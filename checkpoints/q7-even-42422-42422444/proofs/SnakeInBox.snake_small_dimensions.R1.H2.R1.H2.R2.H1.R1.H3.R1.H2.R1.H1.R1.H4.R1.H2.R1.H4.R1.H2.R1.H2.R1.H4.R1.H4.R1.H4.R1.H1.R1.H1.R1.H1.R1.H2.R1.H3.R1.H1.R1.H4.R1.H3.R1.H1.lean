import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s36202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033524320) (lf 7010510426915794632724) (lf 57349)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 102261695660090) (lf 1843345) (lf 1843345)) (node (lf 1693419988264583272) (lf 792724802137096230) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1400971) (lf 1144019866924613639) (lf 909815092638990368) (lf 1400971)) (node (lf 11585104751532957909018) (lf 864793387331960872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909905947) (lf 954875278302806092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 138002266783818) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 116553870016536) (lf 7969885246033140170794) (lf 18143619751945)) (node (lf 14161600707) (lf 9150422824656682041388) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1144050653250650218) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 5682263782215928414216) (lf 3244351) (lf 3244351))) (node (node (lf 94569074278532) (lf 136347495776280) (lf 1071975465952804952) (lf 94569074278532)) (node (lf 972888033719779464) (lf 954875276826345524) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 1103500665894404116) (lf 7315693613) (lf 7315693613)) (node (lf 3211631) (lf 7969903241739952013320) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597579) (lf 105562444922920) (lf 7969903248337021779988) (lf 1597579)) (node (lf 16040583343) (lf 14227816532) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 954868680159297600) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105595) (lf 1130534359494672422) (lf 2105595) (lf 2105595))) (node (node (lf 385041) (lf 1026937272601968724) (lf 8781442902787499622436) (lf 385041)) (node (lf 69823350956091) (lf 1008916274136809512) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1144026463994724428) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 1103503967247908926) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 6040223768) (lf 972874283515314224) (lf 2214846491)) (node (lf 125907571876035) (lf 8265060173910305767468) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 1103478674856214536) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 828750301493461000) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 17046683688) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688581) (lf 126450683035700) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 1130525562596212762) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 8191020978444014092300) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 94565113888779) (lf 882790196339834906) (lf 13221568645)) (node (lf 12953460881) (lf 136354475212896) (lf 12953460881) (lf 12953460881)) (node (lf 1827033) (lf 8412634141893413404744) (lf 1827033) (lf 1827033)) (node (lf 69826975227967) (lf 134701583761450) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187857) (lf 1035951068926492768) (lf 792724800862027814) (lf 1187857)) (node (lf 1144019871287689390) (lf 1144030862041055272) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 139653010940110) (lf 9371981933915436531796) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195173) (lf 1103492972668338246) (lf 3195173) (lf 3195173))) (node (node (lf 12886220944) (lf 1008916274136809496) (lf 118759604682840) (lf 12886220944)) (node (lf 8412670170696942895236) (lf 8412724198492798189612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 137997836943368) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 7010510420318724866056) (lf 3539285) (lf 3539285))) (node (node (lf 102816082665643) (lf 13422362676) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 7527136375461634375738) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007715) (lf 1130512368859136032) (lf 1007715) (lf 1007715)) (node (lf 3539327) (lf 765688909446594572) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760533807327459983364) (lf 864793392365174842) (lf 855785095008075808) (lf 79791760533807327459983364)) (node (lf 1515699) (lf 954857684640038952) (lf 1515699) (lf 1515699)) (node (lf 66526426767385) (lf 1144024264971337800) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105593) (lf 1130514568956166192) (lf 2105593) (lf 2105593))) (node (node (lf 1450129) (lf 426008) (lf 8781541983078813581350) (lf 1450129)) (node (lf 106115288670369) (lf 837764092583641132) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 1144050653250650202) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 134704670769240) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 123151745499160) (lf 972885278631592004) (lf 15235080355)) (node (lf 40136939708425) (lf 900825483422728244) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 1103490769752735756) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162467) (lf 855785093397463048) (lf 3162467) (lf 3162467))) (node (node (lf 95119232770189) (lf 125356808634426) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 9371846811632964010042) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 1103486373316771876) (lf 1728691) (lf 1728691)) (node (lf 12482723851) (lf 6125012668180596998164) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 548869) (lf 15436177510) (lf 7969786154746709934100) (lf 548869)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1026922976736215098) (lf 1745107) (lf 1745107)) (node (lf 140754200461496) (lf 1130507971215212582) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9887797105876965343236) (lf 1008916277022687304) (lf 828753601907441700) (lf 9887797105876965343236)) (node (lf 105015911211163) (lf 1035930175722176552) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 112157300310092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260681) (lf 138003608961118) (lf 3260681) (lf 3260681))) (node (node (lf 1261056276323049492) (lf 94561490010136) (lf 972870984980430890) (lf 1261056276323049492)) (node (lf 8338874188302428700867) (lf 8486367059599694495788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1103458883646619656) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 6493920521460625080328) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1035940071326974004) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941709) (lf 1130491477735243802) (lf 1941709) (lf 1941709)) (node (lf 3342703) (lf 5682263784414951669772) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 125353654517800) (lf 999880488116797460) (lf 872488965)) (node (lf 35737416605737) (lf 14227947604) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 9150539929242110165056) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105589) (lf 101166479269930) (lf 2105589) (lf 2105589))) (node (node (lf 647179) (lf 1144030862041055243) (lf 7453376408669798318116) (lf 647179)) (node (lf 96114251527134608856825886) (lf 1117002666804314152) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 116555346821204) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 1071961173174108222) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 7113965592) (lf 104465953521726) (lf 6375596059)) (node (lf 117111747322053) (lf 9371864818334892130348) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 1103486371437723656) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342663) (lf 6125057697579801018376) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 109962706092076) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153036) (lf 1035951066443415604) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 140203773452463) (lf 1103472079396962336) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 7453178237092054122508) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 102263909990452) (lf 6125057710773940551712) (lf 11074183301)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (node (lf 1827015) (lf 954873078205808712) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902398014) (lf 101166881873968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731785) (lf 125351439925259) (lf 891813892429758502) (lf 2214731785)) (node (lf 175926223028256) (lf 7114276904) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 1035951066443415642) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 1103503967784779846) (lf 3227943) (lf 3227943))) (node (node (lf 123158188531856) (lf 1117002666804314136) (lf 7305793463174249873470) (lf 123158188531856)) (node (lf 12027628456416746422278) (lf 9371954890327439704108) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 1130488178260787212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 8191102041038283653128) (lf 3440987) (lf 3440987))) (node (node (lf 837765199746654346) (lf 15033172020) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 8486367067296275890234) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130525562998865952) (lf 811059) (lf 811059)) (node (lf 1138712) (lf 891813890684928012) (lf 1138712) (lf 1138712)))) (node (node (node (lf 9664798852) (lf 1008908580441292858) (lf 972878685319921696) (lf 9664798852)) (node (lf 12819259559) (lf 1035922479140667432) (lf 12819259559) (lf 12819259559)) (node (lf 15101272277) (lf 9150593976835685220424) (lf 15101272277) (lf 15101272277)) (node (lf 2105537) (lf 1103503966308384816) (lf 2105537) (lf 2105537))) (node (node (lf 1220629) (lf 13690830872) (lf 999890383721447462) (lf 1220629)) (node (lf 9445602264933595545760) (lf 954857684640104492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 9371972933313251541088) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375413) (lf 134705073422430) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 139646433181720) (lf 7969903275824812474438) (lf 1351717)) (node (lf 57730333745221) (lf 1026926274868150324) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801099) (lf 1130525561656688652) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 101164197412872) (lf 3457381) (lf 3457381))) (node (node (lf 103915460010125) (lf 139650460008506) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695949) (lf 8412634134196832010298) (lf 1695949) (lf 1695949)) (node (lf 958549) (lf 1103490771363348516) (lf 958549) (lf 958549)) (node (lf 12886040640) (lf 828750302298767380) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 286739) (lf 16643981323) (lf 101165002719252) (lf 286739)) (node (lf 11879702695) (lf 116561923440716) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 1144016568390074426) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007723) (lf 1130512369261789222) (lf 1007723) (lf 1007723))) (node (node (lf 112711552835717) (lf 112159514902604) (lf 828755800930730020) (lf 112711552835717)) (node (lf 9224227824150619963546) (lf 918839882200645672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 9150593979034708475980) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 138004682702958) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1026915279751708696) (lf 101166881767472) (lf 50031738740763)) (node (lf 46734412161093) (lf 900814489514475564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820260036) (lf 1103469878763061256) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522881) (lf 7969660047360073564168) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 13690830888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 1008922871206674484) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130496975293464602) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 6272559594774731063308) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 139646432772107) (lf 7453223280784909303834) (lf 1409392645)) (node (lf 11215908654132681342992) (lf 15301640282) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1144019866924826688) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 1103489672254357546) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 7114276871) (lf 972867686445547556) (lf 81605370723245044590002182)) (node (lf 140200686117051) (lf 1035940071326973992) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913153249393756454942) (lf 8486511196778003169364) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 1130514570298343492) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 1035930175722176536) (lf 107764488405060) (lf 53330676293663)) (node (lf 125907571875973) (lf 954857686116761644) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1103490769484300296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 7010501413119470108680) (lf 3244363) (lf 3244363))) (node (node (lf 57727649128457) (lf 123156845821996) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980237) (lf 1117018059967332404) (lf 13758980237) (lf 13758980237)) (node (lf 2105521) (lf 1130500274231050272) (lf 2105521) (lf 2105521)) (node (lf 3441021) (lf 6125057699778824273932) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 9328869428) (lf 6494001599448057430048) (lf 73735)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 954873079279550536) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061709118554302) (lf 1103486374122078256) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805715085) (lf 126453166194790) (lf 101166210678822) (lf 10805715085)) (node (lf 106115691389105) (lf 123152416636968) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401323098144) (lf 125351439925338) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162411) (lf 1103512763877933126) (lf 3162411) (lf 3162411))) (node (node (lf 6644080675) (lf 1035940071326973976) (lf 8781541996272953114686) (lf 6644080675)) (node (lf 12027736546106338197510) (lf 9371972904725949218860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 1130493675819008012) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 7453250292487068925960) (lf 3277151) (lf 3277151))) (node (node (lf 26941055131685) (lf 16643981364) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7527172404258653405242) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130494776941264932) (lf 2007267) (lf 2007267)) (node (lf 9329000472) (lf 7969885229540465754124) (lf 9329000472) (lf 9329000472)))) (node (node (node (lf 13422952585) (lf 102261695397895) (lf 7969849211738563002400) (lf 13422952585)) (node (lf 104465954128038) (lf 109955995041832) (lf 104465954128038) (lf 104465954128038)) (node (lf 16711950553) (lf 9150611991234194735176) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 1071953476592713776) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 15301640216) (lf 7305703380186586021930) (lf 10182836929063844724740)) (node (lf 4765294659) (lf 1035922479140732972) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1144037459111002208) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 138004682096744) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 1144037459110920216) (lf 972886378143219782) (lf 55528357437477)) (node (lf 12101532535098123517960) (lf 918844280247222324) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 109412288176133265261412394) (lf 1130488178797658132) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178857) (lf 855758702970912776) (lf 3178857) (lf 3178857))) (node (node (lf 8707655931444491223180) (lf 12885639232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101173961) (lf 954865381624414266) (lf 15101173961) (lf 15101173961)) (node (lf 2007253) (lf 1103503965503078436) (lf 2007253) (lf 2007253)) (node (lf 14227767303) (lf 720657311219318804) (lf 14227767303) (lf 14227767303))))) (node (node (node (node (lf 1138821) (lf 94560953106443) (lf 7453376399873705295892) (lf 1138821)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 9150485886046581620800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056379) (lf 134701315325990) (lf 2056379) (lf 2056379))) (node (node (lf 918828891648401546) (lf 112159515033676) (lf 828759099465662500) (lf 918828891648401546)) (node (lf 12685107373) (lf 1144019866924613672) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 9371972922318135263308) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 1130512370872401982) (lf 3326221) (lf 3326221))) (node (node (lf 10404369013426501148682) (lf 1144008871808172056) (lf 7969885249331675054128) (lf 10404369013426501148682)) (node (lf 97926090784102505085681668) (lf 9150485875051465343020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820014244) (lf 1103473177297993736) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227973) (lf 6272586614173472079880) (lf 3227973) (lf 3227973))) (node (node (lf 15503515811) (lf 15301640232) (lf 15503515811) (lf 15503515811)) (node (lf 113263389532298) (lf 1117009263874179124) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503516619794991923246) (lf 1130511268944838682) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 7231790286609372577804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 918828891312324652) (lf 7453250302382673575962) (lf 4630683653)) (node (lf 12953460911) (lf 17046683738) (lf 12953460911) (lf 12953460911)) (node (lf 14967054547) (lf 9150611986836148224064) (lf 14967054547) (lf 14967054547)) (node (lf 1941693) (lf 1130514568553513002) (lf 1941693) (lf 1941693))) (node (node (lf 1433739) (lf 139646433181703) (lf 828755801064947750) (lf 1433739)) (node (lf 12819325103) (lf 1008922871206674472) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 1026937270387376212) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 1130525565414785092) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808763408) (lf 1026926274868150296) (lf 108864000032838) (lf 10625612834976808763408)) (node (lf 125908377182341) (lf 1026915279752085548) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857387704518) (lf 1130522262853320712) (lf 130857387704518) (lf 130857387704518)) (node (lf 3391829) (lf 8781388844198808289288) (lf 3391829) (lf 3391829))) (node (node (lf 32438747488291) (lf 136350985551916) (lf 32438747488291) (lf 32438747488291)) (node (lf 15906480325) (lf 1144040757645852724) (lf 15906480325) (lf 15906480325)) (node (lf 1007735) (lf 1103486373048336416) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 828753600296828940) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 136348770959412) (lf 8781397864592202580000) (lf 22541666230281)) (node (lf 11363716796102272647188) (lf 94561490010152) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426865689) (lf 1026930672914874440) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067257) (lf 1130511270421233712) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879456905) (lf 139646433312779) (lf 855775195645329446) (lf 11879456905)) (node (lf 141300197744801) (lf 1117018059967332392) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179297) (lf 1117019159478976602) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309867) (lf 1130525565817438282) (lf 3309867) (lf 3309867))) (node (node (lf 12013838499) (lf 1035944469373550616) (lf 7453376426261984362564) (lf 12013838499)) (node (lf 1035941177416278210) (lf 102260621656116) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13282128667113555558440) (lf 1103478675124649996) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440993) (lf 7305703361494888349704) (lf 3440993) (lf 3440993))) (node (node (lf 11068262641749675245580) (lf 112162668904506) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1958095) (lf 8412616119798322495546) (lf 1958095) (lf 1958095)) (node (lf 2056403) (lf 1130500274499485732) (lf 2056403) (lf 2056403)) (node (lf 11543085067) (lf 909804097522712588) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 352267) (lf 1144016569262653498) (lf 7453376406470775062560) (lf 352267)) (node (lf 34638576115739) (lf 125351036878888) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554312) (lf 1117002666804592712) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3318163) (lf 138001864130628) (lf 3318163) (lf 3318163))) (node (node (lf 14228299908) (lf 17046683672) (lf 891813892698193962) (lf 14228299908)) (node (lf 13624713411) (lf 7084387488397454164012) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 9371981942711529554020) (lf 15369789603) (lf 15369789603)) (node (lf 3440955) (lf 6124949611188743929864) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 1144039658134208536) (lf 1071965570348154950) (lf 88255274414891845003001860)) (node (lf 13490512009) (lf 1026930672914726964) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 1103478675661520916) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 882780300735184904) (lf 3391851) (lf 3391851))) (node (node (lf 1433647) (lf 12885770304) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 9371900854828492554298) (lf 1679505) (lf 1679505)) (node (lf 1684415537923154022) (lf 1071946879522947108) (lf 1684415537923154022) (lf 1684415537923154022)) (node (lf 737291) (lf 738671709728833556) (lf 737291) (lf 737291)))))) (node (node (node (node (node (lf 90117) (lf 15301640203) (lf 747678908983590932) (lf 90117)) (node (lf 3154468903) (lf 13422510152) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 1116994970223067194) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1693419988264583256) (lf 1130500274633703462) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1663115) (lf 1144019867797536832) (lf 8781623044573571514400) (lf 1663115)) (node (lf 11585104751532957843482) (lf 900822184887795752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 9150539935839179931724) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 134704671424600) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 123151745089560) (lf 8781541985277836836906) (lf 48930482233365)) (node (lf 15235342531) (lf 9371783753541599313964) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 137999045009434) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 5903624711100845686792) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642914) (lf 139646433312792) (lf 1071978764487688286) (lf 125355869642914)) (node (lf 1663051) (lf 112156226453556) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 134700107366420) (lf 7315497005) (lf 7315497005)) (node (lf 3260783) (lf 909801898499457032) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597603) (lf 116557561364520) (lf 909808495569223700) (lf 1597603)) (node (lf 8781505959783715651750) (lf 123159530176596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 1103478677137915946) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 1035944471856726100) (lf 891813892295540772) (lf 647185)) (node (lf 69823350956079) (lf 1026930672914726952) (lf 69823350956079) (lf 69823350956079)) (node (lf 123160135106764) (lf 1008922871206723668) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293455) (lf 1130525565012131902) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 123151745187864) (lf 8781623053369664536624) (lf 4228128799)) (node (lf 117111747289283) (lf 8412634126500250615852) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 1130500272620437512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 7231844327605877866504) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 11543150636) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 136347495645236) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 137999044902938) (lf 17114718415) (lf 17114718415)) (node (lf 3506553) (lf 666609717644263436) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 7453376403172240179226) (lf 10000375941)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777863) (lf 918844282260521032) (lf 1777863) (lf 1777863)) (node (lf 69826438225983) (lf 138000118644778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 123152416636939) (lf 8781442903887011250214) (lf 1140957193)) (node (lf 1581121) (lf 123151745499176) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1144030862041235540) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1130514570432561222) (lf 3227941) (lf 3227941))) (node (node (lf 15033704592) (lf 1026930672914726936) (lf 1071975470918910040) (lf 15033704592)) (node (lf 8412670172895966150788) (lf 8486511174787770613804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 1130534357481406472) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 7231871349203642138632) (lf 3277145) (lf 3277145))) (node (node (lf 102815948431523) (lf 13690830900) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854107422429315212) (lf 864793389076840506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007699) (lf 1130514567882424352) (lf 1007699) (lf 1007699)) (node (lf 1138695) (lf 7305703363693911605260) (lf 1138695) (lf 1138695)))) (node (node (node (lf 79791760605864921497911300) (lf 900822189384204346) (lf 882806692772347936) (lf 79791760605864921497911300)) (node (lf 12819308711) (lf 94564040146984) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210304249880) (lf 8412724213885960978504) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249018081) (lf 1103500667773452336) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 12482723864) (lf 7969903258232626429990) (lf 1812111379)) (node (lf 141300197695665) (lf 864785690750517292) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821465) (lf 8486529217773582450784) (lf 17248821465) (lf 17248821465)) (node (lf 3211569) (lf 138003205652568) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 125351037190168) (lf 8781623064364780814404) (lf 12013887651)) (node (lf 57730333745223) (lf 918839882200645684) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 1130512367516958732) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375461) (lf 891813890416492552) (lf 3375461) (lf 3375461))) (node (node (lf 103915728511141) (lf 126456320278586) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 7822338323837052616762) (lf 16040714439) (lf 16040714439)) (node (lf 1126034062429536434) (lf 855774097408770084) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 12483387450) (lf 7969687075554907602964) (lf 12483387450) (lf 12483387450))))) (node (node (node (node (lf 155655) (lf 868359) (lf 792714905257377812) (lf 155655)) (node (lf 7449468967) (lf 13422641224) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1035930175990972474) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410180837560) (lf 1103489671985922086) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 81000834017446539126980612) (lf 1117002668079775816) (lf 7969741127546529169444) (lf 81000834017446539126980612)) (node (lf 102816351084699) (lf 102261695397928) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 1144026463994593356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 16443179112) (lf 3293449) (lf 3293449))) (node (node (lf 1261056275853246472) (lf 900814488306286616) (lf 8781623050071129653290) (lf 1261056275853246472)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 107598678058756990325784612) (lf 1130480481410842632) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408193) (lf 828743704423596040) (lf 3408193) (lf 3408193))) (node (node (lf 125355869642884) (lf 12482723880) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 112157300195380) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 1130493676758532122) (lf 1941677) (lf 1941677)) (node (lf 3482023) (lf 5903624713299868942348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 126450682626059) (lf 1071938082557460500) (lf 1409359877)) (node (lf 35737416572945) (lf 136353669906516) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 9371900858127027437632) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105581) (lf 138001058709546) (lf 2105581) (lf 2105581))) (node (node (lf 385055) (lf 123154631229530) (lf 7969885242734605287460) (lf 385055)) (node (lf 11732696719070832476190) (lf 954875276826345512) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701903) (lf 1117009263874228308) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 1130534361105285182) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 136347495333912) (lf 909834889216999492) (lf 6375858207)) (node (lf 125907840344261) (lf 8265096202707324796972) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1130507969201946632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 6272631650169745866760) (lf 3490121) (lf 3490121))) (node (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980293) (lf 1117015860944044084) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712428351662) (lf 1130494776672829472) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375485) (lf 828750301761896460) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 105562444922932) (lf 6493992592248802672672) (lf 13221666949)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (node (lf 122060287918278) (lf 8265096218100487585864) (lf 122060287918278) (lf 122060287918278)) (node (lf 14093884496544365527102) (lf 134702523875376) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 909828290939273254) (lf 3288473609)) (node (lf 175926222913568) (lf 139646433181736) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348696) (lf 123152416637018) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 1130525565549002822) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1144024264971190296) (lf 882809987549134910) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8486529189186280128556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1103469879031496716) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473755) (lf 747672311913824264) (lf 3473755) (lf 3473755))) (node (node (lf 837764100167843978) (lf 15301640244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 864793390150582330) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 134700912672800) (lf 679987) (lf 679987)) (node (lf 102263909990424) (lf 101164465848332) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 109960827576452) (lf 1026922976333217803) (lf 999900283084193824) (lf 109960827576452)) (node (lf 1564851) (lf 94565113888808) (lf 1564851) (lf 1564851)) (node (lf 14564368585) (lf 9371954905720602493000) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 1130525564072607792) (lf 17248821441) (lf 17248821441))) (node (node (lf 46732801122323) (lf 14227767320) (lf 8781650069469870669862) (lf 46732801122323)) (node (lf 9445602264933595480224) (lf 94564040212524) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 1035951066711900256) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 138003608305758) (lf 3391797) (lf 3391797))) (node (node (lf 29139809902627) (lf 1026943867054456856) (lf 8191264204709729747014) (lf 29139809902627)) (node (lf 48933166948361) (lf 1035933474257109044) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 134699570495500) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 1071957875511640072) (lf 3506533) (lf 3506533))) (node (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190345) (lf 8486421110491804434490) (lf 15101190345) (lf 15101190345)) (node (lf 958517) (lf 1130512369127571492) (lf 958517) (lf 958517)) (node (lf 13422911560) (lf 7010483405318030360596) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 548883) (lf 16644137080) (lf 7969849205141493235732) (lf 548883)) (node (lf 12819243183) (lf 13690945612) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076821) (lf 9372062984415078187066) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007707) (lf 1130514568285077542) (lf 1007707) (lf 1007707))) (node (node (lf 774698310208405636) (lf 1008918476045942860) (lf 7453250307880231714852) (lf 774698310208405636)) (node (lf 9224218816401005428890) (lf 105559156588584) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 9371954907919625748556) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 1103489673596534846) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1035922479140667416) (lf 1071957878195994672) (lf 50031738707987)) (node (lf 55530505183301) (lf 8412616112101741101100) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260004) (lf 1130491476527284232) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 666607518621007880) (lf 3547567) (lf 3547567))) (node (node (lf 10847144904496058220550) (lf 14227767336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385788735498) (lf 1026937269984591924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1130500273828397082) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 6493920523659648335884) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483134469) (lf 139647305891880) (lf 828753601236353050) (lf 2483134469)) (node (lf 11215908654132681310224) (lf 15435874394) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9002984002601856041108) (lf 8412724209487914467392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 1130511270018580522) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 7114276875) (lf 8781623046772594769956) (lf 1187979)) (node (lf 12953575599) (lf 112157300195368) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664121374) (lf 9150593983432754987092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 1103500669115629636) (lf 3244315) (lf 3244315))) (node (node (lf 35736342700049) (lf 102261695397912) (lf 1071964475802632260) (lf 35736342700049)) (node (lf 125908377247941) (lf 9150539918246993887276) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 1130512367248523272) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 7305649318299359805448) (lf 3457357) (lf 3457357))) (node (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1144039658134208564) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198448) (lf 134702523744288) (lf 140753462198448) (lf 140753462198448)) (node (lf 3473789) (lf 7453223273088327909388) (lf 3473789) (lf 3473789)))) (node (node (node (lf 319495) (lf 125351036878859) (lf 828753601639006240) (lf 319495)) (node (lf 29140480991253) (lf 16643981418) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332377) (lf 9150539933640156676168) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118423230) (lf 855780694478536752) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11879456909) (lf 1117019160754192486) (lf 1071957877524906022) (lf 11879456909)) (node (lf 106115691389089) (lf 1117015860944044072) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321437) (lf 1117018059967332442) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 1130534361642156102) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 112157300195352) (lf 7969903271426765963326) (lf 2886000675)) (node (lf 15503794375) (lf 9371981911925203976236) (lf 15503794375) (lf 15503794375)) (node (lf 57731139051561) (lf 1130494775330652172) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293535) (lf 8191120055436793167880) (lf 3293535) (lf 3293535))) (node (node (lf 26941055131661) (lf 17046683700) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 7822320309438543102010) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 1103475378200330276) (lf 2007251) (lf 2007251)) (node (lf 139646432641035) (lf 891789699013197836) (lf 139646432641035) (lf 139646432641035)))) (node (node (node (lf 1138699) (lf 102261695397899) (lf 8781505950983259668512) (lf 1138699)) (node (lf 16711688377) (lf 116553870114856) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1035937872572366920) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 10182981044251920580612) (lf 15435874328) (lf 7969786166841337839658) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 94565113954348) (lf 5033730115) (lf 5033730115)) (node (lf 106993846205060452603936802) (lf 9372063005305799114848) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522869) (lf 5460866824533992112136) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 1035953265466703896) (lf 8781623065464292442182) (lf 55528894308389)) (node (lf 13490512069) (lf 954873077803057204) (lf 13490512069) (lf 13490512069)) (node (lf 109412288167125515646877738) (lf 1103472078591655956) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309929) (lf 8781505937789120135176) (lf 3309929) (lf 3309929))) (node (node (lf 8707709976289488486540) (lf 123158187999296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679561) (lf 8265096210403906191418) (lf 1679561) (lf 1679561)) (node (lf 8523817079) (lf 1130525563267301412) (lf 8523817079) (lf 8523817079)) (node (lf 14227767307) (lf 6125057704176870785044) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 1335429) (lf 94567328481320) (lf 7969885233938512265236) (lf 1335429)) (node (lf 16040452267) (lf 13691076684) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 9371846814931498893376) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007725) (lf 137999850209318) (lf 1007725) (lf 1007725))) (node (node (lf 918828891447050372) (lf 1117004867103031372) (lf 7453277329477995986980) (lf 918828891447050372)) (node (lf 12953559213) (lf 918844280247222312) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1035940071595622476) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 1130514569895690302) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 102258474123288) (lf 891809490222497840) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 9371846803936382615596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 6051252706886319079432) (lf 3260741) (lf 3260741))) (node (node (lf 15503581351) (lf 15435874344) (lf 15503581351) (lf 15503581351)) (node (lf 112163810721930) (lf 1144030862041055284) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503584176538181550126) (lf 1130512368456482842) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 7305577262904345001996) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 7453277323980437848090) (lf 9463472261)) (node (lf 106114751766673) (lf 125359358771296) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352199) (lf 9371981922920320254016) (lf 14564352199) (lf 14564352199)) (node (lf 1810621) (lf 1103500667370799146) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 139646433181707) (lf 828759099599880230) (lf 1695883)) (node (lf 17114325179) (lf 1026937269984591912) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 9150611997831264501844) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 134703328591940) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 918844280247222296) (lf 1071965575314260038) (lf 10625756950164884619280)) (node (lf 8412670172896167502018) (lf 1035922479141044268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130857387704486) (lf 1103503963624030216) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424597) (lf 6272640657369000624136) (lf 3424597) (lf 3424597))) (node (node (lf 90067113590792198824411146) (lf 139649520484396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 136347495776308) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 1130507970812559392) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 747674510937079820) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 139646432870411) (lf 7305676353091263610912) (lf 40134926016521)) (node (lf 1387172460461588500) (lf 837764092583575592) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 1035937872303833160) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105599) (lf 1103490772168654896) (lf 2105599) (lf 2105599))) (node (node (lf 1187977) (lf 1144050654123114616) (lf 882796793409601574) (lf 1187977)) (node (lf 106115557171377) (lf 1144039658134208552) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 1144040757645852762) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 138002266128458) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 116555346771992) (lf 7969885260326791331908) (lf 15235063971)) (node (lf 1646665) (lf 1035930175722176564) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 1130500272888872972) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490145) (lf 7969786148149640167432) (lf 3490145) (lf 3490145))) (node (node (lf 11068532859376786292772) (lf 116560715481146) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 8486403096093294919738) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 134702523777060) (lf 2056371) (lf 2056371)) (node (lf 425995) (lf 972854492306014220) (lf 425995) (lf 425995)))) (node (node (node (lf 614411) (lf 1026926277485690944) (lf 891800694129475616) (lf 614411)) (node (lf 34638576050203) (lf 126450682724392) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189259) (lf 1144024264971468872) (lf 52233044189259) (lf 52233044189259)) (node (lf 3416479) (lf 134703463465030) (lf 3416479) (lf 3416479))) (node (node (lf 1736853) (lf 94560953106456) (lf 101166479114282) (lf 1736853)) (node (lf 14161584323) (lf 7527109346167288709164) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1117018059967381604) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 6493884492663606050824) (lf 3522875) (lf 3522875))) (node (node (lf 88255274414894044026257412) (lf 126450951569432) (lf 8191327257303536304202) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 1035937872303685684) (lf 14564270277) (lf 14564270277)) (node (lf 7315742797) (lf 1130500273425743892) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 7969885227341442498568) (lf 3441003) (lf 3441003))) (node (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 1843401) (lf 1008908577555562554) (lf 1843401) (lf 1843401)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929)) (node (lf 1138778) (lf 6272640663966070390804) (lf 1138778) (lf 1138778)))))) (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 7969759133148945661972) (lf 155653)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1144016568389943354) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 134702523793446) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155085) (lf 954873081494143048) (lf 1071944679627227168) (lf 1155085)) (node (lf 11585104749883086422042) (lf 918836583665713192) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 1008918473160212556) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 138003206307928) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 125351036780568) (lf 7969903260431649685546) (lf 48929945329673)) (node (lf 14161633475) (lf 7822284272944942678060) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 138000118751274) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 6124985639985762959368) (lf 3309887) (lf 3309887))) (node (node (lf 1026915284114751620) (lf 1144050653250650136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 1008918473160097844) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429720636300764741676) (lf 137998642249748) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3285391) (lf 972852293282758664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106663500660868) (lf 9328869416) (lf 972858890352525332) (lf 106663500660868)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 8412670166292385923136) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056413) (lf 792727001160351786) (lf 2056413) (lf 2056413))) (node (node (lf 253963) (lf 116555346771979) (lf 101166076461092) (lf 253963)) (node (lf 69823350956063) (lf 1035937872303685672) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 1026937269984641108) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 134702925938750) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 125351036878872) (lf 1071953475720249392) (lf 6375612447)) (node (lf 125907840311491) (lf 918828889097732140) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 134702523547656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7305631303900850290696) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 102266124582956) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 139646433181748) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 1071941381964808218) (lf 17114718383) (lf 17114718383)) (node (lf 3539321) (lf 8781316788803793485836) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 7969903251635556663322) (lf 11074117765)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 9150503904843137646664) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 1071950178057830442) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214731789) (lf 1144037459110920203) (lf 855785095410728998) (lf 2214731789)) (node (lf 35738356162593) (lf 125351037190184) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051161) (lf 9372062998708729348180) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162407) (lf 1103500669249847366) (lf 3162407) (lf 3162407))) (node (node (lf 15033958561) (lf 1035937872303685656) (lf 122058139566174) (lf 15033958561)) (node (lf 8412670172896167501956) (lf 1008900881645305900) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 1103463281961631756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 7305658325498614562824) (lf 3359067) (lf 3359067))) (node (node (lf 6862972516324592599178) (lf 14227767348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1103500666699710496) (lf 1007667) (lf 1007667)) (node (lf 196615) (lf 7969786150348663422988) (lf 196615) (lf 196615)))) (node (node (node (lf 79791760605869319544422404) (lf 918836587893719098) (lf 891813892027105312) (lf 79791760605869319544422404)) (node (lf 1564857) (lf 1008900880973791272) (lf 1564857) (lf 1564857)) (node (lf 12691900403601361141784) (lf 8486511190180933402696) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249018049) (lf 972874284790382640) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422724115) (lf 12885426200) (lf 972868785957175334) (lf 3422724115)) (node (lf 141300197630113) (lf 900814488306352172) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101272225) (lf 1026943867457142880) (lf 15101272225) (lf 15101272225)) (node (lf 3244337) (lf 1103512765085892696) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 7114276888) (lf 999906876395864132) (lf 15235113123)) (node (lf 48933166964745) (lf 954868679756480564) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930565173291) (lf 1130514566540247052) (lf 59930565173291) (lf 59930565173291)) (node (lf 3391845) (lf 909828288926007304) (lf 3391845) (lf 3391845))) (node (node (lf 97318390243469) (lf 12483117114) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 918836584605384762) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1130507971080994852) (lf 991349) (lf 991349)) (node (lf 12885426183) (lf 693635713455046676) (lf 12885426183) (lf 12885426183))))) (node (node (node (node (lf 286731) (lf 868363) (lf 855785094202769428) (lf 286731)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 9371981919621785370682) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 1130511269750145062) (lf 2056315) (lf 2056315))) (node (node (lf 9887797121270329483274) (lf 1144024264971190283) (lf 747687705076613156) (lf 9887797121270329483274)) (node (lf 9224227824150620029098) (lf 1116994970222805032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584816600607743361050) (lf 8486511192379956658252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 16845832296) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421438472) (lf 954857684640038936) (lf 891813893100847152) (lf 10330573015638421438472)) (node (lf 46734143692867) (lf 7527172396562072010796) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076771388835266596) (lf 1103463281693196296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 7010429355525432049672) (lf 3440961) (lf 3440961))) (node (node (lf 1368103) (lf 12885426216) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1117004865827602484) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 1130494776270176282) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 6051198665889813790732) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 126453166161960) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 139652204838996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 1035933474257322048) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 855777395943653418) (lf 2105565) (lf 2105565))) (node (node (lf 647199) (lf 125351037190155) (lf 8781541981979301953572) (lf 647199)) (node (lf 12953575611) (lf 1008918473160097832) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451407) (lf 1144030862041104468) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408153) (lf 1103490773510832196) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 139646432870424) (lf 972885284000301124) (lf 1318945)) (node (lf 125908377215173) (lf 8412670155297269645356) (lf 125908377215173) (lf 125908377215173)) (node (lf 108202919607636519910162470) (lf 1103489669972656136) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3162443) (lf 6493992579054663139336) (lf 3162443) (lf 3162443))) (node (node (lf 57727649128485) (lf 116559775957036) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738507) (lf 1035953265466703924) (lf 14832738507) (lf 14832738507)) (node (lf 1958065) (lf 1130496975696117792) (lf 1958065) (lf 1958065)) (node (lf 3391869) (lf 7305631306099873546252) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 109960491499572) (lf 828752502127362080) (lf 13221798021)) (node (lf 1532083) (lf 15435907174) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 8412670170690432434248) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 101166881923120) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288604689) (lf 1144039658134208523) (lf 972878685722574886) (lf 3288604689)) (node (lf 106115691421873) (lf 1026943867054456872) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517664) (lf 1117015860944044122) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309863) (lf 134703462809670) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 954875276826345496) (lf 7453376422963449479230) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1026915280154820652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273269289) (lf 1130491476795719692) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490139) (lf 8781397851398063046664) (lf 3490139) (lf 3490139))) (node (node (lf 837765199679471754) (lf 15435874356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1130534359092019232) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 109960491499544) (lf 7305766414088694906892) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 109960827576452) (lf 1026922978950807610) (lf 101165808025632) (lf 109960827576452)) (node (lf 1466535) (lf 1116987273641295912) (lf 1466535) (lf 1466535)) (node (lf 16711885013) (lf 8486529204579442917448) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 134701986414640) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 737304) (lf 1071947978162110502) (lf 46732801155093)) (node (lf 9445602263833815416992) (lf 1008900880973856812) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040483) (lf 9150621011627589025888) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 1130534363252768862) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338083) (lf 1035951066443415576) (lf 909835983359918150) (lf 29140078338083)) (node (lf 57729259970569) (lf 105560230330420) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 137998105378828) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539301) (lf 7231979435594699227144) (lf 3539301) (lf 3539301))) (node (node (lf 6936768500368374268044) (lf 112163071557696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695945) (lf 918836585679126586) (lf 1695945) (lf 1695945)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053)) (node (lf 13690830859) (lf 7453205263087864905748) (lf 13690830859) (lf 13690830859))))) (node (node (node (node (lf 548899) (lf 17046683659) (lf 855765300040679444) (lf 548899)) (node (lf 16040468655) (lf 123158993305676) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 7822320312737077985344) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 1130522264866586662) (lf 1007675) (lf 1007675))) (node (node (lf 918813498284261508) (lf 1026932871938015243) (lf 7969759141945038684196) (lf 918813498284261508)) (node (lf 9224227823600260169882) (lf 1035933474257109032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 1026932872340865100) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 1130511271360757822) (lf 3260685) (lf 3260685))) (node (node (lf 10404224882845061103626) (lf 94565113888792) (lf 7305793455477668479024) (lf 10404224882845061103626)) (node (lf 55531042054213) (lf 8486403088396713525292) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 1103472077786349576) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178821) (lf 6051225685288554807304) (lf 3178821) (lf 3178821))) (node (node (lf 10847144907794660253702) (lf 737320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 927853687049044106) (lf 1035944469373550644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 138001058578458) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162487) (lf 828743704692031500) (lf 3162487) (lf 3162487)))) (node (node (node (lf 4630618117) (lf 837764092583575559) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 106114751783085) (lf 868442) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 8486511185782886891584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 1103490771766001706) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 9329000538) (lf 1071946878650482724) (lf 1433745)) (node (lf 17114341567) (lf 1117004865827602472) (lf 17114341567) (lf 17114341567)) (node (lf 12913288357932668928030) (lf 9371954912317672259668) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 1130522266879852612) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 1144016568389681176) (lf 909835988728627270) (lf 53330676293657)) (node (lf 117111747289221) (lf 9371900847131911159852) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1130514566271811592) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 7969732104954111623176) (lf 3490125) (lf 3490125))) (node (node (lf 32438747504683) (lf 126455380754476) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793849485) (lf 126450951569460) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 101165808181280) (lf 958563) (lf 958563)) (node (lf 3506557) (lf 7969732107153134878732) (lf 3506557) (lf 3506557)))) (node (node (node (lf 581639) (lf 125353654517812) (lf 7305658338692754096160) (lf 581639)) (node (lf 1387172460461703204) (lf 17046683754) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426865737) (lf 9371900862525073948744) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445881521099197104318) (lf 1130507971886301232) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1187981) (lf 1144040758518464614) (lf 7305766428382346068006) (lf 1187981)) (node (lf 106115691323553) (lf 1144037459110920232) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 1144039658134208602) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244331) (lf 1103500669518282826) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 1008922871206674456) (lf 972881980096708670) (lf 11208532131)) (node (lf 15503777987) (lf 1116987273641803820) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 1103475376589717516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 828759097586614280) (lf 3318163) (lf 3318163))) (node (node (lf 24741897609229) (lf 105565599039546) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 900822186095870010) (lf 1695943) (lf 1695943)) (node (lf 2007219) (lf 1130496975964553252) (lf 2007219) (lf 2007219)) (node (lf 327691) (lf 8781541968785162420236) (lf 327691) (lf 327691)))) (node (node (node (lf 106507) (lf 102263910383674) (lf 7305793446681575456800) (lf 106507)) (node (lf 16644571321) (lf 6040223784) (lf 16644571321) (lf 16644571321)) (node (lf 136903762026697) (lf 9150620998433449492552) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 134702926594110) (lf 3252619) (lf 3252619))) (node (node (lf 10182981059645284720644) (lf 868376) (lf 792726999885283370) (lf 10182981059645284720644)) (node (lf 5033746499) (lf 1116987273641361452) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1035953265735155812) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 5903588682303826657288) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 125351439925272) (lf 999907975907491910) (lf 55528894341157)) (node (lf 110514274869385) (lf 109957203165236) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176132714901618730) (lf 1130493676355878932) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342697) (lf 7305793433487435923464) (lf 3342697) (lf 3342697))) (node (node (lf 8707709974640019669132) (lf 125357211287616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 8486457139288823463994) (lf 1843405) (lf 1843405)) (node (lf 8121147495) (lf 134701181108260) (lf 8121147495) (lf 8121147495)) (node (lf 14228217940) (lf 7010501419716539875348) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1597573) (lf 9328558120) (lf 891794097059708948) (lf 1597573)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 918839884214009920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 1103512761730449446) (lf 893021) (lf 893021))) (node (node (lf 139275) (lf 116557561413716) (lf 7969786163542802956324) (lf 139275)) (node (lf 105565801365676) (lf 954873077803057192) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101305045) (lf 9371981929517390020684) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 1103500668712976446) (lf 3211535) (lf 3211535))) (node (node (lf 1269898) (lf 109955995041816) (lf 8781541988576371720240) (lf 1269898)) (node (lf 97926681115941660810297348) (lf 7822338316140471222316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391796839) (lf 1103475376321282056) (lf 65428391796839) (lf 65428391796839)) (node (lf 3342661) (lf 6125039683181291503624) (lf 3342661) (lf 3342661))) (node (node (lf 126455515504802) (lf 868392) (lf 126455515504802) (lf 126455515504802)) (node (lf 113263322349706) (lf 123151745499188) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114718439) (lf 1130514567479771162) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 7453151215494289850380) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 891813891624452122) (lf 10000343173)) (node (lf 12953460909) (lf 126458870415456) (lf 12953460909) (lf 12953460909)) (node (lf 1777875) (lf 7822338331533634011208) (lf 1777875) (lf 1777875)) (node (lf 9445858999802391134396) (lf 1130522265135022122) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1695919) (lf 139647305891930) (lf 7305703377987562766374) (lf 1695919)) (node (lf 140200551866543) (lf 1035944469373550632) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 9371972926716181774420) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 138001863475268) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 954873077803057176) (lf 972888582535184458) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 94565114265644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008761233574) (lf 1130525561388253192) (lf 127008761233574) (lf 127008761233574)) (node (lf 3473749) (lf 6494001586253917896712) (lf 3473749) (lf 3473749))) (node (node (lf 90068884478223274941366282) (lf 12482723892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 139646433312820) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 1103489671583268896) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 828755799320117260) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926082057) (lf 139647305891892) (lf 7305703374689027883040) (lf 40134926082057)) (node (lf 12819308723) (lf 864785690750451752) (lf 12819308723) (lf 12819308723)) (node (lf 53332287234073) (lf 109958277054536) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249067233) (lf 891809491497566256) (lf 17249067233) (lf 17249067233))) (node (node (lf 11879587985) (lf 327704) (lf 8191246172719034187814) (lf 11879587985)) (node (lf 106115557171361) (lf 1117019159478976552) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321377) (lf 136347495776346) (lf 15101321377) (lf 15101321377)) (node (lf 3440941) (lf 1130534361910591562) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 1117009263874179096) (lf 891820485338775620) (lf 11476983971)) (node (lf 48933166964805) (lf 102261695397940) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757233557544) (lf 134702523580428) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3514795) (lf 792708308187611144) (lf 3514795) (lf 3514795))) (node (node (lf 97318390292645) (lf 12482986042) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 900822187169611834) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 101166076616740) (lf 1859795) (lf 1859795)) (node (lf 1138740) (lf 8781623033578455236620) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1155211) (lf 1035933476740448320) (lf 8781541979780278698016) (lf 1155211)) (node (lf 32439015923739) (lf 136347495333928) (lf 32439015923739) (lf 32439015923739)) (node (lf 52233044189211) (lf 9372062992111659581512) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 138001998348358) (lf 3449251) (lf 3449251))) (node (node (lf 14228299908) (lf 3489988632) (lf 7305766430581369323562) (lf 14228299908)) (node (lf 15235326147) (lf 837764094731173932) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1144039658134257764) (lf 15504007331) (lf 15504007331)) (node (lf 3162431) (lf 828739306377019400) (lf 3162431) (lf 3162431))) (node (node (lf 125905692565667) (lf 1117019159478976536) (lf 972888577166475338) (lf 125905692565667)) (node (lf 13490495625) (lf 1117002666804314164) (lf 13490495625) (lf 13490495625)) (node (lf 7315742765) (lf 134702523645972) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 891787499989942280) (lf 3457387) (lf 3457387))) (node (node (lf 3288719399) (lf 139650862661696) (lf 3288719399) (lf 3288719399)) (node (lf 15101141137) (lf 1026922976333479994) (lf 15101141137) (lf 15101141137)) (node (lf 66528440295513) (lf 1130496976098770982) (lf 66528440295513) (lf 66528440295513)) (node (lf 15033171975) (lf 6494001592850987663380) (lf 15033171975) (lf 15033171975)))))) (node (node (node (node (node (lf 286725) (lf 15435874315) (lf 765693307493105684) (lf 286725)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 8486529196882861523002) (lf 6107603027) (lf 6107603027)) (node (lf 140754200461528) (lf 138001058676774) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 9887652990688889487364) (lf 109960491647048) (lf 6494001601647080685604) (lf 9887652990688889487364)) (node (lf 105015911276715) (lf 102260621656104) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 1035940071327088716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 134705074077790) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 126450682626072) (lf 909820590197129258) (lf 48930482233353)) (node (lf 15235375299) (lf 8265006130714777223212) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 138003608412254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 6272559592575707807752) (lf 3350935) (lf 3350935))) (node (node (lf 125355399856260) (lf 11543085096) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 1026932871938015284) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941733) (lf 1130534358286712852) (lf 1941733) (lf 1941733)) (node (lf 3309935) (lf 1071931485487693832) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 123151745089547) (lf 8781623037976501747732) (lf 1089541)) (node (lf 35737416622125) (lf 126458065109076) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 8486457142587358347328) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056381) (lf 1130500274902138922) (lf 2056381) (lf 2056381))) (node (node (lf 385035) (lf 1117009265149542484) (lf 7305766427282834440228) (lf 385035)) (node (lf 11732417495893935505438) (lf 109958276907048) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034767) (lf 1035944469373599828) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195157) (lf 138001460822078) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 126450682724376) (lf 882809992917844030) (lf 4228112411)) (node (lf 125908377182403) (lf 9150503889449974857772) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 138001058430984) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 720650714149552136) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128487) (lf 105564659515436) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285601153092) (lf 1026943867054456884) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203773452495) (lf 1130534358689366042) (lf 140203773452495) (lf 140203773452495)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 1144008872681259052) (lf 972862188887408666) (lf 13221601413)) (node (lf 3959857203) (lf 15301689444) (lf 3959857203) (lf 3959857203)) (node (lf 1728711) (lf 9371864833728054919240) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902529086) (lf 1130534359763107882) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 1035953267949748324) (lf 882806693175001126) (lf 3288473613)) (node (lf 175926223028272) (lf 126450683035688) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 1026943867054456922) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 1130522267014070342) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531856) (lf 109958276907032) (lf 130854232637544) (lf 123158188531856)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1130484879725854732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 7969741112153366380552) (lf 3391835) (lf 3391835))) (node (node (lf 783720904639398026) (lf 737332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 8412580091001303466042) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 1103503965234642976) (lf 811091) (lf 811091)) (node (lf 196619) (lf 792710507210866700) (lf 196619) (lf 196619)))) (node (node (node (lf 79791760605869320014209030) (lf 102263910252602) (lf 909828290536620064) (lf 79791760605869320014209030)) (node (lf 1515687) (lf 1026915279751708712) (lf 1515687) (lf 1515687)) (node (lf 12691900407449987383320) (lf 1008916274808094792) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105569) (lf 1130522265537675312) (lf 2105569) (lf 2105569))) (node (node (lf 5570207763) (lf 13422362648) (lf 8781623047872106397734) (lf 5570207763)) (node (lf 9445602264933595545776) (lf 918828887084269612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821409) (lf 9150612004428334268512) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 1130534362850115672) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 136347495645208) (lf 1071964470836527172) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 105559156588596) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 1103500665357533196) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 972878683709308936) (lf 3424613) (lf 3424613))) (node (node (lf 130304007577741) (lf 136351925076026) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101190349) (lf 8265060181606887161914) (lf 15101190349) (lf 15101190349)) (node (lf 958565) (lf 1103489671851704356) (lf 958565) (lf 958565)) (node (lf 12885426187) (lf 6493974571253223391252) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 548875) (lf 1138794) (lf 972878684514615316) (lf 548875)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1116994970223198266) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 1103490771497566246) (lf 1040507) (lf 1040507))) (node (node (lf 95117487743109) (lf 954875280517398604) (lf 8781397866791225835556) (lf 95117487743109)) (node (lf 9224227824150620029082) (lf 1144016568389681192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 1008918473831350348) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 130854232744046) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1008900880973791256) (lf 972878686393663536) (lf 1269787)) (node (lf 46734412128323) (lf 7822320301741961707564) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 1130488177992351752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506497) (lf 7453151213295266594824) (lf 3506497) (lf 3506497))) (node (node (lf 10846892702916925472774) (lf 13422362664) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 116554273030196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 1103475377529241626) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 6124985642184786214924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 136348770959400) (lf 828750302701420570) (lf 4630585349)) (node (lf 11215841098488869093392) (lf 15033172058) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406084) (lf 105560230543424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105533) (lf 1130507971483648042) (lf 2105533) (lf 2105533))) (node (node (lf 647215) (lf 126453166162010) (lf 7969903257133114802212) (lf 647215)) (node (lf 106115691405487) (lf 1026932871938015272) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451359) (lf 8412724220483030745172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522841) (lf 1130512371275055172) (lf 3522841) (lf 3522841))) (node (node (lf 35736342749209) (lf 102260621656088) (lf 999906881764573252) (lf 35736342749209)) (node (lf 117111478853765) (lf 8486457131592242069548) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118569510) (lf 1130511267736879112) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195211) (lf 828752500516749320) (lf 3195211) (lf 3195211))) (node (node (lf 57727112224777) (lf 11543461932) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480331) (lf 125351439925300) (lf 15906480331) (lf 15906480331)) (node (lf 1941681) (lf 1103478676466827296) (lf 1941681) (lf 1941681)) (node (lf 3416479) (lf 720652913172807692) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 6040223755) (lf 738678306798600224) (lf 7231862348606289805445)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 8486457146985404858440) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153061709118554334) (lf 138001058758704) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 9731940489) (lf 1144039659006836836) (lf 999900283486847014) (lf 9731940489)) (node (lf 106115691421857) (lf 1035951066443415592) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348640) (lf 1144037459110920282) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326247) (lf 138001997692998) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 112156226453528) (lf 891817186803892286) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 9150611975841031946284) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738633) (lf 1103472078054785036) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162463) (lf 828755799051681800) (lf 3162463) (lf 3162463))) (node (node (lf 1417261) (lf 868404) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9371810782835944980538) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1103473179177041956) (lf 2056437) (lf 2056437)) (node (lf 123154631229464) (lf 7453376395475658784780) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 13422895236) (lf 1035930178205564986) (lf 1071957877122252832) (lf 13422895236)) (node (lf 1564839) (lf 1144008871808172072) (lf 1564839) (lf 1564839)) (node (lf 15101272265) (lf 1026930673317609544) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 138000521297968) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122309) (lf 15033171992) (lf 828759099868315690) (lf 46732801122309)) (node (lf 1597507) (lf 1026915279751774252) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 9371981940512506298464) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 134706147213416) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 1117015860944044056) (lf 8781560015069509140550) (lf 29140078370853)) (node (lf 57730333745161) (lf 1144019866924613684) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609002) (lf 1130534357749841932) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 7305766411889671651336) (lf 3457383) (lf 3457383))) (node (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843407) (lf 9150503897146556252218) (lf 1843407) (lf 1843407)) (node (lf 2007269) (lf 1103500666968145956) (lf 2007269) (lf 2007269)) (node (lf 13691347020) (lf 7969714097152671875092) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046790270) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 900825484630753344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 1130525563401519142) (lf 2089211) (lf 2089211))) (node (node (lf 7527046280383705464964) (lf 1035940073810214988) (lf 765702103586127908) (lf 7527046280383705464964)) (node (lf 12953559227) (lf 105560230330408) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 1103490773108179006) (lf 3293453) (lf 3293453))) (node (node (lf 10404368998033136959498) (lf 1116987273641295896) (lf 7453376415266868084784) (lf 10404368998033136959498)) (node (lf 55531042086981) (lf 900814490588217388) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1130493675550572552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 6125012661583527231496) (lf 3195205) (lf 3195205))) (node (node (lf 10847144907794593103878) (lf 15033172008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 116555346772020) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 1130507970409906202) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 828755800259641370) (lf 2483200005)) (node (lf 11879702701) (lf 16643981402) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 9150593972437638709312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 1130512369530224682) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 136348770959450) (lf 6494019617145101828134) (lf 1695889)) (node (lf 140200686117039) (lf 1144026463994478632) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913288357382577569822) (lf 8486529211176512684116) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 1103503967650562116) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293649) (lf 954868679756480536) (lf 972886383511928902) (lf 53330676293649)) (node (lf 125907840311429) (lf 1008900880974168108) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1103500665089097736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375445) (lf 738665112659066888) (lf 3375445) (lf 3375445))) (node (node (lf 58827831877675) (lf 11543593004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738501) (lf 1117019159478976564) (lf 14832738501) (lf 14832738501)) (node (lf 958547) (lf 138001058627616) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 738667311682322444) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 126453166161972) (lf 747685506053357600) (lf 1122313)) (node (lf 1387172460461703188) (lf 139654620758136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972287513) (lf 1008916274136957000) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555359906676926) (lf 1103489672657010736) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10805715081) (lf 136348770959466) (lf 7969849215037097885734) (lf 10805715081)) (node (lf 141300197744817) (lf 1035953265466703912) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321433) (lf 126450951569498) (lf 15101321433) (lf 15101321433)) (node (lf 3260715) (lf 1130522267282505802) (lf 3260715) (lf 3260715))) (node (node (lf 11476967587) (lf 1026937269984591896) (lf 1071961172301643838) (lf 11476967587)) (node (lf 15503843527) (lf 1144008871808679980) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004680) (lf 1130496974353940492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408225) (lf 7231916385199915925512) (lf 3408225) (lf 3408225))) (node (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 8265042167208377647162) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 1103478676735262756) (lf 2056419) (lf 2056419)) (node (lf 1138728) (lf 7969903243938975268876) (lf 1138728) (lf 1138728)))) (node (node (node (lf 221195) (lf 1116994971498381370) (lf 882793494874718240) (lf 221195)) (node (lf 1531963) (lf 123151745187880) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 9371981927318366765128) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 134703329247300) (lf 3260675) (lf 3260675))) (node (node (lf 1220740) (lf 16643981336) (lf 882806693443436586) (lf 1220740)) (node (lf 13356277955) (lf 1144008871808237612) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 9150621013826612281444) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 6051162634893771505672) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 1117018059967332376) (lf 8781650087062056714310) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 1008916274136809524) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1130494775867523092) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 7969876220142187741192) (lf 3359083) (lf 3359083))) (node (node (lf 8707709976289488437388) (lf 126456722931776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173905) (lf 954865382698156090) (lf 15101173905) (lf 15101173905)) (node (lf 8523800679) (lf 1103512761596231716) (lf 8523800679) (lf 8523800679)) (node (lf 737287) (lf 7969732111551181389844) (lf 737287) (lf 737287))))) (node (node (node (node (lf 1335435) (lf 102263909990440) (lf 8781541973183208931348) (lf 1335435)) (node (lf 16040452263) (lf 139651667968076) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 9150503900445091135552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 1071947979034574886) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 253969) (lf 1026937269984591883) (lf 792723701350400036) (lf 253969)) (node (lf 1564735) (lf 109957203165224) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1117004865827848268) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 1130522266477199422) (lf 3244303) (lf 3244303))) (node (node (lf 12483518602) (lf 116553870114840) (lf 7969903263730184568880) (lf 12483518602)) (node (lf 117111478853827) (lf 918828888023990316) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 1130496974085505032) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 6493974564656153624584) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 125351037190196) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1130522264061280282) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 7969660049559096819724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 1035922481624170540) (lf 101165405372442) (lf 11074084997)) (node (lf 11879686289) (lf 15033253984) (lf 11879686289) (lf 11879686289)) (node (lf 14967054535) (lf 918844281186779208) (lf 14967054535) (lf 14967054535)) (node (lf 2089087) (lf 1130525563669954602) (lf 2089087) (lf 2089087))) (node (node (lf 113261375783050) (lf 1026943867054456843) (lf 7969786164642314584102) (lf 113261375783050)) (node (lf 17114325167) (lf 1117009263874179112) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 9150621005030519259220) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 1130534361507938372) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 109957203165208) (lf 111063023288394) (lf 87046201075363972919787536)) (node (lf 8412634141899923931268) (lf 1144008871808548908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387475110) (lf 134699302060040) (lf 130857387475110) (lf 130857387475110)) (node (lf 3490133) (lf 828753600028393480) (lf 3490133) (lf 3490133))) (node (node (lf 90068884532267569981440010) (lf 12885426228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480269) (lf 7379562422871689527354) (lf 15906480269) (lf 15906480269)) (node (lf 974899) (lf 1103490771094913056) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 7969759128750899150860) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79790579942186610048679940) (lf 864793387331960839) (lf 792721502327144480) (lf 79790579942186610048679940)) (node (lf 12416606375) (lf 918828887084204072) (lf 12416606375) (lf 12416606375)) (node (lf 66526963769369) (lf 1117002666804461640) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067201) (lf 1130512369932877872) (lf 17249067201) (lf 17249067201))) (node (node (lf 1319057) (lf 11543085080) (lf 891803992664358950) (lf 1319057)) (node (lf 106115557105825) (lf 139646433312808) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101305049) (lf 139646433312858) (lf 15101305049) (lf 15101305049)) (node (lf 3457325) (lf 1103503968992739416) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 1144030862041055256) (lf 909834883848290372) (lf 12013854883)) (node (lf 57729259987013) (lf 1116994970222805044) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030211084387) (lf 1130507969470382092) (lf 61030211084387) (lf 61030211084387)) (node (lf 3539297) (lf 8781442887394336833544) (lf 3539297) (lf 3539297))) (node (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 9150485882748046737466) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 138001058660388) (lf 1859763) (lf 1859763)) (node (lf 12482723847) (lf 1071933684510949388) (lf 12482723847) (lf 12482723847)))) (node (node (node (lf 1269899) (lf 1116998270033264704) (lf 7969903254934091546656) (lf 1269899)) (node (lf 11585104751532957909034) (lf 139646432870440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 51133398212635) (lf 8486457149184428113996) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 134703731900490) (lf 3514795) (lf 3514795))) (node (node (lf 14228299908) (lf 109955994943512) (lf 7453376411968333201450) (lf 14228299908)) (node (lf 13624729795) (lf 837764095804915756) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1144040757645885542) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 630578721601978376) (lf 3211583) (lf 3211583))) (node (node (lf 125905692565637) (lf 1144040757645852696) (lf 8781623067663315697738) (lf 125905692565637)) (node (lf 14564270217) (lf 1144024264971190324) (lf 14564270217) (lf 14564270217)) (node (lf 7315693645) (lf 1103490770289606676) (lf 7315693645) (lf 7315693645)) (node (lf 3342701) (lf 8781541966586139164680) (lf 3342701) (lf 3342701))) (node (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 1035930175722438714) (lf 1646737) (lf 1646737)) (node (lf 13872496543863466164312) (lf 1103478676869480486) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 15033171979) (lf 828753600833699860) (lf 15033171979) (lf 15033171979)))))))
set_option maxRecDepth 524288 in
private def p36202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a298fc3611b314c76300931b8c3e1e6c3d787aca49f493c09e53198f0a1a82301c5e5080e11642498602a3bb477426653178be618023a3c7af0e8d2ebe2e785d70c4615442898bae8f3b1e7c3ce5315a426365a989d2131b291ce63d78738a62317ac1238256a61f0b446ca530d837e49c436a530b848e0952984ce9b07963aaa983c36d005e018a33dc67b0c3d48be068922e8f731eec3dc92088d4f1a9c3d48684a60b36442b58d9c9bbf099413789871c0e067c0d28ddf1a4e00fc97051afa35e343a257c111095e3682981c61723554c061ec80bea5ff07ec0fe8dfca5fb0f9426052fb807a4b8296dc3cd07924b6a959c54123aa4aca97cc1bd25c702c492a86d28da31e9c36852cba5c64b2c6ab52f7819e01a297ac37900e1485e01d9216a5e738e48ea8e36a5e3014c1009272a4db020410c8619039a052c93652ef87324b4c1cf802901114bb60a98525032d4bae0299239032a149471b52e98f2e1b22973c0cb018e342a972c19f034a345a971c1d703a63752970c0db00d148c635e86878f2e1a1a337c0b109061a6c70b866f09821ae491852df8ad6384a96ec3cb079e4b6e70991d51c211bd63dd86f4a5b314842928ecea5af037c96ac4e502914b4e04191d507320ec46b152d1819a032c68952cf8bd609549038600a59b188c31085b2a59707446a852c99c26149476152c7a51a022a962c7a90d2148d691a822ea587490c6a952c19b1a367429291d51b3546762e6861f233a1e32340c6810f72192295fc0d524994ae603d92b900a6112471f92bd825219d6058869f0cea1b240ca52b98182032c0638d1f2572355a95dc7a90da54ae601d92b786f201aa95ac05325354ace7098d352536032c8e952b1824202c404492af8d361e9c34752ad818e075c11752ab936a27340ba8a44a4870f4c921528187960f3c76146798d8a1b3433786790d061c9c94052a98cea4a9e34f80b0a54b02c434d869f0cde19d4341872325034a0403152a38f2e1c8a950c6cd0eaa1c9a94fc14b03994a761328e88a537054c0c852999cbe4a5e2929296a48701f4921529785ea0d4294ac3cb079e4a4e73091d51cbd4a468ea8ecaa51f366c8ea8d9c9aeb01a401e803f1ae94a3634887a90dc5393e1318e4ea517020c944c3d3017d4a169428d26a50f175c1ea8538a50b06c474652838cf21b9a940c009069549fe03b80791b2148be03e922ea4fb017c919c0b124661a0a93dc7850d6949e630c8617036e2a3c2ca8a88a4ef0dcc19f5275858649a2939c0b10d3e49c633a86c9247149be01d8068a4db07f402980b124d71a7c33a86c9031d492e92586c4a4d308b48e8818ea4cf1e9c362526584ca0bb2931c7a90d61498631386230c3207cc0fb925f8102086492d525d83ee496e0ab81cca4b31e9c38f52578d6249563d4869ca4a7186430b821305ab0b5416052518d7204ea927c0b124661ae2926c0450125492e3d38682a4931ea4353524786f2112a922c619031702040c5524387620e628e0c0832381490633c86cca47f1ef491ec7af0ef148ee36680b10cf21a8a0c5c2190391060e0c1801b031548e60a9818ea46f08b491ac0b10dc248ce3d3869aa463130c09e522f8086024a916c3cd079248ae76991d51db948a621580fca44f0874912c1550339488e31185d70b9e00fc0208516a44317cc323918f0bfd487e25484caa43b007490dc0230301486602091a4a42f033c03652158c8e1ee434087ab8f56187a909c619242301fc08f51918be64642907c2651d21483630c861704420b02328c65b0b3a19428fec5f106521284217467fa3fa1bd2305c5f108da182a0afc15f02c2178a301c4190e7e180c33f87a2a41717d42a485fea41317cc32451efa3de1bd2903c79b240b1ebc37552038bda1984303520182b600928ffc13505911bb639c87af0ead192630786488cfb1bb4164867d0e1947f63dd86e8a3f7095c8e2c61f238a1bb28fcc5e50c0547de2c4863c8f231e442e6473b8f3e1cea8fac6170ca147ce02481848e8b1eec3a251f18e8a47be3dd8798a3db18e417551eb8bda181a8f4c79f0dd9479e1208239017d47960b2821b038d478e10c81c4a3c3085c0e351df899647763ce879f0eb1476e32c8608a3b302040ab8219038d475e06c8068872b0bfc1ca51d581060f6c17f839ca3a708bc8e8c6c50f4e1b82149c61905320a4a8e7c61905251bf63d386fca39b0a6c31e51cb816e050a8e4c0bb0049471e30f8767238b1e7c3d8415b82b2056c2f151c3810634f48e0c3dd073946fe06f837f00d546f606b8140a3770f9405f51b981ae050a8dbc0d700d11d3e3d3874e979b2c2c14c8bcca36b0364036439581060f6c1ca51b389ce138431e44db89b646c6269863ca35f34d42418d3c89ab05040a1866b09aa18f28d1c08305f2468a8d6c3d506e60bdc1ac51ab89ba46a61eb84c0a34f0f541bc8358a34b036c1be806aa3470eac1e98394a30b187c16387ad0f5e1c2a33dc7b10cfa1bb43d6867b0f3646128d0c4950c260e242bd8487233f187c3a2919d8f761eaa8cdc21b039146662f286010a12465e3cd87658f5e1d928cac1db0c3e1b7c3c587b2a327127c31e43fd8c2612541c4848c87d70fac1fe80bea3231804323918f8f3246363dd87b8a31717942aa845b0c0946262058024a30f17948c2c6030b7e09522ffc5e50bfd) (ReplayFast.packedGroup 6 0x384c0658153034a168476d93f31d8646b4758802f06da018c34187a70d8a063a9f9c0cb079a148c9db53dda7ba02c29eac36125491b9e241812900ee014430b861927aa0f642d585ad0a364a749c48e9b1c72398476d82c1019607ec0d882c304661b9437387970eaa1b24351929b0162384c1e685371d852f8630b861917c212a45eb53eda4a639829eac4830372185c1ec85ab0b5a146c94e93d5271220de1ec85ad253a4fac05f8e610c4e188c30c8836a7ab120c094807725e64f5c9ea8e43079a030c0ff93b6906f01f46b281f303a620da9f5ce611c720a7c31386210c46186406f80d51b860bac9f2cd6503e64e960e993a4a713020c9f78398a53b189c3118619010207240e680bf02ae4faa339c013069106e60dc86730d234a7475146738c4e188c30c827b1c7e020410d81c9039a055c1ec93ec8373014430b861909064f940dc93c904420b0413782c307b24fd42d591d51db616b428d8e130352398406581fd271106e69f284830226044403b8051068e0f349f983d927ea4e9c74d80c30052020c1cc839d073e0bbc04486930d221e5c3d486730d3a005c0dc80b0a7eb0f642eb8617044216ac137853ca7e70f649f08e391c5e4fc6041839904424fbe1fc80bea7cb120c31386230c3209ec9f293c70102086c0e481cd02ae4fa476183d527db02fc2d693eb81aa07da9f4c61927cf020410d81cd00460f7c1ce53e584f6120c088807700a20d1c1e693e501be0f649f08e3927ae020c1cc80c3005202fc1cf808903f24aba9f2c3cd068e120c03b805107b24f8471c8dad27ae020c1cc80c900520e7c95893e383fe4f529f0c3d90bae185c040898304364f7e29e85aaa7bb1a7c3438062a7b714dc2d68e5ea7b3490c6b453a79d46357c24193a6a7af38fc6ab8483248638e29eac5ad1c4d4f4e13d811aa7a31a843c287510d3a1ea43978e2f1c6e4bcc6d68e3f1c8e0e3c321839f0966130c2648e3d06ee100a9b7c64326dd1a9635280b0a79f3bb4241922aa79b4d1471b853727974bcc1e58e46a78b4db49e253c99d323a8c8ea84831d354f1e97984831c7d4f1671782071d554f0e32184b6a783190c15553bf873e0e629ded333260a369a1c9c56b07254eee30b8643090628e29b6c20526d94d9634f87970e460bbc011805106c24d941a553b984c63a2229bc6170a6d0e36102827b0026005408d838d037d4ede0d88367254b014495253b586920d8475f531f85de0be498f8348a76702c49d8c6a1275f1e1438182aaa75b074458153aba3aa3b62940d2811da60f1c76e53a98d3602c29d3d2431d354e96162827b15f14e8e9b881ff1c5d4e8605892350d361e9c37093691c5e07446f2539fa4fe36440a9923aa51f0f241e6928ea73b0f241e68e9b2737475474c5399a732082c1068e08a73338841048eaaa72f490c6b75291a5223b629cac48318614e163419384a727185c7178e390c86120c66d53678a4a4d9a9c5c56b27154e46321938f84f60aaa9c6c56b180148ee91d8190a7170e4c0098116a6c70f2c1e79362a71347440ca53878ad638ba8e8d1d104654e161ac835b00c51e3e3d7878f0b994e0e0d29381835239ba9bfc051034200b402f42a784f60a9a9bec6870dc94dee0438d52a6f3073c9bbc029010d4dd628d85aaa6e7391c9a18dfaa6e308140fd8e548a6f14dc2d5536f8ad63b629b6c20d1c8d4dae9a286210c4616cc29b8e371cbe370474c820501964da61628232a6cf0d841a553658a360672916c3d124594d8e6e191d51b814d863c28702a6bf06a4753535d81621a6c3d386e10465495600b80b124aa19c29adc6a303761b663aa86d8a6b318646ec8e2724b7020492d5357a6ae369a9a1c15726854d5e13d8e468e331e5c38c535582ae07ca9a9c20f1bf94d4617582748e531c1c394534f80fa18640ef81c88e0b1c143aa86b6a55f4abc058534d808a07849a5c15703014d2634e80b0a4af02c492b8114a68f389c13d8e54a68b02044c153438c3202040ee81caa68348c409c533f8b5a14ea99ec0510186021c030933b8d0e1a4a99cc27b03754cde10982c0a66b01e40dd5333a4261baa993d31901614c5e2f29316a50f167c94342cb84520b2a97dc2a1058d488e31386230c3207dc0fa8d71841e07324c1c61913051bde3d786f68daf1e1436b46eb933a488c6c986eb264e343a375c6eb25f635c2998c03d236d488e3758d7124464cbe01e91d6a447488c687532d847a0602911c99d1a06488a995c04901ed1a5e36c87550d2d4ca606981e504854c9e0d88da2a49b01f406981e524994c969298d928dd71bac6ca4baf8f3a1c32375cbaf0dd6185c30c8b5d177a2db415082651b2d2ebe3758d9504ea4c945d78d0ea64b267413392239b1a06a46d14baf81d218942e785d9264210c421a84751303010403746eb933a365413986eb177626045d78da28dd71bac687899d1302362c0b992231b2606b46d1522381b201a49118a4693031bac6878d9504ca2602681c2671b29260e0ae8217039926063138621264a46dc8eb82ea8dd736541398d03133a185c30c9327130624cc49489810dd61ebc3cd93170a9606c40d781a912f6364c6c58d8d033208f499281808dd7091c681899d0dd609540d082671b194c9e0808d8904ce0b846c681a51b254c9607486250b9e176402684352647273c990c8f501da)) (q (ReplayFast.packedGroup 6 0x3bb476c83cb0dce3a8c1168e3f0ad612bc9dc8e16895f06e40468eed045a38fc03b810f0c2e18643518e6b034a2b7c97884af15151a8e30b861904262f84160422d80ee014430b86190102260c10c92451c2e073416081cf0416052c0ab82c31be606840c786cd0d8a1d543d386a30dc202c411681211cd6494c6e446e78372023477683cb00ee0144093820d01621a743d486b10da61b9c9a28e3f0ad609ec9b3c1bf00220452373c1b9011a3bb41e58077024e014410680b10d3a1ea43698e170dce38fc2b5827b02a606fa373c08d1c2e06e477683cb00ee049c028820d01621b9c73581a526cd4e262b4919ca6f314941a8536781020834954c0b10d3e1e5c364861924d748d4381c1cf0396052c0c746e781021a6c3d3868f011a01dc30c820f269e07249bc8d68811b06e4373808d0e0649ac95480c304de4e9a954c08d03721b9c381926b1d56081c041922d025201dc02880b10d361e9c347936704de395495493a6981b074c60653678dce1c0c961c21126c949ae094807704f64e24108926b27120844102922d00a202c496186a10c864eba961d22d040a0144058869b0f4e1a3c7398083272e4aa60e983d3181b4efc9c24703811a1b9c0dc93b30e06303406193a7042649aa606c1b90dce02349d987031d56020c05e839d05f20bbc0fc91d5245a04a403b805101621a7c3cb8723181a084c9e392a90a4a4f52606c1b91d5601449e48e0926ce3a52381c083017a0e7417c82ef03f247542eb8541245a04a403b80510c2e186413d87030162030c96993970c86303429292c28e0707e409486a10f0a1c0c9e093b4a7af384428f8e1aa76b1a7c3cb8723245a01449da8ed2a7ab099470353c79d5638449fc8e5ea6cb020c9b253b38dce4e261e99388a6cb0f4c49ac0e1017d0236046893525df4d141378e2e926b06e40468eab0dce020c916812900ee24d497780bd03f20864107839d2792382472a82f90a4a032c0d293d51d294bbe49a86e7010618649d94eaba41e3aaa49ac08d1c5e06161328e2a811b1b9c04181b9245a04a403b80510c4e188c9b280bd03f20e641ce839f0046007417782f9011a4d1410893c71c66389c017836101964f5c05880850d3607cc3d3868f0e2a022c18d92cb0a020612046c6e701064d9405e839d004607e430c8935041e072c046926ba4864fea046c1cf03721b9c8ea8083073a0be4916812900ee0144058869b0f4e1a0c9fe8643248601dc02880b10d361e9c347808307320e7c04692ef1aa6149493553fd80a238847698e731d7e0694017836100c524d649a80c327ad4d963738083037248b4094807700a24a249fe9345278e4db405891a307a638cc9b2839ca513020c0609288a7fb1b9c0418619126a4ece0e6802307a60e729c2c029011524d60dc922d00ee04a414f939900a202c434d87a70d1e1b9c04193d707a600a49df80888dcf120c0dc922d025201dc76e86e7270a38e449a8e9b043a084c9f693fc926b120c9c28e390dce07e40dc8edd245a04a403b805104f6190c49a82111cc2032c9d949358372120c76e8643270a38e413d86e703f248b4094807700a2384c0a993b10162014430b861905561c043cb89350d9201640c753b18c8609ec09493b0a70b06e4916807702521b9c0fc80510906083c73080cb0172260c7098edd04323a6c321926b0a423b6a935c0b10d461d543c3859a8dcf06e42418edd245a04a403b80510dce38e4103926b27d63a6c9f680b10d3e1a843cb87850d921c0c1379384a7db032406593ed1b854fae71c86170c3209ec3218879017e03849f5526b8372120c76e86e71c72081c916812900ee014493580b10192032c6e18e6124a63a6c13d864327230f5476186170c324a1c76d851f181949ae0dc84831dba1b9c71c82070c2e186434f87970d924e4474d82c124d609bc70953918d461d543c38edd040e48b432183d51d863b742cd851f1db54c3676e85d70c2e18649c846e78372120c76e922d025201dc9ff86e726194ffe06580c31cc24d3c6b253fd9c2639849fcc1a525e14e462a092c918194e1610386170c32384c9c28e9b24d60b029c2c20702524e42986c0510c3202044c181cd1c26008c0a58157041637b405881a1005a1a6c91d87a70a364e14964526b80a248e40d28e8105a23982373c0bb0372120c76e922d025201dc028861913060734709814b02ae082c6f680b1034249aa0dcc07700a206e4373930d010647541ef93e9073a3b2c71f82f91d7200bc1b092431ad2030c9fb81f9042a087c7358e1703a6054c0d281bb00c61a1c36a53f787be4e22986c6e7037201dc0288ed927ee07e410a821f0442086c7358e171d4638fc0658153034a049c9fc8ecb27fa0e2c98653fd80a202c491d869b0a361e9c8d686831d724c1c77553f9878e48ec2918eeaa7ef0f643738ed9037201dc30c85ad1cd64a7477581b11c7e4fdc0908dc901be207c05f53f783f606c406586170b56146c02891d11d9614dc70b8153253648ec364838b0f2e1b540df51d181960f1c9db4ebd834a474491c4be185a23a22373c6e7017a02e42418129037201dc9fb91d507320eac1fa83f317c23af4757836d1d9d3af61b383611d794aa602883cd25524fe29fdc0cb0186356a9fcc0510e461b241a583611c1a39640a981a503214fde10d821f042a07e40288e391cc2) (q (ReplayFast.packedGroup 6 0x353276bce470d4635ba767c5d70c2e4b1a3bcc6b10da61de21c2c08d0d220e1275ac21f27ed1a4604183dd0c2e13041fa8398871b0d941b08eb4870b1a44046838d07c20e149a74537843e14da1c2c08d0d220e3430b83c5098209ec30c838507160fd45f64527858a2f2a1f0c617078a1304261827b024e01441a383c725023b8c8d584d7106e370c76b8215043e041c7308e13034a0b140339231027d0e363488205024e023403b805101621a743d486b10da60e341f08779269d0f861c68691040a01dc093805101621a6c3d386e1053e02341f093751d9e149c9a7c4491d853b3e30b821f0a6e16ac9a78e5f26063b3c0d8936aa69f084411293da8a4f023430b83e109821a441028077024e0144058869f0f2e1b2434e87a90da609ec2e786210c324f1c0a981bf0712149c91584d707ea0fec3038beb17a22fbc2a49239034a39ba915c0510a364e0c91d45278b5a4dd21f0c3e107ca3b4a1c6c691040a01dc093805101621a7c3cb87230d3a1ea436986b104f6023430b838d0ef238cc2608ee30a4e0d22771c36509ae3b5a293c6b10a4d38ce1eb808c8a4f01dc293477984f6081409380770ad64d9a293c01302290e36348827b0a4e0e3476e821f106d0e36348820500ee049c02880b10d3e1e5c391869d0f521b4c358808d0c2e0e349a780bd043e38cc2604527a4561a441028077024e0144058869f0f2e1b2434e87a90da609ec04684a50c1a185c30c8ee31c2639840a981a5037e06ec94d857d09e215b429387790f5e1ef43228a8e9dc71a441028077024e0144058869f0f2e1c8c34e87a90da61ac40468617071a0f5c260834906ce0d9426b8ee2a4571a4413d922b04224d3c41b8edca69f1a441028077024e0144058869f0f2e1c8c34e87a90da61ac4046838d1aa148ae1a3808d0bae185c9158edd07ca4b1e10a93dea4571a441028077024e0144058869f0f2e1c8c34e87a90da61ac40468617071a0f5c6a884c1042a38ce1a484d71c1b0d947734d5180a2185c1eb84c106920d441b2851b0b56135c7734691824e023403b86191aa20e0c04191d507ba0e641ce839f00460be4348870313064fa40e681cb041e073c706922b1c22397c75781a5005e4b4c96393b89c1b47541e78ebf272e4ff4017933b01151c0e04183dd073a0be430b84c107320e0c14f86270c424bcc71983cf06c2391c9fb91ab07e208546d682eb1c4e0b144f5469187ba020c1ce82f905de008c8ea829f00a21864348898327d207349cc820f01621a6c34f87a70f2e1a0c39193fd1c1a1c0c7084e0d80a20d241a883610a4a3832348c3dd01060e74177838300a24bcc34887230f2e1a7c05881f927ee4db26a8c08d095e4e9c9a7820d024e023403b805101621a7c3cb87231aa24d1471c93b326f74d1417a83d70d23014430b84c106920d943484d51a69e0834093808d275e35449bd808d024e01dc9df93c7889238429dfc20d00a202c4224870381021a7c3cb86c90d361e9c370820d00a2186472f81a50e064ee6106822ea6f7083403b812700a202c434f87970d921c8c1a3937b1c264b2473081a5032200541a8537b80ee0144058869f0f2e1c8c30b82f526f2380c6bb80bd09820d241b28e1589ae38526bbc0810d3a1ea4338869b0f4e1a0c03b80510c32073400d814b02ae374401681ab002e018c071836506c235dc70a92291c194de617a805101621a7c3cb872326f13546040807700a202c40468619041e4d0c35181c9039a073c0a58d5126f64ed61f08934a6f71a6c3d3868f00ee37ac6b1802d010d354603b805101621a6c3d3868f1aa200b49bd937780a214940d0923a9aa31a6c3d3868f00ee4ddc6a853af841a01dc093805101621a7c3cb87231c7237f49d793b3889238da9d7c051252d4d3e04684af1dba4d3c9d3c44925014d3e723808113060a7c9cc812700ee0144058869f0f2e1c8c9a7937588923b4a9a7c61705ea4d3c1b28ee726e70f5c26b84c0a69f01441a44be18d3e1e5c3648e470102260c710829f273201449b981a1029a063a257c12700ee01441f28be1268a087c29b8e3725e212bc39187970d3e4f8c0584be18b5a4a945f0844925e306e49f08e3683730d1c1e381b8a54b07fc1048e0297c316b41f2812700ee014430b80b10d3e1e5c39186c9095e112471b8be12513086c9ba4eb984364a725f0c0510c32384471b8e5f0102086c0e681a502960642257c61707ca130402884af05ea0d441a4851b06ca16ac10d869189ae38f2257c34703734f8471c408d837202342578be10d2237ce75c8077024e37ca75cc0c327b137ce776820723aa3b2c1e7808300a202c434d87a70d1e37cc735924307a630346b44df3a3aa37cc7768ecb079e081c02880b10d3e1e5c39192c31dda3b2c1e780511c2e14941a74be18372023477684af23aa3b2c1e7808300ee38fc4c18e170416149475c822d1d46049c5f04eb9811a38fc25780cb2512083c7354be18106260c70b8df323aa3b2c5f092a5034a39aa6f9d1d51d960d848d18eb897c3083c9b244af8372023477685d70c323b6425780c10192032c0618dc91cd635a4929807d1d461a8c71f856b04f62f8410880bf07aa3b2c29c8eeb0a3e302a5f0ceed1c2e2f842908eea97c3175c30c853b18152b7e70b8eed0bae186476585410dcf149460546a3841e4d3a257c1b9011a) (ReplayFast.packedGroup 6 0x2a249a2807700a24dec1ec93c501624e2c1eb8ea2a7171a743d4872f07b22a249a283d71be54dee5448211268a023403b805107b24f14058869d0f521cbc9bd93879c5e3aac9b293531d354dee03b805101621a743d486b1011a50145f05375a6ae3a6a9b7c211268a023430c8ecb26ea4b0c9d9827b1802219c2b593b51d853b2e30c8ecb1c7e3bb48ea827b271a3b629b6c69f0f2e1c8c34e87a90e5e1ac45449345011a01dc0288df325860d24740801327a537ce04680771dda38fc6f98ed926a70bd41c94e818d3e1e5c391934526f638e25f0c6a10f0a1d4404693c317c139f609381291d452a265448e7d0b5a084c907922d07964d9494084491db139f65448213011a4d4c73e80e126ca16b405f8e13241e020445a856b1bf939f6544808d26a616b490786190426185c16082d126da39f48ea80e11d0202fc04088b50ad638aa9b6d3531512084c04685d7068e3b3c90785410a4a22bc49a53539512494c9b683d726a54db654486190426185c16082d126da0f5473e422d845a38fa6dbc6170426186416082d124a636da9b6c3d91512483c30c82130c2e0b041688e070c2e2a24109861905820b4403b80510416149433a81a91d194d4e09481211b914a7e10192389513023454480e1253e0f142d6930926a64e6a94fca8901c2023494f8ea307ae16b49a98e32a53f2a24070808d00ee0144094929f0b5a4e6475580b10d3a1ea4358872f26a63a648ea8e9b26ae02fc107938b1c5d4d5e040938711694d4e7558e090bae18641a385250a8222bc66b8bff017e083c7178237036e2cea94fca891c1201dc02883d307aa0f6474d8e9927323aac17a852501621a7c3cb872306960d9c7534a89811a2a2494f85ad26a63b1e2248eaf878a185c260808d2502020c1cc91a309ae0fc47578ec706d6280a9a9c3c50c2e1304046810f0c320d1c1e7928101060e649b291a309ae0fc4107838d26ae2f5294fc3c50b5a48b477683cf07964eac9ff4a89a53e0f5c093807700a216b49cc80b10d3e1e5c3918a891c2a1a6c3d386b90c2e130426191ab09ae11246e08ec71c1b041c09d4a898c2e1304028937509ae3834544529f811a185c30c929f0b5a4db470b8e210c86038460288bd017e09ec9a9536d824e01dc028929f0b5a4e6405886a10f0a1d4404686170c324db48ea9409281a09ec600936f18095036a038127011a4f0a9b6c08d0bae185c30c854127fe4db42928bff19b609eca05c643280f4fd471f536d8d3a1ea43588127011a01dca03529f87b24e6494f83d51bd54a7e093807700a202c435087850ea202342eb83470a824db4093807700a202c434f87970d9202f405d808d0c2e1864a04852517fe336c13d86431c7e4a7c0cb5409824e01dc02880b10d3a1ea4358808d280f2f84a02c27b0231500e040820f017d500604183988ce719cc08d53ff8c2e18647658ed30c86301413d8e3727eb083c9fa53f980a202c434d87a70d06018c003923aa7eb186404081c927e308fc05f53bf81ba050a9b6ce17278638826f5c08d0c2e18647658e111da6190c602827b1c6e4d0c6f581a115954b266fe86a31aa52a261a38349069e0bbc17a93b925923b721c2cd5f0d4638ba046c08d070a2a2406080c90196030c9f1936726da084c03e92ef87ae02fa544ca89011a4bbc22482651cf94dae75586170442186416086270c4246ac93252ef951202341c28e3388923a62544c08d0c2e38cc260838500ee01449b58a8925de3aac13783cf1caa4ffc9f1820106ca048408380b10d361a7c3d387970d061c8c030800906914bbe1a3808d0c2e0e1403b821f0b564bbc28d930327ee4f649fa8e5526e23a9c8e88e9a95134dac1a38e33070a023403b80510bae185c30c93bf1d5615041e78e15272e1c8c3cb869f016204840889367235636ac29281a515114f8e30b93e2a77f0d1c04686171c6613041c293df27f20f1c9df83651dc64fc49ff53bf9c660d1c9b593df27f20f1c046861709820e143138623277e02e4110821b1caa3a6c71792430732357c0f983f103a626a29dfc347277d4f7e2eb861703f24f7a9fcc347011a185c71984c1070a175c9fc836527fe08849ef53ff89ae3a7a9fcd36b068e38cc03b805127f202c434d869f0f4e1e5c341872306920bbc00482f52772018c73081a51c254fe61c2808d0c2e04849df822127c746ac6dd53bf8bae185c9ef536b868e0234719838500ee01449b592c3260616b4755928125de081c9ec80b1277e09bc74d53d9824209bc6dd53bf85ea0844028869f0f2e1c8c1a8851b033a007c9d7c0e127054dae1a38e33070a023403b80511d9e3aac1e793af1c2a1c8c3cb869f016204849b593031b8636ec1099364a6d70e141a38e331d9e3aac1e78077275e01440468e150e461e5c34f80b10222048438f87a70d1e18641c1936b258e00a4044838913c938561e783470c2e13040288e1505de0bd49dc92c91dc60d3a9dcc08307394ebe0fc8207041637f404089349c2b0f3c30b84c100a20d241a883650a4a38529cbc2010416380a1c2c08d0c2e0e14064939723564e9e2248dc0a72f02341c280c901864db403e80cb26ce4b1c13d80c11c664e0c921936aa707084405f536d8c2e46ac6a6536b868e175c30b86191d9e15048d58dc31b9a36ac2b586e6a6cf185c8d58db0a58f185c8d58dad0d46)))) (q (q (ReplayFast.packedGroup 6 0xe4608d826f023224d408d822107b2393c72181b10c2e16ac28d93f71c72175c6fe853d25fe4ae208dc119126a023403b8051257e19cc9a293a301621a743d486b10da61cbc33a8d63181a046c7558e9923aa3a6c9ab856b07260e4400a839f037a073c0e98d5f01aa026208dce8127464afc03b861904f63004433811b0022038c0dd81cf03a607449698d6d1dc615ac9a78eca981b358c33a92bf00ee014408c89350ce64d149d180b10d3a1ea4397869b0f4e1a3c0468d871d564d4c74d808324860f4c6068d5e9b0f358c33a92bf00ee014408c89350ce64d149d180b10d3e1e5c391869d0f521b4c358808d0c2e186413d8c01180a219c08d80130022038c0dd81cf03a607446b6859506a135b66c38d6f1bf601249154d638ce64d1471582670ce519d695f807700a2046449a8673268a4e8c058869d0f521b4c3588617043e19d46b183d90b5614dc28d8e99276e3a9a6b1c21f011a01dc30b861904f6219c08d80110376074c1ec93f70b5602fc41b851b01aa35b429b91d11ac519d610f93450c2e0f642d585370a3638dc9db8e428ce74afc08c808d00ee0144339939901621a7434f87a90f2e1ac4369872f0d92374433a8e151d32382475591d5034a3a6c94d83930a360bcc8d68e949c2b02340d98e8127324afc03b861904f6300408d80110376074c969937325be388233acdd1257e01dc0288673273202c435087850ea21a743d4872f0d361e9c3418119126a023433a8e992586382471791d5253a069474d80b51c2a46b474a802f05e6018c1c7835b06d60e7c74f8403087e130c2588ea29c2b020430c851b1c2919d66e892bf00ee0144339939901621a843c28751011a19d471093c71c7919d66e892bf00ee0144339939901621a6c3d386e10232023430b81a50cea146c75f8acb0c32165460082a104653afe08c81a500ee0144058869b0f4e1a0c769938b235a018c75f836b2719374695f807700a219cc9cc80b10d3e1e5c364869d0f521b4c358869b0f4e1a0c08c83471ba248d413d8e091d560694292929aa46b175c2a08935011a01dc30b861918023014433811b17fe004407185950376361c9fe81cf03a6012c6b7922b81aa024a6e8c67327324afc08c807700a218646e88e091c5e3aac0d280810a4a385691d814b0396073c91a4dd1811a19cc95f807700a24e6405886a10f0a1d4434f87970e4604646e88e211bfa35dc70a8e3da786385a6bbc0bd07a635dc17a8e129ba319cc95f807700a24e64058869f0f2e1b2408c8619034a3744040926a9ba30d1c9758e468ce74afc08c893500ee01443398e3d26e202c434d87a70d06374474c8e09034a054c91591ad1d2a4c1c7534dd180ee0144058869d0f521b4c3588119011a186413d8867023600440dd81cf03a607446e8805101621a7c3cb86c926b138f61ec89351c7a3ae47174e3da57e0f6408c893500ee01440ff80b10d361e9c3708eb91bfa4dbc0d2823326d2390c1618dad06de037c96a8e3ca57f049c09093e31cf919ce339893526e20464046807700a21864058869d0f521ac436993871c1209ec433811b002206ec0e781d303a237466a992bf1ba14e1e34f87970d924dce0289359834a48e2339c34702320f649f093df1c5e049c9b783671c85046649a808d023219cc739826f1c0637cc72f9293257b0f547278e270ad64e045644e4f84324a726f9c26f1c0639cc31385d70c4618641a385250a82335c5ff8ac7034237cc0d9856b036e398459d924303e537ce713821926b119ce08c829f126a01dc02886170b260f641108e6f253a16ac713851b0ce64f6c701936b0352080c95e8e6a8ce708841ec86170b56175c1a38e4f0a79046649a807700a2395409381191ce6083405886a10f0a1d443398e5f1caa39cc093808d08924f0c7354673926a3954093807700a20464739820d01621a7c3cb87230d3a1ea4397808d0c2e4e1c9a28e270ce64db41b28df326e6399a9c3ce73270e0f5c70a4119926a395409383d902324d1410f93db1c4e19cc1b38e6e823324d41ec8e55024e023403b8051254a02c434e87a90d623ae49a38118a453012c9145397834a4f529c6c4431dcd4e2e003807700a202c434f87970d9206940c75387868e175c2a086171caa380c7398e6b26f7190c2928cda8ce701dc028893526e202c434f87970e461a743d486b1036602349a38672a6df01dc02880b10d3e1e5c364869b0f4e1a0c6fe81a500c6001c0c7536d9caa3b8c7395269a7324e5c9074be1817a02ec30c81cd0392052c0e792689513018c34187a70e3e0d2249ac08d0c2e08945449345042224d41e28be1279a4f6c9b68eab01c202fc45e859711694db6916808d0c323b2c13d8eaf10ce4ed25f0c211068e4d942d69280926b2a2449a812727b2494c9818e7c926b2a241378be1151208449a28225011a3a049ed937526de24d49b653759d5603849b29375017d24d630c8934a6db185c7238e2f0c86038445e80be9d030f5c1ec8d511d024b0c7718ecaa5870f5474c4ee38c2e186413d864318093a061ec83d51da535461ea8e3697c32a241378a8904224d14046807700a2185c9bd85ad278a02c434e869f0f521e5c3978723270e2f849b68df309824b0c7408ee305ea4d4c6a84be180ee0144544934504224dec2d693c50162023430c8be1126b09ec4338934a6f7) (ReplayFast.packedGroup 6 0xf3c058869f0f2e1c8c1e9931f27710e361c391d5023e023402886c5013e02b408c83dd27720bbc17c9213088236646c98d9b1b1a0e3401781a515111b161c391d5011a06e408f838724264a942578383011a01446d38d931b1a4b041e780cb034a0f4c9dc82f91b320d849fc8679001a0642257d1d5011a01441ef93e927720be49098d991b26366c6c68d91005e0d8406581a500c61a0c3d386c5095e4a6a1c3c387125e0e1c9cc811f0e3e484c0468da7106e364c6ce8d9b1b1a01ec1e58983089204624c1c1a50196020402892a88e3f0e1c38f892fa68a484c41b4139858a04e2412ce611c4e15ac739471f823e0e1c9cc9213068e4a0404686171b4e36746c6882500f602346c980cb26f10e1e04683d90e3e0e1c38f83d9023e484c497493594ba296c1508a6e925f4a940468d9d1b363634224808d1d72364403d8d93034a032c02881191b424a3c939471fa4260f6408f808d0c2e364c6ce81ff00f61c7c10f85ab0a36368c8e88825824604648d58d888e3f0bd41e3811f011a364c06586171b1a069441284c10e3e135c6cf471f8c2e0234028836506921c7c3d386832356019c0838d88904b02346c6807b03fe04646d093f31b451a8e9b893a31c4d047e0468619023e48446cb411f8b5a047c9a282112426209208fc08d0c3224bc351808323aa047c6cd46a38b5a1a8c90993f5106d24be2d693990d4602340288619125e0e0c041839d00460bbc9098da71b1a4b041e783510e4e1d543668d71011a01449768d90925f16b49cc9213068e4a0404680511b4e36346ce88370a4a0bd49a183511b161c9c0a681a10eaa1b340c84837811a4ef2351c6a3017a16b49a288250c3202ec08f4825811a4ccc6d3936526091a8e04683d701761864351811f07aa366a351c0bd26ca023408c85ad2732484c1e280bd0176023499986191b4e36346ce930500f64d0c35181cd1b1635240a580c326ed1cc672385251bf91a461048dfc895f148c6d143878a6e06e69098d9a8237496434141198256484c6d0408d811a046406080cb023606e49fd807d24864fb4116920f04de37cc70192bd1cbd08b611093008373046c08c80c91b6d046e08c80cb0192023408d822d03724d9c9b68e6a837308b4046811b070e08449b281b91d563a6c2b58ac900ee023408c80a3045a046c0dc8eab070e08449ba92c326ca3a6c9a987310f2e1c8c17a805100b60d221c3c22d011a0464061811b0372357c7558e0924863a6c2b5935f15910e167048eab0bae150474c852519ad06e630c808d045a09ec543808d0c3206e408c422d811a0464065811b0192185c1c293fb26ce39547398e2700fa39ac4c186431c0608b45654385811a0464061811b0192185c76b92c7070a0e1c9a28e3f0c8625a402c8aca870f046406192c901924b1c08d8ed7011a030430b8387280e190c45e80bf041e2b2c0d48e428733175c30b83470a4a1504a058cda870f023408d85d70c2e0f542a08deb0a4a336c1c3864306ce3baa1c3c3ed18b5046e08c80cb0182023430c83d90b5a046c9fd8e5500fa09ec05f821f1c062a1c116c11901964e020dcc059125d0466046893502320f1405781b9070e483c1378391079e4b7472793cb034a08b21c3c1b902320f1449a808d00ae189c30b86210c32164c11082c105860e1c9fb84af04c60bb406f91ab017e0e649428824895f0a7c057936b07320e4c96d8e16873339841e48e6a870f08842c9829f030a4fdc71c83c926d638fa0dcc119126a023431386170c4218640dc8387245a0e441cc827b180230142cb8eed23560bac6e683e1858a2f0a1ccc119070e48b49848eab1d4647541e78eae870f06e408c83c5073214dc10f93f7070e3a641e38e9a870f0f149fb808d0c3209ec41b8c0110ce0e1c05f83f917c90e6608c839907c24e747198ea287c30e6425781b9126a023431386170c42186413d83e123560bac5e182c5274d0f861f08619011a06e413d84af1c2e069454343e1823212bc96d81a5037209ec30c808d150d0e6625781b902320f140468617078e0f341f08ea31d36130404191a30732135c1f8838d14050f8608c83cd078e24d4046827b15261a441f04a938366189c31186191db2490c0f98d690e07074c57e44af926a04642578e5f25260f242248e6a895f046449a83c7079a39843488e6a8373046449a808d037248b41c884af079e0f2c7639290895f189c30b86211d56391c7768081130646ac71082eb1b9a06941628a9287234a5473941b9823224d40c28e2f03724bcc1c183c9095e38fa0dcc3cd03721c0c71f4185878a3ae208dceb91c4d046649a808d0232046c1c8920f04de49a40c29397045b014402b85d70c2e18645438acb159216540db856b25662b1a0c2c93502360e441379269241e046404685d70c2e06147278dfd034a2b2c5648595158e15041a392b925e5061608d8935072209bc934920f00ee01441eb8185016204a411641858c2e046c30c80bd05820b0c08c83d5126a0e441379269030a2f846bb8e1097c301440d28be08723046c08c8935011a015c31386170c42186411082c107b20e4413182ed250a209406f80be8723185c08d8221126a186408c839103f6303416082c30b260a7c03b805126d6386c70b81b102524d72606c119072207ec30b811b0ceb1864339c22105820b0c1c9c0511d79)) (q (ReplayFast.packedGroup 6 0x2bf40dd8b030da61ea434e80b1095a46ac76c466f9c7209ec0468d351cc2189c30b862105d6370c162838b019e00ec1c683e509820fec036438d8c322f0c30b8bcf011a34d431286211db212a45e2867509d10e2e71c8e610c4e188c30c93e4854f02ac30b866f235608ae398892f0716217c13d8617235602ac952812700ee023430c8d1b235e34f402983c9071a1ea434e86c70dfe02c41538bc3045648e2153c12705860a9a1c5c27b01564a9409380770c4e188c30c81f30e061ac40e980c715fa20d457f84830716385c058815326b51c0e0468619235e1c0c685492f84f6037c30b91ab011a189c31186190bb2348c735848310ce1a440f78dd915fa07546ad803b012e48bc03591a5237e47f46bd8e591cce10545f847318c2e46ac9528127011a347c7138dfd1c7e014c1e484830e62217e01d91b68e63185c8d58e3f01be01dc6ab80c701621a843c287510286130c258466f87b202ac952812700ee189c30b86210c320bac3988dfd1c0636ac13d82c5019a217c5e58bc3071619ba398c6210c4e02ac17583d9254a185c1f084c109861c7c398827b125e047c26b808d0c32344c69c82c517962f0c1c48bc107760fc46978bbf08920d74699492f81560f8495286210c4e0bac1ec86170982130c38f8837811a047c6914731811a047c68f471f80a6049c03b86270c4618640f986e704f6054c398871f106e35340e980c715fe06ec1c592e2906f09ec30c82c513a920ae04686191a264e94685473184f6014c03b808d0c32348c6d88d5b01b603144d289e513ba07541c4838b256200c46ba46e7824e01dc7138d571b5a031c162813d827a27e44f886bf07164c9a23fc6a101610f86310862701560bac1f0811f0c4e188c30c81f30dce09ec23f871f090637249d28d688e3f18645e18afd058a074c6a6447f8c3211fc73546e79c4e36b471f82c50d8b120c4f843e1811a186468f8d231a2646bc13d83e08d63189c31181f30c32356c6b4848315fa4b2c348c03f236d19d6237806a88ff120c4ee40ab88fe023469580d9015619ce30c8081041e0e740e6447f81560204107847f0ad303841ea80be88ff02ac040820f08fe12be07092ee88ff16b430c80ab0102083c0e6847f01b20e7223fc5d70a82023430b8d1b1a8634cc8d7937b1a790e7600d8068870b4abc04540ab8bae1864055839d277a049c73e8e9b1c1238bc75584490ad6150474c83850a4a0444605439d88fe365c1ce811888ff39f41cec449095d0e661a393c914690e1e13c848508fe19042b48561233902ae1c385ad277a19cc1ce83870b5a4ef4348867508920d1c33980ab07323a6c9e48eab0ad628d21ccc449068e4ef493f86b10d8a384c6e1929100a648b49d8837901620e640628d648d8b09ec2248619079615ac4388c0109061de46e487a90d3a02c40628d6906f20e62358c27b08920d1c30c93cf13b90e768de85db073919d62eb85410ce619d43588e9a8ceb036430b827b0cea3b7498686431db213041fd80708ceb09ec2eb85410c2e186433a84c108821b142b58c0b25b24f5a362c5d70a8218647108ed31dce3bc41b1852317fe302c5ed838907e22faa33ac27b0c2e186433a856b1822190c56f46758bae15047698eed090619d2348c3870b5a0f5c34846b19c123a6475585250ad62932348c3d50d223a6c76c8edd04f6190c98646918d223a8c776827b0ad62b7a348c5d70a82120c7408675070a15ac75546758c3209ec7718bff1c42148c7784673811a175c30c8d1b1a5634d46a1827b0ad630048d784490a821b9c699439d85c209c21c6c6b109060234a028d2a870f185c2d683872356023468f80d91b2238fc97a8e470bae38dc2a0873127250e1e71c85ad1c8e0f2c6fe8053011a347c06c8d91015649fc2eb86171b5a0e1c1c680b1018a355c03e803b07320de429d92d9272638fc26083f101290e6601d91b4871b391c1e58dfd00a61a7c3cb8723071a112471b82f50e620d421c6c69d0f521ac472383cb011a347c06c8dfd1c5e38fc24181170732004c9e843879c8e175c6a883d707aa1cc471f85412725047e01d92f6815702ac10282031c1102ae3488e2e813f120c744408da426047c38f92130ce6020c1c3838d013e02ac08f808d0c2e18646c68d930cea364410c82c1039a0b0c0118be1073919d61c3808d1b2636340d2867323aa0e0c08f93330bae19d49078541258249e4534924324c119d61c6809f0156047c30b86748ce7484c33946ab8f0a1aaa339c387071a027c055811f011a014430b86191b1a364c0d286730102491410c81cd039e0b040a592748ce702341c6809f0156047c30b8619106e19cc6c844af87ca3b3a1c6d213023e1b1438f9213071a0e1c8ea811f011a01442eb8d8d1b36364c0d281fd095e483c2a083cf0a4a4e7c415926c871b484c08f838d0e3f098c0468d94871b0e34362d2130196032408f808d264a36221c6c38d2426186408f861703f20b040468d8d03fa4c3c6c9438da4260e1c08f829f011a364c6ce8d8d071a0f241e5936b1b410e360d2808d1b3a01ec08f8051016249b434f92711b210e1e08f808d0c2e186410982c105a24c4a0dcc3c5078e14dc74c411f811a4c5408f808d0c2e0e1c1c693450d463ad40dc812302320f74260921309ba36220dcd1d5011a06e404680512426364c93f8da70196) (q (ReplayFast.packedGroup 6 0xfcc1dd8bbf06be34ba09ec0ab268a02342e785d70c46084409e85ad037634ac74d8e2f1d5615ac1cc8e990a723a9c0ce851f003605548d28de50a263a542828cf4837716b409e80ab04224d1404685cf0bae188c30c81bb1a6a38e476e827b07323b0c29c8edb033a147c00d8155234a37b42898eb10a0a301a0ddc5ad027a02ac10885d703760e6429c819d003e12ba1ccc0d906f201b400c93b483774d149e28211011a173c2eb86230c32350c68f83cb0ad609ec3bc87a90f0206ec69985991a82146c0ce91ad02aa34bc2888d170a0a30220ddc3cb011a166428f8d40827b02ac9a2927f011a39f409e8d2b1d3638bc6dd8ea301b20f2424185ad1d564f142b588b107323a649a9872f0f521a7405880c524de357a0c2c0b10d421e143a884b0827b02ac1089345027a3b6471c827b0b5a3b74321939127d504f605593450b5a099c74484831c563b8c748411987c614da055c1852606061409e8d9d00f602ac6cb8d8d254a04646c9808d1a1e189c30b86230c321a441f08d8b1b2207bc0cf81d1126904666cb81191b26014c6d0928f011a343c16186911b16067c2cb811f1a91061609e8d9d0156365c9528d931b1206ec6cb8d8d030a0f1c2248d9a830b01ec066812300a606121c6c081233506ee055813d1b2e36349528d931b1203346ce807b0246014c6d0928f030b02c434d87a70dc24da40d38da2827b02ac30b813d1d3606148d58e091d46120c72a808d1a561a446f2819f07c239546f286270c4638bc0f781d114c5061609e80ab1d364b3472a8dbb1c1206141ce81bb078e38ca0ddc08d1a56036c1158de5029a06ec1f280cd024207f402980770c2e48ec944838c87e3086c2d5438d811a34ac06d812100ee0e321cec3e50c2e0fec260438d819a07f4029808d1a5606ec9d0822b807e01b20ddc08d1a56067c036803f1bc906166dd812100ee3a8c1e483d91d72023469580db1caa033402981fd01621a7c3cb86c91c5e3a9c0d3929b2742148c01f92b71d3104f630b813d235604f40c280ab011a06ec69a8edd1db2190c1f0808d1a6a1a441ce41bb837604f40c280ab011a0fc41c6822b096634f41f0c0d70102186434883e100d112ce1e592a5024e120c32191bd00ee12cc06881408967185c45c848525ce02d405881490d42130c3c2875109650e460468d1f235e3b8c69e438d87220e321f8d2a5024e02346a18e731c423bb406b8053245a120c3488dfb029a067c0a4818f09861b343aa8753096106ee09e818501564a940938077011a0b0c0dd8d351c26398476c869100a648b46f6819f0b2e047c6b2439d9bda398431386170c46186471c81ef04f64eb20ddc0ab027a06140468617045606ec1f88d1b1c2e120c32188b9023e0e721f8c1bb0722014c1ce885f011a46bc69e86430c2e2b2c9a692e4873b0f2c1c88081254a049c03b86270c46186424280b507e21a440fb839d0395165e0eb80c7246d0fc604691af1a7a4b9c05886a10f0a1d449e141bb87220b0c952812700ee02346a18eed0d2248b40dd811f1add06ee6fd80c703ae06ea1c8c081011a186469180d70d220e441f0c01b0076488c0e54391811a01a4691422b815608ac09e438d925e389a0ddce211bf6014c0cf9236827b188431380ab05d606149528127011a185c09e8d351c26398476e8dc300a60b140dd8081071a3b641f88e611b86033403b8617090a02f44fe89f90982165c261924e871b3b7430b864313f906ee7308dc3058a023469a86210c4e0bac1118e39071609ec03e803b019e4bbc1c6413d8c42189c05582eb030a06ec1c883e1027a1904046811f1a25190604092a5011a185c32083f11a35190604086170c820fc40938077019a014c1e580b10d3e1e5c391808d08924a5c69946418102023430b8d4307e30f5c26080cf007602541f8806a827b4a9409380770c2e121405e84c1098604f46d58dcd26c6353402980c701621a7c3cb84490e464a5c6e0413d824e01dc16280cd0fca04f21f0c0ab030a188431382eb0c2e19bc16283e10c82014c44086431c2d19be6e693bb1b910f8630686170c320b1432083cb07c2341c1c3c9f113aa27f41c389f88c831b1477643918c42189c17592a51c0636c41c88e7300a60f84735883700a6049c03b8d5b018a02c434f87970e46112494c44858102189c311861924ba07221f0d2a5024e01dc30b84830c8630c44b48135026612cc05893190ea106ee310862701560bac0c2822303760f84293848500fa033c977448581560614310862705d606ec311861903e6121433783e10c42189c05582eb254a185c1eb84c109861c7a242c6270c4607cc952860d0c2e18647238d051bfa36b402982c50dce27c44d389d513fa27e424884850afa09e432093888a4f023430c8d431a3e344c2b5827b0a4d06ee95286170c3220947018e27268e39cc4388c110c861de473587a90d8e11249768e5e830b188c31380ab0376020410d8619039207340ab81f7030a03449804185815606ec31186270102086c30c81c9039a055c0fb81cf030a4a9409380770d6219d40468d1b1a264b449728053058a48da358c08d1a4619d606793008cdf36ac9d28d52854f189c31181f3011a347c4158d22837702ac952812700ee02341538d351c2638e4029815304f619bc42f8e391cc2189c30b86230c3207cc6b281d3018e) (ReplayFast.packedGroup 6 0x304613d81270229303612691ce9817084c257401782761afc00b4c0788d610248fe4bf185e20d225f0d2c50d752f6e24d861e979f09ac2f14bc583fa14842cc4bc3844246ea581c6a90d252bf6221913495bf45fc1e8917a9527091c13f4a898046061a543c70b058d296e0ad818693070f5420141eb83d607a431e493581aa0ef404a492f80460cfa45cc72d0d4a1a0c394806300120d22458c1fd0a42474c0c8488183221b3c394834c90e31cb49284837882a03ca41ac27d233920ae0ad8188904b018c3f2d24b0d891dfe3419267031d1b563bf86d48f7746cc0a447b789da46623dac22103e30f8c05f41ed83e218e40f647b386f208aa3d8c04501a207a404947afa38e14323d6c745090d1ea6090802b0a6d1e9e06a83bb012d1e7e17b83408f2f010c3be479581be050a3c9c61f0e220b223c8c2fd05f6178a3c6c589012d1e2e32e84bb0c9d1e2636b874d09951e1e06f84028f0b1cd436b477fa5d21b123bec0d501251bfe95d86fe873b038c1ce4779a5420d2a1c2c07507091dde029923a8eeb0314958439383fa0e4a33cc0550cf10e76102839c8373014c0dc477380f24ce23b7c1ff26d11da602a92ec8ecf01d499e47618c1e46423aec07527091d6e02481808eab183c910406380a2018a02fc05100bd0196028806480c30144030406780a2019a2bac6110ae915c630885708ae718442b9456f8c2215ba2b6c6110ad9122e309848a890f184c243450b8bce142a286c5e70a19045603b8114831f014c0c7408b80ea022a0dec0790379045e03b8116869b01541a6434b80aa0d2a043c075010d0d2602a834886a301541a8434f80aa0d3a0c9c0530325065e02981968323014c0c8419580a606521c7c07b071d022603a808884b317ac12c42578bd6095a12dc5eb04b5106e2f4841a883f17a420f441d8bd2107220cc5e9083109562f58254837f01e40df46018bca1802322c60f0c8909fe30a827e891b184c24644898c261222142c61505090a0e30a82828503185414046058bca181220bc5e9082d191e30786468c97183c32545078bce141a284c5e70a110f862f683e08ea71e7c3c847518f3e1d9a369c7af0da51b6e3d786da8d871e5c36146a98f2e1aa22fcc7a70bf113ce3d384f28e5b1e9c9d4466d8f4e19b2389c7a70e591c4638987108df71c4c37d46f38e261bca357c7130d5d1d363ae875a8e871d743a6473f8eba1cfa39ac75d0e691cae3ae872a8e671e2c3be47318f161dba397c78b0e651c8e3c587688cef1eec33b47078f761dda2c2c7070b091c7e38387888e3b1c1c3ba47178e0e1c72381c7550f0d1c063aa87728dd71e143a846e78f0a1d0a35fc7850d7d19c63d486708dbf1ea438b46c18f521b0230fc7b70c3d1b5e3da861e8da71eb430f46cd8f66187a364c7b10c3d17e63ca85f88b9b1e4c2e646778f1a17322c2c77f0b0913ce3b084f2802f19dc00b46718ce2005a336c66d002d14de06480510a6d1b16029929e8a4f048429346b58bd64c2a328c6170ca11ac604091e48d4702048f046a18102478a34fc5ed23b5026e03e809a812f01f404b45138bde144a1cbc083072d0e6e041839a839b02040e641c5810207120e3c081038d072604081c8839702040e546578c2e195a32ac6170ca90a3e30c828e8c9f185c32746538c2e194a218c5f10861025603e8094812701f4049409980fa0262288c5ef0a2114662f785188a2b17bc28a45178bde145a21bc5f1086d10ce2f88432885f17c421744358be210d2304c5ed0c110a5630c829485231864148428d8c320a3208ec07f0239027e1c1809e8d3b00fc8da469b811a34e233ac08d1a6919ce0468d228cdf023468f4641811a346a306c08d1a2d181e0468d0a8b9f02346a045978cba18f229bd34100bd149e03b80e3022912ce377878b0dbd12c614d81ee87c311cc303439d80f2049c13d8115037e0e6636b86b4872318b431d82e683730824093827b24720aac36487970e01027e90982a701b219cc0558213037606e404f880f095d027e375809f146906e605581bb037238aa1c5c03f23ad0e1e01e8068854f02c40ddc265015506e62b585ad241d04f603a80c703ae00cc04340b1811a349a055d2130156340c0dc80ab016204f472a808d1a56035c9a28e2f1d36189c31286230d2201a46f281ef007601040e88d5f03763a5209ec08d027a34aa0dcc0b1054e46f405586210372189c13382e6854f02ac04682671a4d06ee1e183a5135506e605880ab0b5a06e409ec0dd042204f48db41b9a68a023430b8d4323560e4209ec01b0032067494380be8233008c1a140b181564d1493f813d03763a6c9668e551b760334090808d1a564d143518617043e04640dc8e9900aa0bd4058869f0f2e1c8c1ec85ab0a363a9c1a5835f24323a520ddc6210c4e04f417580ab268a02340dd8d351b86047c1c541bb815604f4310862705d606ec15383990c42189c17593451c4e391c6d682c51a0a183430b8619070d0a9e055813d0c42189c17581bb024e4d14351927f0c2e087c08c83d901b616ac28d82a7073309ec97086250c46186401d8041078627744f2838913b10a9e7138dad25e238dc72180cd00aa0bd4058869b0d3e1e9c3cb86e10e464da41a581ad06b608ac6ea41bba68a023430c8d1f1a46344c153827b0a4e0b1408c8bcb178634cc1c48bc11a82))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3e2508dfca61b00a493e530ba1f2074c8864e2f8bde38ba709c4090942384a984c5f30c894c1e1509208a60b1e6c981d20504a94bfe0b986b4a5ef49743024b0381122c0c07952f3892e13326a8c015000e3542978c5870a214bb618d92eb8dbe1a128c1c68324b20d22332c2730cc945d62c7863ca1d703b420f4f5b833e06847ad50e9a45e0952117d37d045d43768ba90e921ba147c8755175a30645d42909176a307148c29291829ebb067c7ae52e7876e18f2796c1a71e594b8e32c83e0a5c33c740d38f1ea5bf06a40d89050a5bb0a5c175500ba0163c240d48ffca5b7474498852d989ea14f28dac635236919e633c8190a5ab07340e392d3849a4b4614c828ea59b0bc41ae8348a59705341058190a39347241ac52c987c60d6268dd05f034a415a36cc65b1a351a5e10080c7254d1a5613d81d30d2a045400280110d2d1a5635b927b0db21a543b98007010d4b1e095820d27811a5e0fd86968127034404952c3881a0c1c2f152c1803603da95fc203032d36866d08604a57b0f7c18383969a6712ec3c58d130c2e11a413584090be2112c2178d3323594ae636687330ad94ade399874aa5671c1c3744e59852e3962958c9cb11e203b451252af87ea0cfa954c19d003e02fa952c619052e18f2950c59d0c9d4a7e2fa85fea53b160c1d3529b8812178a8e6c66b23994a6601e806e9c670c54719841b0b8e172c286922f04ad38ce39e87410e461bcc7195297862a4a562778506a3af16f42df91d6a3770ad48dd52938be617fa70bc3151c2d4a4627a85109c4f144c288804d1c4d4a3e24884a9090d4a26190833100494a1e023809aa38b17ac8e252859e7e431c1b090c8a50342e4865856b21a549fe27a927986a614f2332c6650c1149d63649273a3d20952693cd2700c549c614f91f4a4df151428351e18af64782936c2f524a949ae74884cc8b9b1734934c73f082d22662c18898a4bb1e6c9029310a4a3095c927c6f30f4a47e291dc57b108548e603e80190102007c0c381f4a46f15448cc523580fa02040f981ed0b1e461a917c7230ddd46be14d807d010208f48d74e15893a38528e2d1c50d6921563cd92050d6920a642a816f02ea20a242ac81d02e22152916c4ef0a11372624b85e508a21b5c364873f1b9122662be8898a457163c0c35223871215b2910c453241f101c20c51e588da47aa8f1c7c90fba03b43fa51e189de06dc8edc3890ae5475e20c91d384ae47463798740a37f006400f8180a37b00a402f51bb8cbe194a8dbc65923d546d66a481f4a35f162c0f951a58d9a1c8c283519b89ea178a8c8c1f5230f006400f81869b3336642b74ed38c2a3b4a8bdc4bb09d13bd612391fa9de312a42444eed8052018499d875c9dcf0a6c11e82ec9bab37543644ee39c42105a76ec21702ba067276cc21124493b5e55d8aab06262a72769c57d036e1eac37a827e82c7058c0b285e29d97037417082429d8f14941a74ec380f60f243964ebf8362434275ec20902564a9a75cc0c7019a3bd275ac5f70c8d3ac606e80be9d5f0b24385870d240a1e748c347b98f721e62755d1970c013a9e277850c9d473a2405f807f239d3a7e1f1864e871f120c1c7469783a61a5a74dc04901f91a5e043869726693a6693d869501113a5610982429d231d3436b4837807220da744c081043202fa740c41508c51a9e1b5841500c21a9c07946718ce21a1273ec685258a021a739c04d004939ae0a781d52669399e27d85e29cc30f3c28f834a9c730f6c71c46a185121a8204bc0d3012d397e8f4870c9cb30ab472ac24d0519393e27685089c8f127431e4e3f893a10ba71ec6610c1138e617f83589c6f1d443bd4e3384b217242864e2f8b0e18f21a2c58b0c790cee19d801d068938ae330863c9c4f0be419e4e218e7e1b5a70dc4a9092213326b4c5791ad1385e39c87650a0e171c20b4e15881211a4218428385420a0a709c333086915c62be87ab0e0e15c2708c32d1c1310242194e038d9a1ccc2b942fb8bba144c288804d05f60cf26fec409086137ee19985169be70a7c1474ded89f200926f5c4a90915379603b807b1aca101c6ecc7491bab1cec20c4dd18be647e26e6c219058137263ce84190b7a47e26e1c13509a136de6db82569b8313e46ddc4f7004936de2df91f89b6308dc9f84dad853218f26b2c4931ac936ae2d280be9b432ebc1644d9f88d213a26ccc7330d99365e30f85b923f10a163d582470dea0a126cad31b0bfd364e12382849b1711d49014d898436361e0ab81c69ad301ec03c8d689af71e743bd4d77a63647e26bac7491ae31e748fc4d6f87ae35b620080be9ad313bc2b94d65880e12326b1c0530e4e4a8c92092a7001a06426afc07d01a202fa6adc0470129355e024818699eb037c67a4d53a58a1c826a8c34b0236018a6a6c0df25dd35262f781869a8700bc06581b106da018a6a0c03b012934f62c883c297c3021c5f0813a9a730b1409185369a6b0dfc0384d338a62178a697c4ff0bc534ae06e814086030c0c18085e29a4f492c0c84d238f220cf2172c2e505be18f268fc3d506b11e36204842e83cf079c3c64d1b8b46193a3bfc14d0efe4dfa68bc2db0c79344e32e84bb0ca5343e99d80889a1709947b24d0789221b222d8c215048516be2d885af0c79341610392a69a0702f42014cf589ba051a618c4a10c79) (ReplayFast.packedGroup 6 0x2b9aa23c5b3288b084464ac0e104852d3614b824d055a0a3a592cb4d0b0215fc5924b4d969a160c64a4b238afa15ec59153aba756071a9afc30705f24d7aa21d4431422126451154438936125c50a5441808a0252a1fc0d503e550f622893ffa3ae4ffaa1dc1ef03e650e60228d9ca86f04d447b4b6b8b2a2daaa1ac57b0af2325aa19c57b0af2285aa18c26f0a7d50be2db941187a650441cb54058be65012a16c1731c9d50ae15893d6a853150c30054278de21bcc39f861f0b861072a12c2bb0ca5508e2f58d76a7d315ec9f44c0d8b2a3ad22dbc2990b6e0474606542185321864334823d03de07cc1da81eb0baa0474149541f8c2213bc2bc941da38e1422a0dc5792781506630884ef0af24ae26d6c6191b59505e30b85e2a82b15542a48ad6a7cb4f948fc5207a40e18126b8c2f900491be637c85f31ae1503e2f285e71761502e32c8652a7ef03a412b53c9889a112c2ee8538a73f03b4301538f84ea376a8f8c307277116de9c791f10b6d4ade30884f10bea1e3c9fb467f8cfe2a4a77ac6150bd63bd28f8c5eb03660e0ca0a91f1273e2894a0a92b723e20e0c0d985eb273e28c49f3815d23aa101c52589e1048e4f2429f8a44a793184427885f7279147c65149415256e28d49f3815d23aa0e0ca078a4714a629548f885430a7e29328f7c2a1262e47bc54951f187ea0fcc51f940b23e24a3aa07c66127ce16cc10783d3281d4e969889207262d4ade9f38657043207340118b9787d24ee22dbd38f282a2e5a2dad3a50b6a16dc2b992b709194e963d58e030e8a4e92a0ad3b5039a02f4a09d3b928230c1c17c8510a757083c9d553b582ca055c2894b9783660e0c9da8b96a81f0734a06c023277135d62f984511aea4a3a9e5d3cb0f7d502e228845518cd50262ee844aa80f0cac948540588a235da9ffd1f927231e6c902873927214ff62e58418a7f71d342685305a60a18129e2c60f27894fde3cd8600a7eb17cc9f9d39b0ef54c7e36986c90f3647a498f86009c43388420e53f1a33e4a3a9f6c05507094fae07688f8a7d313c4701538f87d24e3a9f2d3130f354a3e203928ea3e347c494953e393f627f44fb93e18b2a1d529efc0ed11c94f6e0268186a71f4f6c041823f271d4f6e9dc82f9060e070c14c83b103ee14449ec93b89c5717b471553d9803a061a9ebc65b0ca54f560e0808327a70fa49f753c9a7924f423dcc7b923f14f4627885950ae94f3e19b93cd82fe145a9e5c79d262d4f263a9877aa78f17942f48b98a78b1b4c3cd9316a78703b44774e038c22380a9e0c60f0da61e6c949529f9af64a7a9dec44f08a228329ddc44f08a231c29dbc5f323314ed62f489cf273e272a9d9c41f2763474412d53ad8bce4e7a9d5c21b0b6505760ae821703994e3e0e080be972f2e4c5cb8b5d0bce4e3a9cfc611271f15e49c753918832172c12b42858c2a0a129c7c4ef1c054e1630785f31aed4b7e98d860496bb18543088b5ca537113c2288b7c977b183c3088bbc92571144229892a8d2b07fc34a4be1818a2f828dac6312369346e96f8d1a8d2f01d434b4ebd80a63af2706c0c91c194a5e102938e9163069c458439381960e4a910c5df272145862bc9384819f01f4067408b8066022a8add16122b5470e2499220a2f715e494b4ee78be24a6a763c3cf1d8d3ac61098eb09d7319748bd4deb892237aa3d4c1010f511dce10287728edf03343b74769840e1da23b3c0290ecd1d862f287609d4f19a47734de58af23a9a6d3c0cb1d71367606a80949b37124c6f241e781aa079a3aec0c30eb9364604691c29b1b01dc03d8d9d23aa366c03c8d91268a36349f48da70bae4e7a9cbc65f272d48ee2c1923aa543196c9504935808624d29d4c65923e94e9e2928678a74b171c246478d88d61e326c9c07700f2364a9d1c3e52743086c05f539f8a4a1504403539d8c1e1b3245dc60f0c2622ea9cdc79d0c014e6612682708ae318442b85397856a47d29c9c54702e216047275391851e0a5414c86b0a71b177c29e538b85e20d326a8c0d5013119e66a88678a713193426052bf82a64afa9c0c49327014e1e89f91470ad643ea9c2c3171d4d4e0624d8a12a6ff23ac473845511ed4df627a8538a6f70c5c18a8a9a9cfb00a473e40cf819e2f0a9bcc37f242d4dde0678d4081f300f407c53758bc61e449b9c4fd00491a8e0ae86a29cfb030c73e805ea6e34dc49b989a302e626ca9b9c16f02e2272a9b8c987133205d44c4536f8b16090a9b6c01d01ed4dae0a191cd02814da62bf8506a6cf13b42a186010f361d943c7861b0a0d4d962508434a6c7124c20384169d2319148c791f889c73a4426844df89be138a9afc1810a2d138e271863ca6bb196c31e535b8e9a1c3a9acc12502754d5e1b68eaca6a7103c079534f8062031404453478d521aca581c031018a2c0a9a1c5dd08694d0623c933d8942102421a408b83ae022a68bc2e31a2d45c6379825aa2bb180490382569eeb0d8c1b48f74a2b745c48ad836f22b945c61b5836d22e145861b0836706ca458299dc1530eed4ad610192b48eff06843bf53398f724c5a7bccf7d06ba3de2999c4091c7d4c9e9dc809f813e19d2907c493241d493e9279310a64b12843c6531f8b7e095a331c4710cc647aa98cc4ef0af2142298ac4f50a253d767ae8f4a8eeb01dc3ba52a58cd24a92989d20504b5)) (q (ReplayFast.packedGroup 6 0x3222a17c17313390e0ea178382a91b102422554898b1636b2a43c5870a31393e9178e4ea7ab291c2c089b6a0df18649ea5061a0c241bc321906aa90b11b4901548182ea05cc532547d842216caa3dc4a90c8951e627e85e2a85f50bc2058b96a8d705d40b98a6ca8bb29042488a36a8b3154453d54578af6270aa25c6a3051950c68e7828f0432071aa17c4a107a6468c9dc936d086950ae4e48491138d508e2f8858909424a92a10c5e51aed506e0ba8a62a82712444ca54059486124451c53f58afa2ce29f9c9f1092227ca6cac5e51b294fc608e8294a7ab0934773535f8aa2268294fc54927ea512a8cfc5f3233d4a3e24c8a3ca47f161c948519f8bea294272ac5f519dd32762f985f5193937ce0b78acc996b15e42be89b29957117c4784ca7943a12645204ca5947631fe24c8a16985727cc24c89ec984f290c24c8a1e965f272424c89c28f07013402484348e9312a43a487bf1bd619ee904810f1be50e0e33d8383145113162c3935e87070e0c1e993b9060a0c1c26245b7994e125463f44c58bda186412685e287071e0c26286690cf6020c1c194830b1230ac2f583f50b6e32ac65d8cb3092250642c985b307a6479a2dbc0830b6e0f7c9f78297055e086c72a45b78b1232941fa942b052e184433d91d501060e0c1e983f9075a4ee495283070baa02fc157828d051e06cc351810f0a822cbc613857d0b6a124465a8caf0b6e32c2652c58927aa5082615d483098a50ac33d8b8f278e2e645cd8b9307ea2e4424883f316e6116c2a7941a985305d4a3b4b2f965a2cd42db8b2e984f329465685b7194d308e254928e898b13149f8919e98434a7c51044c5898a1e0e2c383d328251316a3e84c48b6f17cc2bc854327e6512a262c67b280a0e0c2db857909de13146108c2b1852308c2f984a9251e309c91f85930f054f268ef9292a47f15b491f93088f0719ec61084910af217ac30891d50f0513162778579290617ac30891d5070613146558cc5196612a4248928f1c06506436b8cbf0366164c3a18deb021e50c43c0c24d05291316277857923aa09dc1c184c514420fcc3c08cb528d617cc8cc817315711e0627785790bd618442488e032832081c2c987810be61e0a94fc49114451e062f586d70e861b4c38586c923d2164c28d87830b7a1e0424384a70b351e0e9e48d768f031e0c9b0878124c616f42df8487091a095c963852705913aae2bc8eab252913162bc85eb0c221314a178cc1196217cc24894231947117c4ac44c58af2328c6568ca7253e165494784c5283116de33d9405290616243088ca5197a32ec65784910b6e17cca11845f12ad16de2be85b7165950be2bc86110bea150c300879b247a1b4ca2584911969501633d89c4a53f15e4a258543253d4a3ea25923f0c8949a62c086d2a2f70c548bd92690ed519ee33d928f27e3196c04186530db20af49f7528f8cf6467e36c94009bcb471c94a4ce18926126c5c1467b8cf61624a4147538e061c9a33dd47d0cf633846f2875328f5379633d83831bca29543078ce10bd228fc51a89b7148e4a3c2c0919ea46f03b420c4de58cf628d424987529aeb1bcca464ce18926125c6654cd38afe0c5c7714ccd889e0c5420b467b8cf651eca3e838329063334a2c945729165172666c6110bd228ec5258a311366125ca3c467b8cf619842f68dad2906123c2db467ba8fa19ea5b7c04d06811d4e2db94828cf719ec3a9947a966f17d4a1147538ea619ea322c5950bee19123a9c753291250ba3a9c497285d1ade2038ee28cf7521c1c1867b0d6e1d4c24986110bd22cdc66985790f561d149478a40966f101c24986110bd217cc9cf8d7512d615e42778b6f0d9251a48ce84150ea237923a9c7530c3a125c6668b37198e17cc0ba84ef246d1d4e51b86110bd217cc670857909de2dbc364946908221d443a984151bcb094c6f24ce19672331c2be845128d11adea4286b728de18442f48ce127e22eaa670cd7513911adea42946f0c2217a45ce9405174519ee1c189d30cf6295c20394810c2217a413b8a4b0af250649d68b6f0d921eac10380eb0f3a1d142438d6507a204a408a86b70e0650a42cd467ba90218442f48ccf19c2335459f84510af205d433d548d8b7e0952a45c493092e28baa43d483290e16dca44c493145d48de91b8ac2a90f125c2db54858926125c5ce548387a65002a40c493092e333aa3fc0ed27fd51f61e983f5280151ee9af83d32771334e30885e919ce2d3c66994798afa4fc25b7c6110bd22dbaa3bc16f157551d60b98a6ea8e7126c3664d7b9af615b2a38c44d236d51be2bc857d15dd37b628c8513066e37b2a36c17114e551ae657854f189551a630785f32845519e09a84e2a8cb1154a31c4511409518638882caa8bf15347f84ee38bd23b8aa2ec1750af218442f4861f0d9a1bcc3918de5062a0fcc12d945b81da239aa2bc5790c2217a44d884970d9a1c8ca2b917b0aa6261aa2cc5790c2217a44e484970d9a1c8c1f989c122f6154c4c4545787e626a2a2ac0fb1ae5514e3a086af02192dbe2bc86c923d21e7439d825b04ae172c2df841d0a0a1802084c7410d5e04225b5cb6b16dd51462a98a7aa573164c95c447788ee480aa14c5f52851513e022809aa2e345c430f544d8d9a1ccca254b238af22c8a9afc023003a4d7aa25c4f10b2a15b2a24c57d0af6) (q (ReplayFast.packedGroup 6 0x1ada3e7c0b900491f363e7845b08be1f323e7c7cf08c22222aafd253015555769318684aab71294274555980de02c2aabc4f902fa144a9dad3b5039955562d081ccaaa7340c0e65551a80202aa96fc4f929694ace8588f85034243928efc1f503ee08dc0e64ce1836e076a5c7d0a51f96075487d4b8199c22e3c24a8b80a25f155496f466f836e54c4959856e8c0f19cc3378606a24f091caa850f38c2618546024bfb864e102c21a4be7a1e62fec24a8be697db160c2be8beca1e7124424c8be4a13707445494c1d8b0615f460e509583662a4a849c07f0102473a7d9cfb32136074c8494785892e477c1d385c30f093f16893912f0c8644ca6b8c0831ae13efe31785b29f6b3ed48798fc503aa42727dacfb503a2075c7df4fb59f6a074c84a555185420a02aa7c49709a1553605980b90485552e13a8270a1c702f48715549836e09faa93d5272a4954ce0268510a9b352c42288455248b31942a58aa08b63549c2d850e3816e090a337d2451bbe074c3374f8182ae072a0acc5df02b25362681c0b51a052fce8718f81034a447a5ebd53317ae11545f9553388a254ca9e0c5e52781551e1cd84f705f2145aaa2c23d03ed550e334823d03de0bacaa0c21903992d7e5af8af4aa7f4ee40554305860a0e5a33ec67d04a91e3e37b878f09020a029e3c5eb278d54f610e819c982308842d5470581c630443829296aa770a8416455398bca54442be93c49ef70d7c7bd553788f2112aa92d5250b6554d6a9785e2a8cf1264a33553388b62f4aa98c16f0d692eee05a82c096bf2d7c0db8bbaaa5f093c01247a7808e1e9aa96c2610bc554ae58c8b47089e2ccaa94c43d0bc5549e05a80b70b554ade2f292b6aa4b0f64201552387ae100aa90c21f0339483690680aaa8c7518c49e845f1895463e2f9918eaa3f44248aa827b208d3a462f98e90aa3b16f420b54d584ea02c294dc13516db12642684949a5362524a6a8cb296d72dac5b654498af6512275acf69222206948684ced94f633662a48a708c97192c75a8cd9095233b2a8dc247260954665fc86b51735545e22585e104e10a162f58284aa270a8413f4f55aa2642ec0d48f5486131034184467f8d6a0a8433f551590aa4c5aa89c1a703623cfa9e5d3cb2611242ea89845508b2242aa89cb0f08c22432a88d51108aa11644a3551198a211844ad43af875e18f2a4ac17529293a8e1f784011d4515b6277856ca9db0f7ca76550f85761942a86c2bb1a25330e30786111985541e18b9506aa1712ec950550982ea2dd2a36d46d15d1541e18a8c4487ef0c5c1fb42bd857a16948fa43f7862a30fa1f3c3f707ce02faa82c66905d5540e33491e705d949d62f39274991f125464754a98c221254a54550181d247eaa48d4910a1153fe2f1937389f64dca481c459120553f61918434a9f71604a7d467b8f361e643a3918d0cf612223dcc5f30f7153ee2f3817529ca1b22a61c4a5298553963a891e904b6095407485c929ca10d28cbc579232d53e62358dfca9ef01344154b558b0215e45aa54f58cb6167495094f3981616ca389c7130d1d48b632d91f4a32f17fc8cb922ca3ef196c8fb47ad8f5a1d8aa78c3530a7d512e126944b273153be5568495158553b604180bea8eb05d4a3a541b82e6506a395c72b0ed553ae3a88758a9d311b46fe5475a8ea2bda9fec45301da1b248fd873b27f9539e24b80ed22e15396185850ca9c713bc2b74de58c22379247ec17111f95386227831526c5537e0ba94dda1d248b2a6dce5f04ad49d60ba9274964b0e241d34b2396462c92a0fc5e7283d471e30885e9238e458207ec04301f9536628894d7809a0602a55c6192955463e8fc918f0c8d535622e8c52a9a7164c2529496a70b17949c25461826a518430f54d18cc20f821eec3dd28014a7e20685e288f711ec94f54cfa4921c82a66c13524d5532e30986111911474e14f940aa38703b48e991c289170e241fe848b0b8e12942b68593292d53269448510a437013490d833c9a03183c3088d00a98f0f741cb54c58f421cc429554c38b26193aa60c0ed238552fe0ab94aca97b1164a3f451589ea1452a5dc3530a7152e62528652a96f161c98a54b58b0e144aa24c4070712477e2278311082e0e9c397873c9717477c8fc4b1d963a160c2bd8b30963b32042be8b1c95e751245c58af2a967006c011833ca33717bc8cd549d8c2252726bbcd970de609542e285bf1aed3bc62038ef0964352cc2bd857d164152ce6478583168952c6a5885490a962a7294dd29b129152c6627855515794a6e229845718d12eae11482c692df152c5bd495d92ba2df45d5844f173125764ae929b08b62dca4aecb7708aa2e424a4c96f1292113c4ae54af8bca4b7a5c5c5831715505e2049416a3f717ac8fd4cdd8c26184466e4d978f4a365a5cbcb97078552b610781c6a9570a3435885e2a9531eac3a283fca6bb17bc2c3935c96af2d5c2bd857d16512d5e5ab85831941519e22e9466a94f529c2bd857d164d529e5aa8583193d4fde20285cb27ed52962c38e2aa94710848f554a182de095223dc549262e4f143cc918d08f61912a4fc21f0a79501e2c69406a7ef4fdc21a549d8c1e184c66f549b849a0aec1475499849a0aec14646b78c261adaa4bc6590c9d525698b9493a3321e6c2e49302a92316fc87443838706520aa47c4990922) (ReplayFast.packedGroup 6 0x52046f98b40882305cc4cb43eb82e6267a13cc5c904a9094e13c85ef0be2094c53042798bde17c4614425382e62cb211ac82304a6040c6e58253104609e422c845f114e18d43188413023e1a4406b8071082212241f58141017a19ec11a81f68cf717bc9b844898bde17c46578ab902e62e42209c82304a6041469f44118d2237d213ccbb7293d094e12985ed11ed094e4538823089a17bc2ea86350bda17c4129891f1256249449184150822104c22a95e7123a24b4af685f3094a24844508927262e4ce4934879b0cf61d1c48d82790911094e41195ef128e11342f8890102e618cc129830b0f6e2564450893d08b60c4c7ae83f512991ede2f887b70af2256a129c5f1120205ccaf589590bea094c2e592ceabd7113445385f1114224f422d89552bce257c2f98eab12b5251e22a84152bde229c41195f12bd617cc7558946abe357bc41195f1082210542268253114225b2af8c44d0826104420a95ef114e208c2ea86352bce57b425288dd11f223b4ae793170cf6238aaf7c5ef0be24ac2af6c5d32bb6112aaf5c44d0be2518caf3894aabd3046cabb531ba63650a2860c5812181579e31995e59a261e2c75cceb92bc708846d5425389da17d430092690f36094c3b2850a976f17b422c8bb6abc34b149a755df81aa57761dd8d5aabb70dcc75d55d989da46926f2c5791bc955fe25f86d8aa57174cabf80bea77717b42f8895d0bde54ac0ba8cbb2776339aaebcc6327763132ae8c5ef0be21e7a651cca31961527e2f685f1145525b6228845912d9524e5158bb781da2742453c5f123c5208e2268823114e2edc22a898f0bde26642a188a113352ede45385ed133d229e2268823114e151c2a8855329262edc450c5d106a614e42e9844b07ca16841ff88a0976f17b44be80ed176d524e2f68a0c997f16846d54cb78b4216ca453c44d104617bc2f688a708aa2922453c5ef0bda29242a58cb7197e0d4c4534cbf8bde281a65bc5ef140e174c226844b0ba20ffc1eb88a1293e229e2f785ed0be20feca4948a18be2478c05f48238bde17442f685f10ba6208c45388a11976152c2aa8cb7189a5744aeb48a78ba217b42f885d30a8e15442a98cbf114e576462948238bde17442f685f10ba62aec4118abf0a9e150c54e8abd2bb30d4caebc53908960f94aeac5a12ba70ffc05f55d18bde17c46268353196d573e0b99514ab9b03a4988844d240d49c62c99270a18305d4a484f5d9eba1154860549fa93e14e2497c01b125d56deadb8dfcab971a7c131843f0a7d52ee2ce94baab9305cca4855c78b1e4872a79c4a1066610ba860c42f12a9423632d858729e53d7622a840912a93cde8468f5d1e6d423684681a50342427a846d08d035643025dac24904ad2d6e5788b5b036e2ed223fc1fb08fd57160aa8d56a92b17cc2c09494ab87525c60593a8a61312a498455c1806203140438583269d56fe31b863b03e556f6a9f82f9015556ee2048dfd26d3566421747ad8926101c277831726d20e243d655b99c2a127423495b7809610baadac58d0a3156ce1d88043013556c6040821b1b554e9e1e793a6a5db00bc17983a525da56be0618062ab5b086c0e655abab564294888819f21a156aead581ad034642eaad5d099034e4222ad4c4a1086d569e1899368ab4b037c27455a3803a01b2ad0cad914fa05d45364bb182de05c45d8559f919621140ba8858ab3b057c0ce559b8052021aaccc04b01ed565e0b181c4ab2b08241028ffaab270824396559185ea0f1c1a5558f80520182ac6d2830edd1a6638b86989a6b036c69a558b807e061c0c095898b1e1442ac3ca3d11e604d44fb558581ae0522a49cce3196e114467b52cb8a424b2c367871d0ab11dde00780150eed1d4e4fe8a43026a23e22ccc7530b3112c62c584b0a923524c2dd9490a927524c30047b78bea1edaac1c0cb045e018aa82c4fb06aa14f2595c7390eae1342486cb2b121e11444864b4796662d1c22989169657117c22c8b2aa4d728f498a8a3aa4af0a5c6d582eaa3a70a6c11e95049ae301346b84fb3a36e1134369926b0e1612948e982c8800b06cc0ea8fb2800301dc000800524ad560629285212271327e67d857f193d55fe6a683d508954f7602893dcaafb020403e81ed103555ee01580e30192045caae8060aaf30f3496642178102085c05f5577878e0bd41a44e0d81c6048408b46a78992049470642d980561a9a167c2d9059e18f2abac37f01b6135ca91557387a60ec404a801d072d52e6a5c84ccaae30a7ca5c556f8196018aab6c497287955ae8fc93fba7f61e8a8eec45b23ba482a33bc615048e19da9fbd2050c2a091c33b86d3091e4fda338c67100c555a62c58669047a16caaabd3430a2d538e2c3832d25214a5e0939296857b196c15e456d8af215b2a45c57929c54d7630b935c9843522c61053cf8b224f3a94ac579252937ee2c68dfa8117031c045540f8b1e555a879c60f21e54d9e2f5940ea4d3179c9b34037806e0d8c1788505082a0c7211dc5e724d108d611d8235017d559e24a86c89a67127469954f58b5247d2a79d2a10b3a53cc32854dba9ea19426d5c0df2601168e2d18daa897b12f436c42b7856e02fa7c2d4db2a753dee03e808307853dde8ad8f771ef63e12ab2c3570b3e14e2ab1c4f7064e1442ab0c49309362242444c5190a2613dc19e46b78926)))) (q (q (ReplayFast.packedGroup 6 0x16b42f785d10be208dc349833b06e614e408c819d27b637d46fb8de91b9e082c0d493a6823317bc2f8801b02312a8610581a927f11d762f78635047e162c6d8940300fa4642349cd25047a162c0e7839f07e60eec78381dd1bea353c014875d0d261a1c7804a9d953a11445504f0582e6237270ec23d0bda09d46928e8b035e387408092d71b6538762f7890511fe14141bd8e769afb17b413a8d7c9c1f383c29085231da1383e70e851f1c1d3c062f68063035e4e3a692cf051e02349475d8ead06c60d9c7598d351a593496780823d0bda486413a8d249e0f17bc31a85f103ea3ad45b74d259cf63a2c1b38d249e033c04782835b046e3aecae880190ad13c162f6823d04ea3c141b68e8a9e0b0d6c11f8f0500e234fa782c36906be3c046988d351d893c0623a82370ad13bee2f682751a493ad6011801d236937ce6f990a521a206847b44df39be606a40d18f2e9be742240d78f3e9bdb23cc51380ed139937667aa8eb49a37346c9708f269b4f4fac4e94d2b82b2060a685c0d5077a548a647c1a303523ce2467c8cf11b930a6614904903523c6a614c1af03463c72543c4071bb2121a467c997026a263242ed00b10ba3c4c0d2900290d3198422091ea90bb21a40d38f048f973cdc467885d0f950d7620a835d127923562828c4c919f3cdc0d681af03463cf2465c57f1619231e06c889d808201b2449c019003e21ea407c57b29511fbe24a87ee901302cc8d78146900b163444944758fba201423a87fb092a0fcc3f747eb8fea126c24b87ef07ea200223ac7eb08ea15543eb4805913a11d4402801901ee1f2422f8e151001201644e8475100a161c44987fb101e1fbc309857b0bca35dc59b8169296e2022402c475100a15443eb489d88ea478c3e487f508b24ffa449c4a106663dea433c86710ca0e2443a48918c261854433488f911e224c2488890911f125424c88aa90fb091c8e1487b830252da43cd561113a1254447486d865a1e3223ac81308ea110c9014869835206c47fe4863852e424a410c2b51a251bfe2f394188d2b00a42ae95af0e3a1a3223bc2471f0911d623b80b9016601f400c8081003e204c33287d7035221a440f8863246a4dbc33081f50c12061c69580f70dfe4b6434a886d08ea478c7fd827b04ca400223ac665016602e44348863246a198400c936f23d6007c040807d03ea061c37f92d908ea2082436c07f205a3f8408087c88dff02e400f86ff0339218e3eb8665016602e412181af0362006400f818110c6099c84c48698fae18bc3e4805d07c21faa431c0b90166006400f8243030221760d481b1035e421a425c3c724d921269519576907b219c0db88b4903f0934849481b8a463dfa23bc4771026534441046958cc221bc40f854d07c2218a149c08100fe0934149447788ee4df427a853d0d2a1bfe2d6937c8d2b1bfc05c807d010201fc2c3923f296e16748df881b235e07cc160862f0c4e204c90186092656097c6d3919b2946478c7868f091de63c1c34a8f0090674c2c7e4481b80fa02042c7881a9053161c2d948218fae20242a687ea88ef1bfc23b481d8b16206e14c81f28ee73e342828f988dff02cc00c80688d3f020403f869e88ef020403f881b08ee1a7e15d878088ef206c23b8c8f103a30a4291863f017201f400c8081003e01fc34f819d030e3ca479d8f171df2053c0ea82651e824a5c37f8772903b02e400c8081003e01fc46388d310de199443e819d105a061c42b81730d6a3c547958f29240a09ec0d38a86903711dc05c881b103a234c46a886f0cca0b0443e82a10172006400f819d105a061c7a081a31e61207640d8477191e148c40e8547105e02e400f866505820674419881f10423d0240ec0b9003e232c467886d0cca0b0443d82a1033a3d0240dc477191e02e400c8081003e01fc126829303122124291881b107a20a40ce8f289037323c2918019003e062423b85470172007c0ce881d103605d479448498032007c040807f049a0a4c0c48e59017202cc4638857107e05d40ce882d04861f2e7968f2888ef11dc6f687cb102511de23b8083010201fc4248f191ea23d4c241884a909311dc42480831a15212623b8c8f1092212e1328e3d116d212617a83c70a3601fc1a88727248209bc95f8f1709063d2223bcded08ee3bea3e5c0bb0cc6130223bce3d00fe02043c086650166006400f81871e3e2174410886d103e1f2c42488610aa605cc431847710d2052409a8f1a9043006400f8187010201fc150887b109637cc410485d8032007c0c3808100fe233c43c883310ba37ce0b98df29e3f006400f81870fae3cc40d182671e813bee03f80810f0221dc4658019003e20bc42c818702e63cc46f9cf1504f63caa148c08100fe0a426f6cded0ca10a4614b82908d2b049c34a4ded9bda1a7c46b808301023d3c7b2859d0ad63daa6d3c07d1be63bec96b8da69be7031c06292d71e3d37b62ce82630a7d323e00c801f030e3ccc3ee880502e61f5a614c8cb0a8e20ba5dbc58d1bd92e9e2c58e2a9513128419993431bf529de30e895b8aa257224acc9dd0926276a2cbc6170b2d251e4ee849113bd24b6a478c8f1995249e2c783392799246e0fa80d30129229e03f80be91431d9498185c90a15208e2bf94908f6f4e0c29d4193829a06840c9467b94ee2e9c0b88aec8913013454483408827) (q (ReplayFast.packedGroup 6 0x247cd834b1de606546ae8f8f034a351c6a28447088611247cf8fa107a20f247d28f9d1f46349c17f928b06de086c7c886c524ce1a0c77d8d43004e3e64a97937523590026004834b1de606543d98d5d1f1e07f40d28d7d07c63e8a004c3c7079a3e747d083d706963bcc945800906b60d846f48aa1080500260ca8d5d1f1e07f41a58ef3034a1ecc9d38fa51f46086c2918f91256a1b3c93387290d060d340048efa8373014445c41959f263e8c0dc819508ea14842918fa51f3608540f84193832600b4707419586963bcc0ca81a9037106560ca81b99aba3e3a0cac3631f4a11d41a58ef304160654a0180bf1f223b1c10992b51f2e1b2c9b081b91f360f3c1f14195841611d41a58ef3017a0f140ca83e30ad23e6a1f1c3670cf106561a58ef31dda1c9c920819486c711d478b434b81b63e8c6f8834b1f4a11d41b18f171f250d8e7c7834b1f4a3e8c23a93011f46069c1f18f9b0a460d2c7d283631f16086c1108f911f2e220495a4e1d808201a26f8c34b1f4a3e8c23a821f01b64c021f1c0db06963e946f88f9307c63e8c23a83631f1602fc0fc821f043608847c78f911f2e069c0a987730a360644440d2e90dca1dba1a5cfa30696146c28f8f9b0ee7036c440434b9e3e3e6c1e78fa324323e641af82f106961c9c9208f290ee63e3c10580db1f46065495f81a71f223e4c1f694028ee71dcc4038f291e3e3e6c1e78fa324323e641af82f106961ca406d805508ea0d8c7c58edd1f22081c70e86a50f6639fc7c947739e3e3e8c2c984750a7e1dcc01f8155004a13ec29c47738b263c7c29f8f292432036c28a877307da085a533c201254d1dce7d192190ee63ca406d84751cfe299a794c0db00e13c7e06d92f49e3b04947c54f1b805a030475a80631f1606ac06e8f92800f07f434392e9000d3c6621e952c9d8f3bcc3d98f93042a08441078fa51f1e3e4429081a9256a1b3c3948f191f360d9c7634f199de61ecc7c982111f1e06a410a8fa50a42083c7c892b50d964d841098f97037311247d08643258e06e413b8f189ddb030423a87b31f263bb47d28569017e3e6c1e98e6105ea3e7278cd2111f1139861b38e609d8704947614f1781c23bb26b1cd7d0eef358c3bb8350800f069477d8007031d3c5629985e29e134b4435182949e0f0f7c9dc4f0184ca3e5a77dc1a52add37c61f182151a4e37c2776c21526013ad6064810700c12f1606d95a28f6b058c0e647b3819a032c7c583631de51bae1b78fa2896b55e425a86eb0e491c7e23a80bf1d1207e410e82131f223e3c7c981530f6a064406586cf0e3e2f142b587b31f3939fe1f6938286c735741b14e5f843e07c2440c3792b46469a1b1cf8f1f46035c4408fa506c63e4c1c5807100d23e341ad80410346397a1b1c3631f363e8c0d380d700e21a441ad83751f1a397e3b992ca91033e3c7d180d70b5a3e4c1b18f9b1cbe01c434883750ee6521c53343639f46069c69a8f9f24323e6417883630a4607f43488f8d029a2202739c30106b1397e1f180d701024e823dac4750a4614847cd87b51f493876091826f1f2d383e92580629bef037c7c54df181b202fa6f4c36509ae3e7a6f3c12303fe1cb26f0c079040a4a9a6e7c7911ce535f62918fa294cf3e447c68f9303da07440d68a669abb099c7ca4d4b80f24cea693c4751f452a861d58f98916314846938aa08f670f6c29081a71d123e440a992b51162499c0e886831f1a0e541d58f991a861ecc7794d27800600346934d259756397ca504cafaafe02fa349c6110d2525264a48c25a8c651944aac46108b625525a3c8eb11de114447b464b8c8e17cc3254b298b0215fc5944b0b88b2117c6574b0598661144612443b8876178a56bc45113e52af65828b0708a22c2a3aec90d168d1c0e46f89ad01da268a349c6130c2a30022cdc2f11cc104662cd823d02323bea2cdc23f047a0e1c69a85ed04ea35f411a8e82868737bc11a8d72823308f42f68275068604642f8823d01fa35f411a8e1d1d050d0e08c85ed0be208f41a1827501f635f470e81051d050d0e69285ed047a073c13a87671ab90b560268342829717b42cd41198232052c0ee8eb50bde17c42c582d51e0e01341f9834285ab349408c814b05aa16b42e88d6b0bde461c11b85690a723b6455e8dce85ab08f43ae814b0d26073c06182d51dd91a4e2f685f104ea3a6c6be810525ae3a0a16ac119047a0b542f682751ab90b561cf81190296077475a85ed047a0e6c16a83a50b3709d473b42d58bda09d473f414b847a17b49c7411985aa07940ef8dd300fa1d7411b81cf0b5a04646928df7040e166c6f483cf0295166e03e856885ab07940ef8dd300fa1d7411f8237039e02840518d252bba15a40a5cde70b5a37dc6fa85d10c5237a429c82f11cc2147c34987210e4e067495d87031a9a052c99a859b0c9e37c413b864305aa37823aec237047a1d7406480c31b524ca46a54779809603fa3b4c3f508f11d762d685d10ed214e41ea875c8ed334942d685ef0bda08dc3b48ed9033a37d46fb8023157a347c6f4851f15ad1da608c8d250b5a08dc11e86932652077475a8abd1a3e373c75d8eef1c32390476682f1079e1da429287789b9f17bc2f68e0f15af31d4552855118d92af61f6875c8d2717bc2f88df51bee373c6f3852103522b5c5528abd07e60c5c55841199a4a) (ReplayFast.packedGroup 6 0x333624b8ccc950f124c5434ce18afa33827aec5512b9d3afe0d28ebe84d3130c1344d0b89a6342a775c4a129f9181e93086069db7030cac744b1847a12c2737c0292b5d38462358e109c87162c7ae4ddf86fe4a626d1c4092b7120f606f822129da08b423a8edb00fe368c30b91ab1dd6120c30c92531cde189c03e86232b6207cc6ef883d1c851e3e30a878e88f7179423d47858bd21e127c6c58b2a853e2e0ab95528b9b17a42e6448b892a122a2dac6130b693e262c591de9f0b15e4a6e4d778bd635da7bfc57f238d365e2f28d969ed717a4a134705824e1c127b2c57d29bd3d7614d95449ea7124ca244ef189263bc27a8c24f28f13d262a794149e8303446ad4ba38bca17ac5d14f3d86e6260a79dc04924013cde062813a8767074cacd42d7808e0be41d9833e859b0b3416b863c8b370d7c2cd4f3385ee49da798c8f5026a27e21d1c5e508a20e8a797c54318e50e8e20386d70d6e1d0c1d184869e5b54ec5d78d7c9e57067476c84f90a253c7e2ce93969a4f162c11e8d272a893c7609a845325e5165e24f85969e370474a4d4f0189ea37ea77dc35329193bce2f293c49ddb16446d64ed78bde45d2458c5f111613b1e5d7953a9d330ccc91f4363853619a41b14e8d80ea0144061930c8a5713c42ca852a9d0b179c2f48c4c9cff13f40e64e4783ee07b414c95ac9c1f12842174df780f24be206ec0dd029137c685c827b218937562f48dd482bf057ca904de98bca4c726b1c1731ac51a062f982470d6a215433e86e909921a0234cc03506321a640444d638bd61b3430f87230de6142613c8508898f0a849c28dd10f721e942638d629afb117c6e84d638e2254ea5e0cc07178135762f594e690ab21546e84d4b892e17ac9fe4d4788b637426a2c34b0a75349e0c181870b164d52265c499099533f6081883699bf0404abd4cdb8bbe093c94492f099ab03b44f74ccf8d6a096c07689da9993116c25593c88b4f169c3274caf865656d2656ccad195e2aba663c0b5028132be76b8cad06222a8a656d37b1dad328e0688098991f54748fc4c8b835e141403292eb06390e8e1d1878890970dac35392311d690b6607182d8871f0f241c745c180f6212a283c6c90b82141a642c3f118220a32630c45b0a9e1812305c6610c1530162bf857b19f92e967d783a520ed2cfe0688acb80860252561d49d14aa2b0c2358a0e958711b452b85e50942287c2bd848f089a44bc4d04aa18ea605148344a67aa7e178a393c1730e4e096a4b6c4511b2925a601a80c51d32045a037c03f00dd24a6183839a917b162433391929163199c72348ab8afe15e464448818bd646123d9c7b321da42d40d08f868f67323c7a681af211d14e619a93648a1717048cc432184d20c842fa8cc90ca209a45618269064222ac2fa8cc90a72142c1348321057e22ac2bf8c8507f232ba29cc269173a09a419088ab0bea33244ad850ba11a331a134c32104d21e2a190c2690be616fc2dd8ccf064233545d28acb0aa205cc12a86ef0e46142c28485390afe31841f98c8a8e4f48bc2854539862a1c9c44044fb89f60d5429c43218f6617cc2fa8cdb09ea2b2c2f788bd12d214e41ab835318c2155402e94b7247e48641908f688f6717cc2fa8cdb09ea14ea393c409195909a62f98727199e17cc5d285930bea336c2cf8cdf116252dc91f804d02d213d42f788bd0b7e16ec13483fb04aa1bbc39983212a0a54bc012817d167e15f42b781b7180a186483783f51a450c8612f819904c656f46e742698be62b2c2fa8cdb19be22c4a5b923f009a17bc45e82690bfa1554630835308de0c8496c8e852a5e06646e742698be617d466d8cdf116252dc91f85ef117a3a343d981991b9e09341348c052b5a484445cd12921f609ec81f47b38be617d466d87b325b122c62f98ba519aa17cc56585790b7e15440b994dc91030c2c18a8cad08d238fa3d9c5f30bea336c1a98c6112d2110c23091408e4f17d42ce8a328e3f03b44e446eb94421b2e07689c68cf325b465143e3a64224a20f8c1f11f8e3edc0e88fc086c708f41734351881253ca1a6c58f0a2d0d2e2ef827081270114049420b819a299a0f8c1f121ea075484f41f183ae074c84b41958762026c00e839a801f055476c818329ae48fa004c1551b9d001e00480e1001e3e6c2218f9f06963bcc375834b1de63e4c6ae8f8f000e1af40078f9b08923e842218f9f1f260d2c77980090182037c7c58107024a132409f8f95058a3c02007cf931aba3e3c0fe834b1de606940ca868324b2499c0078d7d032200541a6400f832a1a0c7c98d5d1f1e07f41a58ef306ca3e7c6be8441001e3e820cac34b1de63e4c6ae8f8f034a002406080b31a8e35140ca8fa1088a11047cf83651e36018c7c6802f06c6056c6e78f98832b07f41a58ef3034a00241e68195024a37da0cac0090182358a007c3cd24b20024060834b1de601441a8800f01be3c74396400983e200247cd81951aba3e3c0fe834b1de606943d9805107aa082c7d18475017e086c7c8807907c64a9c6a586870a36350c8d68f9887c7082c0048f9b07aa3e8c23a80bf04423e5c224812b1f41082e6ae80091f3606547d2820b1f2e07c47c781fd06963bcc0d287b3088611247cf8fa102563e8c1b788b086c709847ca420b80123e6c1ea81f106963bcc0ca8d5d1f1e069438f8fa283e3))) (q (ReplayFast.packedGroup 6 0x278c3ce87111afa47fc4f4829f0b3a47d2301c4a5095227a432992a1053e278c2a48da088330a6420c89bc8acb15ec59b441985323e721f1c63b05320004074844d1bfa276c22889de8497152c66c4133abbe391a084d1ad28110006000844d049604cc08483e3054210041f792030832159405f4419853618ec3178603094a1062384c19b0b4214ea2e0d36d067d15962d08fe08497100412583e38c760fec000844d0c5e061414d8603097623e41f18457141d0f8e70a8a2c8497092c0c28e150c5e18ec14d8001089a180c252813302120a841f18ded256217dc32487bf0f3a50a4331900a87c704cc084863b0002113431783fb0536180c2528071030a3854331937f05420f8c78682651e150f8e08383e2849718ec31c8565030a3854317829b0002113430184a502660424901824b0542106408945658002113431d862f07ea0fec0c28e150536180c22284b90266042490c95df24061594130826b04960a848068f61020a4dfa2b2d4b3067618d431385e31a46143c00c8f9a88df0b245d79316883311d499c88128227044c28843e3854211dc1648709231a48244e8424b897623e4516845914ad07b66d38a2c8267198c099418581f6368c07b41339b6e000414c88e313b611644f341098c4e0a6c08481850266092c3318e1501d234cc0f689fb04ae1bcc3d2931713f907b609981090c4e07b4125c2451dcd07b614d8299000211340848663039e07b45e68d331c2a03a40c2824b21e647ec1f18bc70a9e15fc5e08bbe83db0a6c14c8001089a04246998e1501d2198c0c2824b048e07b21f1c4750002113408493331b46503c193802483db0a64879829b0c7627ec8fd81ed13ea21b44f58555131907b62a7857f13d6301c4f64133830a0a6c14c81090cc6385469981ed0265092e4fd89d5049627c424a89ed180e0d4417ec9eb0a9e27d2125c9fb274a27f20f6c0e908ea218443f93a5110504ce0998108830b0a6c4df4133800211349998da305fa0fec6e092ae825f18d431394b7064e3cea084c29b13de198c08441139b8205fc28c4111a81e5322084c29b00020fec4fd845513d503be03b84830792061200bc0c32379000600b8299053618ec31780010fba03bc1f189d281df26f44df80ef0cc62742077c63b0c5e03ba000c01705320a6c31d862f08de40b42528001053e04243dc866313cd042600b863b0c5e40b414d829908de12940848f97022238542b24111802e18ec317829b053211bc31f80010582084c6e680fb081238fcaef932b03d9042600b863b0c5e0a6c14c81131b6e3eba000c299205a18bc31d829b002e11bc08981cf210e36dc90884a501f6042408889dd13aa1f7c4ac89db1f3a04bc09984070832404c7f18a8708921d04151901b0de60f1c12b8bb50002092c2e041118bd63ebc0888564821341c47f7810905423352843c4dd205904264ee895913b63e742038109083140b631786270c6a18ec00b90869f5f27c44f78cd521311596331856488df3ebc23787e307c627a27d7c7fb07c628e2237c603097611bc75cca2d1b6f368c3f8c0f71c291f16507854f1495180ead2814109d111be6d3909882271f24471811311f20f8e25d864f1d72194a089c66302250a0647584070926184c37b87470da609fc243856707c5044e47288f701df3b1c7cb812d2ab5005e2618299039e11c42378469278e423c140863f0c0615942f991f902221e6c3d288ed11d6238c3e387c511ce40b437b87390e2242649b180ef048e0a8442a8ec725f6044c18680cd002d159651b900b145642644f341118be647e43cd9205199e04444ac8faf13b504462f991f90f4a1c443cd86f7240a091c15093110df23b1c7cb92fb04fe463c07686eb022204cc256847d0402053c3f8878f28d215946fb4603938e27444e289c10be647e43cd873926c60c441fa89c287cf0b24385870d240a1e746db428188d211bc238862f0502271c4e989d1138a270447084bb0c9e194c11083e70c0617d495089cc87cf271484b87dd0f361ce49b1831107ce270a140c47108de423c23482990c5e0a0451689db14561fd425d864f0ca6091c110829f21ea424c8fc879b0f4a481437b871104aa09fc1638169036608940f683d901aa02fa849c5f5212543d692785f52542289a140c4c3050228dc47689dd06421b2c927428189260a047d789e685034264140900aa1334b6c9074281848e124c26193ff27d603bc07680eb0976194c3e387c511ce0a7c84b879b0f4a481439c871104aa4d8c16482c7061a033437b8017850209fc088814f002d425e9059093a54237b2847c46908e20a6c4f889ef13f626fc472849328fd421e31c95a526d613a2816c8f911c21be4471500ba92623da3c4c6430f113f8631786391fc13ff647089d3139226fc15091fe9fcf3fc478181b11fcd3e6e31786391f353fee9449290837b158c0de4fe19b6216ca37cc6f9224d3b1e7638dd09f8f0a6c4fd4fc1826a277a7d7d3ff1f3b3e744ed4f9b9b623e6a7d2c209040a42e2798cf31147d3e8e4738fa193d604d45024f9f8af6294a7cec0ed11c53e6e72385b284b3474412c4f998af6273a7cbc2a10f713e5612f8f149f2715ec5234f918baa176c2f087b49d3f12fc74f4f8f940a47f450a4f3782423cda295c5f70a553cb609a8f2c99bf048466f484b805e212a783c3071e0d) (q (ReplayFast.packedGroup 6 0xf9c08b8001053618ec31785650b9a191c2b386808eb323a42bf88f08d034c44902870b1406124434091ff11cd1a0698886f10e9a0a7c1508a0f0ca612943408fa309991a0622f88e68c8f045c0a8856500023084a1e83e7048e18548fd93110de61e943fa8a010c8e289459b8a2708fa264a323c57f07e628422e6c56502a2045c000829b27e650f44f589ef0c76159e3c6832f01ee53e22b2c151022e0f9c98886f30f4a15940008a0510022cdc51e847d132d15960008a3b0aca15fc0008a0507e628522b2c15107ce091c30a81170002159477a8c2108124c448ae86f306421e9424a8605089a3e3a2b2c55123f630845028c0729dd022e045928d2559158e2f2931e87cf000414c89df05320a6c4ea82990002054408b862f07ce117c47143e793ba251c1f385039f82238a1f3c3e7053e140c92882570be61bc43af89e88a0716fc8fc87a30e9a133470d84a50ca627a21f1c5f51741054600089c902a2092e22f88e082a3271c3ee800113920a644de829b137e50ac08b85fb0fbe274c0a288e104ea04d41258fe920d211ac07d4117822e1f740a88001022e17ec14d83e312ba051423c85cd0bf60a6c4df88e1026a1592125c7bf0c72140c846824b16f6155453d43e3822e0f8c2b189c687c7000408b81510b9a50ac1f1829b16ca247c09a8f2d08be2e6c3df8151022e18e4281856714e5158e08b88e1022e17ec00081510b9a24aca1583e3053626fc09a87df13a6158c3df45cd97221c7c49145678a962cdc5ca4563822e262431c85030a962cdc4e64503a9b6140c2a1854b14f1140ea2c8bac82a3189c31d829b000203a41f1811702a253e42048435061637f4226942b0bca18e428189cf16c22ddc5ba8b79109a37943ef854316fe536c5bd4503881218ec21a830b2856273c4e585e50a9e37920a8c409086a2fec19c87dd0abd045e074829b0c76189c08b850302a2102421a8bfb06721fa42afd52f1b823b9a0a8c29b022e27bc14d811713e2101c0008ad70a064fcc1f182470c2a18e40a881690a324c54289830b13ee13ac2fa85cc82a30a6c08b89f1080e000456b85030a024fcc1f182470c2a1ad48e288550dd21bc437989fd0e8a1bd439f87a526c647e418585f502a227da281c11707c6000414d850315ae27d44c6855102e6546a281c1170536140c4fa829b022e18ec07485e5081210d4185800127e653e44f5854f1bca27e2281c29b022e27ba23ec5f50a961802208c2a108dd045e08b80010c7603a420894f918420f8c281847d2785140e30a85e50c5e288c475845f026a11fc3df92050da61ad40b48503144a32bc514857b142111fe3ab870b026a1ee48ff447d822e10441f18247081e125c22880ed11da1f2446e847d1bda11fc3cd86050aa22cdc478447f880e091c30a85e5240a1bdc39c87470da61ad49b181730616054223ec4070a961d620a8c6392522159a08bc0e9000218ec08b844d1bfa054413fca4308a228b20a8c0e90c7611346fe83e3054205442288681132609fc2548a2084ff0a8498393390f821c440d692fa82a317cc1f182a1000203a431d844d1bfa308420882470bca20044cb8f5d1476054498b854b166e28f20a8c6150f361e6437b86d3231a09fc3238563147d045e1f182470c2a179400081cf022e11fc3fe8a43054217cc7638f971ba2463c25688550df204843cd87a508fa1bdc369878f0e2209fc0a8855f25f607ec0668df688ff00041f1811708221f7c40b847f0c0a47e42fa8a51166e4d7c5254b378c72503c7fd447f87c6000408b87df09221e8c3a684d100020a6c3a94117848e1fdc3fc8a2f14720a847638f971ba212ac37c8131026e1e6c3d280e3022e1bdc388927b04fe11fc97d4a87946205cc4ca48838c7214622b3ca470ca24a8414f84a504fe159c24348619412152c4c747df89523e5a3dfc6050f461d343178da10f7355c4266475f8e9a52e220cc555132d104607485fb000218ec208844d1bfa2522208c3e30c2a179431d841108323cb409a875f0f7212443df82c91d5e36843c9870d0e1e140c3ce874d140e292c266920b094a4a8452247bf9e5a0a7c3df860523f217d43ef854f141e194450447df9496194452247bf826a4fea3dcc0e90dd6280c5188c61081210d42a7879b06161d9494a8a348ebf106420880e900021d7c3dc8c21092212647098a128f7304d42fa956a8ebf04d41f1861501d217ec2f280010c76189c3af8409086a2fec70983390f7e13d43dc8ee70ff654ba3dfca091432519c2bd8a4c8f7318ec20484351bfa0a6c0008145053209d49088441205e41ac24191a320cd1d7e14d814508f2159613a9068883310441f182470c2a03a431d862711da239c248841911e21594475875f1bda13d446e918b0aaa1e6c982873902d24d8c185834c8ebf101c2a48759a56e23d22b2c7c9081210d45fd8e13067223a4a97919b11e6159447a441991ce153c7829304882300049e183e30c2a03a414d863b0c4e288c4008a2f140a102421a8419082228ec19c8bfb066654bc50a919b092a561c59b857b147d104600083e3140a091c2a784112609106631d8dfd0c5e18e47638a4308320a7c301c4410ca510667578da102d2153c2a4926a87c7000414c89df053200044a3863b053627541f180e9083237f423589d70c5e238c09a89dd0c0613348ee87590ebe) (ReplayFast.packedGroup 6 0xe245bb4bd99c1e4c6a41ac49517ae3a147078c4d18e2101c637857b0712203c8d084a5254231b42fa84f1106a4fa25ebcbd917be2f545e98317093615fc5ee83890d6e2f5c37f4737a5fe2dc22b6c389092a0c5c20391b7089a4d8c39e87370e661d142b694d3090d17f62778389080e0c5c24d8ee31bca203c9d685fd10692f5e2c9878b17ad393ea3886b69c8f17d46f44e3fa2ca457c24190409c43314ca838c709c1f18445054df7938205d45034da1866a10ba6a3c3231c1d33ee0cc853a99ef0bc418c4cf38b121ff266cc0ed249d333e2bd9222985330a48278f270342415a666c5ef0b1e46ca662c3bd0c7931864e78c318af637a2609c6132acd2fee2c881f6979b13b4a624bc183563d1a145c5e30516565a56ecadd178233dc2a98c74978315342a38c7095bb2aa456c854515b92efe76e9398976b3dac12b85c50b9638825d7c61d27652e962d98d0319292e462d182b724592dde94a867b9c6e15b2209c4130cf52d9600081ee96ab18a431a82ec966f47b42d9430587b60c12595cb2b1bfa4c3c31b9315067d2cae1a0833d0b1a4c5256bc07500f63ea2521c2990519289e5d2908093fb127421b49dba53e00924eac41500720c72299c03f00d202d4912921902aa2754299958a93ab276c01f8069016a275491249db807e01a405a92252432055429a958a93ab05549be818692bb421483d852520ad24ae0228186924712644cb491f8c1e185460948f39c1a557402f48ef8c5e511a426c3df072d200604093a2845f032c0d8822f1a851ff62f88c308feb0a5c14647c98f92267c2a1899a8f93151c2a88a4e8f8351d453f817102e62bda3dfc49b14011ee6515849b14391e3e662845319e5017e01580c90202017a3afc07903f64a9a089c58f0226503c944471f8bbe14ea375c6eb192e160c5a746eb8b0215fc593468196aa2d3c2be8cfa8acb05cc97f85471c9d133e0b486b488ef151427695a687cf12948d04281857e53d20a8d4f30bba37ea000c2990c76189c000811705020f9c0a8856528ba29044f38615048e1a0451586eb0e3e50dc0749311240a1c2c378874d1482517431784770592295c14f8653094a133a38fc71f149215e4529471f881210d44098bfb0e1f0ce42af46eb948217ac36b874d0dd629248fd80e91bfa384c22688f725362872375c5eb0d921d44527950109da1024a7c8435141a0c2c93746818aca045c207900b0aca045c14c89e707ce1a0437893108d03000408b856528ba28dc39f8a41241e4ef41f3829913ce091c30a91fb07e619267cf8a1c8c8f17dc25486488b9b239c43e89d68acb191c2b280010c5e0a6414091e5184205441f3829b028a03ec375868106b61c3c51389db11d6153409a845d00ba17349029311199e05a40b992b1290e260479345cd826a1c2c23f85cc8e1f0f9c0a882990c5e47942b286470dd6000414d814501f61a0438788e30f92091c38f87410de609540b4817311e252d427b88f5176e3d4c474471f85320f9c0a8862f23ca159432386eb00020a6c0a280fb0d021c3c3e4844f080e4d8c666830b11e218e4089470f889e04d402e94c101da514a375c98b11ba21f44c946818d0204d437591c308a603b41238fef08e6275a375d4d114011a06a6888e68c8f05442b280010c5e0a048f283e7053628cc4ca864729a2280a323ca21028a03ec476813501da517a2b2c00105320f9c517862f23ca277c51193c311de426422b94d1140913468f5844d2131054614d89f10c5e0a6c08b84d102a227ea268c62f09a211348f581171f8d134614d829907ce27549ef909887cf00044e483e729a22704a4289c5089e271c20387dd053626fca15863911c204d45958ccd082e272c1858112883327244708135137d0fae2f38de487cf045c4e84281850223b414089950c5e045c51b83e114060a6c4f88001145e271c14c89dd048e04d402e814507ce28c40b985531f0a28d21f3c62f07c218e498a91e501f601bc3758f028503045c00082990c5e18e414089df139229041f08a0511de265c1f38a3b262a4a448f291eb02d20c2c6108a23089a1c7c9d943e7848e05cc2a98f85147d0a0631c862f05360a64000811707ce1064248861305020f844f38813166e292426883eb238913462bf83f314390a0631c862f05360a64000811707ce10642f584d10c8e480ca4288e30f921134a6d88eb048e23e484c84a905420a043ab85648c8f18e43178299022e0a6c00083e70832134447b45658922487a268c4d1089a11749018a0c89a304d42b282c9053e194426887570e7253042e6948513ce54ec52b45cd93b654ec51644d1892213422b2c4910e161c3c39c874d2982386c26684a52542295ca428a2c883327444de87dd07c22704470845d026a536c4e98ffd26b6386a1f3c9d5137e27ec4f98247137e23948e18151a3ca27ba08bc0010536045c0a883e70aca10644f9898d24ba462a2b3c2f71d3e0d6220cc151022e0f9c98886f30f4a15940008567184210648c5943d1325106620c8a2308aa18122b3c151022e0f9c98886f30f4a159400085670832181423088ee8acf10240a8811707ce4c4437987a5240a1594317863908b6351c302920b08ea153c2b385cd14a211fc47945cd88ea18e42e694db1495173631a86270c72558c98a84f502fe54d22b3c4911472536c519456582a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37f431d842508960d5c8f387872a062c4613282ea8a7f11d411e95690536162c0c985a11b56555415691d285fb31fc497814b0be21134214853f05fa052a29fc669047a55a42c5853f1b5a55522a7d421162215542a7899885fb2c8c78f87c505fa4e1255dc409157531fe5e2814b1e3e0fec8d44c6f823a2d320b3c19919f60e340b34c63856625e2620c14323a52f162358efa957711ac21944318be2178c3128430956f027c3034aafab6e009254ec5f1231254d24bcc3ed2ba514fe2c5853e925718e47df4737849a09c4298c2b9017d052e0a583ed0a6115b600081f48a7f00040c945318a62066c29f814a8a63052c1a985308a7f11d4ae9453188ea575429f42fd994a153c2d3426d8f7e153c557849b1575064e0f7892b03e5052e0a584090be2064c2fd82fd0b2616742cf87c5231e0a7c13a853104da3c54a9f8bc5016114c617e8593032616743e285fb04ea3c0c8c7829f04e24e34221897885fb052c0c982fd0bf6179423a84fb14ce14c43e2865b0ca2536c39b82bb0aee16242aa854f0d262b344828c7f154914c62fd8275029613ec5338531029613ec5338a9d04de05142b69060953b14fc6208a9c94cf368c23492af2665052e0a581930bf611e413a8979828a15b483448ef8c7223ba2b6c2fd119e15442aa856d18c514d6a3789ce8297064c4bc8a670bf609d455b843d04da0fd42fd8275067614d4656814b1cf23c5255bc593156e463c14f827108864e3255bd50b0f8929fe6098a2092f30fd4533950b0bf609d426b8c4104de0cec29a8cad1f8a29fc4bc8c8f1bee2ada620c4430a7d299e1fa8193067617ec13a912d195a14d62a88555128631046268df716f10e5e6d18de483270e5c0c985310b3a4bf2298c53104de19448d44531889214fa0c9c3970b8210242f8844d0a3617ec23a92a1089609d41ab83550a6a2a742d08531017e41bc160953f2a6a1ed4adb81450182038406d80d51eaa56fc46781831e42414c826836f032514d6136826f0a6a299a54ec357081211d429d9373153a02fcadb86370c5a393c11f84a117492a7605a8c6f1c9e36844c145c18bf63abcaeb855115390e5e22683f5072e38546d185c1266517f62fe8a06872f0e5c781c5a10b3e3bd623a8d6c9d5f15542a7845515750e5e2fd8275072e066c23a8e8588020fbc05f439789f611d429d853f2a220d2c1ab839707ea0cec2008071017e3a246378f55195a43dc895856b2265247622c84551239173622a85cc872f0fd41cb4b8b8be612442548b8a9c9f18dc31685b29bef126ca5e4de5867e4cca66cc5dd088e14f265ecf3b0869323e62a854f197925e64bc854f12950f968dd83e5272d31c62498a3098df084c10a8d4498db2f649cf8bfc98b7066429e4c598c22302261ed52f13b5103620694fe96232c4450147bf8b9a1efc61e4c539c360a7c09691d2982b0c2c5eec46926652f6622c8cd884fb09f45004b138cb647924ffc5e72349232e2c0946084f709eca428737941a281c46584870e6e0ad43288a0b135228246fb85430bea28148cb4737a72e169415a91bb235e35348e94487941a1cdc60a89ff0532121c39b8c1513fe0a64589857d18dd27fe2bb865b04f6185c3fe85fd0cb609ec2bb86170ffa31042bd8c6e8e6f196c13d8617140e30542bb89ff17ba1cda4ffc6170cb615fc2bb8bd913fd312e226830b01d2382260aca071382256c4c74bdd853a1ff25ecc0010ff92f5e2a58c6c97a706dca4547638ec61c1ca454b91881253fa502ca0d11ce117c5024b11892a27fa587d4ab23e9169e502849913fd12fe25f85a6954b1b4c23f493b82b64f6a465cd3304f5222e1588291052e197cabf880f23ce037c17548878482203eabf8b9084f7280413d8a07101e22162bc8a0a906b162ca6d427baa1a09ea407ce0f138228146a588e68f5b0c5c49d47378b02232a2fec57f0af2310a2e6c49b13fd15b609a89428a3b3b8c2de942084f7280413d8a0313821734502448ba5fe48bc9c942598926101c0768259246d121e2c089a887cf0734ad6821923e909ee1fa827a84fb124c501427b84fa1994742827b187e2f4461e8c4118862a6c2bc84931c1e1b248f4873684f709f474283e718923134628827b189e0fde901859d2542572c328427b97a630541c4857f092a383c49e83f70976312c09a86cd0f564fa43c987330e8a09ec24543f79d5e525a1f3c27d1d0a126c1f3831707ee121c4438c5d0a3a316c90194db0ca211342c5829f162215b420b85cb1da515b639e87232a12458228ec48718ba0c5c24d8a9f0a8e3792243c3170afe393a1fbcbd50ada2f721f3cc59080e0f9c95084a5234231ba1f3cc59080e126c6368c6f09e20fdc1f3949687ef0e242bd8e0f257109f613e89fe874715442a18aa484fb3a14707827d18b2312462f83f70afe126c364879d0e7631746f2854318b6542c62b8451191d09f65eb8e85092a20d42bf827d18a22214629838909de380c0db8b0f17b2162ca6d8c4e84fb3a1413e92a1094a101c2bf84951c1e0e8c1c485fd090e222c3a594db0e66162c8f08b1887474a8425284951c1e31e41d1950b18cd09f674284070cb6383c3d68c7118f231d427783890afe125470186ff101e09f428e919c9d5f164c37f4c718afe383c2fe8f2e8f5b0c5c2bf849518e21eb4a618b7698e3383caec8c7296ef) (ReplayFast.packedGroup 6 0x11d40a58009022e2eecabf8551017e161c2fd85110bba13dc6e083590f8a05fc20082b50cb654dc3268ba490c3045c0048bbb0cb6052c2c38549290e52d427c837504ca26046f98cec822f00245dd865b0c2e052c2f78d130ca6536443088ef022e25be222815a91df002432d86532afe052c2c385490a2213dc1ac806f08823ddc4b78a7090c300245dd85512afe052c2a485fb290e52d4477898104ea052c00494b5245a13e4a90847523ce1f2c67645498a921c3e00484750c0f15444bc45498012185c0a584750b0e181cab1870f0012185c0a585ef0c0e10245dd948702b6161c2a895630f8a05a46998475004a1b2c0bf848f120e17044308d770a922ac208bc0090aa255fc32d8617029617bc23a804d0302373c08b8ed71b6209347c88d0b2b7d31062a893d28c0f00245dd85510f8a52c4483860729791f1623a93d28aa30afc2d2922c8a2b145419385508a2b13d428a85112b8e1f125ebc5ef0b1a165c08b829c977711d4004908d02952cde2c791cc962b183c3088cfe956f126c4c8454b8046152a088c58f02212a7628789da8a97007490e858f0a95240e0ce821103dd21560b78854920317d45a947c58bde11d428886230c6e32f22a8c4f506722a72004c00907f600240a58551166d1cde639857d16291b2eab185ef08ea14442ee85d7197904cea0781330a31181e30387be8aab2adc055455189ea1c24ab28ef48a9711d49448dc10a2100262a8814b0b0e00242aa8e10801315441f6800886eb0674a90947c801300242a585fb029615441f984750b0e1cdc13a87c502262eec0b483ff06f6144427c83750d951cde0a5855108ea044c0a58551001219a45dd816907fe152c1f984750b0e479c05f85b304363964365454b8cf2152c481873708be2402481c45112051b2ea2186cb163a4e146cb86f32a311b2e87986cb16424e1472a94208d9743cc3658b57191d1b2e6e8938517161e6c579920527fe1ad436588e29777161c23a85190a262ae61988dc091df13e40ce834a8e6f32c42a58ab886eb1cdc29888ef289500260a585510b0e4a44a5b837508ea336c2fd8bbb04ea02c40044bbb829615442c383ed07fe088a1bac3750a664b625bccb2108a22c72558c9b50b0628622e0c45f08c249122aac0f700922a7a165c14b0b0e251405895630bde11d422691f908121e8c3d2874d0e22155454f815b004a05fc16545558aaa15242e088cf16da2ac22a8c551166f181c4304acfa88207ca551c40908612a7e23a85190a260ce46e041598bbe0562533c47514cd0b2e7d189eb13520b2c4c74a9b8bde11d46e08dcf25e12a0e7b3900f020241a2477d52111dd251603789810a31241e483854b0aaa2512483c8ff0a92241a533c0251b8225ae19292f08f9317ec0a58351129209d43e2c14501f6403c8348ded0a96233a0acc1590a250d8eab495e306c51c7e108959c8c0f15542a4899a8b8315542a48ace8aa317ec0a58551247e52dc02684f50b0e17bc23a95650c0e1704ab1840920de54d4ade8bbb0805181e27a95650aa248fca5b804d08ea0ccc192952f08f2252400486192b7a1a6c5dd822a801317bc23a919b001233622a8d23f296e013427a85870bde11d4ab285510b82558c20495352b7a479c11180db01aa181a2e0c33d05f611e427d835525fa112a2a8d23f296e0ccc23c89490aa201bc34d455188ea48fca5b804d064a54bc2f784f52aca276c67d85a127dd153e6e887a50e221e6c37b82a110aa426c97d453f8af60e24a2643a38b2648b21cbc57f0af2326a136c96b08a2255a0a5c14b04da26642a58a44866b185462c42fdaa622b12136c5fb0f91071601181c4842f19e42a58543161624120b3cf4907463d245eb8aa28297052c0b3826d05fa39641fd840107de085ca828a6701f50bf617e80fb02cd0bf60a58f1f21e609b40b383f507f610041f787c5188217cc9b68335089a0e5a136c14b18de0bf4136814a866b2c8c2a742fd82ce03ec204814b05fa14fc0b38f1f0f8a17cc59190f30cd211d419a91e70f0e154422680f72b6e18ec93282ea8aa3052c78f82fd0f8a17cc2a8433588120f5c1ab8335089515460a582fd16463c7c879854e85fb0fb41ff8c4118c5059e0a5816704db16241f483f9044719a423a91e7196e02fa0b3c14b18de0bf40a58f1f0cd211d487985c107f610041f787c51882060c0b3826d1ade479c1598b3682cf10041f78c4108ea02fc8f38cbf0566066c111871f02ce072a136cb230be60fec33485e516f213a4136848f0f563abca88890b0aa21c1c5418aa3153e478454d4b7996460fec226826c8aa315442aa894316f231b46264c4188ea55a42d080be84db4e143df855504d917060a58f1f21e60bf462087c50b8214fc2f98b23195931060a58c4118c532b6a2194208a7f19a429f4c6388ea318c656847518c60fb44bc91e7197e066c111853b09fa072a656c3ed0cd211d44bc91e7166f168459b4c4188ea318c1ff8c40991f369c6e44c7fa83629d217ec5fb18fe0bf464795a907ea4d02647ce1518fe052c3348c8f0a7f14fc11e829b0b16006c69380d52a49323e17e8e091646052c78f8c7f0f8a17cc3078335889a153a17ec14b08ea0bf4a11833506460eeca978425030600940b3c4fd02cd109614d8d2685fb052c78f82fd1c2a46a217ece1518fe052c334847505fa)) (q (ReplayFast.packedGroup 6 0x383c22d8b8518262e72572cae508b62bb27a0cef313a52a3e2c781f6923b3bcca578615151d0b4e48e8b94851f0a6c7a082d3069a04742ef828ea0272e1422d8b7097532dec22d8ba89b4f1e74609879b0c22369c369500d8bca1b4c9e08611194128b647c89d321d628b2800c63b03ed2b56491898f1de6116c56a4ffd9322160c4c34ffb8c2628e27fac48f2bc93fbe2dc939a9fc7075c7e44acb92362b2c05a81cc991319e46e04b1f963e15f46444e219f1a388458e9363163e15ec59e495f96ae52ba4a5c95f18aa11644a54c3b8e1e115458e4bed984e30ea57dc45526c52b7656e8bed15f53c368008f0d03423fd2266c4cd295d19e604080b3017202ec95480690cf105860b08dc1017206727e3c0810cf311d403e8fc6899b391c33c44cb8c0a52bc3d18b210e9a133409a84cb11d13f865f7838918053f1e0f887cb2af93f0600486048717047c1c54bc19f6a2f044c3438b871607ca7dfc61723ed1d8e3b193189b3304749684d2f82b634ba04bc045012d327ea1a8c9e968f36645a34faf8b1602d411b82190a923ea61de81f29f4705c45384f9fa1ca42c4959819f265e44827cec0e108053e6e2d191e71c9d3e3e78282ea9c432c742c1857d26c6322258bcb17147532ce65983171921303e1888e208f5f179c3d745b5871216d2497c6150c22303a3c8c92f0f2213fa0c5c38d031647d25cbc797172d3e362f28d950bfe3e1656793810f3a29fa62fc2050406435a61dc5e5278236542fa8c9d12fe30ec63b946719dd09f62e6827c96532ca462f4f7f826a26c2643c009295d16de2db84930936321a7bcc5bb14e13dd64d68493135d3dbe4fd81351481317e64c858316a1311663c8c450712317a669c49b19a52e462c18a169287250c5c84f6d880208aa4a1c9431eda0d9c8a4494386da0d7c7b747ad927a1eb44a14f739e423dd48314cbba2ae45441b38f728a43148428f90d49237246c0f743119ef20c4465d4899913248ec41c431186220c5464b4f7986260c546414f77908a06dc43b497d8cf225f27bac36120c929c62f3941c930b183c538478f8f1e26127b8c93f129612a44a04f2ba2fa3cac8844f6788aa09f47b34f6b8972479a77dcf7722b63dd477d440d881a009248bc90b1666115c48b4f679de6257a569c46108ba2b4a36cd40107ba1b627b0d2e50c813d6e2c384f90a2d0d8e1b18ea69eab013419f4f4d89420f0a40dc81b1e8a147c7a64f35896256b4ab447f584720b440e387f497832f047ad8f35034a42725e0d0bf1782422a7a9c04b06813d268d9879486c746bc1b1481b8a42206a7a3c36121bd3cbe06180c91f553cb68448fb903aa42e2795c56b23013c2e00491409e0b02d40a14f0383ba52fa33dc67b26313bee8ad8f789deb44ec8698523228d09f6475846104f932369478c87092232323f7c7ef0ff53bae24c8495145d29fe53f8a109d5f26ac24a89ae9cf3276424a89dc9cab271c24989c49bef2654249899298e331c45124de78afe3bca283c6010f361e743b285069bcb171c20e41f5810201f40fa4dd1a42e3cfa6e4c57d295d29fe2bd8a7e9b5b162c91c4be98af62fa257dc57b15f518e631d86392aad369e24c8a2e84a3270c24a89c683870a6412881c3023a473a6d0c6111bd1366622c845f1445305660a8eaa9b2f2acc6098ac899ab47041c14937a7be335449b4d278b1602d411f8f9103dd25b62be896c9a47196ca4444178b06126c188841682ef1b040bb4cfba8b62702676c27b18a933662bd89aa95bb2fb457f4a15942a284a33bc5eb0ced059e0b38adc837b081c0de43b381860eca285c5b90a152ede4b58bb6997b13f467d496b89ee25aa56bc07715ad32de2058eea996b17ac9fb4cb18bd64c6a656c6111b31141e2f385069917014493e467180a219c2148c29124ad00b60168c8a92db125c4b6478586221e1264dc29b1f19323e1088f2a8a17186c28542d9820a0b62639c0cd1bcd12d61e684b498db037ca954005810a0012631c6152389316624d8f7e989b3cc42bc8c4393ea23c409a8a3a987b199ca444bd78b1622c25ddc01d0122012c5cb4ba5a2ce45e41b08f869723453c7b883612295253618a83131299257e22a846112bd2d6e87994ae962f12445184b0d946a125450d409783ca025a585c4a5178928562488a14959f28a424d8a1a956f0cb4a434ab18536162c56784b0953f168c9164a9b87fe203a545c6150c222a2a538c61119861144678426d961609b24abca2d0936287a491c9231321241e512849b142d240e65a93d491df2adc4c94861856e30423e4c0d103e51f16a1f95248e1f1c3c586857b162d1c3e2be858318851b2e2c887fc8b871d345b645c18be22e4228eca31092a285a20bc51d0b86105a2a4cacf03dd145633385b28597118422a895682970aec9f841179dba240a004c14b0012185c08b84090bde11d42c395630e1e056c16585ef0672143c61e42cb8012154423a897902964bc42ef84eb0bde002430b81170e1e196c2c385512ac61f142a489cf0c2210240ad85151a66179423a89070b8223bc54d8f3b0d960ad415d826502fe38242478af3174a0b2c2c985f516b63662387c587153d145620485ef08ea3d4428a464d804a370494f41178e1e002430b814b0bde2eec08b82b505762184135864d0a1e01345e78d23087a2f5c3e4464d90c2) (q (ReplayFast.packedGroup 6 0x5142fd892d1e6252bc13a8db4858309f400486050f461d341188d3300660b04118827d143615f42bb89ab290e0b3619c85510bde0004166891b282e41bc7c842c18af63cc45b68a3e84630b04118844d04fa2adcadd87cd0c4a0bb4a4342c19b6e09f2118c27d156e161c01980090bf636dca5a84f90c0a05143cd87a30e9a08c43a982c1000209d408b8aa1069636d4aa3811d08820a7c5f69067205e41ac20b939485831d4c6138b5717da40343088b6d19e108c613e94b509f2161c01980090582000408b93170f3246346db85fb04ea0d2c14f823107223bca166c0010bae161c19c891b01020bb2160c033001209f46db82c1059a2854166860f1de6132c59084a9163d0b363078eeb1de6132c590857b0b0612a459e42c198563bcc60e8aec85730a6415d8bbf293109f613e800105720d3415c827d25be0b3401985fb04ea2524160948705264a2220bc2c908de1c343ce86010bea32742bd8cfe859b09f400082b9059a0d36251935c859b00cc15c814525be09f4000858f022e17ec13a80fb00120b041499399053e044c23c8aa1201e41a43aa8ded0b2a3cc215cc27d00024b7c2c782b90aa21e2c78d81cd1f12246c03e8416857309f496f85fb006609d415c82c18002163c7c4807d26ee02c42e6834d05820b322e6c001022e0d2caa0933703dd0ae612682931b320ae47424417811e168a1c8c3910af6287c50c85950c950e4651f8a55149a191c51a42d3a8ae273a166c5ef069a011c4ed42c19a4e356a13ec27d001217ec5a39443082e2c7457982c128fe23a2160caf30af6160ca3f891484fb00241fd85e5072230ec485951104fa184416682c11a2654342df85f5053e3b4c1698931297a2fd21c8c39109ab17943028f85082f52bc309861114690e4658e870f0c0a1e6c57687390afa105c50d42cda93a467c2f286011f0a37a2160c5e50c0237a43ce8acf0b9a29fa0bdc0bd058100cea5b8033156e05ec16682d1055a0acc01980090b0e404c11e93b507210b360bd80330566161c334948725be0dd44bc837d1f8d05ee0198ab7296e0b34019817b0946197c30b85ef0b0e0ffca43880f0c720cc468b867882f70b340bd8985288600cc00490131c862de4266417b859a510c0bd93150aee31bc3498c8682f700cc004817b2376404c96f85511c86071c22084d482f70b34a218033001217bc2c394b520264b7c33585df1c8605ec3fa86e28c73161c31c466b8b0e19a431cd4b525be0dd41a5439181f62e3c3819010859b0fec019d4b7059a0a3c9cb8617006611342fd89490f9a0bb4704936d25324b2477d8a04859b2084147c28f047a0b32172c45b0c710b361668033089a0b94a5b95bb091e189463790f30f9a0b6c00482ed1c1203a41c88ad48c7311844b843918ac62b92176c33905d30c9c2af42e5859a127401982e3889a56ea147c28f0066113417195bb0c5a18ec37282ed0cd21b94add863b16210b8e6db828e85b72c8422d870e851f0b342c7829b03de00cc2fd8949051e163c14d954725be326caa080ab19990a3e335858f053607dc15682e7051e0baa166c033187600244a58ef31ece1efa019d4b7006608f41718033001217bc2c3824100e20b3430b82b507ca521ca5a8c8f0696345c7cd842925661f5a166c033048201c42c380090bde0b6c637817b091e02c416682e505d105ee0bd8b5a85d3002401982e30cd218e416d8c6f02f60e441748339064e189c2af888f102d0b6e33485870bde0b4416d9483293a02ac31e848f18de1b0c2f9895e8d8705ec6ca46399b6e0b8a0bdd20702f50b8e019823d05c5135607d910921623f6c81281d50e050e4644182e885c7521c51694b305c618e41c8800909a918e615a93972a420d2ca5a42e3945a00cc2fd898108f21a6c16d82e3094638ba0bdc17b15d913568799443099a24745798aed15ba21545ab439180663964a5694b31eb500cea5b8032846324b461393e1191900ce0198231177236dc2c7829b03ee1b9464d95df1eb508c601984d504620ad48dd83910f0d08c62f784d50d86161c37187eb1aa200245c7823089ab00cc36186392376135431d8787888256ea26ad1bb056a154430b85870bde1b8c3f5866905d6328c26a840901ae56742208bc08c73161c36185ef0dc600cc31c87868fd7340c0e44639801208c487987eb0c7203a4302879b240a05eca578b2f2622251a118c2310be624023f5c339191252d23c3c6690d862c44372d1cb0f0d1b8e3348619052e0ab47a482ea8d8736dc0194231a1e63abc5768de882f72bcc56e857d0b0654c4559414f855a5502019c7eb18de00cc2c7829b03de4b7c64d8f05039900ce2fd87eb18de11e496f81cb0586354407d80090a023ed438180071fee40148048033029e07ec06382310dca1b8c36192bb02f64bdc99a4bb9855a2e161268d988fd7161c5c2866b0bde145c2eb84f918de1fac14d81ef239a550427082ea8fd72e1441080fb0a2e13dc27c80091aa21004038804f004a1fac44c8817a782205a5c2c4011ab6390c516c821293a0c2c0048e2112ae2e142fa85ff0f361ce45164b859bda33045c28bb89c4317cc949879b0e72388248ec8ef1ffa24726d0cda1139d404e1ff8d5b290d33661859486970b475c9c885fe95db33644db40d981b207da572d01315ca2ea42c185f5165e179423e8de90f3a) (ReplayFast.packedGroup 6 0xeb41d74921a0ea0d9c791491d8a8a266a484c58b023e03640384907823a50c2480c05100aa3d8a47ec5ad2b8500ce544803291f743241e690ce8ec300243b048ef9eee235a43dc019003e46bc43d48e988ea020c040938711ad220e6e6933703e521e6a9e9521275121562c791de851b3b74a9e828c809f013c28b41e98c7607a469e4817a81e00940bf8bb68f931f242a446ed9c361bb490747f58bd613c465647eb8bd217ac5b947d78a22144c02689da809f013c6e04325864a0cdca9747cd8bd217ac5c947bf8532526a3d6c27b18351e1e0b9941e8eb3273c0b9875882e331fca0d817115d51d664e7817514d519d633a87588efb10f45e7475991f605cc4844755a6da32da387d2c30735053e0f981f702ae053a386c45721d51b8e2c086e28dcb357c0f946e382ea29c2361c163123519e63be8f4c8ceb05d447e4673810201f40f9466b803200841a08f7a8bc317844ed465d80464f6211dc1830475192e2c08fa28c733eec2928fd28c1b453c29290d88b9b179c2c08175232916f622a89548ac7504c4cb4507935e12444d84487862a2bea237c2cd02d2208a166c27d059a285c20bc417090e11bc2b182cd04fa3294283456380120b3413e8e1501d21832283c009147628c43098cab295d121e13e82cd139511be166827d1f25105e166827d120e272c47894bd14490e86000829c86970d2c8ef42cd87420b342378417090e256c49180092996192a26ac5e50e161c347f786d2882f0b3420b4487859a270a237c46f07420b346998a1e88df0e8416680090be6305450d43a1859a00241d094431386286c308857907d652bc4ad8563082a2aaa1d0c00908de0e8430e895710f23fd422684d4874311bc16683a12a1a287a1d0c2cd0012286c2bc83a107d511be166800908de187431c8b8088df3bcc20bc57914350e864ec89c3142218542b18415295d0b361668417057615fc237849907422cbc4ad89968743125424c857f0012197413491f5161a19cc300859309de0e846bd446f8476105c13e85fb0afe00242838313090e0c2c23782cd09370aec1268d990be20aec12684090f1a18b431d8b0e88df126c33a8b81059a105c15d857f0012141c4e786111bd217d4328846e882f0b342de841704a200248608495135e3bac2f8848f1879105e20b88ee8b7b00242de85cd001215fc2b1850701d20c2ca4e866a8b9b15fc7a045bd80121734004857f1de6256c283831715810b362bf85bd0cf21b0c24a8e791dd600241348b0d0c023aac27782cc8d8719e42de857f0012158c28380e906161a4c33546798cf2126e24a849b144119e62de8675801215fc4ad8507062e264a339cb0d06423aaa2dec009047609f44e78b5d0cea19e4128857f001217ec2f283eb1bd252bc18985bd090e34cc33986c3173a117c49046c39616468233ccb8107d60c5c4e246758afe09447a0466b8cd652ba339c5f5139919ae2268e088c97141ca578c4b0ac517362bf8b811de61734283c5e50a0e16ec2dc91a48c8f3e645c34641929a1eb2306c51d0ac7158c2dc85c522b914fe7758a148817102c6a344b18c2214fa097c12f247d04ce2c781328517484c14540ef825203ba1c8c23d156100b61b6802c869b04844b442db803219e211dc00904760b6c19ace43235e035440742db847609f419a82db1e3e2c8c637834d12462a2c1c890c1196229a21c8ce4714f50d365918f1f12b62cbc5ae834d1c8e2bc21a6c17109950cd611d827d05b631bc78f8999194a2c8c1a683350bca37a430f85bf0bea1bcca508b4a869b36842fa8bac85b7208411dc00904750b363cd8799061632d211dc23b05b60b3450f89a10afe256a16dc2db04770d34166823b04fa12c472181b30c82191c1c8857f0c1a2642323d3170f461d343cd86f7194a3bcc51d875913c228c422f8c53152519060e082ad23a6472c6af43919de60e44491460d9eba27621a6c2cd047631bc30686410c8e0d344c846478be623a4323845901da2f649f281731509191e5f18f5d15551906306823b059a390c63793770b164c5c3ce829b0bca15fc32088b1069a520c6cb867507122652320c57f0c73256c4778ef28c1b08ec1668c6f04fa18341a689988c1b4ac49d289e08b9b0c5c5cd42cd859a274a1a6c29b0b1608f42588e43116205749bb8f610ce50b36004823b059a1734597834c8b9b0a6c2c5823d0962390c9bb85cd11624d14339860d0c82067c4c445cd97020d366f389c2859b09f44e5423b84fa0d3411d82cd16520024860895b14dd132e2858f791bd10b364e9823b869a09f411d8009292a132c52f8b230599132ea4a89870afe5254166423b869a132c00493170f36183c11d44cb95ce15fc1668a5888df2e2418b8b94869b09f4525827d136611bc00493170f36183c2f28b911b6e0d32237c00904fa11ba11dc251047511be4838b911de5105e53b8b8087233bcc4ad8b2e869b329436942db84fa292a166c95b13450b066fa8e19034234fa15cd371216109f6a5b8032846309d48a0403380660b04226827d0462185c6998009156e1f34add82ed0c76123c70480e91e361a4c2b18de90bea2ea2019c2c1046215dc226827d1a6600cc2fd8ab72afe0b6c3e68001059a36c413a8f5b1c1207dc15c834b80862b2a160c2c104fa08c4699803300120d2ca658a15295d0d2e2f286051b4e)))) (q (q (ReplayFast.packedGroup 6 0x130c04180170252414c27288a703f2031c09590c5036b14c490840c7a19a01d41e98083036a031c85d8f171d62434c8628643096a04ba0dac3cd00aa4a9c9519579025f468c863412980ea0f3402a8037002e049406280c110e1040e01a8fff006201d41e68055098600dc0948103219a139482980c51e6e2f8443886bb039e07e4931852704ee06d41cd81c52171040e01a8fff01c600dc8d190c701f355e4a678836806b04bc01a846317ba04bc8638717219a03e479f836b0205118e09790c70e2e433401a84c3006e1a243738bdd01f23cfc1b58467025e00d45ee8e9b084f0fd41664103806e040a207c02f1d6904be097842d0ef104be09790c90e2e433490c8f3f06ca486479f95df1f72012c01b8edb0d121b9c213840f01fd109e38b90cd006a130c01b8462825f00d41fa8779084e46b402580351c0e3ccc3338e2f0c1604ba38bc38700691ab690c8f3e8d333b6c0618d0e8d1b0e7c1d2862fa6ee3ee20c2cf3f006e019476d81848c1711d486841859f7237649268df2806b00d407d41039db603f47dc4035806e005c0818185006a260c2019523219e52346ef92852afe3dc21dcd577219100d60c283b921960d6c86382f3081e00dc3c689351f7200d41d283190e2a1c5c92c868d2aee3b6c86483791e7d0ee60819482830b468c0c2837d1e7e040c00b8f3d219210ac866804b219600dc3058d9d1f71061608180171e7a432421590cd009600dc681928b219636747dc860b00da3cfa081c0171c0a381c0818185219a4c94194804b084e0ee419987fd24060004415806d1e7e43446f98698830b0e7c20780170856050c8638ddf1e7e0614829460b86ca0bd41e391831db5040e31784a1073e3814703810320a6182c866932524320ca479f92030b5e43446ec869986de0024554460b881e377c2158f3f218e06161d980c9005e00dc03086850dbe33dc0b24103980e128401b810308560eac86690cb030a433c08e90330906258449f845b0c16259a0c2c66919e9040e94c8f3f0c5e00dc7028e07218e16bc8688dd906da23fa01bc0170206414c0a18699006e3cfc8668105030a3ffa34cc10320a61a5e00b84e5028511a62d690ba806f34d4081905308d2137486790cd2432431c038837921a24324abc87210dbe4cc43488fff006e4222234c1032372414a1c3c46901f5059622190c8821b1ab4086410382ca3cfc69a81651e7e005c8668103070e3ffa038c01700e1059608390cd0886015c08390cd0882433c0808fff0192432408e903301f6103c21590c7250a00bc17880f726da010c7dc838f0d32432c1cf839a818307e4945401781c2035406d90bb1f723cfc0b280c11d7e005a1d9c36d21a10ebe1b390d0869f0dbc868426b86ca04f622490c881831a14962826b21a6036c79f80d51f7200a407090bb0182021c09e83b32112073c6c490b882cb036c79f805101aa3ee4014807501be414c07090bb016638147038107020243347ff84430882432447d90cf024a1a5c1a786830d0e496463983af17e20d2486290b9218e0bbc3be81650096009234bc0db1e7e037c8298107219a04047ff844324524a121a7c0c11d7e018a135c96f219a2b5406f9053024a03547dc80db1e7e0f4407090bb12de433413580510d2e164c951834f08864a121a7c443069e43224b7c0c101c2036c06a8fb901be414c13590c71e7e00a41b58eb512de1a1496290bb016a0ecc04390b9039e361a144c289217125be573868484d7038485d820101b63cfc02880d51f7200a403a80df20a603047028e07159643241e78acf219a0d9475a86830d0a31cc39692c5218a04948678ae5016609ac4b78dce95cf4b1485d8ae5827a4222567c0df20a62b3c56cc12515ab11048674acf959643241e780e12176036c79f805101aa3ee406f90530d2e1a1c567805f24523ffa567c0db1e7e038475f90ba9597110c22480db1e7e037c82990cd020e038485d820100a203547dc80750182433c26483d1024a21c255bcd851b0618f2559c00921810b9e0a782e69563154405f4aab9b22027a500ccfb14012a86000858f2b6a17bc19592e6890b3fe478981a120050cae2eb93cf0b1e144419583bb0c4e2a8403688c7016a12140f94aa187561552549c5e917692a2eaa8863c94ff1cfc6f2418b8cd215441f283e70316055c8e98d5f1c8529ee0768baf1c6529c606b80708e2700a40188f12871f0bcc1d2838f0e2602223e6c5e70f9929be30b843a94d317d45e6942894bf01e4682434f97e20d3c8998525218d2966ad08a59176251ac57a4a5995b22ec45a7464d8bde193224bc61f1aea37a223fc49701da114c23f8257a40a1ce412b466f8afa19ba12bc2570b9648da259c229096528b60049494942f00249db44b382de33842599530942b2f744a5467f93a2295c4f3867f13f5284663e8c1905422f7a502c17f02fa00923c7c27f0f1d26ce14e8d2b052926ae2c39410834b26ac0d28f7d034e3d120d2c1b1034a437a4d5d11b1eb206a485e499b82b635c2068c0d12881261663a8c7d0b2a31e24b8d2f109ee0e6a4b4c21f1f2a56724afc05500f60f1c9534957826a3eca4aacb2d28ee2e4a4a6c04d008e477a2cfc59f0a81132e00484ca928f00242f98de8924324841af836d1e4912c624a84b0926317a4a39492d82d2318a3afc5eb22e10ebe063875e875b) (ReplayFast.packedGroup 6 0x1c4865807b006e005c2248097017e433c0fc83c9001643140958d451e2e42ec6ec80cb1915002e01d83d521a211d4030800b20a601c400b822d1d123ac49408dd9154d018669a9219219a002c82980351ffe00dc8638415237227f4475403b8016414c01d84dd002e050401a84e509c23ffc6fe951723c60acc742403b8016414c00b81428017002c0928071219600d47ff80370076431c01c80a1019e03041ad837f06ee3cfc86480c900c21a1c4af40c1819e00ec8638071219600d47ff80c11f720e949a792c501f20592060c0cf0076040c86480c126f24a12081c443019d0306050800b024a01c486580c11092257a07cc0a100e2432c00583c9024a01ec02a80c12691033e03890cb0076431c00580351ffe433409c80e3090633f49a38e0c8143028401a8fff0076431c01c8071219600dc0678f3f01f2040c22190c9250a0b52081cf3f218e002c01a8fff006e4334264841506d625044fe893c81f300d47ff803b218e00e403890cb00160f2401b835b00c21a0c34492590dce2fc48648377219a132474040cf806a3ffc07c80e32066033c90840f9820642ec07c90b9040e16b486940f9820642ec0fc803b218e002c03890cb006a3ffc01b80810b5a434c2b490c901f243349bc8fb9074a43449a78d530b35040e00b81ff03f6080486290b921a6020411640cf80fe005c0fc80bf07b2434c10682070512431201dc03b24323cfc868809786de0d9c0b290cc807700ec819807f0d5a01c4865800b006a3ffc01b801700a200ac06480610d06496476181f9017e0f541dc403b801601c486580351ffe120c66f86ac8017433c03890cb00160f1c09e400b8016434c06790c5219e005c04b8103007620047d24103a19e015409e4097819a11a201dc00b21a6033c862812300e2432c03d872d0d7200dc09484688017033c862812315aa433403890cb00f600d47ff820d0016431c01d8fb90062031408186ad00a2025a081cad5219a433c081826b1e7d040e1ad800b218e005c44e4097a4663ad201dc00b2bbe431a005c0cf218a08340918ad5219a01c4865807b006a3ffc01b841502063cfc01d800b025e3ee404b81c500e2432c17980351ffe00e401b83190e361aac079412f874a2c0a01dc071219601ec56a90cd019e4314091820d02063cfc01a8fff0076025c7dc80c5074a57849a4409786b6485a01dc071219601ec56a90cd019e4314091820d02063cfc01a8fff082a0c2c867812f018a03347dc90bb0076079c86880970e2a49642cd90c906f21a7468590890a3210dc46a409780e2432c17980351ffe105401c89d5063214141cf8097211104be03890cb00f6048c10681031e7e0bcc01a8fff082a00e495387190d1a0c62081c05106d60324919840e819f2b5486690cf00e2432c01a8fff002e0f5c74490b90206431c01c841505e6033c79f805106d6032420786850d0e1b7c18c83a51f7201f45e190d314be04840da9032819f00d47ff8ad5219a040c8638415219e01c48658037002e04bc86980cf17863ee403f83a51606038c819412f806a3ffc08190c70072433c00b83d71d1242e456a80712196081c0978c0b00fe01f48198fb90f860e943ba41c5873e4dda097d0b9040e01c4865856b0b2600d47ff90cd218e10548688369025e43241bc8e4f086e3142097c59b0a3e1662081c6ad15aa43341a780c9006a3ffc01590cf002e0f5c7448ad5219a3ad434292c52bbe3ee40438f2d04424342063c76f18e61b82060c0c5019237447dc4071820604bc82980710182031a097c69700e1040e221807180e23ee400b957280e304e4038905302061aa409741038d7a0712038c0711e7e00dc866810321920d9476d86890dce1a1436f868324b200d47ff91a3218e105417892cd271611944ea83cf0a8629a2081c0711e7e43340818139823a40ca081c0c3006a3ffc16c81390206431a038c2ef06f201c2177d0c905de433401a8fff006e005c0358041218e38241ae42efa192433401a8fff006e0d6c8d190c721a2105417790cf2af21c94373800908c90bbe26e91b885ab57a403042218d5a00d47ff8031006e1a6476d8767073e1a0c34292592492088485d804d006a3ffc01b85ad21a60bd479990c91cc20bbc009935305a90bd6869850f2346432c17a90c90a7646b217ac2f51cc108860e7804d03a64d2c85c4139806a3ffc01880370d320e7c1ca410386b60f6c71c8035002e381470383ab060a266c20194b71c2a0cea060c3b104423ee49628075018a110c22090c900aa005c86788fb024a03049a440c7a1920f4c00b810302723cfc1bf95750806433c063862e8273432406483af0d061a2492c86bf002e0be486390d10b36434c56c813925150be61e98037002e0be41bd94c70806433c2619358875f032401a8fff0056432401b83af00c1040e86480351ffe00dc0818f3f0056032423186bd0d0e01848d1928488c743240818f3f019200d47ff802b206604841e98037002e04ec261840306b6018434381c4820740cc1e9801706fe55d420190cf020635047dc412f806a3ffc0718037219a20dc0974221806a3ffc1cf83b1269e3ee20e2c01725160f4c01a8fff0d66149c0e290bb2806084c6f841c58242005c945813921a607148ea90c8838b048403b8055079e082a09cc037042a088485d90c50253033409c40c787a6)) (q (ReplayFast.packedGroup 6 0x3edc7dd81a11dfd005e25d80b901820fd405a84a50156002404c8f6b0972005c10a8c1127960fec13e85870bde134c9528f812422135c4f4951f14aa04b463b84f1025a2dfc4c7866f163504b622a8eb8816b198c25d80b901323dac1fd85ef0b0e0fd41ee80c1002e134c95284b90156199c52794a713a216cc1f8812d14a613c40e2856f0ef647a405a8a8d1fc2153488340b58d6a05a405a41c593ce06dc4dc4099817212ec00b84b90b0e17bc33380990bae136c08e81c50b66304491083a0838b161c2f780990bae136c08e80b90182199c27c93ab0bbe100474a82950741026620083f50172030425d83fb01320f7400b84b90b0e17bc33385130456155426d81c50b663a5410341c58b0e144c6088206802f12e42c3866709ea35bc2d080170b65030620084b91b620fd42c385ef0cce134c0f340b987ea0f742c385ef003201f405983fb00da02e4000855509b502e61fa866309760fec05c87ef0032527400f807f1126060413e88d311b6226c46b885910fe17ac0e240b9816602041c88019003e06041478812815702ac2c983f507ba161c33385b3017201f400c801f0bde09aca5b80c109a64cb42d78001192909ae33183fb097602cc00c806d0042007c25283f50b0e17bc3338aab04d609f4996954d000246c2135c8d311b6165446b40ab84d602ac14486630bde0fbc20084d30b5e302c9c18db1053a0934aa542899ed609aa055c3f507ba302c055426b8b260852110d3170f36481412d825115e63bca10ac5870a29072e0e5921d1a3d079e0008a8b1d1215220dac49d091e2854a9c890a825b2f7c63c8b1916fa2aa4278866e8213161c1fa84e1282206d40f38109025a578a0f1c8af10ae225c437849518c504b62f786270b0e0b3c14f8663025a1fbc00084751132204c3f484d5059104262c384e10bde0fd4a0881b50c4e079c16781090802199c2d981e31d2906d62c385ef0cce46cc0da883d2abe16ca103c139023a26ca0f3c1e70b0e199c084820705be16cc1b185871a5609c40aa952110f632fa103c001053a0424333863b08020fbc2c385ef2912331c09c88a70f01079e33182dd04e9072e68f91ad0606145a0e2c59509e217dc2bd84b1242a32b414f82a103661e046014109a96e161c27284dd0a260424a4341b58bde161c33383f507de1384545418b817202ec2d5418593c62734a8a8a5082cb160c3644161943e270c4ec91ef13d9057e0b482cc827b14c43c0413982ae4eaa097c7c115b62d440b78bb2825329646ed402d8cea00b2088c40b155d040e09b954e81f317bc59b40ef80123aaa067c2bb049a4fc2060d23f2432155205ad4b704fa19944e889b9149e13c4337899e814317742878434812f0c04225406585421d82030c23d0b160a6c15a83e50aa2474c0c586e4805b2444492816f120900ae24f82cc802b018493f803b005653442f7835b0162002c01680a1002a00242a58a4f0a46033c04b8a7d01823ef477e8fc90d8a02d493380250d06009c02480651c22001c0768abe819f018401d802d002a152c5028157039647649cc40c180c200ac00a8009001614041ad80c11e9e1b14367871d0ab9030600a80090a020d6c34a40b5888e056a00ac0a100c2002c015835b1ed2025c00a8fcb00e243ea050c02b016200ec01685ef008a3704088921d030254bc0ad9529088e1e9c1c04015812e00ac7b48061007600b4005850106b6055c9a692891f9644c40148e6f1e064bb43418685222244fc93386df03fa063c00a831b073e25c204bc061005637640168cdb04e2084c4bc402d80c2002c015835b010201f423a8fcb1ed243ec01680718fca39ba016c02b00c249fc038800b010211d487d82031ed201f47e580c300fe40fc041913f00a653446ec85ad005a23a49c3844308921f448a0914508be03ba038c08308ea020441688d11bb216b49c3406180560d6c030851b06a62404038807f010201f404184751f963da487d913f227240fc0619591078e4a8c1379129024e3782038c06100760554944923e80c300ec91280b902aa4a24978803b244a02e40aa92271db205a4a6885df1b7601240bf8e112a423b741fd8551125630841f9828d21e648440308009099a22e456e4061a1e6529c47b8a2b148235744e8403b8056521ca5a94b7066200ec03081611be5018601d802b00c2099c3e5406180e2018401d94d1195e09f4a5b8a4f296a175c2ee802b0bde1c7c04b80b90176235c2d585950f65025ea5a8ab9290d01c6657827d29a2295c030c03b296a13e42c394b70056196c1ba8df300c21f2a034c08100fa11d446b889b116e1a7c2b6838911de441a030c5ad04ca48b201dd4b5290e0cc4657827d29a220bc6e040378f96057c01b803b1f0e06ac85a403b836206b479c4037a24a3d7c0d790a0806b0004547402b806a161c0154035807e00d46e0837d25e100d601f80b300d100b6ac08ef48057146428983311c3a02cc6e04017816a08543db400b801600ec00b8373218d005e005835b006a3ffc0308f3f0056005c3428184802f00d47ff8097219a105401b80611e7e01c486582f3001600ac1ad90d1005a422400b86df06320e7c1d294411f71025e00583770075002e0308f3f0016431c1d9803b0886002c86380351ffe00dc8668e09082a24f2005c03b235a0f548688475006a3ffc0308f3f0056) (q (ReplayFast.packedGroup 6 0x9d44418416842b093c91540ff849e0934000804d042903460688da30bbe249c2c58145047a03fa19ec0010812164404885390092477a18fc001081256dc31b894d1c124cac1a540d1849e0c7c01280d126da3852121c24f09f60092068c1450bb6000412186cb049e0934068858b1e0a3e440c3891a81ff093c12685db000210242f881931e0a1ed2068c31f0bb6000412186cb049a177c2c782ed0a2e034419e82e11e0a03fa19ec5df0b1e0c7c2ed82ed0a2e000412186cb01a208f4173431f9012176c00082430be212741a242438bb6000431588b10cd2051206ccc1914222df463481350cf901ae90b80d900d5068618f8aba82c319fc0048605295e05843cd857f240a09544e5417daa2a2f920a5c2cd028a09d405a800b20c6413479090671f5606841d28ab48243402c7f440b59ede23da03fc5ef064a2a72029c387139100de05a898e806b01fc03480530242196c2c3837901c2035401a817d04fa036c84686170bde16cc2c994b50bba177c358803705da052c332899e82fb185c026921d05da0cf201ac6170bde000401a8ed702fa56fc28787d7049a0f9a0a5c65b0c2e128c717814b05390486029908d0aa2090c090430989ee0c22121c19d244a3d6a090c06900a604841bc80e101b6161c30b85ef04864f5c222844125e2146477d84f71e76263c70480b484870ad4029812100d20de407080db04ca3764101c301131d051e32d85b28243014c846957f0cb601a42b3835909ee4bc207fcf9103e501fe0298c4080db383c5bd8c4f18ca1cdc6a540538aa201a403f801f01020064010807d010602cc23a8437073e201422e8243039e01b40a380ff23c63fc40038f1320463f9480380c91e620484389856b00a616748154053a3920674801901d00a60f1c1018384848711740598019003e161c2a8806900da46fc1219315033a3f1a08ac47508f2045222ec665056a10dc40284750cb601a430181159292045221bc0b32afe100c034d2e300d20ad413a801483c713d4a5d40698c0e1944916858707e601a444c80010b5a19ca034c60725c61a7c4488437111e020c0f18859125a01a20f1c88f112211d413e81691bd217d40f14437911e1a7c23a886f10ee21d443285f51861105e23a8083010201fc45c8867227d105693f82670029103e27685470c950ca6ad48329130102ae0d4855720aa147c82c4099813202ac77b81a91f6102ae0d780aa86830cec1a0804717f510360299592881703b49d843e58c220b721eec58b0cd208f475382e726622cfc05887fc87b74c444ef43d38eaa2e5a1e7ce4923090f2e3ab8dc287733a7c73943b38766237a0d1c3b9034641440d690568347068c0cf905e8773412c82481a7209d0ece7bf89a6875f0c5453d42798c3e1ebc3798278873b03b454943878d6a277a1c0c3130f5d082e4e780092631049e09283d1041504568a0807f0102020c823910904ce099487291552a3e054c0938381204a038c1ce81150e0a3cac359863f25d2062c28d92be87034504040910904ce099462f807f2a3e01f47ed932b21ca42c47cf86d51cd50df627686e286f355fc55843698b7e0d8e004860086bb15843a4435389421d547098333172d0d3e0b9825b0e4e29fc37843318bd62204631861f044a05a437d909503dd0c6e2bc894682a3054413e43198afe12646b14305932603b44c44301828a233c0dac92103690bce24a82f285f7117494d42f986d6103a17ac4fd18b50bce2bd8b2485df0d6c48b42df8c3213d42f7858f281e02e4126840c85bb179424b42d9802e281a16ac62d2a4e393a167c009262d0b262788cce856701bc484429588520cea147c57b23b50a26025948684d72f4c9389548846325ac40b422182be524210ac0471f11081e14d823d0f89079e31c8fde838b3b341b08eba836b41ec83b83611e4d06166fd827c827b0e7c20b41398c2652ba096c49f1dd9042612e9350818303041e483d122dd03068b583cb22ed005e3318016816b280442e401781820fd409c858707ea504406080b5002e0424333813d025a03ec8058f0e827b161c1fa94110182005c0848667027a04b407d900b1fd904f633383f5002e0fec060813d0b0e504447b81090202041c5068367025a03ec8108443203104f6084858707ea504409e9081016a3e0c06088f70202041c811838722f904f61fa80c10273294c51b83891439030605a801707ea04242c384c304fa002406081cf02fe04e413a8f6920da45140929439027a03dc808413d9f9600a4836810117c104e614d91d3047a50e40a740c187ea09f40b48009002e199c060950b284a193c34984010b4622640f185f50fde37a2096c49d1b3d03061fd83f504fa161c06084f5247e02e407b812c81830fec06085870cce0fd413e81391cb2005c08481b5027a09f40b481c5293a00240c285f50bfe1e6c90281e704423e3458e80ed15e5079e0f6825b13a5071600488e7030a237c47688f911ea15f423d413d87ea09f49958e1481830fd413e932b07ea09f41fd80c1247e04b670a921a81830fec2c3866707ea09f409c80b50012173c0b48017021206d40968e2f07de100414e811d027a1fbc06087dc825b18ec0968230836b002422684e9093a06d417d91ad089504b62c385ef09bd030644c8d77102502e6a998512816b0fec7b69219290d02ae0d18ef88133) (ReplayFast.packedGroup 6 0x1ccc4068d69002e200a0b1c7f900ee01ec6b2803d0fe5053e45d807700f620543fc84911bd61d0c3ed85eb0dae20343fc807b092201cc03c93ad0af6200c11887ec829703b43e34139841e325204dc3b10135045e03b807904ca40da088d2131b1903fe07684531b350366332881081a309dc26180b7136a27dc0308a50816f2acc00480b70b0250ac09c89c6816f092c058cab31391027e1578f0525b9025e2f8847912923a0a047c2fb29d611da035c3db139101360008bd680874d540fb404183ba55047c781cc807b1024068803d004611ac02085d7265610c2020c03d0be200940118041081224ea020d32b1575008e2f8840901a2009401e8023290a01040b3806f0b9d010632e8d2e804700f40b48025290a034400084090be2008c773815b0082010c6d1804d009200fc3c180451c1214e431b848f00d62ee4908823d029e064c8e98f0525a901ae22684eb2a9609d40a2829f08861104950808f293a3dcc2fe9367190e01aa047c0b51886313450b8752808710242f88023004a296c01e4041881203442f880231cce00f4012804109423d542048025007a008c06885f11cce0104250932b073618dc78a819b02b6061c00c8027008a536cab4849d028a521413a8e09094200f42998ac3088209bc08e8fc525aa56fc0218009068a2832021cf691f96451489f903f1e5e0e3a020c0230be200f4204815b004a1e0c0c34023807a0104047803d08121894012806f0162008cae282632b7a10d2011c03d081218940208025008601bc01185d70c46186400085411d9e56b46ab81f3086a0b5c15340438086023e2eb80b7045602c4133859e80874ee403782a68083189420483550082110c2174041881200f43128783004a0cfc8ea806f0776155201ec03d008211ac2049369007a01042358c07004a034400084090be218dc312849d085a3b9c021849b0386013c27f91a9012d013e8d48bc4808311ac603802501a2000420485f129f2068455d8aa30c6e189419781f50b8203fa01ec4090be200f40278041011e10d43128f5117723cd2047c041009e034420485f1011e066404f8f152ad1027e30c8f34811f013c0208025007a1024a82808f0a720eec212408f867e011c72140418b160094a42803d26ce3854020933d028a0b3464f8cdd016a085413a906320da14148264041809e034401e8e15290a10242f8808f0c4a12842148e67028a0b3459580b5008209d48348a0d20da0dbc790408f800207d402780d1290a10242f8808f03ee485c023809f0c424dd204fd4d50c79023e00080250be2023c90b82d701b2027c31e40d9809e009402380d1081217c43108e6707760cfa047c04f0be2023c00085ae811f15b42eb9345267d01ae3c986d7186e170c60f404f807a009406884090be201ac2c8933d196e013c77384ff02c60eec2b6404f807a0094a42804e80d70004068803d1c2a0094a4284090be2162c06c8435059a18940478ee701fe00741818d031e9201ac48d811d0f6a2d3405a81b4811f09ec0478a0681b300f4012948501a20364027c167009d03662f887911dcd023e16685a718f231144c286fe809f000420486230c4a173c21a804100d500f62c595990079010e06c834a807b2f7400081f5004a521408e80f70036010c01e936723be07dc96987bf169a4efc14f8265293a013c1668c9f0a7e02d43c9833d1831013e2508bba804b03440888ee7009e163c00081f509ee157c6d1802504ca13e4a428b8523be023c0a18358809f03440888ee7004a13dca428275235e2812012c01501a2044477384f709f210248cd858f290a00040dd849d094224a4121802505da281408b82b3009e010c1ee814a809f000406881111dce13e4204919b290a13dc0dd849d0942090c01282b3140a0bb42c78e090066110c027808f02863a9c50680b51ee5090e05980bb080506ee068840902223b9c2c7800102c210d405081f505d9058607b8049051104462eb8625124e21b4aac81bb0656163ca08410988da10249b440ff89fe34bc06cc01b0d85034ea0083df048503462ef80ff2b12034c07f824f049a0364068846b15760c7c07b40d981a603fc127824d08da0c7c07b8e0881a30344069c0ff049e093408840d181fe2f74068824f049a091400084090a7e1a4c0698169030e461c037831f0f06113431b862d04ba00241918109047a09d406c94af189a0cf2084c24f030e01140b4824d048a064c08482e703660582191c24f049a00041bc83e7047e064a12ec40901a6093c0c3878300de461c07f8bdd01a22834191834504ba0d668e9827481a7093407f824f0002102406984350b160d2a069c24d01fe2f741668a0d01a2093c000863723be07d490b832303be034c1a2839104e90d1619e8ea701690cf67b98d030ad10c8e31b80ff17ba093c12685db000210242f881931a061ed206cc5fd04f6281c47384cb01b1044619e80f7267903fe07f824f022201f401285db05da1974191824d0002349c04a4215940e30e46738c9728ce25da088c0ff0fe2093412782150222176c2c5835924060bb401a91af06890d66127824d00023e2407f81868223000420484a10b220444402918723bd085612780ff049a00042158f89042a384c65b91872a5d08562f885db000210a407f846d049e09347c482150c7a196c3348187068b09342ed800105da))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc1d3830f01b203c4338824904a9036607588e081a703cc07a80e50bd649cc0b2409d813a002a054c4432219027601881250a6e017c3429249258a4d3cae080c50d121afc09d8499001e029c2d68125018a017c34486bf0d0a4b149a7839f0d4e1a0c343808d013a02a41e683c901a644641ca911e81a7034c95e8443222d02a60018051081a378413390b6813b000c73e81cf0d62017c34292c5269e0e7c34486bf0d4e04940628683011a01440548209081a3b0c1e680d32232027488f40d39e32110c72d40a980be1a2435f86a71cfa023405e81cf015102f613390be81531ac41338dff1e31029613390bc801f021409280c500be1a2435f86a70d061bf40188537058639f40e780a51a72003c05e85ad1cca034c35180a881a7000c20683cd0886397205ec5ad0c2a183c71280b5840a0aaa007c6110c2a1b440e78e71027239140ea82051bf206fc00781531c3d029630988f3010a39f40e780a503ae074c05a80bd01a636240ab8da50d423aa2069c2651c5902f61328de2816b3a3c6ee8d891c5102960428125018a017c34486bf02761a14962934f093257040188537016a02942d68e8e816b0494062805f1cfa00c429b82c70e161b6c0428685258a5704341874f24ce0b0c05a86130c1e1b140ed877f015e12da05ac0a9016a099472940b5839e5112054ce010b5a387a042c003024a031402f86890d7e04ec34292c5269e1264ae092490d061d3c01885370d0e01441e881271d1a0834053860f0c2612da005c125018a017c34486bf027639f4018853700160212053c2c70e22220403a80f4814b39341e7400b839e017c34292c52b824d3c24c8227014a393472491850412081400586a321dd02960fc82c3039e3252042c003024a031402f86890d7e04ec34292c5269e0e7c3538683006239f40288c8b1d860f441e684a711e6021489b913d2286027617f884c810b110c89a839f039e0214221843d1cf644ec81e85ad257a20cc10d828a80ff0024805407b9e963df42928f8680f3151ca16407784ea03ec0a280b5024101d62f48bda80e73c146a6400d86d20952001c80d001a000c06c800902be03fa006c00301b200240068d690ef61e743a882cf0c0a4a54226830b264a01cc08b88a908b21f4a039c07b00f230849d6400d8006036403980b71082003406c800300e602dc42088c3001201d4302879b0e8e01dc03d8d65116501d606c8451001901ce06c80730f360b3c08b88d880e71d1c37b849f00060364004807700f6273c0a590c1108222cc61e8d650be22292006c03d1149000e406800301b20024006877b0f3a0b3c1b18605119a17d44038075089a0364a038351111a1154454400d81b2000c006880700ee01ec03c807300ea233444a82cf0af61e6c2b987470b8e0ff4456407581b2002403d807500f217bc27a94b70e1201fc30c824d0e1e441c7ec81e11b0d01fe06c800900f601e492d89ab220d01ce06c8003001a201c03b807b00e613ac2dd85c70b920d8c3cd92050dee1d1c03f8e99002e52dc6108169091a0954427407f829e01dc03d8079119a544c43588ad1aca41bc44f407381b2000c006880700f601e42b985750afa164c03988cd107601fc3cd82ce80ff04442c4814f00ee01ec03c86f70e8e0a0c4358299115a35946f5889f116222fa039c58900e613d4a5b923f022202e465e807e801b01ec03c93d11029000e0e1800d100e000c3cd923d0dee01ec03c88c9033213c415d83a30ae90036a8780030f361bdc0cc80732119000e06c83630bea201ca878003242201dc03d807500f23e9c9219038800748440ae80d301b20d8c2fa8807013a072473f800323aa4f9c2a04003839e003400180a700ee01ec56b9031206a077c0cb903b0d8e067c0bb409d81b20d8c2fa8807013a02a405280a700ee01ec05e82bf041e16a432b81a1206240ec81a819f0eee112482140d381b20d8c2fa880701a6066c0ab815d1f02496cad681e1017a484456b81a1a3aa47c42a0419b8cb603641b185f5100e185c03b807b00ea01e425f92111b1e3e9c81c81eb243a4ee2069c0d906c617d4403862d0502496c908863301b20d8c2fa88070c2e01cc03b807b00ea01e47d39039008a0ed4069870e822f03640048605089a01cc68995e52a1a4844015925f022d053e0cd80d9001206ec0a787e701fe0b3c0d088d88377053c3f380d9059e066c0e6885b03433c7c0d0419b81b2053c167800903361f9c4668f1f037507360b4817302ea03640a782cf0fce20c419a88188387005c01a419b829e036400b819b104e23746be80351061066e0e18017029e03642fd81cd08fa201ca71819b0f1e3f020e6c7e707fe01cc40741c3802e053c06c80730386201c84681cd03b222348c588c483b30b3c06c41cd81b20b3c41841c38bf617d423e91f911ba2b4c4c741bb8c0217d440341a1a852201a0cdc0d9059e053e0a787e68333214c6c9886a830f33cc166414f98de053a0b3c4c519a9027e72c8f03013e361a0b1c5ef055a161c14b86191e92474a0a7c7e10f361bdc0b3414b939e364c43940ffa63238dc6b440d981fe01d403c87d9029e1fcc3ed80d90faa05bc0ec86dd23d2052c12d40d981b21f9c07f87d904521f520a7d485102103fe408814f16261f6c0b187f90ffe1fcc07f87c682cf364c3ed414f829e1ffc0b1c1630e96) (ReplayFast.packedGroup 6 0x423400b8ba1165e17d40048c6080d302740348bfd17ca005c0f18be717fe17d4004869318623002034c3fb02be1ad437987a500d20c841b14069813a091c004930508be01a44b1409d801202745ac846f17c902760048615013a028e4558220813b2e0c2bf809d04d209446f4409d970615fc42880b7165e2bac6f4883507c5024e049809b87e6280a049c0930386060c16640938bf6023614c94990d3e093415d88351dba552a042c00900eb18043cd92050d6a2772038c29f031a552a031c0ed04ad017e1e483cd01f6017c80c8d7f0759017e1e683c900be12941cf91e307f216241f984790bda38ac1d683bd076e018c83c8fcf023a456411690430ca6038c0f684ad0699017e06f814309ca139c8b48ec5075900c601881d503ae388a018cdd303a6375a008c011006216b402f83c5011a0f341e48071088601d40e78085032a024c78c83cd07923c1c03840939ac238d40e98e5a810b086ca0681c680eb073c88680751b1206547f190a280eb44340e790f91066074404d90a280e32bf4221911700e201d40468443222e3b040e7843d010a43fc0e981d11f9e42a403e80452401021621e8443222e3b04358821b2b620a2c83c904322da06c407d87a9203101d604684431d82073c21e80751d82073c0e981d11f9e42a403e87a7289e3cec99e4071811a110c76081cf087a01c403ad0ff0d623c62038c01d1d82073c0e981d11f9e42a43d383091055017e02b83c9039e01d489e911f00e202147eb807d01aa0274116902122a6017c83f95b1220a074404990ae80bf0f2405180ad015e1ea4080805f208a1a0c34486fd0d7e484409f827709560aa204ec1cf010a1e5c7eb4085839e075c0e990af1b124412038c26717e500c625283d1079a0f24046806300620f148ea913b22e64ee41838f1880c7027456f40319dca110c768401180620044161808d07920f341e880af039e01c48bf914322e60bfc0318447014e409c054809b1fba002c04290828153023416182ff1c72111c0539027039e0b0c13390b3088e146c04690e7029a0644933868300be420c06f82610292466c331918100122962053c0831dca073cad98f3b014e3f72031c3d100e20f248bf82c3039e018cad98fdd2656029e85981d703aa448c09c910a80c701c41e883c922fe0b0c0e7902700c6026c7ee800b2106029606f83fb0291018e1e8807101460d6c1e6917306e6458c01780630d161c048c090b30a0a00242ae4071879a1294038809d88860302038c3cd07a2073c2218071032a3f52038c3d1079a110c76882c325ae41f4041808d039e002c80f80711d36108c90e8f3a80e3073c85681d703aa447409c9102806316b41e483cd094a01c404e8afd0152073c0188383071900c60188443106500c604182c325ae035411684430062419204ed13723aa44f204dc045013501c62d6808d07920f140388075223e02748828081043602fc06f907f058a09948a9409d9daa0b0c0e781d303a23f5c857807d01aa513c11683bf22a60b1483f87b10f75002e080800a810b037c0a04075879a0f248ea81cf22d2446403a8fd103ae074c8558d89220101d60e7819480e316b400882c307920f3496b8075088601c40e786b120b641e482e81d3257a0ec47d640718886073c3588085257a0eac1d88265006243c488a8fc3014a01c41b6911a810b445c132803080eb01d4221808d05864b5c1e68dbf1e3100c61628031229901d6221826507920f3403a9117058a453203ac08d04ca0f340188e5b1e3100c616281cf006206547e64031839e075c0e990a71b1243f2009c51b0012156a008c2c3079a073c11480110b5a004c8879121035202f2009c08d00ae110c8868e5b087a25a40d24011879a0f44007912308864472007c3cd07a20f14aa6800f03524ebc873844321c1003e8c0844322f1002e0628031024a39f402f86850d124b1492486bf269e570409d8499001e002c00983c90f0a034c0ea80108027000c005835b00ea003c0428125018a017c34486bf0276130c34292c5269e12641cf95c1249239f4018853705861a0c0e78e8d03f2089c053840d01e6444c7ce83d5228e0d9c89d4011801e017c34292c52b82049406286890d7e04ec9a784991cfa00c429b800b24921a0c37e8051015e12ac1e484a70f0a23cc07a828501b20aac053400b8006003c0428125018a017c34486bf02761a14962934f09321a9cae0868b0e021b0492486831cfa00c429b8687001603c407a80130022039c07285e912623b8c6698731074a05e405a80a703a6089c2b88c8b079a12ac933818f013902d609292670dfa014469c91951bc20f3425580b5036e1b1404ec09d01fe50842ae852e81ff16ec2fa855d0a5902762ac84f3295e17e48ce400b824a031402f86890d7e04ec0058075001e021434292c5269e1264ae092490dbe1a0c37e8e7d006214dc161868700a217ac366872f01b2029c07f809d03aa08146f08c6309560aaa04ec5eb0b9a46540b6809c81ff12640e7929d1d8607e410480f3992a099c861409d813a004c075831c813b000c04e80f281b3000c2f586cd0e5e05948f480c50062075c11380d304aa3b0c0758249074e0276187866c80eb000c0078125018a017c34486bf02761a14962934f0932570492486831cfa00c429b8051013a075c1138ec301a601d449887850de6)) (q (ReplayFast.packedGroup 6 0x7944418a671b82478c0039029202a4074aca8ff1018a1c4c02f812527d902e605780030cc202d41f491f10136175c2c785b30266143c0f48fa91c5d02d600b80af0bae5214251858f000238aa057ce3d290a480c2f780af06563c62057c58f2b12198490c85ef07c2480c7138609054e3c6204cc5eb002e277c28184e2806b005c2fd80350076005c00185e5007a011a01dc649000600f44e889e7000624bc00b8c210082163c01d803514ad011e61090f3001a09f43cd8169240a1b4c16986b513ca15ec4ec403b93f600861508001066100560e18017002a13d4ab284c0802b00f42c780030002503c00a8519129a477c01d83bb111100560e18001002a000ca0780410b1e05fc4348047004201f405788832a95011e434817f002a503c2c7804706ea18843264047802e01040e180150006552c0bd84c0802b00040e1801701a201040238275002a010400b8275007a02f403b89491e15011e2c785df017256242ed80170cc252941f086092a5e0c9412f950505aa08fca914003849a000c14c80170082503c0e1881f0c32163c16f828d07ae33d46d88c851c9e38ac13a811302c225146ec88dd131e2b4c2208a8280071864a07858f0bde0a4c12687d709ee2814a0782990bde163c126861905261f5c27a828d09ee13ac2ee8017007a30840e18041039e00ec28c830b029608fc11b80f9024e009c0238337009615b409c81b30bd20534a049537029236c42268e3d04ca02d40a78c290132054c1ec87b30006042c09a8b6a8007005c4738003162a25444bf897b0af61e220a9c12313922f84085c0ed21d612143a086af021606a40d78ff2829f005c4c788dd02a6057c2d6814e82bf27245688aad0af60e720a9c70d1311053e39e87390e661d5c6e18a9515322a4454b90dd0c8615ec2b740b58076005c0a780b51e1a37b41ec80031975053e46e88cf060a3faa0a6c03b1a3d052e2c7851903ee011c6e040038a9a000c09d41418b2a019204ac5492b5a006c04a8042808346bc08981632ad2503c11e86690536005c0a08041026505062c7829b047a07cc33480170bde081c1958cc4827f34d468d4087801203d2014c6131a0d000e2d68c951f3a43740f3807b039e0f1409580510052030c043868f01be000c10690ec827714843064139824e05fc13e8a2b053218645d380170945049e1498dc1049a0a4c30c85ef281e276a090c5eb1549045e8fd85cb1ba903fe64a85b281f31a74463851881a7436c7a38f4a8163127c19580f8811b00343cd80090bca1b4c7798ffa809f301c11d400d811a013c069800c811b0fec006404f801a005c004860506c617d42dc85bb2a160fec699827b07ea0b2c23085b70c820e5c4ff400d801218141b185f5001a013c78f8035147a117c12583630bea16fc00486050bf625f44bd8973007a3d94489404f8012181498b804f05ca239c22f8c6a809f02c4004860506c617d498b804f024100360048605089a0d8c2dc93170bca0234058803d01fe0d440a88169022e116c4e48b491926309c0068164822f02341b185f50012181498b8117024333bc22f897e822f0024302844d011a02c407f815102d20d4401e83630b724c5c2f28415188e2dfca02800d02ca2c6a07fc0b1007a002430283630bea4c5c07f845b022e013c5a980b719f1045e50380b7163503fe67480b71691034605d84c081630024302931704fd0236004860506c617d42a88035011a0344511845504f602c4460897881a300d42a880090c0a0d8c2fa931708a2116c67680b1114625e2058c59d0ca209bca78408d806a185c0048605089a102401e80ff011a116c068827a811b00f401a861706c60024302844d081203fc04685f50b7e27240588b4119c6194414f8d25159902c632d8617016e2d0c32882bb053a061a046c0350c2e0024302844d262e0234204803d01fe045c61980b1160d045e22d87ad01a3301c166408d806a002430283630bea4c5c2fd8b05016e2af404680011b5a20d45e480d1186904466d5956881ff17c40ad94f723e610ca006d1e90f3a003207ac2dd0b721714967400380061032063c003018d03ce00181b881e3000c92a40e780064f72072c0031d79038e00186a481bf000c39640d980064a9a069c2cf1f8236dc4a540bd807a11e205ac8e7028a3e8461440af8f9e0672056c2652a7d027604e8665015a553447e409d8cca02b431f80690a0202bc2a2809d16ce2bac0c18171017a29d204ec0ad02e218fc03480af0a8a0fdc05a876d0de609542e5865923d6113431f866500d247943318c21013a45ec51040c18cb2185c2f683b8815f0fdc5d080af0cca02b42808c2d167605d40c18ac7017b08a484f40af8c7e01a41fb80ae816b4c6466b8b3d27262b22056c7fb015902be2a98545158d02b605693d30b16024a056c663007a185c00084a3174d02a622b83ae80d328e403480a6813b02744e740a79406534451b409d999630bc654847f12c9024e32d85a50125026ea078587276a56b4049c2370b6501a650180690136002404983f3059a14fc0b4809d014e214445a889907c9029e54d8068813b46bc089409b8126002451882b501362e14030409b816e141c5758a630f0e2cf2049c01707f609ea034c093013601a45ba827b17aa30fc13e801702d2315c24c8c630af63172034c09d00d221445c18b9f16ba) (q (ReplayFast.packedGroup 6 0x30c6ac40f5805a06a40d38d2081c3148c52740df805a17b46bc8105001223da06ec1930305034e2f785f106e61e7a02bc057017a0712068c36f06d63aea062ceb306da3b8205ec0bd26ae34c205ec35f06ce34b2057c72901c500b605785d5018a02f413882e1005a18cc2e886290bda17c493c853d06ae110c22484e9022a479a05ec0af05a202f2062c267017b3a2c00481190bde17b40c18128815f17542f680af04260844aa540af82323252055c5ef0be209b405b890c805b17bc2f88119005a020403e8475230e02bc6fa8e411ad601840ea818b1086211c41f85951ddd00b60168d35005a02ac2ea85ed0ba61dcc22583d71816479caa540b994b235ca016c0ab005a17b408c827501c2175474a8270805b04642f785d50bda09040c1802d004e203c52c808110c623bc6e9402d8bda17bc08c8183047217c401688f714b234546ed8ecb1b520404a2a402d823217bc0c180091bea04642f785f1025e02e4016825328d900b600481190bde00b422c823b0bda17c477083f507e611e205cc1190bde00b42f889550be600240c180ab058217bc53c939f158902be08c85ef0bda11d48c3959f1be902ae76c80af001202aa057c1190bde17b452c82671bb502ae1338e8a813702ac331809a815702aca42809a815702ac511809b139202bc5038c211c1e480c473844d01da319c2bc8116815702bc503827b1c1e02ac5bf8c5518f6239c2bc8d4a815702bc610809b015631242548665140e27bc3f5809b1c1e480c62888e7089a15e4a6640ab815e281c610809b1c1e02f40558c1724063174473844d0af202e205ec0bd013638f4901827311ce11340768fa10dd902f60578a070fd630845ba80c51c1e034425486d3017903462bc89ce818b026c3328b60817b1d5c78e88e6817304d42f384e2815f001c04d40ad8c3a01e40b990e88157199404dca0d013602ac16c85e51c1e00343cd88850da502ae4e08a0d015a02ac50340ad802e026e0578c21007a02b450380af18422834006879b240a27042d389a91c2603a404d825a815f283405785e51c1e00343cd86d3141615f44d440af941a02b450385e51c1e000c006879b240a1b4c505857b015e09f45e884cf16e102be02080af016b02f41a840af93822834030800d0f36481450789d70d6a05a4a5b89eb02822822056ca0d0bca383c006879d015a221436440ad941a2704055ca77131d026e0b7898e8133026c04c91b70a0211cc13d85531339026e0308a528133273c9908f3101f605147f8406180c20264610809b0c220224a1789ce8137018404c8501001a1e6c9028c210bca1b4c2bc8903139e26740b992ff04aa279412282bb1b3102660e18061144a28ec4e592b12ad9024e2f286d30113186c3088087139d01ee7ba8e55218231c2030c3f500c101b672a8b5d0da501860368e55059a05a40308009001a1e6ca868af300e501b6a8682cd02d201ec03686f30f4a003203dc2cd02d2018400b8009164603d2039c5e50da603d45ae406d97021ad473c4061804e005c0308dad0d3e0e82030c551097a35b202cc30511b9013e2be94a1139d00ce2c68f01094200cc19983d2804f070c02c803d009e009a02cc059111618fc013835b00d2184c2f28c21001a01843cd805f92061b4a02dc41300a501661fd8026808b2dbc1a04027804e0a6c2c58dad047a55a404983d9006e01148e982b727a610041668f8b28750116013858b01260a6c6d68110806f197c1588290804f00248dd8821004e00dc022863b088201641718c2480b3060c15c4045a3760ad432f807305d500de4438027a72e3c7c00f8019031216b416d401d93ca15f44d24015939e15f44d1400f801230843818dc92645001e4348665002a00dc33080170b0e438caa68e3d23d605642398945003a099c02f8d1f013237047ce8337040619842c3801523d611cc00e81c3006e438c71e8159128a5534133805f1a3e02646e080171f3a2edc022846d1d360e7c2d880ff03f20994013844d01ba17ec280805b11ce01b486e808900f6003c003805100b2037a03dc81b00f50226092812b027641ca003c0590d1e1dc400380ab12b9001e0808089000d016e3308587002a47ac239801d038600dc8718e3d02b22514aa6826700be347c04c8dc1002e3e745db804508da3a6c19b839f0b6203fc0fc8265089a03744a181b50246026c028805b015a43742a6800f174a034c0f380df0a4a1a3c9a7901c815b005cac3409b836a561c2a6807a813300dc00a90e30b0e19848f58473128a00740ac93270bde54a202fc5ef09ea14f4056843a806f19848f5866107c202bc247863b0c4a00542c381590cc234d422681c30b660f642c980170bde199471e805f076e128404d8511028a03eca4e81cb0bba13ac6428969006e06d41808f3108320ecc42e866f0afa026449b40af8b0e005400e86611a6a070c2d983d91c7a199402f809b031602bc28c85111b8201149dc83c2815f062c2f783ab066e48346e08f18813700542c381590bde4a44a5b84f50f4e0eac19b81810aaa10ec17a405f802a161c02f9291296e11b490d405f8386161c33085b307b2005c68185aa803b007490e956312d6222200ad485015e175c9018661000634d404d844d281e163c27a837509ee010400b81cf028a02d41cf94d11a3e005405c85ad0c9e03ec550800102fe) (ReplayFast.packedGroup 6 0x9445c1857f011901463328a37008a02c41668169004e28e42f98084808b28bc01fc9c70986199451b8027147200fc0468c210a7e00f4a118507008a28b458b404b8c3a183c18d93f4808b199451b8027147217cc004807502d200cc166403f8c3a199451b80271472183c51a831b0afa28c402089ae806328c44ad8562805f03b4510402d813a001c5184013980a326498c8ca08023018415d922d20de00f435880ce801700bc00586310c6a00442f78183007e35240ab838a8023004c005837f006208d47708031002200b42f685f1008a398c6f781ad157e29f407688f6808b08d4018c5f101f618c40168635006207dc00885ef0bda02e2018c11f0015004e008800b005a17bc31a85ed0be218c4037921703ee402c00980b88023002c018801100120dfc7704011801629c400840318062002c794844d0016174c92340318016004434880d70b2600b431a8631094a20040f780311d2213740554031805a18d4318800b00221a4406b880103de17c4022804b10be00c2025c0611232116459a4045808a002c008804b26623602025c00b00a20042022c00b00221a4406b8801094a012c022805189b20dfc028404b8b2608d47484045805a18d431881ef0be2018411a8e631bde38ec0e88919166a03b457b40118012011400884a50be201842c993cb0be207b2022c009002618cc31a86290c622ada008c00b0ba600441bf9246802717c407d4011802217c404d85bd00164a642f685f108f23b8403f8d808023002c31986291a6a13a2005c0130022002c01686290c6216cc1eb83fb2711004e318802d00220fec31485b300164bf4008802d07fe004c2f78a9f230e3f1a017c02d0c5218c42d94013805a18c431485b300220ffc005821f002602049774013801600441ff821f0b26129401686350c6203740f7801308ea4bba009cdf50bde17b42f88a5900c24f2c09740118022011401783f500250046008809b009600ba022c0450021012e1b7804a808b17c42f68948805f03e4008c0111a6e00bc04d80bd0bde17c40088055008a12240168d211a2a06b469f40558bde17c41dd833a808b17c42f7833b073e00442448d09005a348431a86311a2a07dc04581fd03f634643518d1c8023002c2248010805f10fc00540118022004e04d85ef0be20cec02b4011801617b42f880111d8a135c23c401187ea17b42f8809b06ce11e4770400b8ba600bc225802f0022015400583f5013617bc2f8833b0025002e02a8011013600bc005801381a20312005c097005e004c0088055005a18cc2f786350be218c419d83bb05ee0e7c3358f5316de0114033834301a6359c6c0808b001607e46368dc4812f00bc008809b00aa00b4731836f1cd900be00885ef0bda17c401787690675019e0d881ab1be900be008802f00a901462f685f108f100be22180570135004e008809b00aa17bc2f685f100263b7c221847901c23b22009c011013601541b78ee88023025c02a802d00260dec0088e691d6e3ba40658d4303621a2c941802d1cd2099475081ff0ede08cc6e382c325ad0046016837b06ee11341fd83ff06b609940088e571cb6394417883cd06924a8c01780c9028636ba017c05104ce0392008c051019600441e6802f1d763a945f8812b03fe02ba017c3cd036200bc7498bf10236350a017c3cd019604ac0ff80f28023032c0288ead1d9a3a5c6a1812b03fe1a1c117801101b1004e2e9844b005a0dcc1fd83ff012e015413280131cd23adc7748ea1019606c40ff8d430d164a0c119876f058605246e3401380aa0ffc1fd802d0c6218a42d980670ca6004c0a18db8802701541ff83fb005a18c431485b300ce0d6c09580a5005e004c7318ee1019606c40ff95830022039a009c3fb07fe004c0a18dca80270154017802d0c6218a42d983f307f60ffc1ad8475002636bcad88e5f01be388c6ff8b3f01ea030c4124013805e04ac06581b103fe350c073868b0e02004c2f785ed0be21e3c10b84ab19661572052c373005a576c72b8dbd08ea56c472f81491c62382c161839280cf0dcc1ad802d01920294aed8e571d6611d40d88107045a019c749958d0d150296016884b1cc63b840d884751a8608b4345958d1d39025e02a802d0c5218c47258e87014a36cc04b83ff018e3a0c06683731cee16cc74582f908ea06c4345822d25061dbc73a40cd8ba6112a063c3ff005a392c02886290c620ddc2d98e8b1cf611d40d883cd045a031c73a409780aa17bc2f8809b019a025c1fa833b1cee0d842218e7a812f17b404b40cd814a18cc31485ed09d2025a052c055019a4b5c74180a501360d941b7804b1cf5033606683fb005a1e545aa40cd805a2d542f785ed0be2026c04b83f509ca0cec0668e8281c30d841fa833b1d6d03361b58e7680ab34ec0168d210c5217b42f8863101f234dc2218d3100aa0f3407e847906b60ffc1f6837b0b6634fc696847517e208b43948d2903fe04ac07180cd1a224b5c6d58223043e00240708d1881fb17bc2f883fb07ea026c19d80bd817a34fa07cc02d1a4218d42f685f10c6208d468680fd1d3634240fb8d1503ae1d7417783fb01350396016812b01ca03640ff8dfe81bb00b42f786350c62055406e4031805a00c46ac8d4f03a23552069c09b0be216f49dd404b8c6618d4314863101360344069804b046a2ada061c02d0196)))) (q (q (ReplayFast.packedGroup 6 0x11443ef802c808b0044009802b009a00e401a80590bf601140198011002600ac0268039006a016402280470fc608c2023c011001a1e6c902931103da00ac0088013009a00e401a800d0f36481435a8169195e026c2de8059008a52d42ef84eb296e05ac0e787a10e621e6400485fb0be619dc02389f913ee4f8c038852a808f00343cd920526223b1c7cb86f900ca47bc2408e0d073206f2022c00d0f36481400e95310d6a26dc0b494b7134e26ec0a089b4806b00343cd92050bca00d456e8af3008a011a01cc04d0056004c00880590006012401c8aed0afa160c50d40398006187400687a50e221e8c3a68799231a1e6c39c920500120fcc04d802d08aa2bec907830b00720c3491f801501d601442be804f13f2202c52a8a3f0492040c5d58cc905460a940784051936e26ec4d8947b136901260098003009a014402489ad0afa28a2028c24d0026000c30c804d001a1e6c902827d15e62c740b4825b01d23b9c27c80a10c76241a026c02b0026013413e81690a7e0034049879a809b00440468013005600343cd92050f3a17946108e13009203a40358029005900ce60380b48057005c0094027936e273ca9889e48027017c0098011149600244818ef30a3a0fd458b40138022004c02f8a4a8027004c02f8a468027009c015842702d200441fa8009262e1e6c3b2805f0a3a004c039402b804e199c00493170f3a017c0428051091e00ac0168169006650cc043402780be28ec00493170f3246343ce805f004e01344f08299049a00b41ae9308809b4c5c3cd920500be272c988803d2561009e004805f162e3bca009c00900be191c009951517d23022008c1c300c2185c00883f5059a01340c1401183860044013800d0f364814030803d00b5009e030803d001a1e742f2802d0052070c03080271646128404b4059815e070c4d080af00da000c02c406d805a02c403680b70172116c04d8c07132502e65c5806c816f01b42f9860f001226744b68986816301b42618923130e26442c180091de5016602f899913120164006879b240a262c022c6b502d2011202cc0b11312262c05b85f300b2493a05bc061134102c6036845f11b901b603680af80be2662022c04504f901b600b899680bf02c40368009001a1e6c3b280b702d24c6402f8c810012142c006879b00be17942bf8823015d01b603680b780be0b32036c16900be0024006879b00da0c5c3b2931904164c4c076895280db1d9498c88a1139d017e02f85e5001200343cd873907e6026c0368619053202dc058806100f616f40168487017215e451440b99c2e330c36940b780be00f402f806d091e0214610406d816200343cd920500da02dc35a81730e720fcc04d802d090e0184560800d0f3601b405b920501721ad40b986930636267205cc06d001a1e6c90280b70d6a05cc0588df6816f017c01e800d0f361ce41f9809b005a121c349806117ee2fe42bc8959128d02c601e805e80db01b44e78579001a1e74058802c80db273c2bc805f093e0214006879b0bca00f403640b18bca00a44e4405f801a1e6c90287650012140402f82cd164605a4284820a80bf0fd40168613001a1e6c28085e5016e141c02f40af97021b4a055c35f06ce3d0c0d38f56812f004414e8096814f17ac3d540918036024442a40a5800e060a051c471236d027631b90008017002c537409780163efa045c00b1a4502160058c3c80ff002c2cb407b801622f203ac00b1b9d01be005959c80d3002c0ad4067801618f202ac00b0bc5012e2f388ca807f002c2ee85e0806717945c38647182500c62c09274805b00b40188a36805f0c5404d402d805a0b340b48033001200bc4708823129d00b61fa802c805f00bc019c03f005900be4e38033001200bc04d804b180e028a025c00b006600bc0348a2d135e00b42618321144252f45ec848f187a2562019c0a7005f00c401684c3138e28dc190846123f21e6c39c8033005e288492885cb08360c5401fc017146100ce6db802c8063480c238802d938e00c40258031000e28c44ca8173005a28e4307803300aa1d7a019ca2f006623b409a8031132a001c518802d1472183c01f814501d200bc6c5809b0aa6017418c8f27142634d41944057a9a2026a016c02d0061012ea428c20806700fc4f84031807e27c45178a3700962e8c006879b0062161c4ee800302ce070ca4e80330da628d42be89ae8093000c2c383528067308429f83331c2619e402480328063012c4ee89c70022015c30e803080af5274006879b17461b4c51880558af228d2025c9c7009605a402a404b8096015635a86f30f4a003451b404b946e04f41668a870a02011465794b700123084030809b001a28e422d8cc90f4a0a8420884c70a9e463c38887f714660b1c09881370b2a08042c280e2808b00240a895cd151100fe01f8a2f002e019c02a89c7008a199451b8027147217cc004804b011a01ec5ee830b01de015c59c40678016019c30c82971179019e4e380450cca28dc006879b240a009c51c85f3059a05a412a8085048a0a5c72c8157120d01564e380450cca28dc0138a39002e015202bc00d0f36481451682fd17f9015659e8a2d19a10146005812c808b31bc3328a37004e28e4004805500a201141668169104605f2028c05500a228c2022c3f5008901560228041173e0fd43328a37004e) (q (ReplayFast.packedGroup 6 0x25e404d803d004501260009234803f070c01680430032005c32d804900b2007c33291eb089a015c0258a2500be0194076806109a2277a032c8e311ba2444259893880c3470c23f8247178d017e604897510fa3392025cc210c26017c3ac804b14d623745688a970b020482025cc210c2601940308aff1796012c4994061848e1ad4377872300c22cc48e1891480c316049c9806112f501964ef8ceb09162d1202fcc2100be05cc03289df1446091c0158259121d01962bc861300c2471447140618c2604844f7840b2981017e2bc8c210c26237402f8247005629848e18a6480bf277c0908a8080af196c8f5844d002e19943e68c21005a184c00c89c90a6a273c470806100be015a030ca7915de51845b4405f8c260184203805f0a8a5142030c9ef15d2012c539401f80b2007a023c065008e00ac0304059847e00046d68378809300f4589801f8012006400b800f018a023400f941e8073003c0048049007200ac039401f818e007c004404380860aec126811d1e11010e15e8019002e196c34f897927a6026c44580670b16070c045806b2a4a16cc06a80db0b26207404e81b302d2010c02c80c7001e00242a2876280b305a4247809b0032005c32d91eb281610fc14a80588087022c2c5865b002e549406a809d02d220740d98299008616cc2c980db091e070c04d80190c2e00dc14380c100ea016603b943300b2272c3fa8a4480b301643b1406b8cb612bc2d688fd006e1952033c0670d3e4f4c00b897901360064035800711fa01b403bca1b147e291c52689f9011e23d2036c0071646005c04d80190c2201b45228a19251e4aac277838080db001c00b809b014a1f2c4cc892326e21514a0f406b802e1a7c4bc809b27a60064063800f038602240048545018a507a033c0170d3e4f4c4bc865b01b6168ca91864e80b3247405581a4805705d435a86ef0dd21ccc37a824704d5008e05c85450045007e2a380588033194415a865b0b3a01ac41480190b1616ca00cc02b003e00640c48475017602cc041807d010201ac0338017080607c441c804924064b5c1bd83b3144d00ae0358651030601b471e80c500ee25e415e821d043256ac848800f004a06dc015407780da026c71e80c50012060c06590a480db0fdc13a406b80d6534411280670ca20a7c00b8077111e01cc043800f0bd618442bd82b5230a01b2035c06b00ef194460592a080d7019c00b824280cf162400b865b0c2e0fdc033801500021ff403b40678ca20ad432d85890ca2019c109859d01fd019e2c4859d028d017e249917a802f0fd40518055014600b400783890146003c00b800907f6542c3c5809b00be031c2c985450cf5017e007809b0a021e2ca858d33005a164c063854500be0fd405a8b7700c205d4032405f8136542c0638545005a34cc25d8d130a02162c000803700fe484436c80b5067638fa020c389005900de01e82990b16010403581ef044a017c01b829f001e000c05e806680d705a402f800f0006002402a8c590021017e1f9809b006e017a033c0150c224d9c04491850069010601b80410136017e016808d001e1844001803d00124d9c2bc86c90e76014c00494e1002101061f9800f00060024277857926ce06cc01b8089001e380c016838900a900de14c80851f5e093475140158b160a6c00a91af047a55a41fa943b07de10049d04023a52a1dac39a873f05e601aca70805e802b008c01b809b0082002414d86690b16032423c894905661a6c033809f01f63c4402e8015002602a418a8169202e390c1e0833a8047008c01bc3f32ad202fc14d91af047a162c1f683ff10c2474c3e48095038200dc1f840bf87fe55a42d091af07da02fa065c55300b100260048a4880ef002403b403b801200ea064c00911ed031e0048a4e818b002452c40c380122d7a05ec009193d02e60048c0e816f002434040b580120c42058c009123d02be00487b881430024375409f8012402a04bc0091a01024e00494a6811b0024a2e40898012329a043c009113501ce004885880e30024409406d801221fa035c009190501960048b2680c300245c6405f8012324202cc009133d01560048a1c80a700245204051801226e2027c009173101360048b3280930024422404780122fba022c009160100e60048876806b00244fd40338012279a015c0091519009e0048a56804b0024536401d8012274200ac00914f9004e0048abe80230024515400f8012294a006c619049a0152004c0090026003c00684f5030a00948df923f2432173c176400d805a00343cc918d0056004402c801500a20074006879b240a1e742f280270afa00a4029816f139100766378032802b00cc0208012801f00cc009800d0f3648140158c210022016400a801d02de022412d8041184200d41f9809b0b7a003a00ec015002600cc020800d0f3246343d087310f3648140158c21002200242fd803507e626dc3088039003a1ad41238169296e26ec4da85f309e219142ca92b70a52129420283472a6d00e6009801100660104334800d0f324634015809f296e0144016401d8bca007436940358cd20104006879b240a179413e8169013e1ad48798add0da500560198013008200343cd802b184200442f28bbd002a1b4a019c011007201144e989bd0bf60044009802b009a00e401a80451392005401989c5137e) (ReplayFast.packedGroup 5 0x3dc03486250869005e0068017001a0ce491f80c7007a368c00d84090f061d6c00fce09094200b400280931586003c02a80530082308a00bc339290d0036006862d23ca0034250803d0142002400e805100aa05d40168613091e1d7c02280e9002d00360068109003a00f49b38051000a006400484090b0205d4a728046801b1024a74843500124d9c18580050092160400c801f001a13ac00e81750a1a1c8c9ce8026803f006400e80050162007a024d4e9007a014200bc30b1576005a023c0970d91004e027804d02de004a022c5e704f1010e1b8809a807f017404d403b8aa6026a01cc36d013500c6227809a805705fc04840298bb200fa012c4950b69008e01d80bc803f53ec0044019803236dc0464019815e0fd404640178626026a005c6b50065001600b8043005a008c0038665000a273c00c80990015006632d80170032010c0168023000e1994002803d23d6113423689cf0096002e02f8cb8800b196c01191eb0cca001c00f85510032005c002800b244a0514621813f1331002e0118665002e051400280250cb6008c30491eb0cca001c00f85510032005c30b8c431332068c037887904be1774960800b1fce4ac46c58421036a026a012c0230cca001c00f80172b0a009462181a3133100962a880190c2e01bc32d80230c1247ac131843927ad001627785790bce010c011865b23d6007c2a88017000a162c2d985931a6a009401481b302ba496c65687cb0ac500a600b89c90086008c33289df048e196c8f5801f0b164b5c69a802d0c26154400c802916ca05a49128c631a36158a014d587119e151c0568d62804b196c2bc85e7004647ac2268665005a184c00c8017092200a427187512b0e106403c88ce800b15e42f380430cb6008c3328007003e00b43098019002e060c16d8025006200ac4e488e10922255c0028c4116c500c63098031092227245328b43048e02b2018c5e70c3e1b24379875100b600c44ab8ae314ba01e4584403191c2237403c8912804b010c0118007030615e432d91eb089a19940168613002e277c4718491004a2be40908ae0804b010c00c801f05b63104016801713be12443098005150a103c5f54005805a184c2f385790f561c1c36b873509de007c1cf8389051e1b6400283a8804700b430980430032005c32d80c7001e070c00493670af2008c01c802513be0114248837d0062029c2a285cb0e0e026c1f980470592530c8d040258cb6003c0e18009004600e401585790032031c2b28024807300b400b89c90922008c02180c30cb6070c01c800f00124eb41c48c41008d008e00f8049038600240078019018e00b42a8801727a6))) (q (ReplayFast.packedGroup 4 0x9e20f87390795003e007800b00260034610803b139e0fac01789c4804b00ec017803f252a1cac021401180760042011c0130f2900260048c428003480c0004021801227ca00fc00913dd0076004898c803700244fa40198012239200ac00913f1004e3318000800f001c0004011805e0d3a007c001000e272a005d4d1000100263328000800703b4031810c8003000400a8012800300d40098005002202c400e858b003200040198021004d000600f8023000200242bc800e8003003c00f8001003a000c2bb801b0f7a4814005816903ea2eda00dc01f000600cc00f8015000a000ca07896b000200ac1958027006a0a84038952f0052466c60680c68023004401640178076358a008c03d004e004400d8019000600240078579002e043c30c829900f6179c04b87ab0e8a3bc4029401b806e093452181b3002e043c0018009001e01542bc8024802f00dc9694013803a005c00d8019000a025c009801f801e15f402840138bd6003436b91fb0ebe1cfc2e581690026336420e401b8032031400d80b70ebd006e0028096802f027c006c00d000e003401e801700360cb41998327130236dc9438243003e0e6c2aa401f85d2003200dc00d0b0e102401e800d002e006c5ee851709ea031c020801f002e03da020c409002e03dc21a401b8302) (q (ReplayFast.packedGroup 2 0x40098a3b1842008c00a800f144a00a495888f101f600240018ff10072009a000c013001a00140078c21000228a46618579002e264a000c00f002226740178001089a15e435b802c80230034610803b00221e1c99040158016004c010801b001a007c01880150032009400e4029889a0002007c00f1311) (ReplayFast.packedGroup 0 0x58007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36202 : (runProg 6 (evenMask 217) (s36202,get4 s36202 0) p36202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h109 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s36202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4096 u14 14) u78 78),Z7098,(R u1 Z3 1)⟩,⟨(R u7 Z1139 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5562 u109 109) u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6407,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4465,(R Z7477 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1470 u30 30),(R Z5102 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2308,(R Z5713 u117 117),Z2308,Z2308⟩,⟨Z3341,(R Z6548 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z557,(R (R Z4758 u76 76) u84 84),Z7669,Z557⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5871 u117 117),Z2560,Z2560⟩,⟨Z3609,Z6732,Z3609,Z3609⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4899 u76 76) u117 117),(R Z7851 u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5363 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u62 Z2790 62),Z6154,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3820,Z6870,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4140 u84 84),Z7159,(R u65 Z30 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5013 u14 14) u78 78) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z5609 u109 109),Z2164,Z2164⟩,⟨(R u126 Z3195 126),Z6448,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4568,Z7521,(R u7 Z305 7)⟩,⟨Z1557,(R Z5131 u84 84),Z1557,Z1557⟩,⟨(R u126 Z2391 126),(R Z5749 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z6590,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z7728 u116 116),(R u7 Z707 7)⟩,⟨Z1741,Z5261,Z1741,Z1741⟩,⟨Z2620,Z5986,Z2620,Z2620⟩,⟨Z3644,(R Z6783 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z973,(R (R (R Z4920 u14 14) u78 78) u84 84),Z973,Z973⟩,⟨Z1929,(R (R Z5392 u90 90) u109 109),Z1929,Z1929⟩,⟨(R u120 Z2858 120),Z6284,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3862,Z6898,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u117 117),(R Z7375 u116 116),(R u65 Z65 65)⟩,⟨(R u120 Z1228 120),(R (R Z5040 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5657,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨Z3229,(R Z6486 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z334,Z4656,(R Z7586 u116 116),Z334⟩,⟨(R Z1603 u79 79),(R Z5156 u84 84),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2451 u79 79) u109 109),Z5782,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3489,Z6630,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z4842 u76 76),(R (R Z7764 u28 28) u116 116),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨(R Z2665 u123 123),(R Z6024 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3715,Z6809,Z3715,Z3715⟩⟩,⟨⟨Z1051,(R (R (R Z4940 u14 14) u78 78) u90 90),Z1051,Z1051⟩,⟨Z1968,Z5510,Z1968,Z1968⟩,⟨(R u57 Z2942 57),Z6324,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3886,(R Z6980 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z163,Z4372,(R Z7444 u28 28),Z163⟩,⟨(R u91 (R u75 Z1370 75) 91),(R Z5063 u84 84),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨Z2262,(R Z5686 u109 109),Z2262,Z2262⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6512,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),Z7617,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1649,(R Z5194 u90 90),Z1649,Z1649⟩,⟨(R u104 Z2495 104),(R Z5837 u109 109),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3545,(R Z6694 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4876 u76 76) u109 109),(R Z7813 u116 116),(R u65 Z853 65)⟩,⟨Z1822,(R Z5340 u90 90),Z1822,Z1822⟩,⟨Z2722,Z6074,Z2722,Z2722⟩,⟨Z3765,(R Z6839 u28 28),Z3765,Z3765⟩⟩,⟨⟨Z1108,(R (R Z4973 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5531,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6366,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4067 u14 14) u78 78),Z7055,(R (R Z4067 u14 14) u78 78),(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4104 u14 14) u78 78),Z7124,(R u1 Z7 1)⟩,⟨(R u7 Z1146 7),(R (R Z4997 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5573 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3119 u116 116) u123 123),Z6416,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R Z269 u14 14),Z4488,(R Z7491 u28 28),(R Z269 u14 14)⟩,⟨Z1487,(R Z5110 u84 84),Z1487,Z1487⟩,⟨Z2318,(R (R Z5728 u109 109) u117 117),Z2318,Z2318⟩,⟨Z3355,(R Z6560 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z4768 u76 76) u90 90),(R Z7683 u116 116),(R (R Z569 u11 11) u28 28)⟩,⟨Z1706,Z5242,Z1706,Z1706⟩,⟨Z2582,Z5954,Z2582,Z2582⟩,⟨Z3614,Z6737,Z3614,Z3614⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,(R Z5368 u90 90),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6236,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3825,Z6885,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4168 u84 84),(R Z7170 u116 116),(R u1 Z36 1)⟩,⟨Z1193,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1193,Z1193⟩,⟨Z2173,Z5615,Z2173,Z2173⟩,⟨(R u126 Z3200 126),(R Z6455 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4587,Z7546,(R u7 Z310 7)⟩,⟨Z1577,(R Z5136 u84 84),Z1577,Z1577⟩,⟨Z2404,(R (R Z5764 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3415,Z6599,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z7739 u28 28) u116 116),(R u7 Z720 7)⟩,⟨Z1749,Z5267,Z1749,Z1749⟩,⟨Z2634,Z5994,Z2634,Z2634⟩,⟨Z3651,Z6793,Z3651,Z3651⟩⟩,⟨⟨Z980,(R (R Z4925 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1948 u40 40),(R Z5398 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2869,Z6294,Z2869,Z2869⟩,⟨Z3868,Z6926,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4260 u90 90),Z7398,(R u65 Z69 65)⟩,⟨(R u57 Z1244 57),(R (R Z5045 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5664 u109 109),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R Z3234 u64 64),(R Z6493 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4679 u117 117),(R Z7590 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z5818 u109 109),Z2461,Z2461⟩,⟨Z3501,Z6642,Z3501,Z3501⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4847 u76 76),Z7769,(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1787 u43 43),Z5297,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,Z6040,Z2674,Z2674⟩,⟨Z3737,Z6815,Z3737,Z3737⟩⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z4945 u14 14) u78 78) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z5516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6340,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z6994 u28 28),(R (R (R Z3976 u14 14) u76 76) u78 78),(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4396,(R Z7449 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u91 Z1378 91),(R Z5068 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u107 Z2269 107),Z5691,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6522,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z440,(R (R (R Z4740 u14 14) u76 76) u78 78),(R Z7630 u116 116),Z440⟩,⟨Z1655,(R Z5198 u90 90),Z1655,Z1655⟩,⟨Z2503,Z5842,Z2503,Z2503⟩,⟨Z3563,(R Z6702 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z864,(R (R Z4882 u76 76) u109 109),Z7819,Z864⟩,⟨Z1832,(R Z5346 u90 90),Z1832,Z1832⟩,⟨Z2731,Z6092,Z2731,Z2731⟩,⟨Z3780,(R (R Z6846 u28 28) u116 116),Z3780,Z3780⟩⟩,⟨⟨Z1119,(R (R Z4978 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5536,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6374,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4072 u14 14) u78 78),(R Z7072 u28 28),(R (R Z4072 u14 14) u78 78),(R (R Z4072 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4115 u14 14) u78 78),(R (R Z7135 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),(R (R Z5002 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,(R Z5583 u117 117),Z2140,Z2140⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6424,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z292,(R Z4524 u109 109),(R Z7502 u28 28),Z292⟩,⟨Z1497,(R Z5116 u84 84),Z1497,Z1497⟩,⟨(R u62 Z2351 62),Z5736,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z6568 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4778 u76 76),(R (R Z7695 u28 28) u116 116),Z615⟩,⟨Z1723,(R Z5250 u109 109),Z1723,Z1723⟩,⟨(R Z2607 u116 116),Z5970,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3619,Z6744,Z3619,Z3619⟩⟩,⟨⟨Z940,(R (R (R Z4910 u14 14) u78 78) u84 84),Z940,Z940⟩,⟨Z1895,(R Z5375 u90 90),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6248,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z6889,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4187 u84 84),Z7314,(R u1 Z40 1)⟩,⟨(R Z1206 u56 56),(R (R (R Z5030 u14 14) u78 78) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2185,(R Z5631 u109 109),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z6462,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4633 u109 109) u117 117),(R Z7562 u116 116),(R u7 Z317 7)⟩,⟨Z1583,(R Z5143 u84 84),Z1583,Z1583⟩,⟨(R Z2423 u43 43),Z5769,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z6608,Z3443,Z3443⟩⟩,⟨⟨Z768,(R Z4821 u76 76),(R (R Z7746 u28 28) u116 116),Z768⟩,⟨Z1754,(R Z5273 u117 117),Z1754,Z1754⟩,⟨Z2651,Z6002,Z2651,Z2651⟩,⟨Z3665,Z6797,Z3665,Z3665⟩⟩,⟨⟨Z989,(R (R Z4930 u14 14) u78 78),Z989,Z989⟩,⟨(R u104 Z1954 104),(R Z5406 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6308,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3876,Z6946,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4284 u90 90) u109 109),Z7412,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5050 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z5668 u117 117),Z2254,Z2254⟩,⟨(R Z3259 u123 123),Z6498,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4696 u117 117),(R (R Z7595 u28 28) u116 116),(R u71 Z362 71)⟩,⟨Z1637,(R (R Z5174 u84 84) u117 117),Z1637,Z1637⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z5824 u109 109) u117 117),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3517,Z6650,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z821 1),(R Z4854 u76 76),Z7781,(R u1 Z821 1)⟩,⟨(R Z1791 u43 43),Z5302,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2681,Z6048,Z2681,Z2681⟩,⟨Z3754,Z6823,Z3754,Z3754⟩⟩,⟨⟨Z1077,(R (R (R Z4950 u14 14) u78 78) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5521,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6352,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7018,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4405 u117 117),Z7457,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5076 u84 84) u90 90),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2274 107),Z5696,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z6531,Z3319,Z3319⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4745 u14 14) u76 76) u78 78),Z7636,(R Z461 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5203 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z5849 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z6712 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z877,(R Z4888 u76 76),(R Z7828 u116 116),Z877⟩,⟨(R Z1844 u40 40),(R Z5352 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2743,Z6108,Z2743,Z2743⟩,⟨Z3793,(R Z6854 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z1125,(R (R (R Z4983 u14 14) u78 78) u109 109),Z1125,Z1125⟩,⟨(R u104 Z2067 104),(R Z5543 u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6390,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4081 u14 14) u78 78),(R Z7080 u116 116),(R (R Z4081 u14 14) u78 78),(R (R Z4081 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4123 u84 84),Z7152,(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),(R (R Z5007 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z5596,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6442 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4540 u117 117),(R Z7512 u28 28),(R Z297 u78 78)⟩,⟨(R u126 Z1535 126),(R Z5126 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2362 62),Z5742,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z6576,Z3380,Z3380⟩⟩,⟨⟨(R Z623 u14 14),(R Z4783 u76 76),Z7714,(R Z623 u14 14)⟩,⟨Z1734,Z5256,Z1734,Z1734⟩,⟨(R Z2612 u116 116),Z5978,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3635,Z6767,Z3635,Z3635⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5380 u90 90),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2848 u56 56),Z6264,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z6893,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4212,Z7337,(R u1 Z44 1)⟩,⟨(R u120 Z1217 120),(R (R (R Z5035 u14 14) u78 78) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2216 107),Z5641,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3208 126),Z6472,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4645 u109 109),(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨(R u91 Z1590 91),(R Z5150 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u107 Z2432 107),(R Z5775 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,Z6620,Z3469,Z3469⟩⟩,⟨⟨(R Z779 u14 14),(R Z4832 u76 76),(R (R Z7752 u28 28) u116 116),(R Z779 u14 14)⟩,⟨Z1758,(R Z5286 u109 109),Z1758,Z1758⟩,⟨(R (R Z2660 u116 116) u123 123),Z6016,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3708,Z6805,Z3708,Z3708⟩⟩,⟨⟨Z1034,(R (R Z4935 u14 14) u78 78),Z1034,Z1034⟩,⟨(R u104 Z1962 104),(R Z5411 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2938 57),Z6314,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,(R Z6961 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,(R Z4308 u90 90),Z7422,Z158⟩,⟨(R Z1312 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2258,(R Z5681 u109 109),Z2258,Z2258⟩,⟨(R u126 Z3291 126),Z6504,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4719 u117 117),(R Z7603 u116 116),(R u71 Z366 71)⟩,⟨Z1642,(R Z5181 u84 84),Z1642,Z1642⟩,⟨Z2487,(R Z5830 u109 109),Z2487,Z2487⟩,⟨Z3524,Z6664,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z845 65),(R Z4863 u76 76),Z7797,(R u65 Z845 65)⟩,⟨(R Z1814 u67 67),(R (R Z5332 u90 90) u109 109),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2689 u56 56),Z6058,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3760,Z6832,Z3760,Z3760⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z4968 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5526,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2959 121),Z6360,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4055 u14 14) u78 78),(R Z7025 u116 116),(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4420,Z7468,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1459,(R (R Z5082 u84 84) u90 90),Z1459,Z1459⟩,⟨(R Z2294 u76 76),(R Z5703 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3326,(R Z6540 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z7645 u28 28),(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R u65 Z1692 65),Z5222,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z5856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3593,Z6718,Z3593,Z3593⟩⟩,⟨⟨Z888,(R Z4893 u76 76),(R Z7832 u116 116),Z888⟩,⟨(R u104 Z1851 104),(R Z5357 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u62 Z2777 62),Z6126,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,(R Z6861 u116 116),Z3803,Z3803⟩⟩,⟨⟨Z1129,(R (R (R Z4987 u14 14) u78 78) u117 117),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5550,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R Z3043 u27 27) u43 43),Z6399,(R (R Z3043 u27 27) u43 43),(R (R Z3043 u27 27) u43 43)⟩,⟨(R (R (R Z4091 u14 14) u78 78) u109 109),(R Z7093 u116 116),(R (R (R Z4091 u14 14) u78 78) u109 109),(R (R (R Z4091 u14 14) u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4099 u14 14) u78 78),(R Z7105 u116 116),(R u1 Z4 1)⟩,⟨(R u7 Z1141 7),(R (R (R Z4994 u14 14) u78 78) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),(R Z5564 u109 109),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6408,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4468,Z7485,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1471 u30 30),(R Z5103 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,Z5715,Z2310,Z2310⟩,⟨Z3351,(R Z6554 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R Z4761 u76 76) u84 84),Z7672,Z559⟩,⟨(R u65 Z1701 65),Z5234,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z5890,Z2573,Z2573⟩,⟨Z3610,Z6733,Z3610,Z3610⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4900 u76 76) u117 117),(R Z7852 u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5365 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6162 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3822,(R Z6872 u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u84 84),(R Z7161 u116 116),(R u65 Z33 65)⟩,⟨Z1177,(R (R Z5014 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2166,Z5610,Z2166,Z2166⟩,⟨(R u126 Z3197 126),Z6450,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4572,(R Z7524 u28 28),(R u7 Z306 7)⟩,⟨Z1562,(R Z5132 u84 84),Z1562,Z1562⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z5761 u109 109),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3388,Z6592,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4792 u76 76) u90 90),Z7729,(R u7 Z713 7)⟩,⟨Z1743,Z5262,Z1743,Z1743⟩,⟨Z2623,Z5988,Z2623,Z2623⟩,⟨Z3645,Z6785,Z3645,Z3645⟩⟩,⟨⟨Z974,(R (R (R Z4921 u14 14) u78 78) u90 90),Z974,Z974⟩,⟨Z1930,(R (R Z5395 u90 90) u109 109),Z1930,Z1930⟩,⟨(R u120 Z2859 120),(R Z6288 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3863,(R Z6899 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),Z7377,(R u65 Z66 65)⟩,⟨(R Z1229 u84 84),(R (R Z5041 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z5659 u117 117),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3231,(R Z6488 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R Z4659 u117 117),Z7587,(R u7 Z335 7)⟩,⟨Z1606,(R (R Z5165 u84 84) u109 109),Z1606,Z1606⟩,⟨Z2454,(R Z5785 u117 117),Z2454,Z2454⟩,⟨Z3491,Z6632,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z4843 u76 76),(R Z7765 u28 28),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1763,Z5293,Z1763,Z1763⟩,⟨Z2668,Z6028,Z2668,Z2668⟩,⟨Z3729,Z6810,Z3729,Z3729⟩⟩,⟨⟨Z1054,(R (R (R Z4941 u14 14) u78 78) u90 90),Z1054,Z1054⟩,⟨Z1975,(R Z5513 u109 109),Z1975,Z1975⟩,⟨(R u57 Z2943 57),Z6328,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z3898 u14 14) u78 78),Z6985,(R (R Z3898 u14 14) u78 78),(R (R Z3898 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z164,Z4376,(R Z7445 u28 28),Z164⟩,⟨(R u91 Z1372 91),(R (R Z5065 u84 84) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2264 u43 43),Z5687,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3302 126),Z6518,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4737 u14 14) u76 76) u78 78),Z7619,(R u1 Z392 1)⟩,⟨Z1650,(R Z5195 u90 90),Z1650,Z1650⟩,⟨(R u104 Z2497 104),Z5838,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3546,(R Z6696 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4877 u76 76) u109 109),Z7814,(R u65 Z854 65)⟩,⟨Z1826,(R Z5341 u90 90),Z1826,Z1826⟩,⟨Z2723,Z6076,Z2723,Z2723⟩,⟨Z3775,(R Z6841 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z1113,(R (R Z4974 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z5532,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6367,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R (R Z4068 u14 14) u78 78),Z7064,(R (R Z4068 u14 14) u78 78),(R (R Z4068 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4105 u14 14) u78 78) u117 117),(R Z7126 u116 116),(R u1 Z9 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5577 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u123 123),Z6418,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z270,Z4508,Z7497,Z270⟩,⟨Z1490,(R (R Z5111 u84 84) u117 117),Z1490,Z1490⟩,⟨Z2319,(R Z5731 u109 109),Z2319,Z2319⟩,⟨Z3357,(R (R Z6562 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4772 u76 76),Z7684,(R (R Z570 u11 11) u28 28)⟩,⟨Z1712,Z5245,Z1712,Z1712⟩,⟨Z2584,Z5956,Z2584,Z2584⟩,⟨Z3615,(R Z6738 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4907 u14 14) u78 78) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,(R (R Z5369 u90 90) u117 117),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6240,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3830,Z6886,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4171 u84 84),(R Z7172 u116 116),(R u1 Z37 1)⟩,⟨Z1199,(R (R Z5019 u14 14) u78 78),Z1199,Z1199⟩,⟨Z2177,Z5616,Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R Z6456 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4624 u109 109),Z7548,(R u7 Z314 7)⟩,⟨(R Z1579 u27 27),(R Z5138 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2409,(R Z5766 u109 109),Z2409,Z2409⟩,⟨Z3417,Z6600,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4797 u76 76) u90 90),(R Z7742 u28 28),(R u7 Z725 7)⟩,⟨Z1750,Z5270,Z1750,Z1750⟩,⟨Z2635,Z5996,Z2635,Z2635⟩,⟨Z3658,Z6794,Z3658,Z3658⟩⟩,⟨⟨Z982,(R (R Z4926 u14 14) u78 78),Z982,Z982⟩,⟨(R u104 Z1951 104),(R Z5401 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2877 u117 117),Z6300,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3873,(R Z6936 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4264 u90 90),Z7400,(R u65 Z70 65)⟩,⟨(R u57 Z1245 57),(R (R Z5046 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2236 107) u123 123),Z5665,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨(R Z3235 u64 64),(R Z6494 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R Z7591 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5171 u84 84) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z5819 u109 109) u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3503,Z6644,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z4848 u76 76),(R Z7774 u116 116),Z811⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨Z2675,Z6042,Z2675,Z2675⟩,⟨Z3738,(R Z6816 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z1074 u117 117),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5517 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6342 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3996 u76 76),(R (R Z6999 u28 28) u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4399,(R Z7450 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5069 u84 84) u117 117),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨(R u107 Z2270 107),Z5692,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3306 126),Z6524,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z450,(R (R (R Z4741 u14 14) u76 76) u78 78),Z7631,Z450⟩,⟨Z1656,(R (R Z5200 u90 90) u109 109),Z1656,Z1656⟩,⟨Z2507,(R Z5843 u117 117),Z2507,Z2507⟩,⟨Z3564,(R Z6704 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z866,(R Z4883 u76 76),Z7820,Z866⟩,⟨Z1833,(R Z5347 u90 90),Z1833,Z1833⟩,⟨Z2735,(R Z6094 u116 116),Z2735,Z2735⟩,⟨Z3782,(R Z6847 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z1121,(R (R Z4979 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u104 Z2061 104),Z5537,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6376,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4076 u14 14) u78 78),Z7073,(R (R Z4076 u14 14) u78 78),(R (R Z4076 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4116 u14 14) u78 78),Z7141,(R u1 Z16 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5004 u14 14) u78 78) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2149,Z5586,Z2149,Z2149⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6428,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4528,Z7506,(R Z294 u78 78)⟩,⟨Z1498,(R (R Z5119 u84 84) u109 109),Z1498,Z1498⟩,⟨(R u62 Z2354 62),Z5737,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z6570,Z3375,Z3375⟩⟩,⟨⟨Z618,(R Z4779 u76 76),(R Z7696 u28 28),Z618⟩,⟨Z1724,Z5252,Z1724,Z1724⟩,⟨(R Z2608 u116 116),Z5972,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3620,(R Z6746 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1897,(R Z5376 u90 90),Z1897,Z1897⟩,⟨Z2825,Z6252,Z2825,Z2825⟩,⟨Z3840,Z6890,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4188 u84 84),(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R Z1207 u56 56),(R (R (R Z5031 u14 14) u78 78) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2186,Z5632,Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6464,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4635 u109 109) u117 117),Z7563,(R u71 Z318 71)⟩,⟨(R u91 Z1584 91),(R (R Z5144 u84 84) u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2425,Z5772,Z2425,Z2425⟩,⟨Z3445,Z6614,Z3445,Z3445⟩⟩,⟨⟨Z775,(R (R Z4822 u76 76) u117 117),(R Z7747 u28 28),Z775⟩,⟨Z1755,Z5275,Z1755,Z1755⟩,⟨Z2652,Z6004,Z2652,Z2652⟩,⟨Z3675,Z6799,Z3675,Z3675⟩⟩,⟨⟨Z1023,(R (R Z4931 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1957,(R Z5407 u90 90),Z1957,Z1957⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6310 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3877,Z6953,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4291 u90 90),(R Z7413 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1296,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1296,Z1296⟩,⟨Z2255,Z5670,Z2255,Z2255⟩,⟨(R Z3260 u123 123),Z6499,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4704,(R Z7596 u28 28),(R u71 Z363 71)⟩,⟨Z1638,(R Z5176 u84 84),Z1638,Z1638⟩,⟨(R u104 Z2482 104),(R Z5826 u109 109),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3519,Z6652,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4855 u76 76) u117 117),Z7783,(R u1 Z823 1)⟩,⟨(R u107 Z1799 107),Z5306,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2682,Z6052,Z2682,Z2682⟩,⟨Z3755,Z6826,Z3755,Z3755⟩⟩,⟨⟨Z1079,(R (R (R Z4951 u14 14) u78 78) u90 90),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5522,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),Z6354,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4047 u76 76),(R Z7020 u116 116),(R Z4047 u76 76),(R Z4047 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4407 u117 117),Z7460,Z194⟩,⟨(R u91 Z1427 91),(R (R Z5078 u84 84) u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u107 Z2276 107),(R Z5698 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4746 u14 14) u76 76) u78 78),Z7639,(R Z462 u14 14)⟩,⟨(R u1 Z1666 1),(R (R Z5204 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2530,Z5852,Z2530,Z2530⟩,⟨Z3570,Z6713,Z3570,Z3570⟩⟩,⟨⟨Z879,(R Z4889 u76 76),Z7829,Z879⟩,⟨(R u104 Z1845 104),(R Z5353 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2744,Z6114,Z2744,Z2744⟩,⟨Z3799,Z6855,Z3799,Z3799⟩⟩,⟨⟨Z1126,(R (R Z4984 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5544,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3019 57),Z6392,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4083 u14 14) u78 78),Z7082,(R (R Z4083 u14 14) u78 78),(R (R Z4083 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u84 84),Z7154,(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,Z5597,Z2160,Z2160⟩,⟨(R u62 Z3181 62),(R Z6444 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4548,Z7516,(R Z298 u78 78)⟩,⟨(R u126 Z1541 126),(R Z5127 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),(R Z5743 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,Z6580,Z3382,Z3382⟩⟩,⟨⟨Z625,(R (R Z4785 u76 76) u90 90),(R Z7716 u116 116),Z625⟩,⟨Z1735,Z5257,Z1735,Z1735⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3637,Z6779,Z3637,Z3637⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5381 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z2850 u56 56),Z6268,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3859,Z6894,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,Z7347,(R u65 Z62 65)⟩,⟨Z1222,(R (R Z5036 u14 14) u78 78),Z1222,Z1222⟩,⟨(R u107 Z2217 107),Z5646,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3209 126),Z6478,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4647 u109 109),(R Z7578 u28 28),(R u71 Z326 71)⟩,⟨(R u91 Z1592 91),(R Z5151 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2433 107),Z5777,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3470,(R Z6622 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z780 u14 14),(R Z4838 u76 76),(R Z7753 u28 28),(R Z780 u14 14)⟩,⟨Z1759,(R Z5287 u109 109),Z1759,Z1759⟩,⟨(R (R Z2661 u116 116) u123 123),Z6018,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3710,Z6806,Z3710,Z3710⟩⟩,⟨⟨Z1044,(R (R Z4936 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u104 Z1963 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2939 57),Z6316,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,(R Z6969 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z160,(R Z4311 u90 90),Z7427,Z160⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5059 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,(R Z5682 u109 109),Z2259,Z2259⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6506,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4732,(R Z7610 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1643,(R Z5182 u84 84),Z1643,Z1643⟩,⟨(R u104 Z2488 104),(R Z5831 u109 109),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3528,(R Z6668 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4864 u76 76) u117 117),Z7799,(R u65 Z847 65)⟩,⟨Z1818,(R Z5335 u90 90),Z1818,Z1818⟩,⟨(R Z2691 u56 56),Z6060,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3762,Z6835,Z3762,Z3762⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z4969 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z5527,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z6362 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7032 u116 116),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4448,(R Z7472 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,(R (R Z5083 u84 84) u90 90),Z1461,Z1461⟩,⟨Z2297,(R Z5704 u117 117),Z2297,Z2297⟩,⟨Z3331,(R Z6542 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),(R (R Z4751 u76 76) u84 84),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z5224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z5858 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6720,Z3596,Z3596⟩⟩,⟨⟨Z889,(R (R Z4894 u76 76) u117 117),Z7837,Z889⟩,⟨(R u104 Z1855 104),(R Z5358 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2780 62),Z6128,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,Z6865,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z4989 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5559 u109 109),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3071,Z6400,Z3071,Z3071⟩,⟨(R (R (R Z4092 u14 14) u78 78) u109 109),Z7095,(R (R (R Z4092 u14 14) u78 78) u109 109),(R (R (R Z4092 u14 14) u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4100 u14 14) u78 78),Z7114,(R u1 Z5 1)⟩,⟨(R u7 Z1143 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5565 u109 109),Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6410 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z4476,(R Z7488 u116 116),Z247⟩,⟨(R Z1472 u30 30),(R Z5104 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,(R Z5725 u109 109),Z2313,Z2313⟩,⟨Z3352,(R Z6556 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z561,(R (R Z4762 u76 76) u84 84),Z7674,Z561⟩,⟨(R u65 Z1703 65),Z5237,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5906,Z2576,Z2576⟩,⟨Z3611,Z6735,Z3611,Z3611⟩⟩,⟨⟨(R Z913 u84 84),(R Z4903 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R Z5366 u90 90),Z1873,Z1873⟩,⟨(R Z2795 u56 56),(R Z6164 u116 116),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3823,(R Z6879 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z4160 u84 84) u109 109),(R Z7168 u116 116),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1182,(R (R Z5015 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2167,Z5611,Z2167,Z2167⟩,⟨(R u126 Z3198 126),Z6451,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4575 u117 117),(R (R Z7529 u28 28) u116 116),(R u7 Z308 7)⟩,⟨Z1563,(R Z5133 u84 84),Z1563,Z1563⟩,⟨Z2401,(R Z5762 u109 109),Z2401,Z2401⟩,⟨Z3390,(R Z6594 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4793 u76 76) u90 90),(R Z7732 u116 116),(R u7 Z714 7)⟩,⟨Z1744,(R Z5264 u117 117),Z1744,Z1744⟩,⟨Z2632,(R Z5990 u28 28),Z2632,Z2632⟩,⟨Z3647,Z6786,Z3647,Z3647⟩⟩,⟨⟨Z976,(R (R Z4923 u14 14) u78 78),Z976,Z976⟩,⟨Z1931,(R (R Z5396 u90 90) u109 109),Z1931,Z1931⟩,⟨(R u120 Z2860 120),Z6291,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3864,Z6900,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,Z7384,(R u65 Z67 65)⟩,⟨Z1235,(R (R Z5042 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5661,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R Z3232 u64 64),Z6491,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4671,(R Z7588 u28 28),(R u7 Z336 7)⟩,⟨Z1614,(R (R Z5166 u84 84) u109 109),Z1614,Z1614⟩,⟨Z2455,Z5788,Z2455,Z2455⟩,⟨Z3498,Z6638,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R Z4844 u76 76),(R (R Z7766 u28 28) u116 116),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1764,(R Z5294 u117 117),Z1764,Z1764⟩,⟨Z2669,Z6030,Z2669,Z2669⟩,⟨Z3733,Z6811,Z3733,Z3733⟩⟩,⟨⟨Z1070,(R (R (R Z4942 u14 14) u78 78) u90 90),Z1070,Z1070⟩,⟨Z1977,Z5514,Z1977,Z1977⟩,⟨(R u57 Z2944 57),Z6334,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R (R Z3973 u14 14) u76 76) u78 78),Z6988,(R (R (R Z3973 u14 14) u76 76) u78 78),(R (R (R Z3973 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z165,Z4380,(R Z7446 u28 28),Z165⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z5066 u84 84),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R Z2266 u43 43),Z5688,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3303 126),Z6519,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4738 u14 14) u76 76) u78 78),(R Z7628 u116 116),(R u1 Z395 1)⟩,⟨Z1652,(R Z5196 u90 90),Z1652,Z1652⟩,⟨(R u104 Z2498 104),(R Z5839 u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3547,Z6698,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7815 u116 116),(R u65 Z856 65)⟩,⟨Z1827,(R Z5342 u90 90),Z1827,Z1827⟩,⟨Z2726,Z6080,Z2726,Z2726⟩,⟨Z3776,(R Z6842 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z1114,(R (R (R Z4975 u14 14) u78 78) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5534 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6368,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4069 u14 14) u78 78),(R Z7066 u116 116),(R (R Z4069 u14 14) u78 78),(R (R Z4069 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4107 u14 14) u78 78) u117 117),(R Z7128 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R (R Z5000 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5580,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z6420,Z3124,Z3124⟩⟩,⟨⟨(R Z271 u14 14),Z4511,(R Z7499 u116 116),(R Z271 u14 14)⟩,⟨Z1495,(R Z5113 u84 84),Z1495,Z1495⟩,⟨Z2320,Z5733,Z2320,Z2320⟩,⟨Z3359,(R (R Z6564 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u76 76),(R Z7690 u28 28),(R Z572 u28 28)⟩,⟨Z1714,Z5247,Z1714,Z1714⟩,⟨Z2585,Z5958,Z2585,Z2585⟩,⟨Z3616,Z6739,Z3616,Z3616⟩⟩,⟨⟨Z917,(R (R (R Z4908 u14 14) u78 78) u84 84),Z917,Z917⟩,⟨Z1888,(R Z5371 u90 90),Z1888,Z1888⟩,⟨(R u126 Z2815 126),Z6244,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,Z6887,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4172 u84 84),Z7294,(R u1 Z38 1)⟩,⟨Z1203,(R (R Z5020 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2180,(R Z5627 u109 109),Z2180,Z2180⟩,⟨(R u126 Z3202 126),Z6459,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4627 u109 109),Z7551,(R u7 Z315 7)⟩,⟨(R u91 Z1580 91),(R Z5141 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,(R Z5767 u109 109),Z2415,Z2415⟩,⟨Z3433,Z6602,Z3433,Z3433⟩⟩,⟨⟨Z758,(R (R Z4798 u76 76) u90 90),(R Z7744 u28 28),Z758⟩,⟨Z1752,Z5271,Z1752,Z1752⟩,⟨Z2636,Z5998,Z2636,Z2636⟩,⟨Z3661,Z6795,Z3661,Z3661⟩⟩,⟨⟨Z983,(R (R Z4927 u14 14) u78 78),Z983,Z983⟩,⟨(R u104 Z1952 104),(R Z5403 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6304,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3874,Z6939,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4268 u90 90),(R Z7401 u28 28),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,Z5666,Z2242,Z2242⟩,⟨Z3257,(R Z6495 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z342 7),Z4691,(R Z7593 u28 28),(R u7 Z342 7)⟩,⟨Z1634,(R Z5172 u84 84),Z1634,Z1634⟩,⟨(R Z2477 u64 64),(R Z5821 u109 109),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3505,(R Z6646 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R Z4849 u76 76),Z7776,(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5299 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2676,Z6044,Z2676,Z2676⟩,⟨Z3739,Z6817,Z3739,Z3739⟩⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z4947 u14 14) u78 78) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6348,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4004 u76 76),Z7002,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4400,(R (R Z7451 u28 28) u116 116),(R (R Z190 u67 67) u84 84)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z5071 u84 84),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u107 Z2271 107),Z5693,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,(R Z6526 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z456,(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109),(R Z7632 u116 116),Z456⟩,⟨Z1658,(R Z5201 u90 90),Z1658,Z1658⟩,⟨(R u57 Z2509 57),Z5845,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z6708,Z3566,Z3566⟩⟩,⟨⟨Z869,(R Z4884 u76 76),(R Z7821 u116 116),Z869⟩,⟨Z1834,(R (R Z5348 u90 90) u117 117),Z1834,Z1834⟩,⟨Z2740,(R Z6096 u116 116),Z2740,Z2740⟩,⟨Z3783,Z6848,Z3783,Z3783⟩⟩,⟨⟨Z1123,(R (R Z4980 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5538 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4079 u14 14) u78 78),Z7076,(R (R Z4079 u14 14) u78 78),(R (R Z4079 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4119 u14 14) u78 78),(R Z7143 u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z1165 71),(R (R Z5005 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z5588,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6436,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4531,Z7508,(R Z295 u78 78)⟩,⟨Z1499,(R Z5122 u84 84),Z1499,Z1499⟩,⟨(R u62 Z2356 62),(R Z5739 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z6572,Z3376,Z3376⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4780 u76 76) u117 117),Z7705,(R Z620 u14 14)⟩,⟨Z1726,Z5253,Z1726,Z1726⟩,⟨(R Z2610 u116 116),Z5974,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3632,Z6765,Z3632,Z3632⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1919 u109 109),(R Z5377 u90 90),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2836,(R Z6256 u28 28),Z2836,Z2836⟩,⟨Z3850,(R Z6891 u28 28),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4197,Z7326,(R u1 Z42 1)⟩,⟨Z1210,(R (R (R (R Z5032 u14 14) u78 78) u109 109) u117 117),Z1210,Z1210⟩,⟨Z2187,Z5633,Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z6466,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4636 u109 109) u117 117),(R Z7566 u116 116),(R u71 Z321 71)⟩,⟨(R u91 Z1586 91),(R Z5146 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2426 u43 43),Z5773,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z6616,Z3446,Z3446⟩⟩,⟨⟨Z777,(R Z4825 u76 76),(R Z7748 u28 28),Z777⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨Z2655,Z6008,Z2655,Z2655⟩,⟨Z3677,Z6802,Z3677,Z3677⟩⟩,⟨⟨Z1025,(R (R Z4932 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1959,(R (R Z5408 u90 90) u117 117),Z1959,Z1959⟩,⟨(R u57 Z2935 57),(R Z6311 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3878,Z6955,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4292 u90 90),Z7416,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5053 u14 14) u78 78) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2256,Z5671,Z2256,Z2256⟩,⟨Z3261,Z6500,Z3261,Z3261⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4708,Z7598,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1640,(R Z5177 u84 84),Z1640,Z1640⟩,⟨Z2484,(R Z5827 u109 109),Z2484,Z2484⟩,⟨Z3521,Z6658,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),(R Z4861 u76 76),(R Z7792 u116 116),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R Z5308 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,Z6054,Z2686,Z2686⟩,⟨Z3756,(R Z6829 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1082,(R (R Z4966 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5524 u109 109),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2953 121),Z6356,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4051 u14 14) u78 78) u84 84),Z7021,(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4408 u117 117),Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2282,Z5700,Z2282,Z2282⟩,⟨Z3322,(R Z6534 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117),(R Z7641 u116 116),(R Z466 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5206 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z5853 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z6716,Z3589,Z3589⟩⟩,⟨⟨Z882,(R (R Z4890 u76 76) u117 117),(R Z7830 u116 116),Z882⟩,⟨Z1848,(R (R Z5355 u90 90) u109 109),Z1848,Z1848⟩,⟨Z2745,Z6116,Z2745,Z2745⟩,⟨Z3800,Z6856,Z3800,Z3800⟩⟩,⟨⟨Z1127,(R (R Z4985 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5546,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3020 57),(R Z6394 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4084 u14 14) u78 78),Z7086,(R (R Z4084 u14 14) u78 78),(R (R Z4084 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4128 u84 84) u90 90),(R Z7156 u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),(R (R Z5010 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,(R Z5604 u117 117),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6446,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4560 u109 109),Z7518,(R u7 Z302 7)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5128 u84 84),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2386 126),Z5746,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z6586,Z3384,Z3384⟩⟩,⟨⟨(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109),(R (R Z4787 u76 76) u90 90),Z7717,(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109)⟩,⟨Z1736,Z5258,Z1736,Z1736⟩,⟨Z2618,Z5982,Z2618,Z2618⟩,⟨Z3641,Z6780,Z3641,Z3641⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5390 u90 90) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u120 Z2856 120),Z6272,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3860,Z6895,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R Z7355 u28 28),(R u65 Z63 65)⟩,⟨(R u120 Z1223 120),(R (R Z5037 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 (R u75 Z2219 75) 107),Z5653,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 Z3210 126),Z6480,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4648 u109 109),Z7581,(R u71 Z332 71)⟩,⟨Z1594,(R Z5152 u84 84),Z1594,Z1594⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨Z3471,(R Z6624 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z782 u14 14),(R Z4839 u76 76),(R Z7755 u28 28),(R Z782 u14 14)⟩,⟨Z1760,(R (R Z5288 u109 109) u117 117),Z1760,Z1760⟩,⟨(R (R Z2663 u116 116) u123 123),Z6020,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3712,Z6807,Z3712,Z3712⟩⟩,⟨⟨Z1046,(R (R (R Z4938 u14 14) u78 78) u90 90),Z1046,Z1046⟩,⟨(R u104 Z1965 104),(R (R Z5414 u90 90) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2940 57),Z6318,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z6972 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z161,(R Z4312 u90 90),Z7437,Z161⟩,⟨(R u91 Z1368 91),(R Z5060 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2260,(R (R Z5683 u109 109) u117 117),Z2260,Z2260⟩,⟨(R u126 Z3293 126),Z6507,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),Z7615,(R u71 Z368 71)⟩,⟨Z1644,(R Z5185 u84 84),Z1644,Z1644⟩,⟨(R u104 Z2489 104),(R (R Z5833 u109 109) u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3530,Z6672,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R Z4866 u76 76),(R Z7801 u116 116),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5336 u90 90) u117 117),Z1820,Z1820⟩,⟨(R Z2692 u56 56),(R Z6062 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3763,(R Z6837 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z1103,(R (R (R Z4971 u14 14) u78 78) u109 109),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5528 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6363 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4060 u14 14) u78 78) u90 90),Z7033,(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4452,Z7473,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1464,(R (R Z5086 u84 84) u90 90),Z1464,Z1464⟩,⟨Z2299,Z5707,Z2299,Z2299⟩,⟨Z3333,(R Z6544 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90),Z7653,(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5227 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z5859 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3606,(R Z6721 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z897,(R Z4896 u76 76),(R Z7838 u116 116),Z897⟩,⟨(R u104 Z1857 104),(R Z5361 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2781 62),(R Z6130 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z6867 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z4990 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2074 104),(R Z5560 u109 109),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3079,Z6404,Z3079,Z3079⟩,⟨(R (R Z4093 u14 14) u78 78),Z7096,(R (R Z4093 u14 14) u78 78),(R (R Z4093 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4103 u14 14) u78 78),(R Z7116 u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z1145 7),(R (R Z4996 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u123 123),(R Z6412 u28 28),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4484 u109 109),Z7490,(R Z268 u14 14)⟩,⟨Z1484,(R (R Z5107 u84 84) u109 109),Z1484,Z1484⟩,⟨Z2316,(R Z5727 u109 109),Z2316,Z2316⟩,⟨Z3353,(R Z6558 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z564,(R (R Z4763 u76 76) u84 84),(R Z7676 u116 116),Z564⟩,⟨(R u65 Z1704 65),Z5240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z5942,Z2581,Z2581⟩,⟨Z3613,Z6736,Z3613,Z3613⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1874,(R Z5367 u90 90),Z1874,Z1874⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6168,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3824,(R Z6883 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4163 u84 84),Z7169,Z35⟩,⟨Z1184,(R (R Z5016 u14 14) u78 78),Z1184,Z1184⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨(R u126 Z3199 126),Z6452,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4584,Z7532,(R u7 Z309 7)⟩,⟨(R Z1574 u27 27),(R (R Z5134 u84 84) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2403,(R Z5763 u109 109),Z2403,Z2403⟩,⟨Z3413,(R Z6596 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4794 u76 76) u90 90),(R Z7733 u28 28),(R u7 Z719 7)⟩,⟨Z1746,Z5266,Z1746,Z1746⟩,⟨Z2633,(R Z5992 u28 28),Z2633,Z2633⟩,⟨Z3649,(R Z6791 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z977,(R (R Z4924 u14 14) u78 78),Z977,Z977⟩,⟨(R Z1945 u40 40),(R Z5397 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2868,Z6292,Z2868,Z2868⟩,⟨Z3866,Z6920,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4252,(R Z7393 u116 116),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5662,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R Z3233 u64 64),Z6492,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4676,(R Z7589 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5167 u84 84) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z5817 u109 109),Z2458,Z2458⟩,⟨Z3500,Z6640,Z3500,Z3500⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4845 u76 76) u117 117),(R (R Z7768 u28 28) u116 116),(R (R Z808 u78 78) u79 79)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨Z2670,Z6032,Z2670,Z2670⟩,⟨Z3735,Z6814,Z3735,Z3735⟩⟩,⟨⟨(R Z1072 u117 117),(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z5515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6338,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z3975 u14 14) u76 76) u78 78),(R Z6990 u116 116),(R (R (R Z3975 u14 14) u76 76) u78 78),(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨Z166,(R Z4392 u109 109),(R Z7447 u28 28),Z166⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z5067 u84 84),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R Z2267 u43 43),(R Z5689 u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6520,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4739 u14 14) u76 76) u78 78),Z7629,(R u1 Z396 1)⟩,⟨Z1654,(R Z5197 u90 90),Z1654,Z1654⟩,⟨(R u104 Z2500 104),Z5841,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3550,Z6700,Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R Z4881 u76 76) u109 109),(R Z7817 u116 116),Z859⟩,⟨Z1828,(R (R Z5344 u90 90) u109 109),Z1828,Z1828⟩,⟨Z2729,Z6086,Z2729,Z2729⟩,⟨Z3778,(R Z6844 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z1118,(R (R Z4977 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u104 Z2058 104),Z5535,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6370,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4071 u14 14) u78 78),Z7071,(R (R Z4071 u14 14) u78 78),(R (R Z4071 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7133 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z1158 71),(R (R Z5001 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5582 u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6422,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z285,Z4516,Z7500,Z285⟩,⟨Z1496,(R Z5114 u84 84),Z1496,Z1496⟩,⟨Z2348,(R Z5734 u117 117),Z2348,Z2348⟩,⟨Z3372,(R Z6567 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4777 u76 76),(R Z7693 u28 28),Z599⟩,⟨Z1717,Z5248,Z1717,Z1717⟩,⟨Z2596,Z5968,Z2596,Z2596⟩,⟨Z3618,Z6742,Z3618,Z3618⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,(R (R Z5374 u90 90) u109 109),Z1893,Z1893⟩,⟨(R u126 Z2816 126),Z6246,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,Z6888,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4184 u84 84),(R Z7297 u28 28),(R u1 Z39 1)⟩,⟨(R Z1205 u56 56),(R (R (R Z5029 u14 14) u78 78) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2183,(R (R Z5628 u109 109) u117 117),Z2183,Z2183⟩,⟨(R u126 Z3203 126),Z6460,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4632 u109 109),Z7553,(R u7 Z316 7)⟩,⟨Z1581,(R Z5142 u84 84),Z1581,Z1581⟩,⟨Z2417,Z5768,Z2417,Z2417⟩,⟨Z3439,Z6604,Z3439,Z3439⟩⟩,⟨⟨Z764,(R (R Z4818 u76 76) u109 109),(R Z7745 u28 28),Z764⟩,⟨Z1753,Z5272,Z1753,Z1753⟩,⟨Z2638,Z6000,Z2638,Z2638⟩,⟨Z3663,(R Z6796 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z986,(R (R (R Z4929 u14 14) u78 78) u109 109),Z986,Z986⟩,⟨(R u104 Z1953 104),(R (R Z5404 u90 90) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6306,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3875,(R Z6944 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4283 u90 90) u109 109),(R Z7409 u116 116),Z87⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5049 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2253,Z5667,Z2253,Z2253⟩,⟨(R Z3258 u123 123),(R Z6496 u28 28),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u71 Z361 71),Z4692,(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨Z1635,(R Z5173 u84 84),Z1635,Z1635⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5822 u109 109),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3506,(R Z6648 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4851 u76 76) u109 109),(R Z7780 u116 116),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),Z5301,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2680,Z6046,Z2680,Z2680⟩,⟨Z3750,(R Z6819 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z1076,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5520,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6350,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4024 u76 76),Z7016,(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4404,(R Z7452 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z5072 u84 84),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R u107 Z2273 107),(R Z5694 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3318,(R Z6528 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z460,(R (R (R Z4744 u14 14) u76 76) u78 78),(R Z7633 u28 28),Z460⟩,⟨Z1659,(R Z5202 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z5846,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6710 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z875,(R Z4887 u76 76),Z7822,Z875⟩,⟨Z1838,(R Z5351 u90 90),Z1838,Z1838⟩,⟨Z2741,Z6100,Z2741,Z2741⟩,⟨Z3789,Z6849,Z3789,Z3789⟩⟩,⟨⟨Z1124,(R (R Z4981 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5540,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6386,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4080 u14 14) u78 78),Z7078,(R (R Z4080 u14 14) u78 78),(R (R Z4080 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u14 14) u78 78),Z7148,(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R (R Z5006 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R Z5590 u109 109),Z2157,Z2157⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6440,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z296,Z4536,(R Z7510 u116 116),Z296⟩,⟨(R u126 Z1530 126),(R (R Z5123 u84 84) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z6574,Z3378,Z3378⟩⟩,⟨⟨(R Z621 u14 14),(R Z4782 u76 76),Z7712,(R Z621 u14 14)⟩,⟨Z1729,(R Z5254 u117 117),Z1729,Z1729⟩,⟨Z2611,Z5976,Z2611,Z2611⟩,⟨Z3633,Z6766,Z3633,Z3633⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R Z4914 u14 14) u78 78) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1920 u117 117),(R (R Z5378 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,Z6260,Z2839,Z2839⟩,⟨Z3854,Z6892,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,(R Z7333 u28 28),(R u1 Z43 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5034 u14 14) u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,Z5636,Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z6468,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4644 u109 109),Z7567,(R u71 Z322 71)⟩,⟨Z1588,(R Z5147 u84 84),Z1588,Z1588⟩,⟨(R Z2427 u43 43),Z5774,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z6618,Z3447,Z3447⟩⟩,⟨⟨Z778,(R Z4828 u76 76),(R Z7750 u28 28),Z778⟩,⟨Z1757,(R Z5285 u109 109),Z1757,Z1757⟩,⟨Z2658,Z6014,Z2658,Z2658⟩,⟨Z3707,(R Z6804 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z1032,(R (R (R Z4933 u14 14) u78 78) u117 117),Z1032,Z1032⟩,⟨(R u104 Z1961 104),(R Z5410 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2936 57),(R Z6312 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3879,(R Z6957 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,(R Z4296 u90 90),(R Z7421 u116 116),Z141⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5056 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2257,(R Z5680 u109 109),Z2257,Z2257⟩,⟨(R Z3263 u123 123),Z6502,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u117 117),Z7601,(R u71 Z365 71)⟩,⟨Z1641,(R Z5178 u84 84),Z1641,Z1641⟩,⟨(R u104 Z2485 104),(R (R Z5828 u109 109) u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3522,Z6660,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z843 65),(R Z4862 u76 76),(R Z7796 u116 116),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z5309 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2687 u56 56),Z6056,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3759,Z6831,Z3759,Z3759⟩⟩,⟨⟨Z1088,(R (R Z4967 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5525,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2958 121),Z6358,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4052 u14 14) u78 78) u84 84),Z7023,(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R Z7466 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1447,(R (R Z5081 u84 84) u90 90),Z1447,Z1447⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨Z3323,(R Z6538 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),(R (R (R Z4749 u14 14) u76 76) u78 78),(R Z7644 u28 28),(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5207 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z5855,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,Z6717,Z3591,Z3591⟩⟩,⟨⟨Z887,(R Z4892 u76 76),Z7831,Z887⟩,⟨(R u104 Z1849 104),(R Z5356 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2772,Z6120,Z2772,Z2772⟩,⟨Z3801,Z6859,Z3801,Z3801⟩⟩,⟨⟨Z1128,(R (R Z4986 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u104 Z2071 104),(R Z5547 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3029 57),Z6398,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4089 u14 14) u78 78) u109 109),Z7091,(R (R (R Z4089 u14 14) u78 78) u109 109),(R (R (R Z4089 u14 14) u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u84 84),Z7157,(R u65 Z29 65)⟩,⟨(R u71 Z1174 71),(R (R Z5011 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z5606,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6447,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R Z7520 u116 116),(R u7 Z304 7)⟩,⟨Z1553,(R (R Z5130 u84 84) u109 109),Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z5748 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),(R (R Z4789 u76 76) u90 90),Z7719,(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨Z1740,(R Z5260 u109 109),Z1740,Z1740⟩,⟨Z2619,Z5984,Z2619,Z2619⟩,⟨Z3642,Z6782,Z3642,Z3642⟩⟩,⟨⟨Z971,(R (R (R Z4919 u14 14) u78 78) u84 84),Z971,Z971⟩,⟨Z1924,(R (R Z5391 u90 90) u109 109),Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z6280,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3861,Z6897,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,(R (R Z7360 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2220 107),(R Z5655 u109 109),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3211,Z6484,Z3211,Z3211⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4651,Z7584,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u91 Z1597 91),(R Z5155 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u107 Z2444 107),Z5781,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,Z6628,Z3472,Z3472⟩⟩,⟨⟨Z783,(R (R Z4841 u76 76) u109 109),(R (R Z7757 u28 28) u116 116),Z783⟩,⟨Z1761,(R Z5291 u109 109),Z1761,Z1761⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6022 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3713,(R Z6808 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z1049,(R (R (R Z4939 u14 14) u78 78) u90 90),Z1049,Z1049⟩,⟨(R u104 Z1966 104),Z5509,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2941 57),Z6322,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z6978,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z162,Z4369,(R Z7442 u116 116),Z162⟩,⟨(R u91 Z1369 91),(R Z5062 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2261,(R Z5685 u109 109),Z2261,Z2261⟩,⟨(R u126 Z3294 126),Z6508,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4734 u14 14) u76 76) u78 78),(R Z7616 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1646,(R (R Z5189 u84 84) u117 117),Z1646,Z1646⟩,⟨(R u104 Z2491 104),(R (R Z5834 u109 109) u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3531,Z6690,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z4867 u76 76),(R Z7806 u116 116),(R u65 Z851 65)⟩,⟨Z1821,(R Z5338 u90 90),Z1821,Z1821⟩,⟨Z2720,Z6068,Z2720,Z2720⟩,⟨Z3764,Z6838,Z3764,Z3764⟩⟩,⟨⟨Z1105,(R (R Z4972 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z6364 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4065 u14 14) u78 78),(R Z7036 u116 116),(R (R Z4065 u14 14) u78 78),(R (R Z4065 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,Z7475,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1469 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2304,Z5712,Z2304,Z2304⟩,⟨Z3337,(R Z6546 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),(R (R Z4756 u76 76) u84 84),Z7667,(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5231 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),(R Z5865 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,(R Z6729 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z909,(R Z4897 u76 76),Z7839,Z909⟩,⟨(R u104 Z1862 104),(R Z5362 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2789 62),Z6142,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3817,Z6868,Z3817,Z3817⟩⟩,⟨⟨(R u7 Z1137 7),(R (R Z4991 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5561 u109 109),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R Z3092 u64 64),Z6406,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R (R Z4095 u14 14) u78 78),(R Z7097 u28 28),(R (R Z4095 u14 14) u78 78),(R (R Z4095 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36202 ok36202)
