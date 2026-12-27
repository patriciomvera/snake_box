import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s30499 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 1117012562409111604) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 909801897425715208) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 7010528450110397169700) (lf 8121032777) (lf 8121032777))) (node (node (lf 106507) (lf 1008906381149601846) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 8486511190180933402696) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 7453232280287582666764) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 909823888732012592) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 1144050654123114616) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1103475377126588436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568218308758) (lf 7453277320681902964756) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 7379517379178834346028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12752191664) (lf 6124985639985762959368) (lf 12752191664) (lf 12752191664)) (node (lf 1585320401457315920) (lf 7453223280784909303834) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293511))) (node (node (node (lf 1335431) (lf 819738704125280280) (lf 1335431) (lf 1335431)) (node (lf 3288653833) (lf 8265042165009354391606) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 828743704692031500) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 891802893152731172) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8486529206778466173004) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 76972793987084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 12348883032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83572884127876) (lf 1026904284635496472) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 16442523680) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 999880487445659668) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178785)) (node (node (lf 156132798791692) (lf 8265060173910305767468) (lf 156132798791692) (lf 156132798791692)) (node (lf 1613893) (lf 675614716802023432) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 882790196339834906) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 918828891312324652) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 9371972910223507357750) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 6125012663782550487052) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040730801) (lf 936849888703545382) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302667) (lf 1035940071326973963) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 9150612004428334268512) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 7453178241490100633620) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529118) (lf 909835983359918150) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282175639) (lf 7527172385566955733016) (lf 12282175639) (lf 12282175639)) (node (lf 1548475) (lf 134701986283568) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 7453250300183650320406) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 14966579351) (lf 837769590141796404) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 7231862342004387381256) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099004218327990436) (lf 91265370996768) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225))) (node (node (node (lf 1237127) (lf 119856096297012) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 9150566947541339553850) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 882782497342226444) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651140118577370775602) (lf 7305703380186586021930) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5435957257) (lf 1144037459715145824) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1103490769484300296) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922882973764) (lf 828752501322055700) (lf 186922882973764) (lf 186922882973764)) (lf 3449251)) (node (node (lf 10330573015638421454868) (lf 8486529178191163850776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819292335) (lf 8255242328) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 747682203089240090) (lf 15101321375) (lf 15101321375)) (lf 3473723)) (node (node (lf 12013854883) (lf 1144016568389681204) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 909828288926007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 936857579513495584) (lf 131407143297191) (lf 131407143297191)) (lf 3342703)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 1117015860944044084) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 936823495189987336) (lf 57729796874249) (lf 57729796874249)) (node (lf 15235375275) (lf 7453277329477995986980) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155211) (lf 1035927979182309430) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 9150611991234194735176) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 7453277316283856453644) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 104465953521726) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 7379472332187444281368) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 882786899080019988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 101165002588180) (lf 8120901705) (lf 8120901705)) (lf 3277079)) (node (node (lf 837756402512576650) (lf 8043618180232095678508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 7305577260705321746440) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 7305658335394219212826) (lf 123709958095056) (lf 123709958095056)) (lf 3342667))) (node (node (node (lf 1597579) (lf 900803497686532120) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 8265060179407863906358) (lf 7046832165) (lf 7046832165)) (node (lf 12175202411205714526218) (lf 7453151215494289850380) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2089199) (lf 90166933520420) (lf 2089199) (lf 2089199))) (node (node (lf 385041) (lf 1008916276754251848) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 9371981929517390020684) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632368042000) (lf 828744804740546580) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712106168) (lf 909831585313407038) (lf 16712106168) (lf 16712106168))) (node (node (lf 10000416900) (lf 6863008534118911098904) (lf 10000416900) (lf 10000416900)) (node (lf 105016045559979) (lf 1103486373316771876) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 7453178242589612261398) (lf 122610379350171) (lf 122610379350171)) (lf 3326241)) (node (node (lf 4228128799) (lf 9371864818334892130348) (lf 4228128799) (lf 4228128799)) (node (lf 6778593349) (lf 738665108095631368) (lf 6778593349) (lf 6778593349)) (node (lf 1876069) (lf 84669375381530) (lf 1876069) (lf 1876069)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 1026915282369413164) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 7527172404258653405242) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 7010456379322219577356) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973613744) (lf 1071957877524906022) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695879) (lf 1035947767908483083) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 9372063005305799114848) (lf 3959840787) (lf 3959840787)) (node (lf 15101206673) (lf 747678904554356756) (lf 15101206673) (lf 15101206673)) (node (lf 140204310388959) (lf 1071965570348154950) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6715326495144419672198) (lf 8486403077401597247512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148527) (lf 16443179112) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 909828289865531414) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 6509830169) (lf 1008906378532012084) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 909823886718533664) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 1677860873) (lf 123154631229492) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292621) (lf 9150611983537613340730) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 76971719786508) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007219) (lf 7453340383171314171946) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 1035953267949748324) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 1103463281961631756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967005383) (lf 7453223277486374420500) (lf 14967005383) (lf 14967005383)) (lf 3211529)) (node (node (lf 101715094462601) (lf 9372062965723380514840) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 5682227753418909384712) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 882790193923620890) (lf 17114587355) (lf 17114587355)) (lf 3244351)) (node (node (lf 1351717) (lf 1026930672914726964) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1071957875511640072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 999910174259494944) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 1144039658134208564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 1071931485487562760) (lf 114912455614601) (lf 114912455614601)) (node (lf 15168258218) (lf 101166076461092) (lf 15168258218) (lf 15168258218))) (node (node (lf 1155085) (lf 918836587893719098) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9372062992111659581512) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 909828289194442764) (lf 16040714443) (lf 16040714443)) (node (lf 2089207) (lf 936857586492899398) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1103472078725873686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 891794095985967124) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 8043618172539877081226) (lf 9371783753541599313964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 8191020976244990836744) (lf 14161584323) (lf 14161584323)) (node (lf 15101296848) (lf 7453250302382673575962) (lf 15101296848) (lf 15101296848)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 1035911484024225803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 9150566945342316298294) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893214411) (lf 666609717644263436) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 9150593986731289870426) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 693635708623208468) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007725) (lf 891820484265033796) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 7379535382582227583000) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1103503965503078436) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 909809593067241494) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 101164196823048) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134568226422340206660) (lf 909817289648668704) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 100059182432267) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9150485882748046737466) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 7674539165976971395084) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974931) (lf 891803991590617126) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 1144034161180262490) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 9372063008604333998182) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 882786895388737556) (lf 1794259) (lf 1794259)) (node (lf 140204243140798) (lf 111057654448202) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 48929945346069) (lf 8412634115505134338072) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672815) (lf 134703328591940) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913153249393756454942) (lf 855766399552307222) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869)) (node (node (lf 2886000675) (lf 1144014369366392884) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 7231889363602151653384) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798886) (lf 111063023042592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533))) (node (node (node (lf 110511187370117) (lf 136347495333899) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511141) (lf 8412634141893413404744) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 7231862344203410636812) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 93465468403754) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1144039659006836836) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 1103475376589717516) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 8781388850795878055956) (lf 14966907031) (lf 14966907031)) (lf 3178765)) (node (node (lf 101165338640532) (lf 918828887084269612) (lf 101165338640532) (lf 101165338640532)) (node (lf 140200551833759) (lf 6493884492663606050824) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587343) (lf 84668301180954) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 55528894341157) (lf 1008918473160097844) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 7674728314962298044424) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 6980042784) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7379535399074901999670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 6051198665889813790732) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639370194458083372) (lf 855774096133701668) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 112711552868493) (lf 1035930175722176523) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 9371927886321861476428) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 855760901994168332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 936859785516154954) (lf 2023607) (lf 2023607))) (node (node (lf 204821) (lf 900803493190074392) (lf 204821) (lf 204821)) (node (lf 136351858475160) (lf 134701985955872) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 909808495569223700) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 2214764557) (lf 8486403088396713525292) (lf 2214764557) (lf 2214764557)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 909828290133966874) (lf 1876195) (lf 1876195)) (lf 3293521))) (node (node (node (lf 4630585349) (lf 94561490010123) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 9150593966940080570422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 7453160222693544607756) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 855785095410728998) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187975) (lf 981896878281670732) (lf 1187975) (lf 1187975)) (node (lf 1450157) (lf 9150621008329054142554) (lf 1450157) (lf 1450157)) (node (lf 14027432137) (lf 6493947549655459119124) (lf 14027432137) (lf 14027432137)) (node (lf 1810621) (lf 936856481612562500) (lf 1810621) (lf 1810621))) (node (node (lf 100615582834835) (lf 8412553050711841521688) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844221082) (lf 101166210834470) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 7453223278585886048278) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326251)) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 74773770272776) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134568226422339960868) (lf 792724797103849504) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3277151))) (node (node (node (lf 188423) (lf 109960223064116) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 8486421110491804434490) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849541) (lf 747674506507845644) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007667) (lf 8191264187117543702566) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856916) (lf 1103472077786349576) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 81369766297620) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 122052770775128) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 8412724187497681911832) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325111) (lf 134704133767248) (lf 12819325111) (lf 12819325111)) (node (lf 140202833862875) (lf 909809595080851478) (lf 140202833862875) (lf 140202833862875)) (lf 3522871)) (node (node (lf 11476967587) (lf 1008908577555300404) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 792708308187611144) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 909831583300042784) (lf 131407143526567) (lf 131407143526567)) (lf 3539303))) (node (node (node (lf 900799099506311300) (lf 837769595577647158) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123812) (lf 8412697192288196706376) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 6494001588452941152268) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7453340386469849055280) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 76974069055500) (lf 135802102669463) (lf 135802102669463)) (node (lf 122059885166742) (lf 747678908983590932) (lf 122059885166742) (lf 122059885166742)) (lf 3211535)) (node (node (lf 1269787) (lf 1035922479140732972) (lf 1269787) (lf 1269787)) (node (lf 12685090993) (lf 5534689829625983565832) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 6493992588950267789338) (lf 53332690018385) (lf 53332690018385)) (lf 3162439)) (node (node (lf 125355869642914) (lf 1144026463994478644) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852101) (lf 7674737322161552801800) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 828753601907441700) (lf 7047274569) (lf 7047274569)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1144034160575987764) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8191264170624869285896) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878283) (lf 7453250307880231714852) (lf 16040878283) (lf 16040878283))) (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 747674510937079820) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 936845486496284720) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 774702702281457688) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1103478675661520916) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 792714905257377812) (lf 6510288969) (lf 6510288969)) (lf 3162391)) (node (node (lf 120407194820755) (lf 7527091331768779194412) (lf 120407194820755) (lf 120407194820755)) (node (lf 12617973936) (lf 6493920521460625080328) (lf 12617973936) (lf 12617973936)) (node (lf 1585320401457315872) (lf 738675008263716890) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342663))) (node (node (node (lf 1597575) (lf 837753102634795032) (lf 1597575) (lf 1597575)) (node (lf 7046832167) (lf 8412616117599299239990) (lf 7046832167) (lf 7046832167)) (node (lf 50033081294923) (lf 7010429357724455305228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648386740299874350) (lf 909817291662245924) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 918828891648401546) (lf 1144016568389681163) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226795) (lf 9150611993433217990732) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 5682272796012252938260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307046488) (lf 891817186803892286) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 83572884127876) (lf 1035911484024455192) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 1103473179177041956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 81370840498196) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211553)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 6778560579) (lf 693629111553441800) (lf 6778560579) (lf 6778560579)) (node (lf 15504007331) (lf 891797395594592282) (lf 15504007331) (lf 15504007331)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 981879286095626284) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 9150620988537844842550) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 6272586616372495335436) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949904) (lf 101166210547750) (lf 1949904) (lf 1949904))) (node (node (lf 1433739) (lf 1117004865827602443) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 9371972933313251541088) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 7674539170375017906196) (lf 15101206729) (lf 15101206729)) (node (lf 14093884496544902529086) (lf 936857580050448454) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546515) (lf 8043681219631762702360) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1103503966308384816) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 765694407004733462) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 14966841503) (lf 900819985864507444) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 738665112659066888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134155788124324) (lf 91266444738592) (lf 134155788124324) (lf 134155788124324)) (lf 3440993))) (node (node (node (lf 1368199) (lf 123151745187847) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 8412724206189379584058) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 891789696731185164) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7453277332776530870314) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 1103492968507588616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 186922882973716) (lf 7010501419716539875348) (lf 186922882973716) (lf 186922882973716)) (lf 3514795)) (node (node (lf 10330573015638421438472) (lf 9150611964845915668504) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292319) (lf 134705073422430) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862863) (lf 765696601867157530) (lf 140202833862863) (lf 140202833862863)) (lf 3506491)) (node (node (lf 15235080355) (lf 918844280247222324) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 936849886690279432) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 108858631045152) (lf 135805189808295) (lf 135805189808295)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1144037459110920244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 936823496263729160) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973761226) (lf 792723701350400036) (lf 15973761226) (lf 15973761226))) (node (node (lf 1269899) (lf 1116992771199516683) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9371972920119112007752) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 792710507210866700) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 891820490707484740) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1103490770289606676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 101165002719252) (lf 5973286937) (lf 5973286937)) (lf 3293463)) (node (node (lf 981871590588432522) (lf 8264979109117012951084) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 7453151213295266594824) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 7453232287984164061210) (lf 15101313244) (lf 15101313244)) (lf 3391821))) (node (node (node (lf 1335443) (lf 981868290710913048) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 8486421108292781178934) (lf 7046733833) (lf 7046733833)) (node (lf 12175256455500821782538) (lf 7674512144379207122956) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1958095) (lf 1071946878650351652) (lf 1958095) (lf 1958095))) (node (node (lf 647185) (lf 1008916274136809483) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 9372062994310682837068) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 7453160227091591118868) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 936853183077679166) (lf 1040507) (lf 1040507))) (node (node (lf 10201768068) (lf 7379517368183718068248) (lf 10201768068) (lf 10201768068)) (node (lf 105016045559963) (lf 855774097408770084) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439179) (lf 693636812966674454) (lf 121510733439179) (lf 121510733439179)) (lf 3227943)) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 6778626117) (lf 747672307484590088) (lf 6778626117) (lf 6778626117)) (node (lf 59930162520133) (lf 765702099425329184) (lf 59930162520133) (lf 59930162520133)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1035922479140667403) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 8043681238323460374586) (lf 12550791339) (lf 12550791339)) (node (lf 59928551661581) (lf 7231817308207136849932) (lf 59928551661581) (lf 59928551661581)) (node (lf 1704112) (lf 7453340380972290916390) (lf 1704112) (lf 1704112))) (node (node (lf 1433759) (lf 1117012563415990362) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 9150621013826612281444) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 765693303332274196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773386943) (lf 936859779073704010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1253401) (lf 9150485864056349065240) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 134702925938750) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701915) (lf 936849887629803542) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 10625756950164884619280) (lf 1026920777309929524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027628456416746422278) (lf 7453232278088559411208) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 96764002959392) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 4899151881) (lf 125351036878859) (lf 4899151881) (lf 4899151881)) (node (lf 103915460059301) (lf 9150620990736868098106) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 76972793528332) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 891806191687614506) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1117018059967332363) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 1103466580496564236) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005335) (lf 7674584206371291693076) (lf 14967005335) (lf 14967005335)) (lf 3227913)) (node (node (lf 101715094446217) (lf 819749693805723692) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309471) (lf 630578716770140168) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 891797393312579610) (lf 14967070879) (lf 14967070879)) (lf 3277119)) (node (node (lf 3557138469) (lf 1117002666804314164) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 7453340364479616499720) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 111057654333472) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1117019159478976564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 5534689831825006821388) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693645) (lf 7674701308757696561188) (lf 7315693645) (lf 7315693645))) (node (node (lf 5167751181) (lf 1008908580172857402) (lf 5167751181) (lf 5167751181)) (node (lf 4228243495) (lf 8265123241897275113548) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 101164465717260) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 108863999901766) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 9371720692151699734552) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 134700241584150) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 891794097059708948) (lf 66526963769369) (lf 66526963769369)) (lf 3277083)) (node (node (lf 2214813717) (lf 7527172396562072010796) (lf 2214813717) (lf 2214813717)) (node (lf 15235326147) (lf 666607518621007880) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 765696606027989018) (lf 1859683) (lf 1859683)) (lf 3211601))) (node (node (node (lf 872488965) (lf 1116976279532273688) (lf 872488965) (lf 872488965)) (node (lf 1333122667527847944) (lf 9371927874227233570870) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 120410282221763) (lf 8781316788803793485836) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 7305703377987562766374) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1117002668079775816) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 9371954915616207143002) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 6051225691885624573972) (lf 14027448521) (lf 14027448521)) (node (lf 25502367852) (lf 891820485338775620) (lf 25502367852) (lf 25502367852))) (node (node (lf 10256632912558071889926) (lf 7527109335172172431384) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 134701181108260) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 82469277925398) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 891787497707929608) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422340206628) (lf 90165859352608) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 102263641554996) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 9371846811632964010042) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 693631314334793740) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 891803992664358950) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1144034161448697946) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 134703328747588) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 891794094777696276) (lf 1728707) (lf 1728707)) (node (lf 140203706269886) (lf 1071967769371279434) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619768329) (lf 9150503878454858579992) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 1103496271203270726) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913288357932668928030) (lf 891795196571336726) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3359031)) (node (node (lf 3422871587) (lf 900822184887795764) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106338197510) (lf 7453250292487068925960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214755541699262988326) (lf 12348751904) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301))) (node (node (node (lf 110511187435657) (lf 136348770959412) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 8486421118188385828936) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7453223273088327909388) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 909828291610361904) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 1117019159478976519) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 882782501033508876) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716375) (lf 6494001592850987663380) (lf 16577716375) (lf 16577716375)) (lf 3195149)) (node (node (lf 828746454143238280) (lf 981879282806980652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371806279240076607646) (lf 7453115184498247565320) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 84669374922778) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 125905692565667) (lf 1026932871938015284) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 882780299661443080) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 130849266532384) (lf 7047274597) (lf 7047274597)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 100064886702087) (lf 1335429) (lf 1335429)) (node (lf 3288653861) (lf 7527109351664846848054) (lf 3288653861) (lf 3288653861)) (node (lf 110514207752328) (lf 6124985642184786214924) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 882795692824231972) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 1035930178205564986) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8412724216084984234060) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 7674737324360576057356) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 111063023157322) (lf 2039929) (lf 2039929))) (node (node (lf 3556974613) (lf 918817891967991832) (lf 3556974613) (lf 3556974613)) (node (lf 1531963) (lf 134704133701664) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 8781559987581718446100) (lf 52232909905947) (lf 52232909905947)) (lf 3440925)) (node (node (lf 156132798840852) (lf 9150485875051465343020) (lf 156132798840852) (lf 156132798840852)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 101165405241370) (lf 15369789635) (lf 15369789635)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 94567328546860) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 9371954895824997842998) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 675616916899020812) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 882806693175001126) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 1008918475777507404) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 9371981937213971415130) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 828747003763834900) (lf 114912724066449) (lf 114912724066449)) (node (lf 16376365244) (lf 107759119564868) (lf 16376365244) (lf 16376365244))) (node (node (lf 10268893331) (lf 8486340027006813945880) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844155546) (lf 134701315194918) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 8191093041535610290198) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457325)) (node (node (lf 12819095707) (lf 9371972904725949218860) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 6125057697579801018376) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 101166210138144) (lf 125909316706469) (lf 125909316706469)) (lf 3293535))) (node (node (node (lf 319495) (lf 112159514787892) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9150503897146556252218) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 765688905285763084) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 909818391173873702) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1035951066443415563) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 1103478674856214536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973368853) (lf 81370840039444) (lf 5973368853) (lf 5973368853)) (node (lf 3260675) (lf 130849266532440) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233365) (lf 8486511163792654336024) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325103) (lf 1103503968455868496) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 936831192845123606) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 12013838499) (lf 1026922976333217844) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 855785093397463048) (lf 15503794375) (lf 15503794375)) (node (lf 127008828350631) (lf 104460584468512) (lf 127008828350631) (lf 127008828350631)) (lf 3195245))) (node (node (node (lf 900803497552822404) (lf 900819990360948790) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 792728653582860428) (lf 9150566955237920948296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 828753600296828940) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7453376415266868084784) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 1144040757645852683) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1103472078591655956) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254830104726) (lf 7453250299084138692628) (lf 135254830104726) (lf 135254830104726)) (lf 3244303)) (node (node (lf 3959676955) (lf 1116987273641361452) (lf 3959676955) (lf 3959676955)) (node (lf 104466222612656) (lf 5682263782215928414216) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018337) (lf 828752501724708890) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 1008926169741606964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 891787498916200456) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 7305658340891777351716) (lf 66527500738633) (lf 66527500738633)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 3691307043) (lf 1026943867054456884) (lf 3691307043) (lf 3691307043)) (node (lf 57730333810761) (lf 909801898499457032) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878251) (lf 828759099465662500) (lf 16040878251) (lf 16040878251))) (node (node (lf 352267) (lf 1026920779927552054) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9371954905720602493000) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 7453250294686092181516) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 96764003287088) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 6715389545532692463640) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 134702523645972) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 909828289731313684) (lf 8120967257) (lf 8120967257)) (lf 3211543)) (node (node (lf 120409073901723) (lf 9150404810258172526636) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 828743704423596040) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 6272640667264605274138) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162443))) (node (node (node (lf 1204363) (lf 837753102903230488) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 9150485880549023481910) (lf 7046750217) (lf 7046750217)) (node (lf 50032947060803) (lf 7231790286609372577804) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538181550126) (lf 8191291207615796346916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918828891447050372) (lf 1144016569262653498) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452267) (lf 9371972922318135263308) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 675621310113693716) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712122612) (lf 7674755366246876266558) (lf 16712122612) (lf 16712122612))) (node (node (lf 10201768082) (lf 1116976278525083672) (lf 10201768082) (lf 10201768082)) (node (lf 11585104751532957843482) (lf 134702523777060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 693636808134836246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321)) (node (node (lf 2214846491) (lf 8486421102795223040044) (lf 2214846491) (lf 2214846491)) (node (lf 5167980613) (lf 7305604282303086018568) (lf 5167980613) (lf 5167980613)) (node (lf 1859779) (lf 909811793030365210) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 1008900883591462956) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 9371981917422762115126) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 6493947545257412608012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1949872) (lf 999900283486847014) (lf 1949872) (lf 1949872))) (node (node (lf 1695883) (lf 1117004867103031372) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 9150621011627589025888) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 693635712381304852) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902398014) (lf 936857581124190278) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282159251) (lf 8265042148516679974936) (lf 12282159251) (lf 12282159251)) (node (lf 1548461) (lf 134703463465030) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 7453277321781414592534) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 999903581552459926) (lf 918834384642424884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 6494001586253917896712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 909820588183601184) (lf 1892455) (lf 1892455)) (lf 3490145))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 8486511182484352008250) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769924) (lf 909804095509102604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007267) (lf 909828291207708714) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1144037459983581280) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 134699301928968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 186922480205844) (lf 7231862348601457147924) (lf 186922480205844) (lf 186922480205844)) (lf 3547567)) (node (node (lf 84122774184073) (lf 9371972893730832941080) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 5460866824533992112136) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862815) (lf 101165404782618) (lf 140202833862815) (lf 140202833862815)) (lf 3522875)) (node (node (lf 12013887651) (lf 981894675969933364) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 101164197281800) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 936859778536783904) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1035953265466703924) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 999873890375893000) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973761194) (lf 882806693040783396) (lf 15973761194) (lf 15973761194))) (node (node (lf 1400971) (lf 1116992772475125814) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 9150620998433449492552) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 855785093665898508) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 107764488273988) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 8264916047727113371672) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 134700107235348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 7453340371076686266388) (lf 8120901657) (lf 8120901657)) (lf 3326231)) (node (node (lf 981886983952621706) (lf 8412553061706957799468) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 7674512142180183867400) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095056) (lf 747682207518474266) (lf 123709958095056) (lf 123709958095056)) (lf 3457357))) (node (node (node (lf 1597587) (lf 1008889885857349639) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 9150503894947532996662) (lf 7046832137) (lf 7046832137)) (node (lf 12175256455500754599946) (lf 666609716570521612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958063) (lf 828755801064947750) (lf 1958063) (lf 1958063))) (node (node (lf 385035) (lf 1026930675532202056) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 8412724223781565628506) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 675621313871790100) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 104460584681534) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 8264961083723387158552) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 1103496268921569316) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 101165136347158) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)) (node (node (lf 2080595991) (lf 8412697176895033917484) (lf 2080595991) (lf 2080595991)) (node (lf 6778560517) (lf 765686706262507528) (lf 6778560517) (lf 6778560517)) (node (lf 57731139018789) (lf 101166075904032) (lf 57731139018789) (lf 57731139018789)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 1116987273641295883) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 8265042167208377647162) (lf 12550758563) (lf 12550758563)) (node (lf 12248998395249496195084) (lf 7305604284502109274124) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1007735) (lf 7453376409769309945894) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 1117012562409111563) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9371981942711529554020) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 101165002129428) (lf 1728595) (lf 1728595)) (node (lf 140204243271902) (lf 936859780147445834) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143619768341) (lf 9371846792941266337816) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 1103490773510832196) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 101165136936982) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 1335331) (lf 1035927976698888244) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 747672310840082440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 104465953177632) (lf 61029808136231) (lf 61029808136231)) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 125353654517812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 9372062984415078187066) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989720716) (lf 6272631652368769122316) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 909820589123387434) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 134699569905676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161600663) (lf 738671708655091732) (lf 14161600663) (lf 14161600663)) (lf 3260681)) (node (node (lf 828746454143238280) (lf 837764092583641132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866551) (lf 6124949611188743929864) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612367) (lf 909811792090497050) (lf 140202699612367) (lf 140202699612367)) (lf 3309887)) (node (node (lf 6778363941) (lf 1144024264971190324) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 855758701897170952) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 1071967769371164704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1144040757645852724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362699792580) (lf 5682263784414951669772) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315693613) (lf 855774095059959844) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 1008908580441292858) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 8412697194487219961932) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 101164465848332) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 108864000032838) (lf 2023655) (lf 2023655))) (node (node (lf 172051) (lf 819738698689445912) (lf 172051) (lf 172051)) (node (lf 136901614297241) (lf 134700509429786) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 7674755343157132083220) (lf 66526426767385) (lf 66526426767385)) (lf 3326235)) (node (node (lf 2214813709) (lf 8265042159511796252716) (lf 2214813709) (lf 2214813709)) (node (lf 13624729795) (lf 675614713043927048) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7453277323980437848090) (lf 6913040483) (lf 6913040483)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 1116976279800709144) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8412724203990356328502) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 5682272791614206427148) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 7453277330577507614758) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590002182) (lf 1144024264971190283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 9150612001129799385178) (lf 1450159) (lf 1450159)) (node (lf 15101206735) (lf 6125012668180596998164) (lf 15101206735) (lf 15101206735)) (node (lf 2007261) (lf 909834883848290372) (lf 2007261) (lf 2007261))) (node (node (lf 10256632915856673923078) (lf 8043618169236979400728) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 1103512761596231716) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 82470351667222) (lf 120410684874907) (lf 120410684874907)) (lf 3244331)) (node (node (lf 6375596055) (lf 9371954890327439704108) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 909801896485847048) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 1071946878649925664) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3162463))) (node (node (node (lf 1105927) (lf 102258474123275) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8043699252721969889338) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 693631315408535564) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007715) (lf 7674755353052736733222) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 1026943869403299936) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 1103458883646619656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 909808493555613716) (lf 1728659) (lf 1728659)) (node (lf 1148553160883421374) (lf 114356189331536) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 48930482233367) (lf 8412697165899917639704) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732696719070832476190) (lf 134703462678598) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12913288357382577569822) (lf 7674755344256643710998) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408183)) (node (node (lf 6644097059) (lf 918836583665713204) (lf 6644097059) (lf 6644097059)) (node (lf 13490512067) (lf 828759097586614280) (lf 13490512067) (lf 13490512067)) (node (lf 108203214782563847118569510) (lf 12348882976) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408231))) (node (node (node (lf 684626317392527492) (lf 139646432870411) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511117) (lf 9150503904843137646664) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 8781388846397831544844) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 101166881767472) (lf 1728691) (lf 1728691))) (node (node (lf 936845489248239752) (lf 1117019160485757030) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 1103490769752735756) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577519767) (lf 828753600833699860) (lf 16577519767) (lf 16577519767)) (lf 3244301)) (node (node (lf 101165338640520) (lf 1008900880973856812) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819341497) (lf 630578720528236552) (lf 12819341497) (lf 12819341497)) (node (lf 9371954918371161129118) (lf 6125057707475405668378) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 125905692565637) (lf 1035940071326974004) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 882780300735184904) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 6272640672762163413028) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 83571943833624) (lf 1597573) (lf 1597573)) (node (lf 2617548809) (lf 8264979114614571089974) (lf 2617548809) (lf 2617548809)) (node (lf 114362699792520) (lf 6272559594774731063308) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291535) (lf 7674737337554715590692) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774698310208405636) (lf 1116994971229945914) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 9150593979034708475980) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 891789699013197836) (lf 44535523156041) (lf 44535523156041)) (node (lf 1693419988264484952) (lf 111063023288394) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 172037) (lf 981868287690702872) (lf 172037) (lf 172037)) (node (lf 34638576115739) (lf 16442392608) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 936830092259754004) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 156132798840844) (lf 9371846803936382615596) (lf 156132798840844) (lf 156132798840844)) (node (lf 15235375299) (lf 7453160220494521352200) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 101165405372442) (lf 15369789603) (lf 15369789603)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 819749699509993516) (lf 4630618117) (lf 4630618117)) (node (lf 10994520702001000833034) (lf 8486529194683838267446) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8043708269824413548682) (lf 693631310576697356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 891813892429758502) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 1008918476045942860) (lf 1433745) (lf 1433745)) (node (lf 1450129) (lf 9372063002007264231514) (lf 1450129) (lf 1450129)) (node (lf 15101206733) (lf 7010456383720266088468) (lf 15101206733) (lf 15101206733)) (node (lf 2089087) (lf 999906876395864132) (lf 2089087) (lf 2089087))) (node (node (lf 100615985504407) (lf 9150422813661565763608) (lf 100615985504407) (lf 100615985504407)) (node (lf 846779546229620890) (lf 134701315325990) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 828753600967917590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506477)) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 6493992579054663139336) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370116) (lf 891803990382395424) (lf 134155788370116) (lf 134155788370116)) (lf 3318163))) (node (node (node (lf 581639) (lf 119855827861556) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 9371864826031473524794) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793849485) (lf 101164465258508) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1117015861950873696) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 134702523547656) (lf 169328347742228) (lf 169328347742228)) (node (lf 5570600981) (lf 6125057704176870785044) (lf 5570600981) (lf 5570600981)) (lf 3318163)) (node (node (lf 48929945329673) (lf 9150593950447406153752) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325087) (lf 134705073340504) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 82470352125974) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 15235063971) (lf 1035930175722176564) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 882806691161735176) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941383) (lf 891820483057057824) (lf 135805726941383) (lf 135805726941383)) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 918834388870463542) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 846773498580123788) (lf 9371927884122838220872) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 7231871351402665394188) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674737344151785357360) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1144040758518464614) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 738671711003901972) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254024700054) (lf 765693306419363860) (lf 135254024700054) (lf 135254024700054)) (lf 3260687)) (node (node (lf 3959644179) (lf 1144008871808237612) (lf 3959644179) (lf 3959644179)) (node (lf 12752224440) (lf 666607513789169672) (lf 12752224440) (lf 12752224440)) (node (lf 53332689952801) (lf 7010501423015074758682) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 125355399856260) (lf 1026940568519524404) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 891787499989942280) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032805) (lf 7453232293481722200100) (lf 8121032805) (lf 8121032805)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 3691372583) (lf 1035951066443415604) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852041) (lf 8781559980984648679432) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040681643) (lf 7305703376888051138596) (lf 16040681643) (lf 16040681643))) (node (node (lf 614411) (lf 1035927976698888203) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8486529204579442917448) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 765688908372852748) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 909831590682116158) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 6862963498122637312024) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1103489670777962516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 936849887495585812) (lf 6510288921) (lf 6510288921)) (lf 3227927)) (node (node (lf 120409073868947) (lf 7379535393577343860780) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 7231790284410349322248) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 828753601236353050) (lf 123710025212113) (lf 123710025212113)) (lf 3195211))) (node (node (node (lf 1335435) (lf 900803497418096664) (lf 1335435) (lf 1335435)) (node (lf 3288637449) (lf 9371846809433940754486) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958119) (lf 999889283538681892) (lf 1958119) (lf 1958119))) (node (node (lf 253969) (lf 1008916274136809479) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 9150621000632472748108) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 6051207677487115059220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905708437688) (lf 909831584239665214) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83572884127876) (lf 1143997876691959832) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 101166076616740) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 6051225692985136201750) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 7453178234893030866952) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 909811794104107034) (lf 1859747) (lf 1859747)) (lf 3539285))) (node (node (node (lf 13221568645) (lf 1008900883859898412) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 9372062982216054931510) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 828747003226963980) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973613744) (lf 101166210678822) (lf 15973613744) (lf 15973613744))) (node (node (lf 1302663) (lf 1008926172627337306) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 9371981940512506298464) (lf 3959840803) (lf 3959840803)) (node (lf 14027399313) (lf 738671705165398036) (lf 14027399313) (lf 14027399313)) (node (lf 14093884496544365527102) (lf 108858631192646) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282224791) (lf 8412616101106624823320) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 16443179096) (lf 1564735) (lf 1564735)) (node (lf 123160135155916) (lf 792716004769005590) (lf 123160135155916) (lf 123160135155916)) (lf 3375413)) (node (node (lf 2214797329) (lf 981884780365135924) (lf 2214797329) (lf 2214797329)) (node (lf 1026932878649892996) (lf 828753600028393480) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 61029942616135) (lf 891809487940616224) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 1122313) (lf 123151745187851) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 9150593969139103825978) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 936825693675978764) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 101166479114282) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1035953265466703883) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 134699302060040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922882859028) (lf 7305649324896429572116) (lf 186922882859028) (lf 186922882859028)) (lf 3178761)) (node (node (lf 101715094462613) (lf 9150620972045170425880) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 5534653800828964536328) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 855768595756744730) (lf 14967070927) (lf 14967070927)) (lf 3211583)) (node (node (lf 15235113123) (lf 1008916274136809524) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 101164197412872) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846502) (lf 111056580591648) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 1117018059967332404) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 74773770731528) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973564586) (lf 909828290805055524) (lf 15973564586) (lf 15973564586))) (node (node (lf 1663115) (lf 900822189384204346) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9371981927318366765128) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 882806691430170636) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 107764488405060) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 8412490000317058220056) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 134700107366420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 855765300040679444) (lf 66526963769417) (lf 66526963769417)) (lf 3408153)) (node (node (lf 981886983751221386) (lf 9150422824656682041388) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 666607517547266056) (lf 13624713411) (lf 13624713411)) (node (lf 15101313232) (lf 6494019610548032061466) (lf 15101313232) (lf 15101313232)) (lf 3490125))) (node (node (node (lf 1597603) (lf 1008889888475185176) (lf 1597603) (lf 1597603)) (node (lf 1333122667527847972) (lf 8412697182392592056374) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410416455883) (lf 8191020978444014092300) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 7453250308979743342630) (lf 17114718439) (lf 17114718439))) (node (node (lf 385055) (lf 1035937872303685643) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 8486511200076538052698) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448525) (lf 675621314945531924) (lf 14027448525) (lf 14027448525)) (node (lf 1007675) (lf 7674737355146901635140) (lf 1007675) (lf 1007675))) (node (node (lf 84022336846697872777953286) (lf 9150404799263056248856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 134701180977188) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 891795194289324054) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 792708304429383688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162274341) (lf 855774093314916384) (lf 59930162274341) (lf 59930162274341)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 8412616119798322495546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 7453178237092054122508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974947) (lf 7674737338654227218470) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 9372063007504822370404) (lf 12282388627) (lf 12282388627)) (node (lf 745555) (lf 855765297221861396) (lf 745555) (lf 745555)) (node (lf 140204243271870) (lf 999910174259609674) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 13745439023113) (lf 8265060162915189489688) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705583) (lf 134703328460868) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451407) (lf 7453340372176197894166) (lf 69825364451407) (lf 69825364451407)) (lf 3506485)) (node (node (lf 2885984291) (lf 1116992771199516724) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 747672311913824264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798918) (lf 108863999754272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381))) (node (node (node (lf 110510650499205) (lf 126450682724363) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059277) (lf 8043699260418551283784) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 828752500785184780) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 936842187961401386) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1144039658134208523) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 747674512212148236) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577716423) (lf 8191093040436098662420) (lf 16577716423) (lf 16577716423)) (lf 3326217)) (node (node (lf 84122707067016) (lf 900814488306352172) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200551833775) (lf 6272523563778688778248) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 936833390257373210) (lf 140202699612319) (lf 140202699612319)) (lf 3326271)) (node (node (lf 6778429477) (lf 981896874993221684) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874311) (lf 7305793433487435923464) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 114356189265952) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 1144050653250650164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 936859236700815496) (lf 666609712812425228) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315497005) (lf 8191210142822503530532) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787525) (lf 1026922978950807610) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600047) (lf 9150566957436944203852) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7453340366678639755276) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 1071965575314260038) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 837753097467363352) (lf 3556974613) (lf 3556974613)) (node (lf 16711622809) (lf 134701180551200) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987383320) (lf 8191264177221939052564) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3375389)) (node (node (lf 1812111373) (lf 8412616112101741101100) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 855785094605422618) (lf 15504023779) (lf 15504023779)) (lf 3260753))) (node (node (node (lf 2483101701) (lf 1143997877296545816) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 8486511180285328752694) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698520779) (lf 828744804203675660) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 792724800862027814) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 1144024265844047944) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 9371972930014716657754) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 6272586620770541846548) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 936856480538820676) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 8264979098121896673304) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 134702523793446) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 6272631657866327261206) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260715)) (node (node (lf 6375858207) (lf 8486529189186280128556) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 74772696530952) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134568224772871192612) (lf 765703198936973344) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244383))) (node (node (node (lf 73735) (lf 102263909990452) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8265060181606887161914) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 738667307118886924) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007699) (lf 909818390100131878) (lf 1007699) (lf 1007699))) (node (node (lf 2214731789) (lf 1026943869671735392) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 1103463281693196296) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 936830091722489876) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 1071971067906293840) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 9150566928849641881624) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 134703462809670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321435) (lf 909809594007109654) (lf 15101321435) (lf 15101321435)) (lf 3424567)) (node (node (lf 11208532131) (lf 981886979388424244) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 7453277314084833198088) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 891817184522125344) (lf 131407143526599) (lf 131407143526599)) (lf 3457383))) (node (node (node (lf 7379382255801213173892) (lf 837769590141796363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 9371864833728054919240) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 6272640659568023879692) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 7305766433879904206896) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 1117019159478976523) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 134699570364428) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830104774) (lf 7453232284685629177876) (lf 135254830104774) (lf 135254830104774)) (lf 3162383)) (node (node (lf 101165338624136) (lf 1026915279751774252) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819308721) (lf 630578721601978376) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 6272631660065350516762) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 94569074278532) (lf 1117004865827602484) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 7453376393276635529224) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 6494001601647080685604) (lf 8121032807) (lf 8121032807)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 83572212269080) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 8412553067204515938358) (lf 7046750245) (lf 7046750245)) (node (lf 114362699776136) (lf 6493920523659648335884) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438291503) (lf 8191246171619522560036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918813498284261508) (lf 1116994970222805003) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468655) (lf 9371954907919625748556) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 909804097522712588) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 114361558171728) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 434197) (lf 1008889885857579032) (lf 434197) (lf 434197)) (node (lf 34638576050203) (lf 134705073340448) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 936830093333495828) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522845)) (node (node (lf 156132396138508) (lf 8043699245025388494892) (lf 156132396138508) (lf 156132396138508)) (node (lf 8338874188302428700867) (lf 7674521149379438624776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 7453340374375221149722) (lf 1892579) (lf 1892579)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 837764098019508268) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 9150611981338590085174) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 6051225687487578062860) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 909828290939273254) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695889) (lf 1026932874555457612) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8486529217773582450784) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 7231817312605183361044) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438225983) (lf 909835982286176326) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671562903) (lf 9371783742546483036184) (lf 10671562903) (lf 10671562903)) (node (lf 855786745484361882) (lf 1103489672657010736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 7453232285785140805654) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522861)) (node (node (lf 12819095703) (lf 9372062976718496792620) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878649893058) (lf 828752500516749320) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 134155788370084) (lf 909818389160312864) (lf 134155788370084) (lf 134155788370084)) (lf 3342687))) (node (node (node (lf 1122439) (lf 119852807651339) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 8412697184591615311930) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 855760899175350284) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 91266445148198) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1117015860944044043) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1103489669972656136) (lf 1499191) (lf 1499191)) (node (lf 5973254165) (lf 6493992585651732906004) (lf 5973254165) (lf 5973254165)) (lf 3350935)) (node (node (lf 48930482233353) (lf 9371954879332323426328) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114325179) (lf 16442523736) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 738675003700281370) (lf 17114603743) (lf 17114603743)) (lf 3440955)) (node (node (lf 11476983971) (lf 1116994970222805044) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 891813890416492552) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941351) (lf 909835981346619424) (lf 135805726941351) (lf 135805726941351)) (lf 3309935))) (node (node (node (lf 1138699) (lf 981884783653765174) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 8412724213885960978504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 7305658327697637818380) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 891809490222497840) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1144050653250650123) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1103473178103300116) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830006422) (lf 765693307493105684) (lf 135254830006422) (lf 135254830006422)) (lf 3293455)) (node (node (lf 6107389979) (lf 6863008545114027376684) (lf 6107389979) (lf 6107389979)) (node (lf 12752224432) (lf 6051198663690790535176) (lf 12752224432) (lf 12752224432)) (node (lf 53332287299617) (lf 7305649328194964455450) (lf 53332287299617) (lf 53332287299617)) (lf 3260743)) (node (node (lf 1026915284114751620) (lf 1035947767908483124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 7674755336560062316552) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 747687705076613156) (lf 7047258185) (lf 7047258185)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p30499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39e482fc22117d541766c5905b974e08846ca471383021c4c11f50598aea415e268853c9fdb18a436947139fda1c4a82ac2e11a8a08845ce476d8f7a1db2829ce7304422f823c4c7710f1141460228f2a80eb010c03a504f891611a2826c0f9029a04ba825c02d0789412604581bd201d411e0eb81fca08b0f6c27e46fd816a1bf43ee87b90aa13e467c8823e9dfb011c77e504380be011403c504187c6129a81fc6fd016940f60b48fbea07709447cf503981e6121c068500f81e6122406846f18de2025203ac16500e91bee02b80b500ae1bec3f58707201e04ba81bc0850e8940763bc86e68def02d480e86f6a06b03cc81850338ef61e1e3fe8786a063023414c80d085770aec06847218e061fec39081ca8efb02d437b86fb0ff61fac373877d00da001c1e5502f85fe0dca816c06305360342815c49b0c9540a61fe84a0a04f12f43254fbd9f7a072a812c1af010603f41708744a04700cc04a501f88e2015c1c5901ea043015c80fc3f1079940763fd87910945406e075864aa033015c1f883d0a02f130406847018e0202d280ac7350fd61c1c09845558d7e1552809c6bf06ad04c602b81530261404607f8128a01f0b7c1084f078afa3c1a806c6eb0f291b7e36f83d0a0171bdc05a47e790061f9c330500985720dfa803c31f06a5401602b8039080601b2801c57d094d400602b815302691dae3ee876a9f1b02d47c681ca8eef1fac3bb4fff83b209f27fec0ff1f851e0e3b887828de31bc405a4ffb83b207da7fcc6f901693c1e05a84a71e0e1bda7fbc29f0c853fd615c827c9f37075c7cd4ff38dd61bd27f8c0fd025d3dd60318f748473021411c4fef9fbe08bc39887f48ebb200c3ae4fed8fba1cda7f5c251055d3fa604480eb04e63e1a7f3c29b04213f9634f8fe38d661fbc40188009fc31d34398c7e30e613eae05d80c71f553d9e267850d1ecd1b8e37187a49eeb0a6c7ba4fdf8cfe1a7a7eec23b1f133e2439a47ad90061eb27edcfa70e693f6630d86448fe31fcc3f846ff8dfe02d27ebc4c30b211e7e401879e9fab0b0c16c4fd385860b5a7e8c1bb06e53f3e2f78ef49f9b0b141a68322901b203c4068f5e8eb70b0c191875b101e1fb434f4fcb891603427e4c4970ae93f1e0748f9e9f8b075c0fb4fc380c206fc17981489f730b0c7dc4fc184763e4605a8f910e653efe07480748e571fac3954fbd8e4a1bae3f586ea9f770164098474580b21d127dcc2d71ea20c8a7dbc80f0eb53ed616b8f7f9eba1a7a379c7fd0de53be633086b31df21f923e4c6611efe1f227d9c7fd0e651bc637b87fb0de13e7e0448f9e8dbf1e0c05a86df0e013ec637d80b49f5f1fac3be4fad87160f4a7d5c04300e93ea6047848501a13e967d280b49f473e8c05a4fa78fd61c1a7d2c7070fd61bea7d1c6fd1e3e04ba3a2c0b50df61b6636c8707026d1b7636e87449ef702247bd4fa18ff61c0a7cfc04101393e760a580749efb02d47be86e69f370a9c03182f104213e663ee87129f2f06b40974f95854e0c327c9c05f00e91de63fd87789f231ff437c4f8f816a3e367be87209f1702d437d8f898db21c1c0984f87809602727c2c16b00e91c2638487dd0e593e0e38187fb0dcd3e0620884f69eff203c3f2472f8dba1cba100c04100e907e60fc801b04010636045818c9efb1fec37b4f7b809202727bcc0bb017a0dca7bbc063054e3dd60eb821080f7017c03d4f7380c60a9c0eb82129ee319fc3618ee90d393dbe00e8f6d805e07da780c0471e011ffe3ff86b28323022c0c84eeb8cfe3baa7b5c62f0d9d1d6634c831302820b3418546e58dca1d627b4c21f05c93d467a8875a83c307840f186769ecf138c7b2c7a50d421b8e37187f69ec705041864f6182fe066a7afc67f1ea93d763f7874990061d22352c6990d493d6e78c80309eb3076402581fa8d8b1a1c3624753901e1d4a7abc79f10061f027aac6ab0d893d4e4068f51901e1d1a78dc2d90e971acc78d874a9e9f150c35d4f4d8392160a3f4c7e90cc13d2e26086469e931c6c3d0c7f30f411eae3d5880f0e2d1c4637187109e8f1ec43e387629e8b203c3d546a58cf21a92370c6e10eae0b9a7a1c71b1e831fcc3a54f3f857a0ad40684f3d8546093a79dc543086e119279cc5811e6f1fc43f987c28b7b19ec2de4f35803200b41e04f3383b6076419e4f3183b209ac1274f2f86be0ce2796c4f109d20442795c05f01de01d227fc39509fd3c967928c0907de2fea792cf2518160fcc5fc4f2986860cf2793c3450d753c9620283ed17f93c8e032869507c13c863bf8f1f8fba1c2278ec0c5019200c23e6c6b30f9a3c6e3f988049e33076c0ee86769e2f1a2c3524f158c86192c14f8f13892e0342788c54508d13c3e335867109f53c3623884a48f6b1fec3da4f0b8a8a11b2354c6790d513c2602f80ef00f13c1e3fd879089ff023c246843c89f313fc33684f89e0b161c35d4efb811e0e3c77d4f03890e0194206838d07c13c0602f80f1082601e277fc05f090e10441f04efd80be03c420980769df7114c242843c9df3203c3ff4ef783be093a77ac69f0b663bce3f787cb90061f2a130c2611de31acc39d87e3100d3bbe2a286ba9ddb12c426280d09dd71a7c3618ee98fda3b9e407880c9dcb043c0c54ee38ce219b42f485e505520842770c6010a1e1a8a76fc6830d413b760ef82a10431) (ReplayFast.packedGroup 6 0x3e9c09b430f861e37246ca81931a023f740b58e72861f418411e870304463aa2183c3070cde0c3a11ec0b505be362c7258e2f1c6a0c7c14787691902095411e87370ed63f9a734c0fd026d1da66c58e4b035e38bc147831f1c6a02d416f80891cd22f2c3b48d3f00c236fc1a981930ece33dc7d9804901fe08fc0e6880f006139a67258e351cd2405237dc0630df5203e00e90068de30204378475b8d061d6a405c0e12051202623a90028aab120c2aa480785264092402c47b1f59200e3558eea8ffb069c826420181de08023fdc065207104c60d381308fe711cc81047e98102408a3f2c6af1f711f8e3578fcc8fc31aac7b846c58d561b12036c05700d9148e35685228a3f1ab428f40958102025211dc085047506060418180879f01741e743cd80ba0f32214c08708510f2e02e83ca87a701741e943d180ba0f42105c05b041504de02c813682670164099413580b204d2097c059025d109e04384268857021c215423f810a08fa216c08708591b0635586c086431abc19045258d5a1492290c6ad0a410c9e3578326864b1abc19243238d5e0c8a361c6ab0d851b1e35586c6847b021411e47df8cf23c5a03ac06100e91f763f987e88eaf1fcc3ab47c790061f923c5c8030f151c6640187188f0b1fec80547738ff61e123b2c7730ec91d463b987508e7f1dcc39f471f8ee61c7a3e2c7c70f891ec63e387b08f4b1f1c3d2478f8f8e1e3a38ec7c70e391f5e3f187d68f1b1f8c3c647cf8fc61f3a330c80f0cc11dc63b887e08f7f1dc43df479b8ee21e6a3dec7bd0fbd1ee63ee87b88f531f743d447278fba1c9a30cc7fd0c311b5e3fe86d68eeb1ff43ba46b390161aca400c8090d651f9640086b28fb7201c35946db900a1aca330c7e50cc118663ed861880271b6c00946d78dae004a7f3c31f035e0a3c1a94f9781fa01647cb4fdd81d201047c94fbf80c63f9a79ec08d1e793cc60468f30887b023c21e40a581120292050c089014116fe33d85be8423018c108421980c6086210ac0630429084e0318212842f018c10b424f811a093a77bc08d1ded0f8603283e0829301840a4407780be01da03ec05f00f9027e044809e813b022404e40a38112028a2e1c67b0b85170633d85c080f3017c03c46a78cf21a9a772c08b1dc9062e045818a8313022c0c4418f8116063a7c3c1671ff93b760228f089cbb018c76e470785563f2a36cc05f08de03441558e5d08ee120438340b58db202d47258d9f1bb23f7473c905f1f0e05a47434f87808201847df40b5a07a02d47c38c89991236527c3d0531f0e362a829cd41044239b65da8733832a2dca05ac6d9016a36547398dc9032634040b381930e66340205ad03d016a395e8318e2e8e771694018472382be39b237cc7e30e7502d681e86d9016a395c7c387230df2059c8294e579b1636fc0c98cf702ce38fa05ac0b51cae3e1e1108ba69caf1c8c37c873381fe4172391c19304422ed237cc221171502d6042828900c22f2c6c58dbf01be06bc18f819319ee03fc0a480bb0382396405a87fd0e663e1a05ac0570df21c8c3b380b506aa15340e5815f1cad41c61a28278a0d31aec3328610a07b1b6481e8d9520d2322664481951b9141a672a8e72a07b1b64834903c990b06546425069a0c241a4837c2231b4d41a6834906d992241ae0ca8dd0a0d3419c030816902923eac832506781fe41968328195032630a2832cc65032e3352830d0611caa3662830c0e900c2395403a905b9ba2064c682503d9b1636fc7348f9d832a3202734ce3f1cab0104030903c8db31b6472a8e4b1cf2367c7348d4f1bb23e747eec195192d3e766cf80fd035a020c81d804101d2017c7ce8fdca07703a481d4fdd83a20a1c02d8fdc9cab39546ca8e351cc6351482ac083035e0c7c07e805b0526074417090669cab1c0c7268e551fd736447cfcc85032a371272ace551a523e1661c81951a6139560e880850512395462780d904aa08ec39987fd0e860aba72ac2e103660744042805b05120c7c8344e4d9b16350664081951b7d1d0623f87079caa1044726470380be03a402090150e0e36446a08f9d01d20a247f887030ff61d046e280e31fd63e7a383d0550e0e34a23f5c04101d2017c7ce470785c206cc0e8804101d20a246b68f850fd61c1c6cc4f85810a03a439a903b04751c1e02d805f0e0e41347c28cc0a0ab07440428289063e08fc39a87eb0e0e0104074805f1f3a0104074805f1fe2352469881931f0a32aa7f8c1af00b60b847f85015a02a362a7c4c0591f11405602080e900be3e7469f80fd00b206bc717831f01d20a247c48f868db31b648305007805a04a2389c0830e251b6636c90551c6a38bc5e58d8b1a7e0c7c0d780fd1b7e064c67b901500920214144823f047a07340e7825103ee37f27c3c085011208fc11e81cf04a23e1c6fe4769a0b606bc02b82891fe21c1c3f58769200d416e0ab8e56a0ab415482d505d8092048282dd06520b51b6683086d920aa38d47178bcb1b1632041448085063e037c12a823d0e661ff43a18289055d1b6682e9061010606bc8328e351c5e2f2c69f8c8105120c7c02b80fd04aa1b6411e5065835e020c02d829320ca398c6a2831f03a241a607e9067847e1b6636c8734a0cb0a4c02d81af0106418c18f81d1047e1cd43f5870704422e7407e8136a0c708845e950619c96)) (q (ReplayFast.packedGroup 6 0x2b8e61c8ae318ca2f4c06e8dc498cb2b8c63980b495c730e457180d501ba32446324cfb86ee3742648cc3915c603745e580b51fd208746d84b73890e0f82571cc39179602d45718ba716e639b46cf4b739d4a313c06b8d6c95c730e45e580b515c62dcc67d8e091f86324267dcb731c12034c03a80a9014e35540e88d4901fa37f25b9cb7320c9324664880d71ba12dce5c58089053a034c02083771fba01e40b88e0f096637440728e9895c733ec5e58c3901a602d47268ae316e63f0c6484ae3816a2f2c61c8cfb15c62f8405480d31c9a01d46c54ae381a6350413a80491f862b8c5da80e517fe346435d4cfb979630e405480b503a2419467d831f047e1cd47d38ff11b2a2e2c6ac905a9b1707446c581d117d62e7418f8ff11fb608fa6c5cc911f8e094411d87351d0e362c6a44b8b9716064c5da4d959a62064c6554cfb9a1a064c6ec4c39987236445e58cfb016a08747018fe91f3d33ee61c80b517a631ce7328d911f86365467d4c39979602d461c8c731cda369c803500b88ea1e12803c37720d9383e03081bf01a1369e10e83771fd2383a639cc3918e62f2c1128da69f0b0de435d4f178d22157c3684e4b880e01b46c0c6ef192f1e6c2534c7398722f2c112821d016a360464b80b5179630e410e82251b020a340e8831f047e1cd47d38ff120ca3e14639906d009e3c5a639cc73032a36c2711c1c1029136067f48e22992f392c64b4c39979602d461c8d811cd9400e31f86cc9f9b06646274fc381de3e22736c3771b3136066c080ef01d639b26c0cd811c130ddc5f04d819c1236027e0c1691f8600647c94e099c1241aa7cec5990b7938260488f9c9b0338246c0807520c93eb6314860e9b0306fc14e828d03a2016c6ac8dd1034a3602704ce0919223e768328f8980863f32704c3771f120a340e88d4104a208ec39a8fa71c1235227c4c1a5035a34c26c0c05f010a02247e380d104a211bc7e04c39816a30e407780eb1cda2e9a61ccbcb016a30e46cf8ba71ada3a946278d811a52066403a8cc09b033a946278d6d1b0206646604d8185c23a946278d6d03523e246c0905102d636627c4c28d03a2095c11d87351f4e04d2752cd6d051a07447e3825104761cd47d38ea51a5235646cc4ea580b60b843fe8cc11aaa366261ccbcb1c9a30e272dc16920a13936048828d03a206548328bb51bb20c7c11f87351f4e3fc403a8d309bfb3e2481d823a9ab3017c0b48200987302d45e5828d03a2021402d8dfd1b7e30e45f58b73063e022411f87351f663e9c7fc8ff108de2e7403080d10382300c23a848317fe34e63208c0698730a340e88d391872325a69ccdbf051a0744042805b1f8e094411d8fb31ff234e46ec81931a1a3a1c6aac05f1c9934e602f808908de03440e8828d1f8e094411d87351f4e010404f8d39097201e269ccff11a7207046aa807508ea345c0c98de89a733fa469c821f1ab139360b582009bfb02d414f860e9b7f06bc0d28dd89aab3a946f28ff10326355403a8d149873419418f8075047e30e439a8d8b9f4e3fc26a0cfc7013a2ed40248fac97af033c2654bcb9c9a02d45eb8bcb1fd237f41158e5a97af362c6a080b51b1636fc5eb8e3e9e270d740684ed3853a070c8074dc98386372274dc59f0c2139ce2bf84a09c6b0e1c1e54cf78c5603425ebc05f040205ac0c98cf6816b2f5c05a8e729c5f014c1e04707837e01843834deb8b8a0f826e4c2ab1e25327e2cc86109913057c74d4c059da6120c76740b5816a3e745ebcbd719122f5c05a8c05193e41ba680c2c30641327e1118195193d30166b68deb1b8902d66c580b51c5d2f5e6808c051c6a37245eb4e81805e07f2009cf1f0025395e24384ca9b9308947404c059a02301472b4d9583263712602cd01180a365268cc0ed08c6027a680cd01008203a468c8d911b8a3e4c0b590029a33010407482851b2a074468c8d6d1f26052c0b58169198240ec69480f90476069c7c44d199b2a37ac1118fdd02d6064c68c4d95816a362a680cd951fba05ac6e481931a01400e0c98cfa9ffb3ccc0fb4feb85a604827e6c16b1f253ee62788b9c9f5b064c5c54deb816a088c6f54f9d84463a72010c02103ed3016110822318093dc624a838d07c13afe76885cb1d7d39e634886cc9cc703fc0a44e59835a382607e8fba9a8b130c3254d3f8972192a3a0c7910941073e3e685b6816b02d46df81cf1a891b661c683c2839f3e746df808901d23f7471f814b01c60694142808502d234fc02c80fd039e37f482186d91f15073e1428253039e3e2411d46d98db2070c72c84750e8135166a28bca87270e4c1c886769a8b08b472d47678d22157c366430f85ca08f63a98746816b02d411e830f1b2a398c73c81d1051e0c7c16f87668e87010c7c9430f861e3fac11e8287061e07446a28fb30e8638246b68c4f01ae09541574e09847a02d416f81d1050e0c3c6a287370ed638247f38e4b832a3762704cfe7192d351611d8d4504aa313a396c72d1e3e04da6a2c23f04760c7c12a8c96861f08f405a82df061e392c73c8d951cc62f5c147831f03a208fc39a8fa7043a39cc704804b1b92064c6808eeb1a8a3c5e07f816702413bae0a98f969c970c3c11e8e4b20c53aa634c83109c9708f418780b520be074414382df04422e9c640c31f0ecf3f9c11f8fb30ecd1da634c83088e07) (ReplayFast.packedGroup 6 0x154a74cc1bb06660622743c6850d8539b614c82671ccb0764127480d901a1fb2726cef30d3d37b60308dec9c13110c2208c249c073f8c76f47338e660f2a6fecc2d02ae304a6f6c06509f10ba624a86cc85c70b8c32982e89bd3013c0934de78bc208626f2c0e108e237126efc08d054603426eccefb1851374607c80fd1829371602c8f8a9b7f014c0184db1856e0d1404c827c9b4f12042e383cc9b4b033c05f8213003601e26b6c48d1ad9367e0d38fa502691f0e2c087c10f861e7c3f884e709c60fa4328869c9b3303ac0504d9586b20b2c19b4d91869a3b7c7748f549b1716542d9412b82020622092c12b003204926b6c39507c10f1e38f819e877f0efc00e83c691ef0e3c1e0432986521f7c47b4d598f4a200268cc54b0b052f863cf87cb0b62196c27048fb8cf61aea194c3290fde1c645f048db8c361b02457c6990a011d6e34c830a86530ca468c88da865322bc7eb88af0eb61ec440a832911f619fc26186430b1e186c2a486c0915f0ca447d867f115e14243504d578ce216fc2de805307220f026aac3b71f39353e21b82009a931d7c7a08fd49a831a640a0830a9a7309247944d318b32182a694c3470671346e2a184370a6d346619488fb0a0a239a68bc71d100134362cd85bc9a0b1a640a084fa99f7167401845238a96148a66ac4cf19231ebc5ffc7a109c5239e33f86a091931fc427186510d4123062ce859b00612266268853886530ca446d88878abe221a15dc2b30575221e3148e7890df0d0c35d484b8c6e0342418c11f033d1d6e04180870a822322194cbff065223043b180810e3a020c0ce81c910621d7c3ab8f4119aa239c35c86b118ca0d1c1af83651132221c64882c510960ae41c1831710de23dc3ad82d70d063da2464cbd3119131963488c0291830ca435c8bff0d22020c0438c650da215245f087171e8a148c46485431182185c804884a97c3020c0408be1033d33561948bff0d22020c04386131182150c31488c90d9e2f4c3d9876518c90ca65ff86910106021c04283291132335447386130c2a230442586290d9a1b3c2a48347064a1d8c3d8852311923c9c21b86650c15335619488990cf63244793884a99833edc38b4c9197fe1a440418087010a185c46085990c52182c3668c910d9d0ca63488cc111ce19ec35d85990c52183419486ce99832ffc30a884b0c520d0c12486bb0cca1832655c2490c1932462a48347086e0c9446487630f62148a644c5990b7d3216348835f0ad21b42640cfe30d3931960418085068e0c941af8898989f092419b4bff8d222ffc44c8c0786be300a602c2b90c8d2ffe3578691010602145ff8325068e300e31486ce97ff1d943594bf785860c9a5f5cfe30d412f8608f886e97a7133c2924bcb85460ccc7e84bb5803207da5d3c5430a792e76026809e9717013c0fe480580b22014790813695c719ec0fe47eb8b3e182a3b5c2890dfe1cee3b683528e6f00e41f583cd0e67407403647238082027a389c01f031518760dc8107031114c62988ee486af171c31043558d221b3a158c1b305c204ba100c4d10a82155c29b41c782ee052207dc0db007a111c04a40b5816a2b8c07d81c717a61c8c6e241c79b2237140a5805f0402321207dcae301f601a407d8ae3029602d40e38ba71ada017c06b8201189d071e07d8ae3016a0ac40e38be101f6034c6328ae2838f3f0c0e38bb4856332445c540fb95c60d5c07d8d6d02be369207dc35717962b8c05a80fb0e2602d45718bcb06ae0ac41aa861d02be3a9c158861d02be36fc0e8805b18e61904602461d9b7e074402d8dd91bd231cc241873286ab36fc05a8ae317960d5c15880fb0c3a07041aa47358b4e1cea30ec28d03a2052c30e80ff02920b7c278873702be3a9c18f823f0e6a1cac75f820a8e6f36fc0e8805b1bb2377c63984810e6719046f647138e6e1c4a158c2b101f61ccc39bcf8719123742399c2b10e2733ec0a983771a910ac607d8dbf0e6e1c4c0e0873303a2016c63982b102be3b2c23a8ece8e2736fc1aac3550e261daa2eec5d70bba19da3b5c1d1051a0c7c11f87351f4e1fac69847378296187407f814905be1ccc14681d119011cce6ec815f1d4d187630e871382be054c6ab461d9a62055c6f343559bb2054c6a740fb851a074402d80fa8563379423a8de881f71c4c5ce814b06ee36fc5f5861d063e31cc158823f03821cdc3b5835501f6190439947139a0a05646e8461d973a052c6df8beb063e31cc158823f03821cdc3b583550c3a03ee07d81590e26153c6f4461d8c3a34525f5cd0d02b23762158c061063e31cc11f846f0e6e1dac7f382df0292009400c906701d60344158809c973b2e74698815919552e760a7815319a91fae07e82e1026d1cce6868d1b1a2e06bc2418c728c3b11d468b435797962b8c05a87eb174e2ed45c58be1174e2fac5fb828d034a074402d814b063e31cc82a823f173a1cd439b872b0ed61ccc0e8828d01fe0d5c030846f01e6022406881c11806120c69c435781960a7c0a48c0705be082c30e835697ef2f845ff8bf717d70ddc5f54bf7834a074402d8c7308ea11cc6018bf720aa3ee23f5c0b50fd62b8a632c14b0e851fae3f5814b18c91fae3f58d6d198205346948d991ab23f323f5c7eb20c932460a5805f04024192639c085051e0c7c7c84c6581de1d0a61cc54508c9))) (q (q (ReplayFast.packedGroup 6 0x95c47e883e912f0b0408b82d890af0b0416c42578fbe1f9411e80c3004e095c43c8211175a1a0c047808d10ae225464f88970a0a17f40f68d7a98db141476f4c498d2a41125d6c08f011a185464f889690af3f9c5d68c4904a2005c01386bb0a8a224404981f710ae07ac044808b187e30640c98c569893005c013867b15c6215c665811f15f52eb61288017004e0dd40fb8857069607ac08f8ca705c233725b7ccc7032a306212bc257004e094400b81f71892030c0138211011202346368c9916de31dc0ca8db696df0224046821d16de06545d64c99816e3e2462d4c6d811a022c6c2821f1b253126046808b18da35da622c34d10052216442834d11e1095e11e87df0fca009c128808f0112005c0468c4506ee327c30781fb0c4e312418f825718ab17dc2fe88e884af326412b8e1898930944013801703f6030c10880890116310444285fd03da360a620cc4104ae31546be4c41986a31041708c48878f0f1c359427b8112022c13d834a988b311435c80c30182359c1bf4c878e963f4a62fc7ef0e923f4a622cd2501120234045837918be349c64380890116095c1298c449a4f0dd47f38d2718b5317e1ba837904a2005c01381f718be31b47f38d27863e0d2a665c1eb03da21b265bc08f011212f42344c5b811a32dc62d8195032e332a62dccb70112023460e819318b531b6044808d18da06546d54d25811e023483448c98a0a200436d87a5119122fe047808d0c2a22fa667ce011a6e0b846fa487f899e138a100c20110fd240608c811f103d1f9611e88a1111a1f940bf88cf10e60b14047808b023e0b643a38ee71f3e1344480853f069a333a65ac4e319470b643d3c7510f4d321e621825b1b1d317e044808d011630fc6bb82551af11f966438c5f10e607ac3f24c8798be223406180270116321c1088c5503d621ca643c251002e009c0fb4c5f909e23f67dc88fc98ab35d41708d2684f732c41708ca31a4a066461a423d818603040448025011a052462a823d18be32d41b98f9f190e0ddc18b8873119e05fc3f281e903d609ec4274c878186030462a823d18be32d41b98f9f0d221aa444688cf058a05fc19187630f62321c32886890a4223e42a4862f0d99321e62a8c5f047a0304354888d058a030c65a83731f3e321c4674cb5804a03040a48cb50112022c6e68d96999f15243624cb582ce0d2a658c0890116358465a81991881317e62a80c1004a052411e8347111222341a68c65120123f61a28089002e02340138f2711cb2b8c13f4889862e1aa211ecc5f18aa0304012823d199e0d1c0a4808f011a32c467e88e51112183a472c17f11c9222606180270422022c444834d1ac6189c47e48898d5e023c046883d1f9a1f6c3e78c9f0c22167c44288890bde07b46c54d638bee08246c64cb7811202340458c431ac6066465b4c5f9f7208f2472cc9311ca317a649c8d3069a21fa472c08f0402324c1a6850511c940562cb86769feb005c01381fc9fe7408c34f4fb98d7202240468ff4917f327c45f4f9f811e022c26885690a7d211e35787c69087023c4218201108d333e06180c1047a333c6b3c37319fb023c0468fac999f00940608149069632c635c8ff290f721ec6584c87825a408211ec0c11fa2315409680c31fce08f443f82c5190e0d1c1b990071f7232f63419024990f3f4443f834b069a234c78b8fb9202a317e044808d063e321c0cb8cfc869702241a5887b9f3e333c0cb8c5e869702240458cb0847b3f9c62a823d0b16401c2a4834b02fe21ec80a46e18dc2204a658ccbd1acd21ee0bf84cf0a1214843d987650fc63f5c45b434b82fe40542848fd710f508f67f38c55047a324c0bf9014847b03040128149029604b4044808b205205a40bf9015203a21a4284811f182a2dec11e8cb100660354036834b1f7940760bf868320394056044808b202a331280ec5051eca4072814c17f0112022c6b28c47033232ea812c2e70d42408e37287f8a04305fc19186e10ebd4076044808b099e141427190159ae2066462950078abe162a7e6c08f011a18547e64ff382ce0df27f8c2c31e353f9e012801702513f6e2a585209fa3023c04590568fd300cc0368ff30fd13f3664f8884847b1a0c16282d9047a0b9a7dcc505118d324e282888298a306640c98c5098b31f744094c55818231540618c5919260dca7d2c34505720e0a5ffcbff0db5374e6ac84e09927374c64988949ba71d9c2af858f0b1619046cdc6b90705324e35488a10a0a02240458d9b192606546e94dad8c52191a6bdc69d0fde33263e587c70caa16ca62ccc5518b2215c00b802706fa0d1441f81f703d636b262cc089002e009c045837d068a215c41f81f703d631bc0ca8d7a98ab0094060814918aa0c5c4504c5590f21a0c42b82c1004a03040a4816702d2030c013808b0422315462c8cc9032e2e8c6b082251ae533265be82d91f4a332262cc08916d631641128c6a98ab215c0448c550326065416c8b651f4a306a62ac8570112022c7dc819918822da41128c549f73022c5bd82d9196a3e963a882250ff21a7a65eccbd033231227cfc193032a308a634c19718d1373664681951b993e466cd819719253e2e15081df04253e1e8028f699f0604ba779c29b1d9d07960f281e70ced3b3e0eb82129d9711f41c585cd07a53afe2e683d09d4f08b47234ea58af2) (ReplayFast.packedGroup 6 0x155c0c54b8d82aa069c0e54b899efe215a5c3c6931b992dae62d8fd483ab318c0ea48f58ca60b621bac7ef0e92215a0eac1d500be01946888b8883ab40943ef805f17220dd40ea87c380c2017c0b741d580be07541f683e7171a2e1c3e1882f0a2a23723e1c05f07c6008c00a855707822df4230871316d5075602f8b8e83a707540e986608d1f1dfc7d78f1f1f6200247dd43758a0615dc1ba806500be2fec28183751f720f8c3ef80c90172018c02f8c09181a2f3434784cb07d2172c21f8bf308a630047cf87c311e91a3e1ba868e9fcf165c2df4bd98ce219ac27e4bcf97b22f3a728c5950b610dd61ba8fe70816019403182251ca13f9e2818fe686eb0fac1fb83f51d760fd41fb8df107ea0f8c80e83f7019202e47dc8ed50996118465080d508a63b4423c808708be2d7c0318e5f00c2357402a81531b3e0dd4756502587ee0fd469150218e920b727cfc38b08f2032406385c50bd615d428c8f9f07a53446689840b1a214076032901d08160fd474a501d9d260fdc7504d6b80ca018c71e82251d29318e00f8015025131366268d6b032e318a626c19903263132656c1531959334e03280611a5e053c66950138cfe1b022f6c6950b3e17b27e6c4370c153ee67e68409080e3ee47f3437586ea1aea6cfc2e10526367a7f3c0651d8d3f367dc806500be3f342bf8bb29f9b3ee402f806517f53ee61f883ef07da1a3e02f8c0e8bd71a3c2f54f9fa066109a7c8c38b084d1c4e06387129ed71fbc5d1c74905ad2dee5b48b7d16d72d940ca8b7a96d32da45b5819717452da60cc819316d11ba601c806d075e1dd43744ccd824e018402f8ccc9c671b9c3bc83ca9bf7046c2734737870e1cda5e4c06500c6017c5e48dfb044e38ca78ec06500c213f277ccc9905ad34b606480c700ca018469685749d37220410488d89a5b134427e4ccd995233345c2806100be2e5e0a68b96999b0184654805f176132a6666815302b232a2666cccd029e34b2396c72d04152f6610d8bd89cd303e46e245eb80ca018c31785ea9c3318a43224bbd84462ef25d7c1171fa92eae5d58223175d36e6112822d1b7138066818b83044a33ca6fac7a71fa93736031806106da0b2c1884dc3844208747024db78b2e17a26d5c06300c20d941834d978a5a10f2472c6b711c93656376877f07e20f2c003806c9b1f181c30485e49b1b0d0c19c4d85870e0f9c1e54d83808203a403b4d7d9e3a0f826bcc49507c135de6e582211b8535d631d859f0bc9359e153902e9ac7116c6b0c38f087934de34986ce9a4f0d7c2b48190999f078410841818a3a0602665c1b7052e404a65dc1ad1cd132e6146820a996f06cc09b4cb581d201e2649c23b0e721dc43104c8f86823652646c11f02322482636c0630426009c0684c418fde1f2c2d84c3786821aea5d6c62f0d1e1b3247bc6810d3923c634c8676918b010c03d48b98d3213ea452c6510ca632d2450c69306ca1b4244dc67f0d3922561d48be089bb196c26e85b688d710dc23548918b2e16f2447c78f0fa122362df85bd00a623da441c5990486183243ec61701261f6c3c6845090f3152c28f484f87660eec01848438032412a41fc04d01491f96047808d1d3510961048e4684af165c100c3db0bd1045647e8013802604544508879107e2eb4100889518da1fbc3e386ab19fa2292100c013022a228443c80c3004e084412b883f047a030404488bf1122024c61b8c9518f617dc30082e11136223c64684c306e618bc3214013802604543f2884f0402095c11e80c30182023c0448017011a009c045842508d2150c467817f193e33f447681fb06e608440f68c41199d1096047808d0972327c212481b8d1e3daa212c8b3109e00a400b802711da0f0c0fd83a908491f9612b8013022a023c0468c9f118a213c0148017004e23b41e281fb075610960f68e0c846f009c10842018026223408ac2570d51004e11e808f0fca210c45c888304023f3440d86af011201fc046808b02fe1acc3ff871f1e8a2f4c45f887d012610946218c35033e067411b811d022a004c3fe48bf8a8a32da45ec1f105b522e63f288430d5e023c04688b9193e235c30a86b30ea223c443448b98fca095c45e8cb7058a1a0c357808f01120234045860f0c22186c33885930a7a22e430b8093188e18a43ff817f1926234c77386c2917b1f9442188bd0a8a150416286830d5e095c0478089002e02340138c9f0c22164c0fd88b90126332c63748b9917e3be426788b8917b0b1434186af011e023445e8543118e133c64f861111ae164c30a8ef8917b095c45e8093011e02240148017011a327c46b83c50756323a658c7a509c123c60f88fd2910b185c45f48438fca1abc12b808f011a141441d88430d061a843f787ed0f8e3b9c30a8cfd0c1e23c44428c778c361b0a421c5050112022c7e68f91119120f631386449077023c0468c9e8fcb095c0448025002e022c41d8129023e09ee6668cbb032a308212bc23d0fbe1f9412b8c7711fa20f40618027042209ec162868310852126047808d1091210e00b802701163f9c6938505108607dc41d817f023e32c465c821b1965349e41d811f1a4b0b6462dc7510ff21a82424c613193e212213dc8fd01860ddc0138211107a3f9c13d434b8112005c046802703fa09fa13dcc5b06960c7c13d4ca78b6632663e7874c98ef)) (q (ReplayFast.packedGroup 6 0x41a65fb8f511fa5419e40686a086eb0dd476f502f8582047c8178edea0cb0ef40fa85c0883312e41db8418a0c71fc47ef50618f8e1fbc7ef505b8d561f1c825c7ef113521660108858a07b140c2828a88a0771fbc34e5039823e0b727f1c11f1f73139c797c7a705b92d760808128963f2d742bc857f163d34861a3837e9a3b336468e857d1a413c962718ef78cbe0b621e3c11f078d3b66355867f17d53afe7f186a29d4b19fc34189d096bb2c742be8b5c9d33140c28289ea9b73141428389249b231a1c6c841c78382071a639c1af18e531fe0708c7e84ef17bc13b4d9581c236526bbcdb91aed10962fb8424900b11d47524357836a201204ac48106ad00ee01d8094836340ec81e418183620602235c54308d539fe2408ebe901303944044555836e1552213c471084d314e0de8c529cfb06f4415426981d609a26b3c1bf1acd379e1548de69cf703b404f47fd80b21ff273bc3411e5d212630b8848996b010465a4531837a14c2730c2a11ded394e041808517ed393e24b82a501a1388635587da9c3b07c41314e0783ae08426f0c5570b1137761b28d369baf17cc0f686151b15373e14d82169b9b00ac00c81fc8efb1df4000800d0e65371e0eb82149b8300341e54dbd9f0601b26c4c0451f890f3e1c383ce9aff03b40514d71892e070c36585749973074465c4d6b8ad22262634c04f02512e6e5cd8c691ae134be079858e9a4f1a5c2cb85e499a7047c4f44b7797722ddc0cc8b9299370eac5534c7f880e15fc253472381d21c8a63cc04301fe059409141fb83b207ea095c1bd0255316e2d18030884f0e24220842685e70dcc1a0833c832306ec19982f3020e2f2c0c884d11a4e1a4427b403f807e0fec2d683ae98a7123c29985749803169421a860a979b1a542f24bc9849209e25d2c29b042509a61348b9f809a02725ccc3f9088e036c2398d851f5e1e5428384a096eb3ebc1e54b678c2616c213bc6810b2a310434f41d58b2a17bc34f87ef0f961f9c35885b080ab20bc28287df1065008603081d50042015413b83f507ee357213bc06100be2e841f683e7173e2e6413b8b6700c2017c0cc8b9496e3133c2704b698d823ba4350482b8a66062a40cc19916e11c4e0fb85c08abf066464141d3833231e202acb6903aa1c4c0a7802107d600d41fa80f90226018c030805f00aa05bc40c904b16ea157c2ab88371056133c35584e10f3a3d1428f852108f20e2c0d68fbb0e0a1c3436b878307a61a140e981931b812e6e0cc819318a52dd601083f707ea3b625b4cb690e2607540a7811300c2017c3ef816f10652da65b4805f03aa044c0308713029e05bc4174b6996d2008438983f503aa0fdc1f886a30fee1f1481d8277194206642c24b699e4a0082389c0211e4a07545ba802102a2044c032806100be05bc27c8ba50aae2e6c13b871316d12e9641787df0a1e20ca5b4c05f16d12e6e1f98c0096eb2e6c02f81d5176e00845d28c0f07d22fcc13b819916e92e9602f81d5022601840b7802107c630241f28fb917e6316c4174b9b80be07540a68bb6969b069c39dc0f91f7509de05c801508c2027a138c403169900865cd81d500ca00846e782771b8e1cec5e6806504e2378a39dc06500c234bc07c80631b7a044c66980c7003e31340c4831b06ee375c0d9829305c20ac439d870a84ef2e6c010806500c608846de42718812100c6f084611bb900861388b9b03aa019403181990042393c64d82771fd2087470e427780ca018c72782211cf900865cd806500c210246a98b9b081201940318e5303aa2e6c2048277033201940108c9c95eb150c2344021804209c45cd81d515ea3fa42048065043a388257ac01f018e062418d840900ca2e9463f8bc915ea11c47604c7f8172005404f80c7003e062c2a1806508b640e435d4bc9810e088473d4ba580ca007c1438293051a39dc74c8e6095eb02e400a809d04a2069c07c815901ba019402a8ff91f463ecc1108bc9040a2e9411c8e6084ef064c0328da284e32e6c0ea83e30192031c05c8065003e35fc265802104e209dc35d85430316313213bc06503322bd2138c0c901720f8c265806508c2118c35d8b4d08062d5a010c27703aa01940318021033231fa010cb9b00ca35ac110821d044a008473f82711c41008635c86b700ca00847c28e0684ef2e6c13b81d4979337340328bc9043a381a6bfc0b9002a416c5cd81d5033235fa010c015004135fe032806318fe089464e4bb381ba072a13bc0b9002a02740c980c700ca018c00f8277068606246bf821d1b112e6e5cd81d4974b02e400a826d01392e6e032805f17f6140c02f806500c22e6c0a88113018e007c0b78bb3105e2e945c884f89767017c03281931765417e03280630d2a17a282dc4bd013d415634a8500812b096c04a50538f0e10a2826c7bf0aa11b8e37186a29d171d4416e4bdd97ba2f7c2008e8a97bb0fd41f38bdc83ab0754825c5491bd9411634f902f9eba0b62814c3f307fe2fba792c06500be40a4792902f07da302a81ed03d1d62102c759503d8802100c763503b87d60fdc1fa8ebaa0732d4c1fe8b4ca0530fd4814502f80ca017c7928c0ea0530fc41fb8ed4a04b087472f501d85ba3e7e64c85b89b9b0ab41108bc89a2320347ef4c5b8b22008c00a854507813006032805f17fb2ff41f38bf4979b02e400a809e9723) (ReplayFast.packedGroup 6 0x476e0048784a39f0ae41404d3385560dca5d0cbb7174205646994bb7829a053c5db439b873610f289ed13d0a1e473a28dc75d0fce146c19151d982823d8c3ad91d7854e084a8eac49307c1474e2cc8d310c2207648de51d187d22fea8e7ca210a0a28928dac64b236a19128e6c697236619da8e5cfb9142d370e2fb8a8e97ab2f545df8dc31bf108be0f5822ea39307ac7e951c7861a042c33b51c5838613e28e1c2ef09f947061f7840917bd46fe34c9082a37b1844316824ea37714144ca51b98b3218447fd85bea36f29145f551b3859a46ca8d6c99b0a0626ca5ead1ad17a946d624584caa3670b3c01851b18552084a774c67f1dd12da633f8b68a35f127c2c251ad844e086c5e351ab97ce39d41108e46a353213c8d3c69909aa0b3c33b519f8a92418a542ca85233d46966b8857503823aa2743c13d02dd1b1e3638e871572152c56251a3827e07127b1c6991ec546860a08306a33f2a442818ac8950b14242828a8497ab38c46e18bd48efb01743be47578eae204a8cec103020a19da8c8d1911c6208945ea519b85860b0450e51998bee23628cbcc5f1fbd31ce0e88c72a32b082456251938ac2051c280513f8d3e3f7c89f5191844608b45e34fe19fc20b5a831d06320253c4e1ad8f1280470054011805f00ca0f1420d518f8a1214344845165899e45928c6c6950bcd462e7cf82d6a31313f471184f6a30f107485b8f92a24b07c48925185937a07c450951838d2e179a8c0c3ab23013c5e1af8f16a2cb45943ff5181875229d2369c5630da512fe25b8590895b12fc25680d09df33be42d94c5b8d2a19dc2d08c5aa2ff1e6c3944d298fde1fb43d68ee71a52148288cc7ed1dce3d7c1a39118a0cf19fc833517d85821a1c3ee4bad87b61052317c62f175a19147698642a2f73d148a547a78f4e13928bcd1650e8d45de0f89174a21b07c4886517583de25f2328c6510a4145ce7fc8787084d45c63a4870e897708242e844ab895612ea8b7d163229545b62de916b80a607da774c6a11dd21b0a8b4c0cd09950e7e26983d5073d459e2698676a2cb3d1429051638f5e1e845b85161909e16f218ac3150d4d3db60298f6d0781457e3e388110d81160624d85490b0145762cb915284031a54100515b855208428acc2c11e3544062869100a2af165c2e05155862635028a9c3db1799454614c837ea12b164c84a514f874a2dc279ccf390d41453608d894aa297133c290514982823aa28a2c01b005e0f0280ac67b20293f6e2678fdaa277451489d51478a0a14242868944a28b141c2858a82a28728e42818a24a2830b0434182e4a27f1a0450a4e999d3227ac2818a089d333a6428489e6a27b1424510513b92ba140c4a548278042209a89cd135066d291633f86830d02291289bc3390676023489ac2d105a600c26f2c0871bc9430e8619130a2670cdc3028676a2630d7c368512f83d60b5a896c2a90bd144ae0f48fb4a25307ac873512782f24362892cfdf22473bd43f7865d17453be63298ef8a2434224351511f8392066a88ec71b0e3e3d04359865905b1446e14d8644a2330c641be511780d6058a701ce0314810fce20283ff07e63aba88ac673066d444e33f8681155144462ce81f30b7d443e2a587af1026148c694cf5f02f234a2886cf4121cd442e1ae8336a21318543e34cb199621f42883c7bd0f01441602983c2a2070eac5f051018236426287fc505146943f608c8926a157151485550fb8986163a651cca309cd3f3e2ca86811f9d43e616086890cc143de2828a0699f7170c2df83bd19f53fde7fb864aa02b1a6480a4f6b9ed63b7a87ac6ab0d6543ce0928afaa1e31a541ed84f6a1df12e4321488f89a213da227c44f111e16da860c681218143b624d90eb8c36191a874c04b0149439e16082d69d173a2c35950e5a1aa26d2871d0d515850e76017801d0739438633d8c36a1bf024c22750dd8986190a86dc6670a7143661a082cb06b20ce286bcef104c51c4e04988010f1e113a1cec39d071e1c4a86ac5052175434e25e90b2a1a3012c04f50c98fa21f4c3a887a521920b6a867c505213123de2f788f6a19b09e413e804b013e03b432550cb89a222ba864c65f09c9412e5f0904a97131a042fb8b88a18f047c45290b0a0df121483750c583de362a861c66f1ced43062f7869ea17f1d3c3a887a50d66195c27250bd8d261b4277bcef709c942ee08f90989ab335642735099914a426285cc32f0ced42de20a8047083942d619b81bb03151f363e685b29ed70b047b550b38572192a50fcfd505b20b0450f50b1a1121a82857c6910ced22c601088b0a15b03c403c44bb89760342855c4bd0b1142a608d8f66a14f050427c4f519ea234027f8c6af1fe142963d287d09ebb3f547ae8fdea1470e741c785bca143079c0ec85bea0c7418c409509f89aa00c27a9c8571ea61b0a84ec1b92137041c0c550998d423c963f787490f3e3c9284bc7a709c542560f483a10b8141863559060a1271fbc34f50918fde1a8a47ac7c70db61fbc7a088f50d3d3cbe79784e2a11f140c66a9086a11b0dac185508b8e8e0b5a844d0210fdd421e2678878a10b00c4169908389aa19da840c4d5028a22ba83fc14509aa044283ec54b1a2141ee30d8642a0f3039c37b50779e821eba83ac1191ecd41ce00e81fca0df1244323506d8a0a139a835c6790d75)))) (q (q (q (ReplayFast.packedGroup 6 0x17f42ff924d0cf2008c92886430cca417c90a863100e608da011c5f30bfa17fc926867b0cf212cc26384b9004608dc928c11f142508de33286630cce0f6c27e85e50bd2050409f8236a49b19e408f89eaa25b18cc32242378c6608da46bc67b0cf2235c284912c91af19ec33c88d7225b047c50748e981da03a420e48d78cf614142fb850d11ae23a466980650bee19ec33c83db244e3154928924d0ac23c52474c6b50cf619e447483db244e49442c448e98cf6334a46bc67b19a6199c33184f709fa070433288d7098e1224474912d24a319ec33c84c3244d23a6030867b0cca198c48080d10bd223a2480c06101a208dc0a0890091af070403086b50cf610742c8895911ae01cc78a524f898e192c077841ca49b1ad42628590a4971a5c18852498b3e1832899c1ef232d12ee34484ba8a630cd42989132a48f040473e51ff974e04ac29b51ed83e23be2896d12d0bc9412e02480a4a04707bc77c46398c72377271bd1ff00611b4634885730da1382e1a686830bee20848118fde9bff0e9430985fb20952f3e0de91ec904308244104bc39bfe2f3c5e14dff9bfe088410e8e0a9bff37fc1138e36a3f7015c06f8285207d449633f86152249404e2a59012a3e715040c54e75808247ea702c98d03de25b26c9c34d058a0c826b2c24906760cdc339810d1cfa184266cc59f23e5311e66c8d65188d30e625e8c389ad3189c3f54cd98332311a668c0850106364a630c1a901ca1c0258acb151c2239d410d8e46962b2c54114821f1c612c5670282231bf119462a58ee71e8a19443604aed874e2d9a575caed162a06645754aed832e064c5764c4b9896065c0c98c609897312c0cc8d68998b007403c4cbf985a33140ca8cd898bb32fc0ca8cd0988f31740c98c469acb065c6b2524583d607b45074237846e0342921c03700d9490610b821305ee07820f2c1e5049d48fe24785331ac148f60f28f3ca4770e2c23c83cca47300cc0365237858a0c8a91ad031191e0c62919c1bd03111c860d392310e4204ba918c14d184148be7808590a45b01142de81fca457077c15082109f5703fc7d58148a453381c02280bd1f25489e55f8505159548960799223882201e2739c3ed1ce5441e8838620a44310dc5d351238552085a7e2c14102e93be67e2864f1df13f16891869e894711c425145138a2642c20ffc05303fd26963ef89a70bee17f430089a51346264c1ed86950b2e22447f383bb1f8a17a290fc11909cd48762d083dd0bd135ee6bd864f0c9a1f3290dc4c3083d316662c8f54a333123c21e490d8a1a141448651199366141c48845e78b3e179a833d06f0c56182a804c36307013d1e30d8c049d37135427e4ded868a40226dec05323bd36ae7a385208dc31a1c37086c4990706d439d4c6388fe3612627c4731b092ebe04682a101a1238623c838b0795079e12781e70c1523760da813691b303b42428457013e007421e48d58b32183245dc6290c1922a606e87fd006a36f2449c6ed00d922062cf8caa906f10843054823823e215a3ddc2c306451db63b687ba90430b1417247c382f21f8a20cc02108321f0c6f685490d221a64345867d108a208441b850520ce1a841a6882306824462422c06100be007c00a882f825205ba3e1c0210832018402f801f002a052c289812717411066345802100c2017c63187c31066141c5d040c98d22019403084d10ad21402050c6af05861982010c0210fbe2372010cbaf11b21a048cc9093019200843148864804303243a487cb004222a45d7919911b202e4032806300be00544228dd711aa106445d80a1105e3a6c0498c828a4f18a469840c98f962ebc46c919911c2032446a8dd7108a37b42a4852720c5219615c86448a4f0ae47ec40c9975e46643a485990b7e07a46f6867b11c2032406385490aea418c688861b1a62149c627888111e221941658fd31125313e33d834d186e224a5d7c06500c6189c2f64b878686313a417cdab170e0c4c4498865175e20ba6caccab049244525e4c5e123612ec62398d94969b05345a640d986862f2201dc0d900751a362a08bb0862b1a3418a4d9f80b6367a7d1c0591f451dae0d4876a8d1f0164347521987fa00e4036473382a636541f88f1f026200440018732a42f01147ad521587b61072909c04300ed4846317881aa41f047c7ea520d9ec23d0e7a18fd49a4b045c692484b8c6a212a7a4c4cf0232138c7a48f60a4170da41b380d0901b203444d52098a961b12903cc8f06b2099c1bf5205808e01ea8e8c1b117e647446075203828a13f48ea84faa403051418651ffa36646fa8fec66d0cde04428fdc0e9014147e62e185bf0b360f028fbc5df0ced47c626784e4a287166444691f0a27b12142654e2b8d2e17a2713d13d2285385670a8e271c55459e34c9166a04b38a48128c0ea3eb2dc44fd5163a2c6421a654c62d23d2191a5d8c55711312e5e6548bb1172e2e128f9c6270c19420e34a9082a3e3474c64451ef8116023419e51df811e477a8f6c1c30671389e35f8e26a3d746cc478c4d111e1416682c853aa3d30a6414f860ca3cf16647f386271cda18328f2c299049d45a605d9168a37316642df91b923c7014c2de51e18a0a14242fb8a80a2db19cc0ed916c976b00ac5da51df871e00c2656c5050a1229325d0cba119b232b45c746238c461dc43b751dd9f76) (ReplayFast.packedGroup 6 0x47763ca87911f4e4772962c05f01de0342961c1a905121e12960cc150636062295fc085051e3ec281ac287051a307c81a8c1c9b7f0e4c6df52bd98420bd460952bb8b9630c295cc47718654ade60c92b58452307a959c0ef2563307c957c22918614ab607384a6a5570fb461652a985ea3082953c48107a1324e1488c92a54b0bc461052a381c6305a950c22318614a7e94a8794a53b1f94618529b8f7a1e6294cc4f1185d4a5e1138c18812b0a2c073847300ba0fbc11182291842306c60c8f9b182e308c0d492971b4e0034380877101294a5e14587810f7a025294acfaf07a14a4e5b283f518594a461bb8c22a51f30c410f8c191cb63082946c16918414a2e2e6838709020f4a6a4cd490f754a269448bf307e23ada944c3e507d6302289dd14722751b1e361867f0d8d311e48789518c2e25424d4c6150c2626a2485c613121509ee623827aa50f08b41138e28a50b13a427781e0a5073b7c52049b5937e14144da4ca582ae05740af8ca4a503134427d527f88ea2cea88cc90d223149f627a8676a4f746cc3ad48b9828e22e293cc119023e240a68ad2791a2a11146155279888e1104614526b81ca15fc20284a70f2e1c9c5c651ef8ad613fa5a3cfa716992c165828b46a357010c09450fd8cf6411a82cc4730afe0fb42535053803a0f82725cb2f00462bea700c08524d537de0d381348fd303543f444a38882128c6bbd0530f252f160288128977f012409444a38882128a5dcc6bf14ed2cee0708e4a960b008c5824aff9676008c57f4bab95ca008c56b45e78c4e179a5bbcdc50d1e00441e54b6d96da3844723821d17cd2db65b68225043e2efa5b6cdf904562f1a40cd1912355157e0de85290319074e5c98bab03a62ddc2af82211789074e40c8225045a074a40cc819044606645b64bab9aee2eac5dc4cf9823e43f2648d16d03f10bce339860505e50cbe33b832f0c21147e2678c910a3d2f0e2ba905901a12e4e7008bc31726088467c4c8b821a06225e2c19919152f0e8f7822317012eee5e18bc51bee2eea909c0f124252f165e182290456087c5e25277a3d249d63168644a4e71aac3578a529327184c4c95271808e01e2937c3fb1d8532fe44683be8fcb20ec3f2433f811e0234045833b067e1ae433a853c98ab047c78d47e5811a33643f24b9b973632fa3f2cc550fc949b634288daa0b30314060808f01164162935c28f1f4547be112822d19e5357e1a091ee88a3024c2284b6f96de32ca62bcc571abe065c6634df7844a08b41158df6a4d33ebc4705267802e498e01388fd03ed1f9641d87e4977b0d1413e47e5a4c61f945de86a511f12ef693185f30d4a23b25ddcbbd1775498e67e80c3018202340458f1d0ce60bcc93152659f5e0f32931c11524bf0234045925ea4c3023404583430675497e1a0833aa49f167c33b50898bfa07bc8448fdea13700b426b8ba7246614da811c5fd2045401e1a18f29048a44e2794c031030e44da77cc599005a09241698cab193e3ca4248818708793a06124834301b209fc075809e9a5315a473c4ba38a92346a58dc4310c152bae33486b7011a02248f7827d002523a61d589f691cb19a435b8027011a005c04491ef11ca004a46bc7cb174619742da46e587ae13f22c4c6131df10b8e07c8132847b13c420b41d588e60f420c8c6831efe439a011c0230cf6137c0c888d716a2493c1df419183aa044c2c4816f0282047c0c886e50cf23a640f484df03aa044c2c4816f00c2008c33186b70cce08f4171925b027e13dc24482bb06fe09e414080ed1bbd0b8e08f81910dca0b8c33c811f1d32162420e46e58cf619e43728505141e07b44bd46e58cf6159e50281ed12e906460ea81130b1205bc011867b028206440fc8b328323137c01181910cf6235c5a88b3300a63a041e1419183aa162433c811f1d320b8c089816f047a05dc03086630d6e199c09f84f711d22bac84d856705760dfc0c8827c85c7047c0ea81130b1205bc01184df0cf23a6492d8b1b13922824341867b140a0f2411e8061025a1adc09f83d707b60aec503837f041216541a385d30dca0b8a58dc4f116352cb60f781eb13611f66596857f162d1b9637287d8920313c40b7458983aa008c35a86630cce137c5a48b5102d23c042c88589081e13f22c4c679023e3a6226dc67b008a07f40ec81f90d6e32d476e827c83ab008c0ea815b164107560ea8679063b047c49241d5804619ec33486b70cf2047c6dc8921123e137c26d8509200e246449385890cfe15242ab891d1202248c7ef8d1103aa1fbc69487ad122e0c74290524f897a493a883d10707a1162635a86630cce13dc92d8588a3db18548f650078d6a401a5adc249191d2c6e58f8b1b0af615fc5ad48e988361074474925d88c22e7292dc40d16a1496608f89f68e7706cc39d525781c2486292ac5712005494e33c8e990cf646b40f8903da07a2b02928d03d14fd3c76046808f0c213c563218ff71e3a198c3338f1501a2125427b524f8d6a1642926c0cd09123c5290ac67b11ae1434282895b0bde25624adc5050a1a256a11ec6690d6e08f278ec6630cce3c7211ed1ef0479417e2598643092a107246bc6b51fad08de263864a8047235c2f985fd0bfe493401182371203198c33283db0bca199c27b849709fa07042f48633249e240211bc67912ce046c50940238be6)) (q (ReplayFast.packedGroup 6 0xe346128385198a30ac68a847118560fec1cb8c17185a15fc25087950eee00fc60c8edd0c95331610f80f11989087e2498c1723aa13c46168c13043e306c2f08c3318621f941e78c971b3e30aa64bc477192d0f3e03b828305160f3a6cfcc310fca01dc0789043205a4ada64bc1a700b20e5c2bf840523ba129a1e7d2c5183d087e61881e3843e088c60c8edd183d031e3978cb880ef4bd45b2807707c60f3c61580bb185a49c41fc8c24815b10246184077985a031c60d83cf185601dc23a8c2f0386308c0e08c13182e06f46e881e3184e11c461483970afe0554158870d0f3612a421f91ee80ef0f3c61581a3182e01dc61181bf0376070c6098dd1185e325c7dd870d0f36202203bc3cf18560e5c03b80ad182e031c60d805b03460a4c6cf8c1303823c1c6174d9f818e306c1e78c2b072e0a4c00740ad879e30ac1cb80c71836020c0568c15037206ec609800f18450e5e0728c1680ef17140f18c27079e30ac0638c1b25ea2d9460b8077081e30c46128c2d0b9215fc6198e5b03c6309c1e78c2b018e306c02d81a3072e367c81f87850f721e44250843f09fe14642b58551185d367e0638c1b051a181c60e4397879e30ac6148d15071235dc2504077982e078c61383cf1856031c60d80cd01760f846b6801d071a0e5c614846700ee021c704814b027e304c6cf8c230376070c60a853f185e147453752eb98364b7e1128c309cb7021404392eb1839078e72d81e2a58f0f9471a41e3879e30ac0f18c13182e0704617857d185a163c96383ed027e251272dc3cf1856078c60981b9182a020c0d180c71836016c60b80e5037e308c14981c1185e0f8c78341e3985a305c1e78c2b01ca4b7c0f143cf818e306c05d92f516ca305c61892fb183e087c6108c192086396c61683cf18261dfc78f81e382aa031c60d8df703c64bc21e7cc3125ea2d940638c1b07c610442098c27184a172c1e752fb9862031c97cc22318354bd697a8c30a5ef037460b52f5818e4bce1128c1aa5e30b8461152eb8c0e30a20f1c1a3037e06ec0f18c12a5d34a9461152e198263e1e60b8c9782aa30b20f1cdd11f75031e05d80cb03c6304c64b80c71f0e084400d928da51a3e4a7c3c1e32579325e0f18c130176032c0a58c9716ca3e4c00d92a90421325e0f18c130196308496a82f51c0d078e0f192e116ca3e1c06341e38176032c108801b03ae078c0a58f9325aa2d920f1d22b183a021406582110036085c02c80bb018e01e460b83e303c6178420892e9186630b46158c23052211dc072857f192e31820f1c0cb0422006c05d80c700f20f8c60b922b183a02140eb8c19042e17140d18c2703c630c41148c1f0c8230ac072847307a22ddc3bf828f1e3e308c7dd81bb1ba1078e065821103c62f3410b52e1a5d602ec10682df025a305c6189225183e08a460c804520863e4c0fe814b0b2e30b4916840f1e02309c9708c2aa5d702ec0658213042e006c7c983131841031e6188b65019608ac60c8c211c0e0bd41788c13018e305a8e2c1bf23894b5696a8c18a5cb1c343c183d0a58f30b405d80cb02963e1c5b28c171f26055400d8c1318424b1c60d82f504214b1e7c38b65029602ec7c98045258d476e3dc877e9f0f305c6ecc15f18591bee0068c1d07a617147c540c796ca037461181a30196031c0608ae90df630cc8ed822b183230840eb8e071de64bac17b82ed05be17142ec8c270cee0fdc9728c2f037a30546e88eeb1f0e1c3478f8c250f061bb46df806d09b2001c3f983cd185611e46ec51dba3b62d92976c22d16c91bee5b286fb23b708b460f46fb96ca037437d8c15037a30bc24192ed1846068c06580c70182015c574822b183230840eb8e0725ca3bcc16f82f705da309c2ed8677021e36fc61290051f0e476c37352eb8196178476752e581ba068c1fb847f0efa1ccc14b8289185630cc942c641183d1bee9768b65250a309c24092eb0df54a160968179038a2ba494280fd25da2d9437d847708fa30ac61492e5072a068c06580c70fca2d945748e0705be3e1c61280531e06477c8d985db237d1bee07e80830346032c37d52ed96ca0a4414b828b183a308c60f92ed25c94bbe16f8210a5db3dd41b58e6ca5d317849748c3116ca4bae0eb92e4a5d3075c153802700363e4c03c92e9184e0f646188e0f02e20ddc95b52e98b460f245e652e7896640b2972c22b18314b8e1448297183e30cc079848b205949ae0d992bea44b304c14d821324d603bc03c83e31f26052c14d8213182e30c416f8c2d25c63c049128641184a309c61983871bee3c846d352e3982e30ac97083db184d4b860728df725bf41643cd870ca4d7304c0238c2125be0c4c077807d1856305c6188c2d082a1784619847724d54b7e0238c250b8a305c0778c3105be30b41ff8155062601f42088c271bee3c841e752dd8456306461082f51ee94b6e23892d9871210a26c2c4730f2a3ebc6c2472d8822331477f400f83660164170800b1f621d14395800f0415002e004800b0e591b7e2e283e307b6309c02e86dea5af069c0d48c1305fe308a96ac22b18614a660798c2b08e611d494c8c26a0033e0c80052d3a5223082968c2a715d200ac08692d10cee46fc34a8218a5a300ac15385d9254a0862783c4751e0d4b3e61580f1259b2d94965c22d18614b2607880ef0c954b1e60c821f1861) (ReplayFast.packedGroup 6 0x1dc15b8c2f036a02b406980df01a2307c14d92f2856f0ac4615800b000a042c609801f004a01dc15b8c1f09df3b4c0798c23205a0b8460d42b7805a002c1f082b1185610445b2810b18264a8c38180ac8563042c609870302160ac45b28dfd072e304c05480f7015a379461482b725d50ac6016800b185a0f841f1810b182602a407b8025081e3e1c60b8c31184a069c2bf8c971f7630cc3868e090f361efc60f84ef1f9502b6016800b07c20f8c0858c13015203dc0568fbb1b8a3c7c0008892815b042c6fe400b8216304c05480f708de124c2468487185e30a461581b5010e0e5c9708dc4800b042c60980a901ee00142378493091a121c6178c29185606d404383970e89001600c82b1000a30ac00590ad16c9002e8008005185600b415883e1003e01dc079903119b1001601682b107c217140858c1301520e5c0058c2f185a178c5b292cb09e637f42038c1f0e163c7c056872f0dda306c03680050415178e01f8155182d002e1cb802d05620f842e284d50216304c05480f715d206d423a87450106002c60a8c1b021a178a158c2b116ca1c2460d80ad20010c0e2068dfd1862401461242b795d211dc1818c32815b00ac03b80ad05360ada384c42d05630ac4386879b07c60094208840f182e30ac6128c2d0afe3f2c6278c1f015a382495c42b18216304c1588703834e305a279c10b182603dc6fe81328563042c60980f7026d02b60858c1300b202a407b802d015a0a7c14d829d053230cc60d8c23183a06cc04287031f620e5c61584f31862172465c872f08221c2c5b28dfd056113ce1f085c5196e0c7e3848cb8815b042c60980a901ee007c012807701a21fec96280d318562d9460b8153034e04bc7d18f1f00021bb405642b7a5f630cc2f08212847f02a407b802b0e8a0b7c10a410b821608fc61982a91836006405e829f183e08849468b64847f08fc08584f3183e0a6c60d805b020e305415b808301521c847fc928f25ee2d9211fc107182a042c2798c1f053a308c14c8c1d063e0a6c60d81d1015208fa279d2cd021602f400c928c856f041c60a81a5182d042e012810b056e12ae60d81811861042e05f810b18460adc60d92df16ca3f04610442da5be2d9211fcfb3047d060603b8223044a307c9628b64821712ac0c08805020e305415b8c1b0212042c765805b15d213cc33b860518e506062558805020e305404180a9035e0adc60d805b0212042c76587010f12379c7cc80f715d230bc7968c290a3a060418f8c1d0c0a19dc216838b09ea309a796cc1500b6181c639cc7318393b2e5748ecb185e11fc23d8c271852180c93e4ecb95d213c46138ecb08f230a2765c60309e619da6f3c4ab100a041c60a81af056e306c02d80830152007c0128077207e11bc0688de7185e3b2c23984f1184d3b2e2558107182a06bc04180a9056e306c02d8805207e009400f807708de03446f38c2f1856403c0788c1f1cff08845b24de788ea30ac07992cf183d201600f802500ee034c1cb80d1091630aa255c107182a0adc60d801f004a01dc61984ab01a60e5c0688c2b090e12242428c27185e30a428e8ecb23b61552255cc33020e30540d782b71836016c04180a91bce1c8481f8fb10f723ebc09d84ab184e4a2c73f8c2507c6481494944ab820e30540d7802d003e009403b84f1185e30b435f8555100a146428e8c2b18522dcc25584fe9bcf1a54085810915d2493a390c109020e120c2408c2f1e5a309a15bd2a9056d178e2ed85e30ced1c560158212860700ac6f38603234d02a6054830325d20b3c5748297051e30cc60e8605237d0c0e0548283056f00ac108429586ae304a143c5d923ed02a660d828d183a0a4c61180a9066600b4012801f003244d414a8c3300562ba43028287185e135484284f302210a1e60d828d183a0a54619860718520a4c61180a90666305418d801f182e40d461580b3015e03dc2be851d0302413438a40a998360a1c60f8077004a0a0c05482931846007c068828d183a00ac15b8f3c8153007c60d903518560a3460e8287183e0a4c6118295186602a414180f700ee2ba424b8c2f25fe4c041b982df059e305c1bb86050afa471c181872118254c0614a8c33092230a424a8c270716125c617828d183a0a4c61180b301ee0c6c1998c150a3a060438a878908594bfe14a863f186540d614a8c3300ee122c81a52fd8d9a19ac305524386ee307a6c0cb65080e15e49668c1f18620e5c6c09243183208947798c1a9b0311d41cb8d80a4ff15e493f4d7788ee126c6148d151f960e246bb4f0783563c1a97dc477090211f46158c271852023c3fd5001a596307a3f9c1b302a61fcc80092f5872e02b6056806c8fe706cc02c83970002001c0018037025e30643868fa71de61e0c2e287f3184e178461992f188ee0a5c7d852af879a3ebc3ca8808989f1efc3c18c2509de313c61344ef87c615fc1cb84ef185e11d40d591ef894210fc6e884fe89df0e541f1857f072e126c618841f255a12a423b843f1866180c27f92af0a5e3064022806515d213bc8f58f191bce4be27e5c397093630a468a84710941382624a8077053e4a749624dd18a3215426cfc29f1f95331606e815f00d91dde2e283d08d1f1a3c60f8c3101e2410c1148c188d1f1224078807718621f9481681e31835087e34783ca807f30c410f83951852))) (q (q (ReplayFast.packedGroup 6 0x30c43f2805f00ee02c4615848b021d02c606f810b0b8a04dc613805b186630c43f2805f00ee11cc1f780a70552034424880b118521e541c5926481bf042c61880ef183e03c46158137184e0fbc23985c501be4a7c956410b98621f940f18c1b021602f405f8180821704dc6138c3103c6306c2e5805b18661f9460b805f00ee029c60f800f053e042c61580d1185211cc1f7849707164abc61741e380b630cc61887e5182e017c03b82a9224646c476792d70036306495980d11f2601e40a583e3182e016c619848b1856125c617857d072e11bc25387970e4e072a09bd2c900b630cc7048c1f092a30c43f2805f00ee043e06882a925f1016e61887e500be001402d85c50b92171c60d8c27018e30ac1cb8477026e306402281d71d9e00c405e8385071a0e540878c2518520f8c2514137a56630c402d85c50b8e309c0638c2b0b92306c3f28c1700ee043c1f1840f184a30b42bf8d77091a40b495a410f80f2369482940c781e21cb202dc0c71856016c613848118623c0461283e9070e0f343c0872f021e04dc60d81e301e21f9402f80772542307c9478c1305c2308c14e84b301a1078e0788c3100be01dc65c8223183a307c2599030826f04dc194810f00b6309c2408c31018e30ac7808c2507d20e1c1e6878301e201743f28c1700ee3e2c60e829103c64b5c38092a325ce307a0f1cc311b9e371c95b413780b630c430d87e500be00142f68137008a075c01885a1179904de30d805b0bda30c40638c2b021e03c43f2807725ce4ada087c0c7185630c402d8c271e0230941f48c2d09020e1c1e6877f0f7203c460b868f185e06ac2bd85530d7e308c6108fc109f1031e616805b184e30c41f783970902305c94f905880b7186c02d84870c85016e61887e500be001402d8c1f044608a460d8c19008a075c018838d073248b202dcc310fca0f3c60b805f00ee03bc81892c5205a307414e8c1b010a07449478c2300b6078c60981a908220b84615820b072e1cac978400d88e6069c0aa83ed018e00345bb40c782aa0fb4063410b89220a7c96240df982e15fc61640c7834e087a058cc1708e6125c61792ab0afa4ab2056c0770926400414d80a918d902ae0a992bc8153373c60b80f31856025661082df05ea0bc460987f3184500fe01b8cc5182d003e0798d9e80172d94007800b2509003e94e8077001e0a7c807400b80c6002a007d2cd183d002e1108c1a800b01dc5748025003e00b40028c2701623054086810f001611bc240847f08f211cc6198c2f185230ac299843d0c0619dc3648c53095a12dc154829f1836307c3478e7e8017002c617800f007e02c460a8005184e042c60980a901ee006400f802500ee025460f90491856305c0d3873316ca4b14077848f1f2630a40a580871b89025604a80a7a542306a007c09518360014613810b182602a405380ad186617340078c23053a4a8460f40a7819e025460d800b185e0014613810b182603dc0538397254630ac60f80ab053e0a6409b8c33183a1c2c2e680c6815b025460d810b182602a407b82ab054a308c60e81b305c240da04acc17012a02b41508c1d010a02a414d8c1f2546042c6098059054e308c0d98fb11f4e03dc00c8dc50262052c5b286df00f502b604a829b183e4a8c0858c13054e308c0d982a1183a021411f4095801630bc0588c15021e04340858c13015203dc0158ae9007e025461982871cb6086416f874503664b446114095815a0014613810b182603dc015809516ca0fc438a85c507a21dfc78f821105be32dc9744095800a309c085802b042230c49128095183d02b60058c2f007e042c609801f004a01dc6158489182e03440d380f116ca054c0058c2f016230540028c270216304c05480f71b8a1df404383eb185230942998efa807f007c012807701a60e5c06884891855002e015803f183602b415392ef007e306c05682a70216304c0da8005184e02c460a810f021a02a407b802b15d22374386878300161d140428087001a307461483d30b8a086430483010ced002e015800a815b00fc60d802b015a037c9518c1f0536002e00585c50425037e61180df000a309c07b810b182602b446e870d0f063e9c01f8c1b036a02c460a810d00b202a40158745257e003460e83d3054217143ad821881bf001461380f70216304c05688dd0e1a1e0c7d3803f183606d402c80a901be1d1495f86fa81bf02c460a810f15d24a8c60f829b2482171400540ad807e306c16f810b000a15240588c15021e00ac82a8214807f4a8460f8005184e00fc61985cd015a042c60980f705320a7460e8c2305c20c7c46e40ad8216304c06f80ad0015037e0028c27007e30cc2e692a1183e042c60980a9001e4b4a01fce5b182e4a8460f829f100a042c60981b5015203dc6e28745007e48c2058c10b02f247f40028e9a815b308401fc2e12521002e0028c270216304c07b801f004a01dc069839701a230ac2448485185e0d5c6144005807e306c0858c13000a0b846118c212486002c73f403f80162d9400282df00563efc800400b80160f6c056810b005a006401f8079017e3c8c26a84fa815b042c97040ab8216304c00f802500ee13ba005c10b182603dc016800b07c20ac4615841116ca37f405680b101563eec7c18302815b00b400583e1056230ac2088b65021630c4609801f004a) (ReplayFast.packedGroup 6 0x231e10a821305be0a0c7d148ab82d6484a0c0c18125120fd41f683e717e106060c088ab08020fe45fc48ab9d5e101c5f7418183023ac2449c2a7042d2086344882091030af411b4807857217b48e748058cba0b923f9c509229d1efe2ca84ba8f0305e4346476b8a1237fa2b1c5650ac63cfc36583808303060476141e1868a07823b3c11f09cd1d6e08f819a8e6f0efc1e1804d1e211cce34a84fc8c7f15bc97e456d81a215b431f92fc8e5f024c77882648e5b185c3e3472b876e16f2390cbb518d11c5616182da8e2711dc83c40df86160c3415380de8e1736ec69e8153178d1c262ca82b08e07152c7a6470186b20b2c6a046fb869a263a36fc6af058a1f9a36ac5690d93134468d468fa3421d648d8465380ee19c491045138cfe144a304cc5f11cd17b60fc8fff03f9178e39a86108bbf0c4c7b142cd8ce60b3c16691608b9b0b0c8c545b38cf641948f5405b8b3201dc2e1846b009609b402d45a1a4161b444254553876e170a279c5ef0d023ed2277c189031e06f429b447d88fa4b6225bc119023e248a255c5990b7e16f40298ffa890f18a46ee446f890a10f2233cd171ec110b60248e7a813f012404f43d98bfa2a2a1e9c6170c2626b21e7ca970c2e26ba13fc61104fe12446b142a5805e093c1528c00847f07bc11f82dc879b10dc7d643998a0a32021cbc5a700ed01ee022807a872b1abc5f5438584920d0c13f4357a3e61aea18fcc8900a63e72184d0d9191e0d640838f8b06210c0e6b48cd909fe363a180c13d05964232170c62711010ade3168cf685630eac5b342958caa3bd210cc21f0432231c3408aaf0042484210fc219043e1d9a10cc21f0cfe194c3278219156e280c2fe81ef05ae1d343e785b50b660ea43098a7d21de2a6211fcc990b69088e2d083dd0bc9086611f867f04461a0c51986811576165c33d88d311a219f42f283db14fa180414a8ea10432224214ac67f0d022aec1ed850914f908fe33f86811fce2aea111c67f0d022aec2cb918c843f18a433f86810c4e2aea10cc2ed041a46fc6df420b9a96341c0a78be2840f253c282895283c746c430641e185720dea0efcc0d18221afc5f64181a5120ff45fd414980c6043a09bc11f1bea139a085c6170e2502e630b809321ad02c630d88d4815b1d2c89440ab8bfa2b0a04ac2490c2101de21b861080b702740768f3a807f1ab48b240378ce619ac184400f8202062a005c0e5201500260eb8ef303f245ac4484005801e02fc05e80b70956305c00280b3001e02dc02d8b6500ee0024611828925c6307c6158095006d00160058c1f00b62d941108c1b0016307c002805b16ca00fc94b400b800a003c05f80bd016e03cc61584ab0016309c02d8b6508ea11dc6178c330bc202b2005c05b08e6120423f8c2b1866002c617403f83ae003c05e805b16ca084c800800f017a01dc07992fb185630cc23985e1184d0016002810b18360026952805b16ca3ddc96a400580b62d949758009183e0014611803780b62d947ba8c19006e003c01f8c13182e054c0798c2b0366034c02b922b183a4afc37592f48013001402d8b65044e08840048c1903ae306a054c0bd0421002600780bd00b62d94110821118350016611800f0172016c5b280050152306c09b8085010e307461481df001230946de8c19015630ac0798227183d02ae0028085183a077c0438c29001e02e46de8c1901564ac2004c1370012000416f803f182606cc00780d300b62d940588c1f01e630ac60b83fd02a63da4036413785be00fc60981b3001e034c02d8b6500ae3ec47d381370156400209bc03f1826003c069805b16ca015c0028077185603cc60b8c1f1dd64b043b5410f83ae36fa055c05b01562d92054c00f007e304c1018c2301a6001403b8699100e0c4460a82cb031100fe02d8b65182e376401f810b1835029e2be8552807f4aa4053800f00b62d9401f8c1b01521a54087403f801e029c60b8137184e13c461781ab01e630ac23a8c2d0afe016c5b284071a5e00fc0698057029207841ed8a21115606020f0ca370652060610387848293003c05380f3185604dc6138c2d09e230bc02d85c51b0104de01f8779001e029c0798c2b00b62d941f8847325760f42087c03f0ef2003c05380f3185602f402d8b6515d202a42e28ccf09da309c94c9018807f30b4007805b16ca029c0858c1b01521a543738c1701e630ac06980b9016e0014574840702be00fc90c8c19184a3dd40eb82fd1b7d042e02d842c814f307c053800500ee042c95481488217050460f800f017a016c5b28e07252d02c602d92cc801f30c4007805b25d9003e60f800f186102ae04a8c16801f003c2e280b0801f016c5b2800f00c64bca007c7e500b62d94002807715d2003c112822b0162306c60c8c21205a3dd40eb82f71f3611bc17692f71b7e3094201810b184e1cdc0558c16821730946118c330926123424383d9185e1b542338d151771037e0f08212801f1f9403b829f01a2003c058c05b16ca08941158c1b1de63062007c0770fca003c615805b16ca12446148495184e407c3c186ef092e30bc20483970162306c2ef80df25ba37f403640df80b62d940028ae9000600e401b8c2518323dd40eb8dbf05be0bf414a40b180b608945b2405b80ee017c61887e500b630cc08580df0162307c14f863101a102c606f805b1866)) (q (ReplayFast.packedGroup 6 0x26059840f07c60a1c17b82df00123e2c2e2812f0ffa1c343c182a1033232741368fc6854317140ea412f9a46344c23992e51839002609680b303ae01141508ecf025e414400481fd02e23e6c65b91e6825f36241f18f01081e0a1c17b82a11d9e171416f80e5034e04b4059804500be0c147c9814b02e23e6c7a980f90ffa1c343c1812f03aa39ac7518ec108e23802182c0e917790a9e64a81991a150a861f18f01081e0a1c17b82df01ca069c059804500be02f414182a9054e0a6c7c98f53029604bc15080f91da23b1c7388ead08f2380217bc0e5034e01640eb922b04223ddc6e38283055217141508ec71ce23ab476d8473010a4a5497842a181ca069c02c857f001a39ac764808508ee3e3c5c64287834e02cc2078f0103ae347c762814d01f20a1c9158f75042239bc7418283055202140718dc509023b5a143cf0107c6103c76280b31a3e2d34386878311c23b34022805f025f075c8ef82cf21fa07f41db80fd9b1e3bac46a40b39e020a1c63582a1016600940168105025e03f417b816b1d3d0bde08282cf03ae01147c980bd060a3b3a097c04521fa075c02f814b02aa3e4c75080bd17163b3c17b8cce81fb02cc0808287054231ac20783e303ae011407e8da3032a3274074809f076e07f207ec0f7034e0b7c097870d0f06039408081d708e61ddc7c58cd1118d02ce02f81d71b7a0a8463582df050e103c78083e3008a34d47c9814b1eb6022c0618ecf0b8a02cc7628ecd08f2351a059c0b300fe022c0228f9302963e241508c6b05be0a1c20780e501fa3a52059c0c31d9e1714044808b008a3e4c0a582a118d60b7c143840f07c602cc6a18d4787a21dfc78f8c1d1f2e36a26a1cc9d032a368a07ec1a708e600347d180fd1b5134d602281d700be350a150c04503ae017c1508d3500ea03fc6a1c0b71eb534d66a38fc31a990c1680a81fc854331ac15083051aa23e6c6a64305808a43f402f8304854331ac02290fd00be0a84182c07501fe0bf418280b7021d0a8614382890352038c635840f1e02011487e81d700be356c6a9847300ba35341508b8b1f123b3c17b82ed0b2e02dc8ce810e8543011405e82a11f2601d46a1814b1d8602147c64c6b881e075c02f8dc7176e3b8c6244287850e05ac6ea4287881e378c7808def08e6011487e81d700be41449148f931fba372c16f80b7017a034c6358ecf01023d6c07b82cf01fe04040828d351ae60a1c0d68df305161d127adc84f03f93d0e7a18f489eb301140fe4f539a1e348c68f8d131a060a240064f49808a411a7a1cd27081e224265bc1d7008a017c930834322720cdc0fe802d0b360b2c65b80a8999f3f9c2cb8cce9e7b31a45e285c0995702542488caa9e5b012c0fe4f218992191a146c6ab0d5e29b211dc1d1051a08ea787c5a7048e183277dc3431deb092413e4ef1823e3a2a775c4912362358426c82869b1f48ac7c586971b1d393e787918c99170234727433183760cc464545819e76160468d4ecb86820cda761cd5d0afe356a757cd6d0c1d33de67b8f0e9d4f14248dd40a9815201e273fc1ed22e939ee335860c9cb7141c5644e57837e0df270ecf211cb1382604282851f6137fe85f82d89bfb300481988e09bef151425e864b08d203ac5cf4cb9997244444274df5849223525cfc469173e11924d3c9a71546185c4dc49a78c2a184c4d349a58c2a184c4d24aed8d723f5a3e4caed0b2a1f226f3c4911ac12bb62f8859515d937960bf8c29241e15ec8bd87469bbb07242838f489bb31ab435789d69b7f0e348e14dab8eba1eb4191865f0a411d6e0de818c88cf1d7c3b187a10e3a1ec443f875b0af6452a01fc4cf02fe1abc01f8bff0af6119a6d2c4211ad1367e0e481171faa45c4288911685d31a441c682e907c130ce61987ee9a2f05040b88d17005613540818c4923b1360631390ee9aef141443f4d6b8d0217dc34f4c4f81b6313a6b2c34718c9358e248843c841f083c319918c96f305545bc4d4b96e6031c407816e997332e42de4d2998e60b720b9c015003e017c0b94d17828205c48d58fc49a2b08d466c4d078432411267bd1d517b1333e8ce88d0985305fc08f8c28997323040fa85c2996f44448b04c9782fe45e47ea4c8382fe133c6d5923698db030c8d98c6c9903047c4e04c73823e27820b9c12902e531b634c8f9524f5317e08c811f1239313e22184710de130ce3cf887e986337d443f40d781ae1bc218ec119063930be2828a56985b19cc16791609857438c5084a9fa1aa2a7a614cf430eb51b862a4812d0dc11f0e26885691ad61a4430e84fa85271f0c346428f85260a3c7164c278cde13f2612c5570b1515c63148d2885d315c41744c23869a3d4a277c4ef0a7930861a686c4983f184c8814309859e0c22006c0e5001930760aa8df69837039482c4c198866426a60bc3431ac930562fe9132982702148fd4c118d5645f22f5c5eb103530361108ea6980311e47c84bfb88824b6a5fcc473258d088e34a822297df09b47ac4bed81aa48e25dcc2b920e12ede0b28faa975f1a5490e4b7782a2320a5b3c063175d2d96189900895d31a4492a4abb81da497228dc6af0a352abe02f92169533125c8d2444f8c26113a51bc345240d18be30a8e1c8bd717ac3174a3382a22eda4a7c345239d237634c9192897f151425f48d3881a395a468c04f1eb5) (q (ReplayFast.packedGroup 6 0x79c33582a3180505ce00a80cf017e03340b949938c2a264a4ced20f13cd15a62b488a091ef307c81d432f8a1a0cba465c1ef0b2a0b0487c908a918f32646eb48bd995a29422b3c01511fa0ae431488b10c8e3c9c26084af08aa482c2b3860a9163005467e86290cc6199415c8c030d9a22ec833864703860a8c80b489d846a41a242ec4211871216611a860c8dbf1b7c2d58b70850f0a8c0f38287247903267d680c91175135e3148e1909ae190a419c01519fa2ba41aa82bd1c31207600a86290c86386467e92fd0c163b4c2b3c66b1805135e00a86931a6e3b4c3664323868e0c8a197cc1f21210a1e336839b050e400a195c889128d02c675e8eb50a3a3682030c6ab0162018419586ad14fa22dc1978339802a166421b8611049a0ce409783bd1f390ce600a84370b3218441269221089e135c19683bd076a3ca2197c0b10d561ab453e84d101621aac3568a7d103a29dc19585990cf60184197852d193e0254125899d108a159c049868b0d561ab40588a7d0a8220ca197c32b0b32223405886ab0d5a29f440e85410d7229dc19585990cf6018404a899d01262114197833913da0b4c08f8f3d00090cbe355832f0d1620ce5428af8903b0184870832b81621aac3568a7d09a21aac05886ad14fa0cac54588b700c2346c9108187089e305c26b81f913da2f1473f811f15f9135e00a9221030a346c21b854318723cec26084d7056e092c307444f802a48840c38d1b086e0ccc2f1860f1b92130404b8af4865702c43558a8b077e0cac22780b10d5629dc1d586ad14fa018435c88330a5a2074429c249222a0252419c0b10d561ae403086590d620cec4f68249023e267485f88bc889f02c43558a770756113a40ec99d01262bcc052804910662c22227c06115a630da195c0b10d561ab453e84d101621aac3568a7d065615043ef881c865702c43558a8b14ee0eac3568a7d00c219544298343065626744f6853d012607c4210844e90a70efc05886ab151629dc1d58ad30d7520761df80b10d562a2c53b83ab15a601845488a85103a2a3c2cf8cd90d2a42e2422c0a5107e012c2e147378e6e3cea419c11f13d9209e8c08a88903b1ac432a88f70bde310239ac6770833005439a43578232066a0b9c4390ad903262d2919881631a44603806080cb08d40584063a262198c1a090c3030e06141ab4061a4e61abc35685711495017e199818c80ab08348c140158fbe005200fc675184d005600a88b1003e005428690bb10b1008608d8b6a803f00544228826802b211400a805f103a20cc02a90ba802b005402f84190042052c18c801f00c2018c4298ddd10b9018e02f84190296005418c8061003e0084283811b219e227461888ca80c3017c0648d2d00c9007e031806105960d641884015803e00540b9814b199905ce02f802102e6207486a883282e701840b9406580ca0184865478399e62e0c10e8cde8eef150435d473b88e60f2a368c6ad0db510762ca823e80bf130c032805f0839189626186468bb73f343388d1a8b43093419e45678cee0cd40f2452f8a5e2b2c2ff8a8c8a5f17e42f98a8889af12bc2608bc2882b16740eb85be86e30dc436843558b42482c1aa43e5965a159a182c30516dd065e1f28197032a335a1f2c0050326319a182cc570332064c61f42f78d6e0e0a087cab50a962b0207ec093000902a67f383c28013017c02281d721fa002403c80a9016e02f476780fd0bb6043c1c68e3685c70fa493742a99d763b1c1f28ed481fb01140048079017a3b3c31380fc854337c465081991a4503f6022800900f202f476781d701fa02a2143c52f091e0e6a0a8c0f9253611dc145862482730d0c19b40c38d3213f45ec86750167459c71b40098012075c0598151021e075c022805f1b8e084c09c81fd0186230491641518012075c0a8841117b248b20a8c00903ae10545e48649021e3bca097c4d9025d04ce62484d3213d04be26b8030821f01140fe8597245902ce0228f93017a3b3c00481d70166176491640b3816648a40228f93017a03f476740b3808a3e4c05e8ecf0012075c2ed922c801302cc0228f93017a3b3c0eb8133008a02cc7c980bd1d9e002402f81d70fca48a4097869721fa469c08741338b2e07f2097c2cf1eb502ce78081d701662e948d88648816701140eb805f00121f94059840f01fa3d2442785d921fa469a07ec1d71a4e07f2059c40f01fa075c02f80b281fb00243f2840f03ae011402f812f0422371c15480fd208d04be0fe8139109d02ce7718732801301140eb81fd025e02cc0048133011602240a88caf1a56065c61d4151808a02dc7c982a90282381a099c12f0552381c0eb804521fa017c42791b10bb2469a097c04521fa075c02f812f1e86084c06181fd0b7646a2097c1d71b8e103c02281fd01fb16ec5e640f988ee129a004c0b3081e3c041f181d7001203e49158f75042248a47bb8dc70552052c6f185c500b203f4239813307a23ebc0a88cff1a0604bc68741518e76376a07ecd1f1d563b5c39d848125c903e6059840f1e020f8c02290fd03ae017c16f80f91a3e3b54762815105c607f438683b70f062384766808f23be30b407e40f983ae011407c81d59f1646c446a81fc825f039c93540f987c6171409780f902671c343c181d481f30b7c00480b319b637c407c8151026504be004840f1bc5) (ReplayFast.packedGroup 6 0x43641a0835903ca18141658303092e124424a90810d32062c2688cce83cb19041bf40218c8602ac1a08359191e00847c5828709660df426381e50d360c04603837e860300840558359191e3e2c16590d903723aa20f2c2cb06b24522065c4c31fae0c0c2c784970e6502ae06580ab00420d9434781e4819702ac010828712c2130c3f280cb03ca22842b1855906f2192a0f2c287098642cc65788c90bfa0794180850d0cfe1aac4738beb0fde185c3a4898d241e25da464c5fd119125861898aed06f902ae055802106ca0d1c34780cb0c361fac2fe8b6683cb17dc4b040ab819618a401080ab21661a3c3f580cb0c3604942fe8c8d1192239c5b487ef0a921d2468e81e48157008434782870fca12e426383551bda02ac66fc9a5060232f630b8acd92ee43544d8468f81961f94566868f06c633cc1818495092e429a5b3cee911911a3e065802106261a3a566c021050d256e2fa8acc8197032c01087e5050e33cc32148c98bee2b32180c5f71541032e065864283cb0f942fe8a051fa6298a065c021050e12cc3f28b670042219406583010d32051c18886750cd219cc0f2860c81571fac0558ed90d5e193432c8cdf1a4a2782055c7eb1db202aa3f5c5f712b50c061098f8b0b4e1832143c5fd0c020a1a0f3c1e70c1d00860108d1306261a5c18087ea8bcb05c40ba804321590c0e3f2822b95a6192a0efc63107be1792010c639060633ec25c84bd095e13041158cbd00fa33fc0fc88c906c600841658341179e0dfc32081de80430c0c67d84af0982232431c84b9045619fc0e2856b004107160a383630d2e22e494084d5031e0712464c7e515a644b406843038d2e33ec68990d9191e232426484b50606179a464cd1319f61a5c46491690fd71f943f5862716cf2b4c32248c9991e43641ac82cb0d2e12cc26383030622051c464430396ce061418140218bfa18044a3802113d1344e34b8cd90c4e179c4328e60919312cc3f28cd115a644b2055c0ab19f22322687c0bb017e15d2403c345100d340e34b830299ff189c4324cfb8c4e190a679c36306c2334266fc5fd12c9334625984c701a1333e29b86b50ced1cce2c386428bc309e4796827c8bb312d406843d98ce213a42f2422b8c020f620efc1df0456385217ec5e10bb21ccc0a382fd11e23f2265ec69b0c0217f49284cb79a5e322e264864a98b31434284891898af19fc2a58f3897b319c42768e2a97473fa45cd4a818d5e4422061c14501851cbe30b872e804300848548a5e841b08347154a6f86c60342524cb83016528661a18d94933b134c62b41238202048a45ecc0f204a4a1c7df8e8490970b04895478997162f6239cd129132d10ae1a692090a9605fc6d58810852702d44198a91151228945288293150627ac1a682c50e7229ec4198a91069a134441187890e8e3b9c5d186c4852729444198a91151210ac53d89eb10461d1c7db829288570b14343806102fe133c3f1875f0ec61f743d8859508562f4a3c4ca8900c229d430981ef190d1ce634380612412152c267881118b21eb42ca90870857369454642e7899e1e9c7ea423b89a248820e8c3471bd902d66688a19016a074411d9251058a0d34341850508561d543f7881105ce0b9486086c50d8604b41018a810a92322a215c749133908ee0e8823b0e721d24423842b1046184c65b47398fde17f47ef442b8eba211c3f1861302fe32bc537423b999e1f8c3af8f4119e5074652788bd195e292430985fd20c102d66688a190d06239c3f787ed0eba1d4c66f834d058a36447748cbd05ca15243f18d93025a05e40bf884b03a208d4101812d090615243418061072a4424309823b19261ce42e28789085602d46b684f890971d746c982350fc6186c42584d119b239ec757850099e7208c4f44cdf9432334447387ef0e92208c4e94cdb9fb634640c9887e99a328644198a5310661a0c66d8a850d4233443f746df899e1b7a66dc833058a2a2c0308caf14ee184c62a89ec99af155c9404cd18e92208c4f64ccf82f21a344254caf897a15142c84a199066289c5118caf143100862868020999b05fc64e4cb9a456463265bce991a9e278a657cc15138532763ff8fb70fc5322e30d8e4e8c7b18ec31e80d08fd718ec6ba848d0fd5032631480c9180531b615e8f4a909705fc53c42878bee2a1a064c287019115960f581ed13d115662b2855906fd0d7e1af8c648ab30af42ac46d3857a0d5657483548ab32b4c42586d280c715640314c6b81d6028a00ac0151915030e00a80c2825f005409740b3802a02ca099c0150265234600a88d098cf005465c4c5b802a31b22b1c0150ac5178e00a85e2859b00541664c57802a316a2d9c0150b650ade00a82b686ab00541aa4c41802a3ea261fc0151b7930ee00a927a987300548034c2d802a4732613c0151e51230600a88c0978700545e14c17802a4932603c01524692f6600a9138979b0054905484b802a212a5dec01523d52e2e00a8f12895b00542564b83802a46ca5b7c01522692dae00a9136965b005467d484f802a213a584c01520612bf600a8dde8577005415d4af9802a3722579c01520912b4e00a8f3e81a300540684a7d802a3bb2018c015006115b630a856c8c7f047c08c89188adb07c47784173802a18a467e8437079a05cc525863f04860aec7a5856c949718a421b83cd1f9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26863098615134136f611a81790ca52a965528617137536de35586ad157936ae5b88a9587a62a526d2c33d2216003a6d1c5490c36176a6d0c6711f99126621884989af335b47b8860a9ab300ac2774a719ada35e44c9c02f132513763ed8d591ba61f3c26e42a58b4a0a946c449938b4a363a442d2510a1240f21fcca8f152217bc54543f38d56457a171c509134d0aa615483f307f23ae41f68eb285530b8c1544849932629c430b899685c70b8c75b83ef1d610fe61fc83e71d8921064428849108136661d283a91545254630a89509b2b16543e64bf39e3a0adc5f94d7987c235e46b680cf03cd363e8de860a9b1310d4308495f8a1a257a6bac9670a0e2b126b9ce5b12d1356e522869e9aaf010c7844d5389da0c325fac1c306e52fc605d837288132fd4204840b07fe10145f841b1a3a206c481489609aa3167c4ced083133a00c2605cd6d1af234c25c0cb7f04362e025fac40917ea10041fc8c0a97eb2fd42038eb89a8f463c2858910997300b41e14c0982e2360a204c40918120fec1fe8c0e981330242018ed497cb189c65c8cd88b3b16742e0437b9ee63bcc1bd41579c86055c69e4bdd97ba2f922e3c5c70b92172c74b45c79c7a171c7244bfd8c862ff43054bf38c1a183c047841888133aec75b840917e5350e02883c297fb115489e496183622ff21f8c96117ce3a7c1f88e9497cb3a345f283eb1d2516c63ed87cf075216c432d8dd29a83184c8304d378a1e46bc79b8ee08dbf1e7c36f4d35996a0a02697c65b09c934b628285849a5732d45e34d278a0a247a297c1ef21cd0f666e791230c8d0a1e34a83d8816b1a6c05a40f9850e14ba073c0e701f10a563268294814f11d40534cf781ca33da02fc1bb00bd349625e8f0a90a70d0c4294d1f8ac2163a60cc5431831305e05f8c16951720cc5454531866614c213fc27f0c19128e23884a285e70aac1794d1d80b24772389c28b0e250a563588294984f038c961400b8356002a053c1ab014d0cfe19f8c269a27150c8ff4cf788e639ca643c6af190d33ce75391ac9873498461c4c17818a305a1c9c393199f01441e24c3b84ae456c8ae4c0784e63662496c50512592fae28289c88e0f1c1c27c45738ae639e25f1c505140928f6341868114792f660c28baf0a7619d45e74baf830a14f2496c50d12592e8e2868964958f141456343018a1a0c02055c5fd0d3602aa5b3ced91c0528ee2828a3a82a3039c0a84b2d8cb616da3c4c3410f11095e34a825695db0b0408f83ab1bfd2a6608f8ca294932e2c1bf498da36a03b413e4961a3822f8c1fb8e9092b303b486848dd8cfe1b0a399c12500091cbe32b84e08293052413c468f858231522b1c5631b6d18de04c84688ab30dc4574836f11020342185c4d5061500862ac80208c630c4c8ec436f86de18dc69b43958d561cba17cc11b0a1a42c20efc5bb016501563398d40804300840ef87e500aa083e1b58c6680ab008402a81df098622046aa820f019a032a107cff70fca034464491b91ede10f42a0855b0b19077e02a820f21a6077c1ca8fa506261ccc28689591bd9077e0108d570b2e0be431881df0c9518c60108891071a349c31887e511ba0aea22fc4c9096a383a107c02100aa32bc107802f08bd083e0108055195e083a22fc01d03ee47e2107c59905f1077e2cb820f0d32077c3f284bd0992355c17c80d107ba23721b5c67b0b32469a0f1cf8b03c5075642788c10b79015622f805503aa12cc05f83d7230d0bf610991b12235075634c868f004201543f282cd191207548598c672222088c67981450621075601080550d1e322444086990fca3dbc0ea814715a649d406841d58fca0b340ea82fd19e60ddc325413d827a0dac183445f80421a3c02a83130fca0b3422f48a186260d8c09e83068d1f008402a8cff11220eec7f3869703ee105412b430b8d32480a17cc5bd1c5e16fa0a4d0d104f90156010830b0ed2015439981490d3619ec6ab913b0d1e04945d082f905de166433b468f82923e94450914522d6322401041d58fca1a3c2de805317060754188468f8ce61a3a4acc34706ee3f6477448a19f3a0082185c05500420c4c7d2831308be19cc185476980f648142e147338bee18044a441d5882a0752347c59d0622088e8d88ef30c890526111869b004244ec02a867b0fca04940a487690d1e05144b08f9d076a0ef42dd8bbd213a26342308b9a8d1f1a6433d87e50d1e16f41da83bd17061ccc52447698fca0d841b183771141052601081250d3644ec34c867b0fca3e944ac8147028a25848b68f9d0b7605244788769213a0d841e0898d9746192a4b0c7e50b860ed459649598d321a3c17e830ba2da16fa17ec30d05fa0c2a450c3c10c95088e010805504451cce20a83108d1f166c67b445fa3b210547b143c1898212bc06843958c02370a111c223077a0ed418981410fca2e0c61d8f6305fb10548eb42238626170c2de81dd0ce6476202ac05500410716859834508be23ea02ac8911fce014c02a86970cf60f046ab8baf04460f7417e84f680ab1f944488fe700a60ed45c1867b0b2e2ef434b81df202a469c05981492142015454c8bd9191e18cc186924b038a03441bb83948ac7002420d45598fca135a1cac4c10c950de630a8394860708d405c43018a0a25620f2c6130f8d02ae2fb922680430c0401080ab191e) (ReplayFast.packedGroup 6 0x10b4644845f991a3d748808938885b1a6c7d28b5b06310a8e4a7872311fa2ee415c8ded068e0a8c401861b0c8e10b422f816e8f03027c5f88dec816b02d46448a110bfa005c4fc8c8914221e04197892692cb005c480c2b901b11e061a282b91772253c6f680d90706090c3918373017606fc04f816e8e5f02f45f8837e816b1cbc2fe8017016a1cba3b5d01321da315a05ac76b016a3f7c3f787191a8227c44a780911f4a0c4c480891a8ed73f7c3f7875d05722ee406c82351a821daa05ac94f01220ae41a280b507063f7c3f787190cfe350448d811920ea067c3c089ee816b2ee411a82b91fbe1fbc3ae8c8901b202d43b5c9c51b26275205ac6130ed60eac05a8277098637cc4e68c0513ba22de30d8c448e5f005c64488b70e5d258615c8d44916f17dc432862714191cbe00b872f19123f7c3f7871912c228144a780911f4a0c4c64688b7124125867ef87ef0e3219fc1a282b9129e0e0c0488c8d12423d9c0cf878113f9254651a8d9314c5242e30d865b0975240608c88b783920682397c0171912272c8308c8915420ae406c89da802f322400b872f116e26a40108e7f0c9f0a543278fe491ef362c2dc8aa9075237cc53b48b7802e1cbc45b88bd823e422245bc0211fbe1fbc355910903ca25c2280c96517461402397cc890e5e005c50880211cde2e8c284899d15151cbe00b8c890e5e00846448fdf0fde1d2433f86ab1fca185c4f9889583d640e2397c97700423f7c3f7879f0e5e25dc01090612202267445e472f934600841df8997074a14246fd8e8f0626243a00bc0170b0f167c5f2435d8a122252171c09313f1005e644801705c50bce8bf880885c70b8c46480ab11ce3b643f7874905e50b8e52282e311ee39344d09061158e39fc6c542e3948a1a743f7874905e6416c17142f3997a0bcc30a89830a5e25c2179d0bb13e50b8e3e5821b183e39fc6c58aa8843739bc50842158ad613e207ac34706ba0d6c7748cd121d5005e34d8c89002e0c644a884c301ea032c2c8858f0d72070c1be40f58e5e005c07a869b063232244859061174639fc0928e0d09be338207acc89024a1a6c18c8a450d3a34243f78c8d096e49e43e58dd680532ccc59e821d15cd005e644872f042a00a487d855d0ac203d46358ad30116005c012801324be04a41bb827a81eb43ec2b08fd70d72130c323837f05560dcc07a808b05e500a634d80f905c6418445b855d0ac2161c2c884c90a1200a410d80b485e70bcc78e45878b0e192c83082bd00522b4a45bc58b0b1e32dc25a9061005222dc09f8d4b09f122de35c8ad301a21914155837e8053009c00b8025005222dc6be807912c108563978c890d3608547eb90fb09861ae42ae856112022b4c07a837f1a66191a480c08b002e00940448129173503d687d85610aba130c569821b00e603d420b904b1201085607c89b104292906045808f0a75086e1a08ad3149108567508df1194206640ca8d231b522d7410d801b042926c66358d7f0c9526962a08c2492a3049407c8e111a1632340f692789217143445ecc4712a2242a397c3a1148a322439788bd0156393447b89a11ca216e40f790f6934343fc34f87ef0e922f8c8948505136123de34f85050fde0f944d0874921fe439c50248bd917a32241df83a109863f5c68f86b921f615242ae88f70fca2b4c6a248f7948a322447b89a521261f2c72885b920c245dc50a49a5a0c2290455b8e6b142123de4d488411a222b4c690472f917a0e8464488f71192239c3f7879f134a17f439749a5934a36aa47bca450d3a1fbc3cf88f717c21cbe3978b6691ef1a743f7879f16e22a5430a88f6917b32241df83a11bc222f452280ab1c9a2a6a45ecc89077e378445e88c90d56337c8db4a9b958632f428289a115352b0e28283e50b72418456148bd948a1a7464483bf1bc214641f183a11c2a22f41e2843b071a3b446fe8ec6917b006c02388bc9c2b32f470a87ee997b184c65e4de1898615046f040df828a037a740c61b106d379e2cc86111bce235270ac79f1c2939ee2738b7118bd355e3498c02933b0c4c68b48a5828239e46ab81748e030c4c3804501823622921eec99d006219d41ee850087070c4c1c14e79828205c26dfc67b17790e461c88dbe9ce70d6486c909d1d5139c616283269cdf047c452c8a51e4a1a72735c4cf0f4f047c3d388229cb703bc1404e4f884234c271bc62911a938ae1a288fa84ff0d0c124827e870b3a0402683849c5307ac0c84e158e5e1f1a4afc50512bd380e284850d129938062848b709307184c30a898295430d347ef87ed0ea61fbc3ae88031a22120c33f8e0b058a364c1728235040a33646498617154137fe2a085389be7189c86e4def9e4203426f1cfdd20a209f26efc43101a1301e0258c069bbb143449b4a9d953a141c4a94ddb846a108464f42b3817a0acc151814904fa118c3234dd383da1f326e7cc650c520d9c1b48dc599a2301220ac4150429086e72f8e29204a086c7e18e8491ef23dc4cf4da58d5a1abc4c44c5d87562a72256c4ad1e21312e1248da4904f366441348bb9896317400240c9903a03246e2866b1175372e2838ac0954b0adc30642e385c621224d4c9a915493726018843b0bc5193e32787cc8ba316542e84d599ab2363a6e2c6291c32190c8f2802f08dd032631480c90d99370e313859f22a5)) (q (ReplayFast.packedGroup 6 0x29de167907e94e7111c0d040fd9222254c092831d014603f20bbcfc702ed29762a1843709dd29267328aa4948b047c66a87e091b7236c6984a3b8b3223c2515c6ab0d5a2ada0f1c1d703c528a62de85bf00a602ca50dc11f142127761da83bd170505de825817693ab0adc32149cd8be62b422f3c69719b239842f349c583de07b44b749c183de07b44b944dd875213724d8c1ed03de240a4d4c9a90e2a07a41408279012208d40d08cc11a0126a63a3874f1f6e1c7468081a1046a024413e49a3a29a27aa4d0c2cf2401079e06882b720de079a32ac4bd0761137626e86550cae32c42db497787562aaa4b5c3431895256e55282b70496377c30545d981e617624acc0f108d9134e26980308e6f373463446cd856e371231dd2490c2218ec1cd463d8c5236b460186cd03860f022d2c58701f110d62cf863d22a50ec621b8736873f10d41d885a5073d22fe2868d268aeb15d47e48b1a90f300bc83942078d361434103485b8a0a377240ec1f9002d203630a8dd28fc305fc7ed4789868a18da36fc7e11b4620322d5c17f0a45098630a81f104c111a625e8627180909be2ca90f8830722fc25e8545086e18dc79d8469009a026413a826f0c8e194c2f18183056d03d62a485da802717f400986df01ea159c07a83790b5620743418788903b28ec73747898b561a7c3f787491cde208c51d46378a8610dc7a786670cca14dc5d38fcd037a18b415b83c10c6d1b7e009834501ea16ac47e82b90ace3a944e883791416141434f87ef0f3e1b7c4f08249089e3bec31a8db11406026c1ae878913da18ac25986468dbf1d7442382c50dbe280c7a786670cca488403b8179046a0c9a1bcc56711fa0d142a284bd0d76301433486650c5a1e046f68bf52155004e2d5801310b60de42d5835f23da43921bcc35f1416141435187ef06f225f4358910886f3282c282881c8027216c1bc80130b5603d48f688bd21c90de62d5885b002603d443c868306f222f63148c6d06a90de650589e112fa14141bc487992d62fac4e086150d5e3afa3a0c7c7199237640f88da488d71dcc3a043b981360ee42354853a0263a0443c444f886e02544298671089d1e061248b87195636c45c545ab8b0e3f7c3f786ab0f8e1e0442d88bd01ea0d144ac82b91fbe1fb477387f50fae256c4d085ab0d363a6487b84b912ed16ae7ef87ef0f3e0d7415c87ed1dce1fd43eb876b16e2279c50385ab09723d1c25d49a18b5227fc2ca8e0b0976275c30d82491e1e17824adcbeb13921dac4e349599e9e199c332884a8f033f7c3f786ab0f8e3f7c3f787490c2a2564297878092b3185442d8fdf0fee1f143fa87d70fde1eb43cf80f512d625d44bc85950976186c282895919b625ca4accda10a863f7c3f7875d2442212c0bc86650fc630dc4b6485b995e03d2425cfcd1a36186c8cf4781917a25aa07ac5a901e90d761d48e0081eb17f407a835d0d06212c00b435d86ba03d44ad90d514510d761ae895b002e17ec2f781f910ca25843138a7286bb005c1ae8cd91ad2189c0fc8bef068a0ae410f8c050486201c7908c41003a11bc6f685410eee156c5e590da86bb03d44ad801703d2064400b81e91456430414ac7ef023e408207ac5fd12b62714341801703d20a5434f87ef221225c467f895b06ba005c0f48295138a1a0c34f87ef221225c41a287cb0fea1f5c3ae89f50b2a16d415c80f513f236b44ac8efb04fa275411a82c50d9f074419040f593e21e0428282b913ea216c4e286cf1c16186c4ea80f514311e061d489e286bb17f44d1878112b6005c4d087ef1be60d744f149a38f02256c00b81e91f9e27d24d0cfdf13f2087c0fc478192b6271400b81e90f02161c4fa47818bde43042ca87810fde1fd43e587d70b6a0ea44f184c312ef30144b2c61b0d9d256e2fe8613002e07a43274951884208d4308489b9866226a272c3ab09c923de08f82dd0b5e3bda1b6c36d1aad23d628c84fe914b184c57648378b2620da40ed05b1cfe35ea2f2c141133a17944528d9b0b211efe6eb89028f03185430989708cb30b043558f1a8c9b23d4326865920890fe634d83f90bf6256a19cc83b0671085609f82148d9f17cc3df430b805a0c2a31ac5a51b1115be3578ccc8a630cb429845018d0e308a251c0e51e0d119e1c484a288bf047c2334369a4f218546464017802e032640e8e190c520ae415a82bd0c8631041b486cf1fda19bc3318af30ade39dc06442a38a1239ba10fc8fd10ca18d46f68bcd099242ca05acad306fd005e00b80b500420ae45dc894f245608163918bba81b3081464940b5843e0a8c06c80b513062a7a10fc0b50546259400b80d9177208d410f845f14ba07bc9078c9911ed117e22f81ef0756173222fcc7303de0eac80e421f8c2629740f782c3023e41a4822817902fe1a3410f40d98546322400b80b5068a0ae45dc894f01b2090c28083831bda1c8c3c08373037e05ba216c095195610f2151c2a3016a005c644869b085a3e9418c8b5b08be260c4a8442d816a10b4811842d12ca3f7c3f787490c2602d400b8c151f4a14bc1898a1a92a330540f78c2f218d10b64b282a31fbe1fbc3ae8c89016a005c5dc82351f4a0c4c86a895085473f7c3f78749016a005c151842d12ee268433f89a30a1a046c0f790b09347483c49949a192ee02d44c1c613204525de00b80b50546) (ReplayFast.packedGroup 6 0x1f14191817902fe2ae43468ac51aea07242c28a73026d0c8e191835680b700dc5358a1300b62ae408f84cf185230c464b857b0a9242ac562405b80b623e43c4435983de321a02dca1300b62b2c4de91850c2a00dc6438a6a80b700dc53588f90cf616645098359234e0da42e1805b03d2140455c863502fe22721b4c8f907420ed408f85b305ce2ae21acc037137a29ac50981eb06b21ae41b4823520d205e40bf8ab9086e415a1b4c9bd142607ac2cc836886b300dc53589bd142607ac2cc8359046a0da664f807708421c5455c4359806e29ac0f5867b20d205fc7a78ab886af067c0498ded1379035e01e80d686a73234009831c85c71a243428a4684c3047c80e424b806a2cea10dc533233104463388673022106ce0e48584816b047c4bd4037a1b205e4647824b049a0b2c6af8b5b06b20d0435284870f0207e401b84210c0e09841a9837f15a6061438080b50042005c85581b307ca086c7ef87ef0fe21c6488789c106ad06ce092802103f20b8c0d98ce319f20da483042e3966a36d467886bb0332117463a40b584c2323c12590d906820d6401b860706fe1c04165848706a62d6c3c081f9049a08d43528757016a06cc092831d19e102d61568b2916561aec296909d05c63bbc22a80b485c70e6c27f88ae83670c6c16f82e303650d4e6af8341179e314c5698dee85c70a5c2418ccb0d7e188a0d9c29706360b7c59886bb0a5a427469d81b306a61dbc3b882e3090211dc70f8e2508aa13fa171c297059618842e28aa91d51098601b90d9019a1234247843905c502d66d78e171c2615f450489b304c22b0201bc341191e09341658d6915522d6c3c081f921b20d64352831b05be02d4332866b0c0a00dc35d83110626427428c8f4f0a52049400b8757063a338c6788cef19961db42aa40b586820b2c6af90d906b2182c31587eb030a02d23f5c341191e09341658d69155239ca3c0cb5b2372323c3038b5b073a0d0447d90d90a5a223c1658d5f06b21e040de87ea911f02fc636843c8fd70d0447d90d90a5a2d6c1ce85990596357c1ac8781019a10f46aa8c8f0c0e42ac5fe47818b32256c10547578eae49140f7897a843739fc224821a8eaf49144dc44ad95ea12b468746fb83862bf21c2cf511fa909fe2cc82490b8609fc03b83848c131a1c17287570d89180e2838a9e8a6b1e7c3a488f70f8d14ae08b81c9241912de1a68820895712ac46a41dd8682092415c8bb91df617846e68879009607741688f330bc632ac3c08d9689230084892439593da3f4c52943078d3e3f7c3408a8e85c7427477288ae8417023c33690a3041610f405f80cd13a9082e336864b2146023c33d820b0a6a124417188910b2e014c6168f750c4e4632171c491180e07a4105852d0a6a223c63282ad0cda19ec77990b3057a30dc7c28c910e42190c30e861b0c060c1c2de867702e20e8482887df172e19f417180fd121a0e5430484b68a0307d40f98030872b249c4818395123512de6858cf5044a2e12248c66d0b7e180c321420b8b3216fc2cc820b0d72241444c420ba14619b404785bd00a62dcc248890519f62b4c6df820b23463bcc82887df06322f6c71c82251d11082e0478b7309222b4c44688810cf61aec33690a319f614ac44789050c3616f402983a118ca082a224c95f1ae5082e8598b6b03ee3c643ef867d0e42301c0f491a320a20c6472b82e30416112428086fb096e1fac304c6091ed632023f5c85b1c1624b237dd0b10fd6342a280cb9701f9112622489df069a273a224c8bf11ce3b643f786170f3e487c48d420b863249e42809119000a082c17c8ed9216211244b842f98df62612171ccf905c62f844be82f90a010b8e67c800505c62f844af90b097c335cc8e54b738cda190a482c56b091e023c569458d8a8214cc2c6488f8cda190c30184910b7a3584325808f0c861504248858d0ab62b4a336cf9d16e610342428d61120a19b44474bd79cda1912336cb73098e16647ce840d191212146b08905011e2f5c0ec88d5154a190433681b909f119b633685390d720dfa5ebc40d011e30fc93b8cd1028613e25b9cf9d0b3232fa489c6771e32043461f49059f3a16645b98cbe8a03244c48289030a02241a5b9cb730b32023c93b8cd096e712147ce856b1ac12556010864e86af2ab44aa81c906ad12ce25989d4881310245b981b0849f07641278e6d24e92e9e69c867301292e86161817f0e2a117c5cac421064e08d464f4715823e05fc38a907717a524364d288bf134a2e84496856912be00847ef87ef0e921a6c48683010cf62e5488c912f057e28ea5cac9a5174224b42b4895f121a0c040109147174e216c8cb81e917292e9e4d28ba116b624b2486c021182a449442d8b5b12192e864d288bf174226940f490e70ea21a6c16f80130602451c7ce83b7040e03244af86ab0d66185c4868ba386323e925d0c2df00260c048a38b958aa6005a5bec7ef0fda1eb4773885296f311c4220880a96e3115435d4a33974232945b88a3302b62e525b8cca516f22df25b3c01919712cf67ee8e5b00f92c6e05e8bd695e7015c02e8bde88ff38f423f8e4495db00844014ac3868e0782550c3bb07662a844274197832e35bc0cb8c5119852aa67c591d7066d037e34c8b8301be00c2550c1451342316c1094a9f9a323d5c43f49a18d32268254dc4372371))) (q (q (ReplayFast.packedGroup 6 0x10143358e4101a604c4001803a87ab36ec71c83d5178e109e077838087ab06a40008c7b080a19ac72080d3006600ec7214001880a19ac72080d301d203ac5e38e311b7606a4721803b00020f5201dc57f02be3ef4662400b801631ec075803b10310f5602b8c270a5101be2388e3e801736ec01d8bc70066390c00584050cd639042bf8cc50dde1e6c0ca8d8707aa38ec213843f088601ba213c4050cd6390406980bb0332128467a84710e290f5601d8bc71c8600cc2028cc50dde1e6c3358e410afe002c05d8b7903321c6a144c6d119e900ee721800b080a19ac72080d3017603a463d8dbb0afe00ec71d84470332065467a8d870da2003c142ce3f0a3211c42358426843713c469e403b807638f4077800b0cd62cdc1c6840f23aa13a42ee8648807703a463d8dbb1c86002c3358e41050a38ec01d843f088638fc1c7821b0c0500ee3358e411b76390c0058cf70f261e1c0748c7b1b76066467a80bb0076065428c800f1b0d0a166dd80e918f619ac72084471b0a33da06fc66b01de192402e866b1c8211cc22382891c72101406982851ae215dc06f84a0851336ec0778e31010210143358e4101a60a240d486f6850b19ac7208447080a14640da8d870a6637f471f41b5832a36ea06fc7951f5e2fe2037d23f1c7d00ee05d819918021c6a005c00b0cd6390472285791c85002e722803b1c7a002c63d8dbb010201743358e41080a128c037866b1c8211d420281b5178e03bc71882851c5a037c3ca8faf0c4506d60d5866b1c8211d420280d3017e02bc3ca87b7094210fc22184471c7e38ec6e88d60815f00cc20286eb07a901be7248dbb00ba10143358e4100de20243ca8791015e1ed430f80a6815f10147d792a680df36ec040866b1c821014251400b807638f4722800b1c7e03a45e3866b1c823914057806f1c7502be5bc87930f0e2fea037ce3f071636ec0d580eb1c6201743358e4108ea1014069806f1c5a2dd4704406f809a03ac0748bd504da46e40fd400b8cd6390423a840501a6129c6dd805d0cd6390423a84050f2a1e447d781b51b82002a01dce4500de00ec71f80af18f606d607581b4815f3914037803b1c7e02bc5e380ef036b38c414582850d8a3922057c03b1c7e02bc3358e4108ea101406981b50dce1bbc3da879b23dd06d66dd8033080a0f5201dc66b1c8211d420281b50f2a1e4c37587870de600ec71880eb01de31ec6dd8bc700660f566628e42807719ac7208b3705120a2c1428e391c9238b41ea8c7b088600ec6fc81d909fe38ec0298c0d178e13d428ec5b31b7513fe21385190a3a017c6c344f5817e02dc1c6840f00620f8479185d723390f5615680e9103106d6202866b1c82034c250844318f603ac9568e3080df19ac7208e4508ea01bc63d80e901be2f1c6dd866b1c821014069860500ae1e543c886eb0016000403640df880a19ac72080d3094d01be3358e411c8a11d420280d3010201bc69e8059036a037a037cdbb1c8a06ac040866b1c8211d420280d300de037e3c286fd0f221464250843f088613fa037c4050cd602dc59b8057178e03bc3b68073081e01bc721858f105a056c58a8bad07aa13d42768cf51e32037c5db476d8b1e229a202c66b1c82390c2028e468e3733d438ac6d11c7d13fe27f8e3e87df0fbc72346d58816391a368c1951b0e040441546c58c0e38b2335c0f1178e03cc6068e308cb315ec72246359b0e03dc73e462391c2181c71f460582be390a301c1951b0d16ce0cc8cf48aab36ec5e3870b02b2398c67a45298f2231fa290cb0f0d7514061e08af488ef0dbc068445f9b2636f43f1432383d2322210fc431209e34c2082d20f0e8e3d147db8bd31bb62fda02dc05b14d6087c08288f901db0ae41a290b310ca122c5c580ed1de9087e6f6810481b3061c6e440d78392180a02dca1300b6290c1918ad1069a1a1c082821f0cf60b141a2825101ae2ae43bb8ac510461d1c77387531f6e1b1436182e51b26153406c435983a21eea191ca1301ae15c455c40d780b6290c08288230e9e1c743a38fb71e8a047c162825111e605fc61484cf05ce0c8c5e985210f76067c0d5847b0692035a1abccd12165087e1ab8ab900b6290c16286af02fe133c10f8ad10d0e0d343f1875f0ec61d943ee87b1102e164c5e9842118ee182a10fc359043e04121acc357157205fc02d8a43158a10ac5688a1308be35943dd43579426041456588f90f122a9c3098358820b284c2808acb0cf6047c02d8a43137a16641ab8aa7108a185c04980051e7a040c08290af0cb22b421abc59906ae2b1402d8a4311f21cac45e8a8d15a21a1c19c8ab908ee152c84788130842236a19cc5990a8610dc26883391ab1140608f805b14860b044de8615230a14a416d8aa70ea21acc35586ad15a21b5455c435786ae2b2c8c289bd0c2a016c5218a13058232bc2804529887e140608f8c9b091b0b6c864874f0b6e120e3d28d2e86af269455c8caf154e0d5c5358f1715a226f430b8a1300b6290c08f86d108ef133c1608f410f42304416d909523e10d5e4de80931426016c521817f10620d5c38d43f38c2e1b6a1dac54b210e3a041f943579e8244a202dc03714d6016c5538357137a185c357874b06ae26f401b8a6b2392284a1abc35706d30c4c7d24357806e29ac50982c300b62a9c4b381171faa1d1c3a78fb70e3a) (ReplayFast.packedGroup 6 0x4c080800f027a063a01dc001013e31ec1e4803b1a7a012423f8dbb032a491c6c3403b9c86004471d83e7016e31e45e38bed0dce1de46318e45038200ec6dd40499c86004471d83e7000615dc05b8e350efe3c7c3d48e590a2e361c00b810118d100460088e41009238f47218f01178e0fd40088e411e022f1c55d8c7b00a202dc5f686e71f4204a407f8101021234f2008c0491c7a390c05b800108e60fb406987950f221bac0538e3f01ee31ec5f68bc700ea34f46dd81a7002103de22d809e81a7012471e8e43183636ea053ce4307da49a2024cbc5016e000407b80ff020234f46c381ad009231ec0378fbb0e1a1e6c0539271178d029e55d8e410002027c72180030aee0384203800680df103c72381572321012608081b51b0d001e21f845b00de1282001c003000e00040248457013d01260aa800700922f1c208800100ea13e40248bc71b76001c0aa84111c8e31ec001848507c604840de8602809331ec02481011b0e05541f180b717da1b9c7d080ff026101260338c6916d9000e001804918f500ce07f8bbe8007391c3f28001000601d4019815508362f1c71d8e3f0712001c1f180b717da035422286e70fd21ba43b982510b5216b46fc804f03f636ec716819504aa11f46c38e311c9206e414f87fa8093012480880039c86000c021804f16d9000e69e8e3f014e02dc0aa83e3000e104471e88e10efe3c7c72c8d87006638ec6dd81a7183a3eec16f800301a610fc222872318f5034e0aa83e311c21dfc3d4877b0eea00cc71d8389016e37f41d785190026003c28b81bd0cb1029e69e815507c602dc05386e71f4203ea053cbc7016e056a019c00702aa0f8c05b8051082610345e38e3d014e00cc71f40a7978e38f472180d31c8e0e3c24283c50cda47140904033957602ec63d40079c82390c09580a71c76390c720815507c602dc0008dbb000e103c03a8e3d1a7a11cc0d380110f22306a008c7791f420f2c0088fba800f39046dd80e5024639140538e3b00a2390c0aa83e3016e2f1c0038c7b047a2fb40ba86ef03821e6c3688e3f08e200ca003c0e50002027c21f845b1c7e11c425087950f261bac3c38cc5000e10a2091cdbb0a92029c71d805102aa0f8c05b818b1a7a097c09184f91b0e103c0b2c1651cb1097e2a48175081e13e211ec1230c05062e7208e430af205541f1800100ea2f1c40481ab016e1e5c3938bb2814f390c720815507c602dc000823d1c8a15e423a8dbb014e34f403a8bc724ae1bbc3cd81891015029e0d580e508ea15e405b8285014e154428c818b1b0e3964386879b04bd062e05b81010312062c25081bb0f2a347471c8fa706a204d2142c0e50f721e5c12fc189094108f66dd83a102aa000412f8d3d00ea08f212fce411c8615fc072815507c6062412f8d87020206f473e82850315097e720818902aa390c2bf80e507c6071e05b8e590e1a1e6c25441b79c3a2fe20c4c001087e111c04f8c7a82cb2f1c05b8f1f0dda056e5f68c7b1032055e7f48b6c82ab1aa47218e9902261aa47218b3902aa3e9467980010e423dec6fc825f18f5055689d8f1b22b20afc7b18e2682a32fb45df8c7a81a702dc230845318f6034c71f41319cb234f2095c57f1b7504863f28e3d0002034415b82831c92171c2409106821339646c340df978e034e1fa80bb871611e47198bec816f36ec0a580010c0a2f1c05b8d3d029a1d0c67a40b78c0a2f1c0008e4302b601d467a40af824201240ca8c7a8067110c250400b833236ea000c0011b0e002c0da8c7a8017002c0008d871b76064c67a8103177d00063358e410002391423a800b0176043419881891c720cd416581b71c5a00cc63d80e901d62f1c7188dbb182615f43938bb302961552019c00b066238e408680bb03120cd471680011c8a06dc3358e4108ea034c0198e3101de36ec5e38057015e4afa019c00b021a02ec0c483351c5a0cc471c828f000239140db866b1c82034c156825500662f1c6dd857d016e06640e58cf50296010c7f540338cd639040008e4508ea002c339866f0cea034c59b806700ae00cc62786f117aa38fc22389131c7502de0008e450cd6390420282f2807706641444001801619ac720803b1c76000405b8bc724ae1b9c37787791f421e6c5fc8e3d09e2390c69e8e591b0e04346dd857f16f239f471f40b7800200ec71d84050cd6390407780e9016e38c463d8dbb1c7a020422384f11a7a01640d381990e2633d4724804301be1bd47d380fb9cb22d746c340df801619bc3358e41166e03ec0ca82551b0e38b4298812a800300046dd80b71c7a13c472181551a7902de01d8e3b01d2037c63d4001829600ec71d800b0cd639045e380b71c7a11cc38581091c46390c17d8b991c72000463d40b789e2055a01dc66b1c82054423984711c7a38fc2788d3d0076109c5e381571b762f1c05b86e71f4204c472c8634816f2f1c2028bed18f603ac40c403b8cd639040a884731c7a13c469e8e4301a602dc5e3803b1b763e9c2bf87251719054672183d5038e02de005866f0cea10143358e41016e03bc0238e311b7615fc0b284fd071a103c5b78b8323aa3de42e286bd0d96054472441659b7603a463d800b0cde19d417d810909e246240b285b2838f0f540058bc708d634f417d8109178a071a235c66b1c8236ec01d870d0f3631fa01dcdbb034e)) (q (ReplayFast.packedGroup 6 0x1b4a020c54f1c6900f6780804280771514835403580f62cf2019c90f03d62482008c545002d003e008800f00021f7c12b802100b6172c2e4883b0006322433d8819044a2f7c5f480331542190420f40338d32076c6a98f18802300440a0800f0006206464489a11bd23fa41538dd48023003c41d8699059a0c32007cc8900060f8c0eb800f0b8a0f6c61d82df15e60044045808d0112023c3f28c9517ce399c74e8e951b3a035491d84790efe3ebc78f8cbb1a9a0bfc74481af257d004633d800f0b2e32240eb8c3b234e213c448400f9912075c1114003991201149318003008a23040ea85bd0e56076420788811f262fcc10a8de680171a041714007804a00ac06140039f3a104c8598bb4800336ec000804918f6003c71d8003087e2e72001c04918f6001c00180571a55000e00880331c8203940058e3f08f606ac043800319ea00d47d88ff91f66064c6c380410066003c71d8e4101ca002c71f801108f606ac043800319ea02dc1c6803b1cd234f201dc001009231ec0078e3b009a02741288089020e427430e803118720c6c19981cd047238b201ac04918f6003c71d804d000e0224008854900022cdc14180351a7a00ec020803d1c920a2c1488e3104d238b2020c0331c8238f41f7800b1c7e0e2c7d780330e76390201ec38d1ee2125434a85d701a213b433b88b9028602a45b781db05a900ee01980111c8215f4072800b1c7e1e547864035800633d400880331c8215f4072800b1c7e11ec2528b470f29003e0038033009231ec0088e410afa002c71f80b7001e34aa003c00319ea00d40038e3d009201bc63d400787c600cc0248c7b002239042be80e5001638fc000838b007638ec39d8faf000d00ee0058e3f071600440198e410afa039423d844109421e547d7873a800f1e540034033800633d401980359c76137c7214033800602ec67a4011801638fc0018cf51c8a390c008847908e238f4720803300762f1c01a8cc50dce3e842788074807739140058e3f002211e471e84711c821044278800319ea05c46c1806c8067390c00186d5178e00cc01e8e3a8067024477e40119c86004436a8bc7015e00ca008c09f1c92029c71c81a91c8639140058e3f010e000c67a800100222f1c01a80dd01a60a3c01d80148023027c72480a71c7239140018cf50002037c02c8041051e00540de801080b3391402e8e3d00b2086a06fc0e501c6037a020ce45013e392424b80a71c7206a40058e3f010e000c67a80010dfe1b740248c7b011201040c9809d1b0e09440de80d1053e0abc71840df9c62190472040d380ae038204fc03301a638ec7218e4501be03dc5e3809f01cd03de20380e681bf029c71c82970352390c0058e3f010e000c67a80df178e015c01a80dd01c33df466240df81a638ec0538e39052e390c722800301be38f402e80e101cf2aec72040e1801638fc043800101ca15fc630879b000f001c5ce40df881e13c460440d39c86000c26f8cf4815f0f8c65a40a79c86000c67a80a7000633d405780bb957601b2057ce43000633d405b8e410afe02bc1258bc6815f390c72080011c8a012463d808915f2392404f80e50afe02bc71e800b1c7e0e2c7238da71f5e1e5460d40af8002022457c8e490386002c71f849301a20a0c14e8e3101ce1e6423387bd1c7618841c6840f1bd5027e721800307c60fb46c180911c7901b60cc8c7a8067012463d400b800633d4019806d18f6023c000800b1c8a123c29981bd01a239f40c6802b0032043404e8b8704820d0c57c829d11061782005c06d18f6108404f8e410016390c0018cf50e46116c053400b978e0384005409f80da31ec2108457013e39143918bc7001603746dd409f8a662362036c0030a39002e7218e3f000633d45e38035016e002c93f8e4080171524721800319ea2f1c01a80b70002121404f800b09960f8c03686e70ef23e845bb8d3d015e234c71e847f1c8e04841e881a3037e171c3be8e390c0e0a3a005c00319ea115c0058c7a813f12f404f80af9c86000c67a80a789be38ea04fc4c3197e0efc2dd8b6c812313c40b84075969a34f2024c0030b65010e3258edd0b7d00ee0018cf5037a00ce6dd80118326361a007d257201a2de2001c003001e34f407f80111c76390c63c8bc7080200ea001c00f1a7a004471d8e43000615dc05b86ed0f5231e45e384010a2e003c69e8003006638f427880ff18d242ac00b400f816e003c0808d87008605940078049000600446dd8e4101ca38ec0c480430202361c2bb81c68093003c081802d0032009401580331c7a2cdc6a88efe8087004471d8e43007b0ffc723400f825a003c6c3803d23562f1a01ecdbb00ce05d4057403b816e0542007c00f025a00cc71e80030002163c01d8175024900ee0219222801f022c0968059006638f40088e3b0002124c0de8e7d001e034471f85190506021c0928dbb02ea069c02180790822390423880e522e500e601c8cc4806700ec63d803d006634f201ec12d000200ec63d8f7b0792004471d8003016e2cdc27c85570ac20d140078f051b0e06dc720403b8076000c00880911a4900ee72180b70002027c63d803b1c7e00f469e8c7901bd00f601d8e3f08f2000404f8c7b002238ec222803d070e390c1f380030aee02dc71a80bb1bfa1dec3bf8bc70a321dd478f87a90e860ebc72c85171b0e) (q (ReplayFast.packedGroup 6 0x4ac4e481290412397a095c10306d2247a094cdc71cba2ee2091c1e111260002082cae9068a18a4601857305660aec31e410382061f7c50441038206048c502801312ea18540828a070bde1a041b680fb0d5e3f92091c103021738dc1af8c8918ca0d9c732410394161aac0828a070d0225d40818a050bde18547f2410382063e72082c10b140a004c082810b90d217ac4488103874225d450586ab0b32040c4f88c8903d202e2081c3a1141619fc34d83b71d320ce47b291f4817302e44a8810a8083121c34d8a070206165409180fb0d5e1a04010886910c6219c505913f0fde1fd43cf87d7025218544ba878913f6133c1ae83a3075a1f9c4f382c7059212e436b8c050ef6186c83180410b9d04a642380fa824727c43098a090042121c8308a0a82132824082c0210c72282c7ef87ef140a03dc0828d6919fe07e400b84370e81041630a8cff12e9040e504802110d21714340859502061ac430a86130d3e25d44f887ef0f121f2c3cf89fb0b6a47d445f81e9099e0c4c5dc87e70d3205047c582bf0619040e13b8a08819f16648e9839d087a033c05f80cd149101b6036827e80fb360c03e920512b103ee07d810513b229943ef8102820b042408280fb9b8603ea082c02114ca1a0434f87ef0f96276407d812303d204142a981ef14c5041652b8c890209048e010869f0fde1d2481c89d881f71f7c5338cad149a03ec53285f5024503ee3ef8a67195a04a407d889107423f8c4ec412983d2322407d41239cde2762084c7df14cd03ee07d8a67195a298c07d8a67149a17ec35187ef0246298c08489d88247047c4ec410983de408207dc10914c61a9407d4109949a298c52b89d902122874090c3a70c2617fc0f78f9f0a5d04260848a67149a298c52b83a70c2627642ff81ef0b721f4c3a882dd022e0c5449b410994ae27644c18a628207299c2fb8a1d020638a44c5410394ce287410486830bee3fcc0e8914081f728744ec858714ca040c07d82b91a7d041e1a282b9131a42ca082c70914c5040e50e86890412466c0f784f314ce04143aa810305c904163a4852e820729342fc8a1d04120d1c4ec919b03de03ec0f08317126e01ac7f0823081f727644c588c70a5d03ae19190e681cf2d5c1f58b5080c7150403187c280df07bc4b1404380de010c064c0c900df249c03780e712423e7407d8091123e07147ce83a123722a6c21091631239039e657810280df1f7c48d89270d56207c49280eb12420244644891f117e039c48c83a5093e21f44818ee118ae1fbc3fb891d0eba1e2c3cf87c500da139c27089170cbe01ba081c0eb124a1a2c33c80e70206248c67d86270b3e1a9c260864517fa3e12081c91f01f6039c48c86ab0206150c48e854b075239ec8b791630f4605e40bf84210f9e245c5d387be820717c407589250cf21aec1a289030c2a16c207dc0e7123203ec075850f1242024448f40e78fbe24940758921012222fc3ef892501d624844738091123e19ec40f85991f3a370c02b80d90766248c48e8bbd01cd03ee3ef892481d71a6c08180fb01d6249a081c013090e249c08181051239040e0098487124e040c0098021090e249c7ef87ef0f3e207c6028ded06c60d84668835d123104161a280130042207c31b8d411235040e00980210c36074440141018a8a21ba07dc9251206004c0108fdf0fde00dc540891681ef00dc00940eb890e004a073c9150b8a249400989211912371c03a40e381264962070cc8105b9037e177831881bb18fc5c940d9a3c616fa06ac3a51fc5034e08f89ce813b1ae419b833b05a647ca048c0d30b32024433d85450d76035413a8fe901d617041de809c81ab024485584bd0b3232a42a2883b043e03542b080d081ab0af4069d027012102560bf81048123166404880950b32034c8f480911076035434681850bb2163206ac83b01b202fc06684b513a9034e048859920ce034c64580d501b3428c21e40d58b3220ec33d87770d1a06141968aa481a702442cc8095812a46e2048c5990b7a16642df80d30b3203542ab84d101210356061862b0b3249dc05d80d31af220ec6f38e6d1e62192c26480d1238a0dfa069c599191235142de8de11cda379a061cbd711a902ee8f3883c812f39fc4dd81eb1421005600a8096816f1d5c5924033936200ca057cb8b1d95025e2a184371fa2194c1cb83cd0c22183c06c81850ce218b415b83c10a6e025c256408f8d6e19a419e4015886e150c00a86bb065a415a00ac5430cce2ebc29b808f002a2bd2053c023165d023e33385430a6e2ebc0478015895e130458480150c89023e047854320362e7a047c543068602bc0478bd911f60d2c15c80a7050209e404c8241002a0f0432340a7811e150c1a186bb11f60d2c5ec80af014e09041368500814f0ae43348343069609f409c809915f2191c2578b8a811f02bc1a185430a6610bc04786bb068619a415c8bcf1b1a0cf457e80990982029a047c0af086610bc299808f068600ac00c82d3067e2f3c19e8afd05760264140854311f63732057c5431482113a053c34304fa0a042368245187d027e2cf88588123150429b8d1b1119023618e873280eb0c64024406f9a5a06640c98b95089901b62cc809503e607d477c843b006101761d08f9c80b30c4c2f24057899e2df2021c0430c96130440f8354809308240004043903e) (ReplayFast.packedGroup 6 0x1f7c0474119810602044188119033d023e438808f109a077c0408085030e0d0444f8e530ec21be431781fe830f023c426818703be020c04380810eee23345e987ab1061061e04080850cf621c447582150e7a18ba047c1df010202141a282150ec607b444f8249041e1ddc0478af110e2061c5df811f1601083e0418087010223345e987b30e3e083a10ac08301021c74107c83110e107fe04888ea83f7020441841ed9ca621c20efc7df03be20cc47f41df83da077c3ef8871119a020c04385230a961ebc3d987b11e821d9440a8e53113e00dc445868724121b041a3861b143244a442641198232010a0f6c7df10e207b447f86ab010602040fd83c7109a185c30a88c3067223aa0fdc1ed11fe1aac041808110620f1c38b8fb71ca6227c00a88c30c2601b447541ed810602043ef8871190a227c72987630e3a20c20efc7df11bd06c60f681b0837f1f142c041b18026008430a864e827b0d8453740f3806207f2054cfff050100c601785a7048e00b63068d630c2100968cb8a54803300b453b869909aa051427d81bd003200940158e9b189207ec206840f06121d6c2af8cd70ad214cc0188361178602a407985bb0cf6469a079c02b108607fc04c8af481530d84015821313420ddc5dd40318d3213540a28c491d361034167802b01520c42016c12500623cd45b3802d0032009401580f280630064012802b027a06c44d08dcd0b7600c20d8c145004a00ac00c8133059e475c8aa413d862604f2054c21317920a6c324402d805a0064054830a827b0b3c0a2802d003200ac34c8e9b23b20f6c05440f38cf627740ef40f1841e03c457485711ac2149a078c83b06e22ba4569883b06de17ac07980f10c9503ce1098ecf0b3903c609e883b042a06fc07980f10d2619ec10d8365217a452418884eb028a16f42e181b10b36234406e421b8ce616f210ac83b0bd62ba409e82e91a1a0f82107c83b06de0dc41e08ae9045502263f2913b011104f641d8558801f1acc78d875105860b740f5898e800f1a6433d83db027a095c2cb915d000e05d4007884f05da0bc417a80c111e213e440d8fc8841b16542f9880c840f255c2838ab083f70f5c74d84d309f9075e0eb8f2c83eb321c0da41f38562196c272404d8786013414041db83de075630983ab0919074608f89ca839b2be41bf41c78f062e04113822119b905766d98ba902ba331a0cacfd301f5022e160830f10ad02260448ca1011636a40ca8df0806316f433d91a70d3228a41c880308373126c83d41b58fbe041649e81b51272041406186270bee24ea082c105007606d449c893d012203ec2878e6f008504160dc87f50fae1fbc3cf81b5127224f433d8105127e209404880fb0b32370c7ce80d910b624ec1d083b300ae138449a865b177a24a4061861b097506e6082893f1fbe24f20dac105127e24f40dc8fdf0fde1aac29a8042820b24f402181b5127207bc08241bf95d20dc423b4105837247b448383450d2220942c48933020a22c435d41b98bde17ec49d8dc3007506de010869e836b24f4021809121aa03ea0d6c5950a5e07bc2f98ca6824707bc16e823f09061d3a01dc1ad0086048c4a5803b025a121c0108037129a24c41919196835b048c18c892b129600ec0968599191249dc2c38e07084a2522091c03b025a166433d806124ee3e7435280431256161c10b89490246082448491b9000202b430b894108a611647c2864a80771f7c01d8909008620cc4a6894b0bfa449201dc0431066253401d894b01ee3054498403b868a010c2d48833129a20a483581dd126207bc6438613128200ec0c589451286069e6f28a4482470244352812283473e141f8406d907601b20a7c14f115102be6af80ae800f0064003418f99fa22f206bc11901ad062e47e87888313185c86f4185802a292a01cc401007105d62d1820c82cb0aac159415b8c2e11420abc207153905562868dca82a30f8c6a3413d8ac6455a09cc117223d04c609681310fbe24ac0488a21144e289418c8fa5022e26040f58512826304b40488a2111124354512412d827a265c4f481390d4a288c89480610e9e3d043d286db027204c45278341027a212400a803b19a629e453f812d10fd04e609e8a8b00c22a2433f81390ea21fe43508885195e2124359413993d204e4511813d0e71050e0108fde827b22b40988a4f01db0ae41a1824901da0b442f040ed81da2e1a09cc131006e293a098c9e9027204c47e987470ea61a945458a23096e161c543413182622a2c3528a23069a07a415c894f177232d411a922b1a022f543af83171e82225c4a3413986362a2c54482930042334c7ae41318aca265a096c5070655030e0618c888253465451c4123824604a2095cded19fe048c09482b9046e23f47ce90b31e06219457c87068253219485988fd163645a46f6862901da0dca091c1c51f39042608187df0252052c0208ba281bf082409140418fbe282406f8109140a00dc0204109820621a410787df0252052c504802113ce14540358769181d037e3ef8a09004204a40a5810310d21a5c31c8a0b021219ec7f3859703ea07cc4328fa50c36418c2a491a70166037c1ee41098fbe0422094c103057220f43ef8a09140e17dc0948103057208dc43290b30c36122c6f687df141221a41a38bcd1006282a094c1030fbe3a645048a070bee))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc083829282e701944cd810700da20cc5488173150627ac52881a714f505ce4f58065133629440368a7b068a0ae41c189a305ce32bc413406594a20194512829302420244541806d02e629ea032c9eb00da29ec107809101e22a0c54881eb239205fc3a3865100ca41a2107c9eb025a18540f88c8682e710ac548406d93d601b44cd8061041e28941608173002a29d430b8c5482e7083c512806d133601840b98a750c2e1d2c160912f133505ce1078a2502e61d1c411417394a2083c5128fb702e6117c548420f841e01b44cd80f103d608545288c870c2e0ce453a421580da266c0308015191e0c0c53a420f80da266c09680610ad901b64f5810700da083c53a8a5105860184096861318a901b61078a7500da04b430982e100b601840c287da841f22cc3c441ffa1aa047c51a8b89157d07ee90780fa83eb0a8c08441ef904632020f6c2d10b410486314810b1bea04820ebc0730631060e1f28182809b441402641c58bee18044cc41bb9f3a114c8dc41b7800e356a0c1c195021105d65b8864682db3f4c6944107820e0d14048867b0d763e740e2854682cb32d44a741318262270a083c2b9068a23f433d8f4f0d7637b40b2810718ce22041ab886509b205241b1816c820f19ec1a28f4f0122041c7d2867b1bda05d41758a3a82eb2194268816d906637b45e5867b068a1aec0b28f4f02da181c29f416d838601b41b941439e36197c5ff4133a08649c42e040c18a8a38aa00fc0070fde00843e390610d5a03aa003c0210d463f7c003801f018201644b08e028183050c003401f910e001e24380210d4606dc340867d1fbe1a6c542895f158e050400383db189205d4853801f0cce13441438fc9018204cc03890b71d0e106c25c8392828732bc048881c805b00b43a2411b972e05b402440538236014c4e290d3002d046e0a585a91066008408d89ed18b20cbc4f184bd0c7e226c4f28183086e00544c983b08237052c010811b02861fbc31f90208237052c4198e030236448206ec96f072a465c4c340538376052c2d4863f024a014c0f682b9068a17b40eb807b01b907b60f4883300c2008418387ef204244244b7405383d216a4029804b1a4a07b4424895483db011400d812505fa0ae406e41bb8b5233646b4862710f207e413584690486099c3238f2108de31043bb855b0cce37fc0dd837e83bf0eac0f7861303b6197432f85b7214a13920dac6ab193906765678ac1085629a20c7c83301d506163e78086825723f46e741218c52030a07ed0d5023e341a075c0eb0fbe2af2075ca0301d62adc86a80fc8233047c86a82dd04323dfa07ec091156503ae3ef8a03023e2af400990cf00420864326869f01bf1ac429a87ee81ab0c740108352811f02a47ac4075857a0e02037c50b02590126024896300ea01bc4a9808f036a010c3098c86811f010c047891100de254c024896306be00dc4b4892f0d5644341f9408f80de254c02489630c2601d4021808f03e9012641a804901aa166493b83571f4a0c641b18dec81ab01bc024888101f9021631380bb1fce20f48c680371ee9012601d807500de254c02480432276035203ac1e9191201d2037c043010a01bc19180858086037c48880eb020a0d7c00a803712d2255c6db892f0d0e0b0487380ad099e1d1c3a786150cc21e944b18593010a0c7443f40eb81be24440218fd30e9a1d1c3e78f4501d6061421b8d6900b6375c19c896281d7255c0c7804912ba1f844b440df809225740218835068a18dc2b3895712d2023c0da8fd30e8e3d143f0408f85c200dc02d892f0632037a024ccaf009101d64b181ef00850126048896312a601d44ab8541011e016c309804303de021c3e987511fa604141a08037186e24bc18c8b2506f60122047c6130122010c66c8df3007607bc1d385ff0b9a04141248037186e07e418c8b2480eb02444b189530c26010c28c8075006e06d40f78fd30e9a1f3c0438d0300b501d644389690d560244021892f0d0e0b04047805b01d6130c1ec807481d7254c4b1803b099e1f22047c92f12a602444b180431be6048401d40878be64312042c72b012244ea041c1131d1502064fb809312f501fe2298d6d17b900b603f802d011e020c0428081002603dc0a18487010d0206016808f010203aa03fc07f011e07a408c8013025623bc0c7801682570464047802d1fbe161c2fb8328823300b40478143010207bc43a863902550206047802d0286008403f88ef0c72067203fcc89005a023c03f8081005a023c0488d6b0652165c08c88e31dc222d48a982010c66001c7034119811e050c08c419d8d3e1a04194412ba1820ca208cc08f01d735ac2c38328810f21d483488a2810317ac6b58328805b1fbc01687190102021c04780130eba1c64041808501d6215408c8a81064a0c4c561883881d71c640ce408781ee023a040c083010220c4435402d81d61e043f7809102561eb438c802d002a0674043402d8b3219ec61b80830102021442291b9073a077c016852d1885077e8dc8c89049a2ed461f8f9c833b020c0fd40eb8fde1c64041808101d620c442a40eb8fde03ac04887ef0eba394c020871901060204042819d064e0c940e482bf033f0d1c8aa8042810f020c043819e81d71d74041808501d62144738885481d71d74729874901d621da0cfcbd310bd061e0e18bc2811f) (ReplayFast.packedGroup 6 0x198c3348af9062201e2011c02900462d7c0008051168208a45974051804600a6030812500021adc032828100a219ec33c802880cb01847ee802e80c3031c01780010d6a1adc0b58afb160608a42904047805e000435b80611a6a011a030c4db005d011e0178cb5005e031c030816b02d201440238065014e014433d86790ead01960008afb1606096c0024047807600bc33d86630cf2199c4dc80b507522c1c02386d909f9018602880c7005e000433d86b70cf201ec6c18281063a018401440519066186c028854900ca01b48318cf900a2019c03c8313018d01e6017807300021adc57581cc80db019c02880c7005e000435b86790fca00840eb81cc80cf019402885491066186c33d802300ce2da431383f880cf01940118b5e80cb031c01780650076019c0b585091619019e01786b500f601f400b406580a2031c35a86b700c22c3403380650a42070401786790fca008490a81d70869019603380c700c22c34333806518924852033c051005e000435b807300ca1f940e64065818e018435a86b70a41014601786630cce01447c0807880c300bc0b5812480a30144017867b0cc6199c01d850900c201945a780470db213da032c50916b22c7c1fd81f480c300ec28480c7005e198c33388ab00c205a427d40618cf619e45af80d51619014635a858a80730004322402f805e01e426184c70072122400086b50d6e19141bf86cb0556061a017c05100ca018401d80bf07ea101c01784bd16a50146030803b017e014403c40658002192c33180610cce00e401d80bf07ea019427e805188160142032c0230cf244ec2788b0b02ce2d12030cae5000219ec032806116822d3c1c6910501110186030803a805f00ec33d83bf005d01965aa803b07ee2d7a01cc6630cce13dc01c80b700f2019c25e803b0cf60efc0324067816e00e401d806700cb01b40324067807201e4000867b0d6e0efc230838d1a8644140268e4b00ce2bdc5868199163902261168227166500e6331866709ee000405b8039168608b45b1403980f202dc01c8b21016e00041168b1880731034000803924b608b459f4039800200e45a0822d16bd00e62bd815f00721bb43938088818f000417b40b78cc6199c05b84fa817f0004322862715ce19ec33c80f8816f01e405b8ae500022b6c35b867900462b5c07f905d1bd22b541408ad904b644640a884c3007502de56e8167175502260d58bb280f3000432540678076142492940518d6a1adc01d806d00ce0144011852080cf19ec20686d8805f019c01780e680db102c2008b5080cb2d3c030c40316bd00be017827115c100be1f483f715bd009e06680bf09650006013802f0cc601840a3814100021ad43328679040217a41ef84f10b1602245694061805e009c00086630cd20c341bb924a805f009c10182df055a19e4017837706260bd40308b4b16422c4c0d480650092010c09a80071f4e1fd43928731046643545d940658d6a1adc0a9814d15ce3f0c2904061804e00bc17a83130cf619e40108049057207e43ab8b171622054c0a68ad91f862bea017c0271692008415c867b0cf207e405b40278b0e00063328f1d004e000407786630cce3c5406384f7182e2b4a014c75715f5009e01780270cc61adc333837d038613ea013c001057200bc014867b03f2009c35a86630cd21adc33c86671f860ddc18884fb09fa2bfc5e780c71f8e29c4207846d103a1d5c09487d9165d00be35b8679027e051c18c8e568053198c333856109f5000633c802f0cf60ae40fc800100921d5c56c8b1702b243ca000c2b9004e00bc00082b90cf600840fc80270051000633c867b03f20c6456e8b25043a0002017c027057219ec33c81f9005e03e4014402f8d6a3f5c33d82b903f200bc47282bd06aa009c331866720be2b4c09f84fb0a920184321861b00ca00a433d88c901562da2032c67b03f219e43ab8ad91646089459940618cf60ae40fc86790c8212e440e805b0eae2c8c59985c9166900be33485df004f00bc14d86630cce2e94077801b004e01e4795821702821d64372813c805f3bcc14d82b90cf6198c333821704260b7c00d802b005e018417a84fb09fa47541f18065024e28cc5d58033162e2c440a78afa80cb018417a882e80c32c147e2812680a71d2415f912e80771f7c036812d00ca004c029836900ca01b4419812d00c200ec0109147024a18fc691405380ca01b4419812d00c203dc00387ef0e92008406e403b81ee001c3f787490042014c01d83131f4a03764e280dc80c3001c3f7812d0c2a01843e3406d80ca01b400387ef0e9204c444a8251000e1fbc3d680610e5a278c3c08c890122042409089ed23a6274c21084370b562792098c1730122019409890d5132904c6032806d000e1fbc3a48599107619ec88885bf03d20b5c15f8a2880db01b40988173820e25ba098c065191207a403685a9024204c40c881070b0e0712036c065024209442d481310122166403681731d3204244f68a9b1dbe015c4f241738b3216fc0f4809103223dac2c391e080db16642de8251197e46e2032c065006e27ac0b9806d14f606b4512812d00ca018426788cb05c2016a0d6c99b02e604b44f58a250c2a06b42c3805a82e728940368a7b01222a0c083899b13d60b040858a910d0e152c89787471dce3d14360861b1c9e421a032c0651336)) (q (ReplayFast.packedGroup 6 0x26c00f810f15821b0426790870c3620dc33040bf823e352205bc111118102ce5e0825317a102a60b588c4814f060420b803a80c7018c00f4001800205d204fc0010eed026e0008eee81330004437408980022aba03fc00122cd01f600088f080f700047c2407980023c9a03bc001186d01d60008f1880db000435d4051800219da021c04306261a6c28680370209010e02180070fde1d2490740438a1a0c4c021403d8a121b8c70040398a86007a004c011020e161c00080111f3a00242cc803b1af206ec325803d00ca068a004c011191200247ce8010805f239c94140118076142401c8013002200bc419869b00a21a0c036801500ea1d443fc85a50d3901d650f81ef1b22286a036c549005e0144341803900260044419801500da1a743f7874906ea176c0f788b7143501b634d85a480a3004c01781d1213100e601d8833002600bc02890e30a1200e400f80678a96315c0dc8b6880a332bc008c011103900e6009902f14690046008802f0076435430081f4802300041a286bb002207a4017803b0a12431a017c03b0002004c4e58039106628443008051103a151461b802f13b50146419801314223f7c3f7879f00020d143bb801f00260de43f989f2807300044198a110c023f7c3f68ee70fde1e7c3ae886d0212143c01c834505721dac00f86bb0a8627cc69b83a520da064c3f181dd13b500e64198a110c023f7c3f7879f0212143c3fb87c50f5a207401789db002a336c00f402f9c1628347ef87ef0eba31140178d928053137401d4025875200ea00fc06d00ce00a40288039000e1fc441980eb0d56007c4d583f3152600942488aad00423554151803a80cf009400f8051007200a441980eb012200dc03a80070fde1d2424891c914bd009600f806d0052014401c8007106603ac35587f1021225cc1f98caf13dd007e03b801f004a000408040258052007c0288039146e005a00fc051007220cc07580290042007c033807b002e07a42c4802480cf007c03c806680f7434c03b401f80ee041c15c89fd204e014401c8833005227bc309801e80f3014401c80770182005c0f480290042046203bc06d021200a40288039000e20cc07586ab0fde041c29a8aac80eb26b460a898880db01b402890d5007101b6014803700a200e400387ef0f3e20cc07586ab13ae01b44fe81e5036227bc4b983450572141403a801b013609f411a80770cbe0afc2718c5f19fe18c203bc051007200a400387ef0eba1b3a03ac02900a200e44fe81b112e6218400387ef0f3e01d45c1839f00760da41d48e7a80eb00044fe81b112e60ae4793834510c21a6400387f50fae20cc075867f004201d42cf841913fe0514403800105723c9c04c84630c8e186c31585d1027a080c18840758002469c0598247015211742f1406d8002014401c8861005200dc34c80070fde1e7c41980eb0d561fc42cc836b020e25cc1f989ef1aaa0a9401d850f063e2e0c39a84cd09c20e842de406780a200e4014802114be0b0c07e40518d4a00a201cc0010072041c55a8a01005201445308067068a0ae41c18049022e0b0c0ed8eef152d019e0148487156228040288a6100720d1401482df01d60ae40338049022e07247ea874f0e221c743e289a9033606840d7834f040e05f42c2858302c211d406d802c80cf00e41b4802880a300e45ad8028807300a401b88cf005229840288ab501e2024455880eb0072016c4d78a010b3207ac8e48c870e9a1d1c1e787311dce3554152803b1816367c2fc804900ce0ab415a82bd045e080c450857515a60f0415b849880cf1664048906700c20d1c09e86c70c3631b2030cb650b320c4c01d80750266079c15b8ca900fe34c2028c03900b626bc500861503e23f4c0c2874c807300a401b85e6805f186c04f4029807200a43ef802f14622ad416080511562019c4d780610076063c35588a50a6a2a5c3ea84b91b0230144b2805a80cf047c30a81f105b61d4487a818e80c3140c1d48a9880a31f7c08f8a310582014403089af0c2a07c416d82610e9a0ea41d587cf00762a5c6c58d8100b501863ef811f1462208c3a6874f0f9e1e940f98379152d0146028805d8bfe00ea028c11f12c226bc30a81f105b61d343a787cf0f4a01446578a9680a30eac59684e4805f00e40148833002628ac51782c1023e426486a8c550a122ab4657803b12c200ba01cc029007201443ef80911562355401d850314620b0402e8a9880a31f7c5188107135e0f3c0858db7015900e601c80010122041c00b8547186e04540674039805220cc6aa80eb0076142447387ef0f3e00ec2848f9d07421d9a014c0010fbe280400989fd020e25cc4e38091021220cc07586ab0d0601446aa806107321664282869d0fea1f5c39887ef0f3e00ec2c389ff082a382c10489d7068230dc01480670b8607a40fb8fef0462012c12e803918f9019e1d0845909c2242c30540659f3a11648dc40618c0200ea028c0010122041c43080170a8e30dc0674047874202e201cc50f1fbe1fb43a987f50fae19fc1fe83eb1e7217542e986bf100900be54a83d30c2a267a014c5a70056093416881ed00ee42d2011c3ab039d00260838f6c800300e401786b7018e008c33d81f9008a2b8c33380010152395433184fb005e031c35b80230cf607e40228ae303b2378c00080a91caa03a47fa8009008e) (ReplayFast.packedGroup 6 0x1c3fb87c5003200ec26b8a110066007c6a784370a86005436484d10206415c2a48a5d0a1e01540868f4d033d00ce0098009008221b426b8a110066019c08140338082000400c803b03f2005c01984bd1bee35b401e83a10551006600387ef0e920024009804103f2005c4198a110032007c03384bf0115006625c84370a86005400c4041991201040288037006600240908001012206dc3f68ee70fde1eb408191d3084210dc00f805313c205fc5e94053a3a610dc00f90130c3612aa028cf6f010a01042cc883b1aaa16f416680d91ff601f46f340418012166400081e3006604840db87ef00f203648dc8ffb041623541a3861b1006274450a89f912fa082402840338012000400980210bee28344bc8c890b32048403c8f9d03d2285401989f480130004009869b001207e400b804103d6015c029802101f212fc0ff405780261a6c0928c8d05ba33843a883190ff2001a029c04103d620cc0048013000206dc0c887ef0e920b74089805703a1010600481f9002e000400989b7159a17dc15184bf0075002605f809303d616640908091001201e400387ef0e920b5c020865f0672007c5be816c8013024400b8721107602fc06791d30872048404981eb0b321a6c02980090b7a000c10583a101860d1c7bc861b0c5a383c06087471dce23740b78cf908923ee2060d0e71fa60382029c00700fa014c3f740bf90761e0403c80091102009c8dc8b8b0415024e049801703d220cc2cc883b0d36024405f80090b7a220401383a1077646e41058ffb068e2e2c46a861b01821d1c77388dd136a3f8a060d0e71fa625fa049cd550076030415140859c5e3e7203fc067003d014621f88450e5a024c5774001800202146e180108003014415c807f1ad2014431383450001014602882cb0bcd01fe0428cff1039014606b807f0b3e01f400f869700a21334003808519b2092441987ed1dce1fbc3d68749002630ac42981fb021101fe03f846901af01fc2cf808500fa1a5c02884cd01ae32bc00387ef0e92022a06bc59f003e20cc0038085002615dc5be8c2a80ff167c03e807f0d2e014406b842d0c76005c7368d6920de0e6a06bc81d010b167c04240c7881200ea033c50500cd03060108078816f1b2400f4041832a010203ccd55001100ce1d080b68027004c03c801703d200cc1b4803300f2008400387ef01820eac15c80f7068a01b43e5874919fe031c6c580d71066444c3fb87c50192143483a801f0a82010481581b281af037c00340c794b23f4c4fa40c18f96235c2da85b90b2a184c67f89f480f3004c03c80c7000e1fbc01081e911ae030401240c780660d1415c894f00da118c32540978772113c21b8097025e344a060c4b9216600ca04bc247072d01e6009803321a6010400387ed1dce0ae40c5801f00f201543b58347117e0c4c0f04079808220cc00387ef0f3e35dc0898cf900af0c4c73c4055800e1fb4773802115da3d7c83e861b00f100ce0d880f70b52004c40e80571c0a025c35580070fde1e7c01087c7018216bc01d835d0a12007c90f86df09a200cc1a3884b06260152060c5a90026207425c80f7012e001c3f787ad0e92030400f8543086e006679d84d1003213ba060c81d0fc2035a02bc0f70b52004c40e8097000e1fbc3d687490f960084060896d00ae164c2da83a1075200ec25c8f3b003e133c0bf87e10a4a21740c14057818203dc2d48013103a025c00387ef0e92031c1d083a9007612e479d801f00ae035e25f8182818f004c00387ef0f3e1f2c01085b50cb6165427089790a12360401d40c1802602fe14a8006812f004c00387ef0e9220cc2d481b101ee264404b8fd312f902e629b801e816f1aac05c40998e6e005a045c04107ca40e203cc0f5003d01be1d2803a80b302dc2df4031941e047c018806f01b500c603c8a0f006201bc5348833159e022c00f817f017e0d3402c8a3e811701e4037809f068a269c60c84bf0ca901e60378a69141e0b0c56080790092072408b82d901ba1d3c551871d0f4a1f140aa81a11bf6111c0d94079811601e401d8ac100de29a450784d1110a483c09b874f074206fc6cc408b81162b0203cc99d00f1022e00f8a0f00de29a441981a7159d01e6419806f14d2283c5678a3f0d0e0d340ce801f00f2016c104811f011501e60378a6910662b3c51f834d141e0b0c26890f10dc23122037c07910660054037407990662b3c00f80790092026406b8ac0813301e40248a0f022e20cc56786ab0062456401b8a3e80f30d0403c806d0182151a03cc34100da23b40768a0f0a8a047c3808a3f058220cc56786ab134e3c6a037c06f15822b3c35588ed141e01e4024809901da269a04cc11722b2447451f9127223d01e65078acf0d56047c04c870100f1026606389a680f3456451f406f8682027a018c963022e00c42a0806f14d23f543a3874f1f6e1c74346817917ee20c403c8259137101be2a08099002a269a018c963003e01bc5348031011b151403b403192c6007c0378a69022e2a8c4d380310686092448081e905ba1d3c3d291f10896023413985e080df045c7ea817f18621d1c0378fb7097e0d644d340dd8586045c16c874f0e3a2b042958139003e05e411d40db9fe229a206ac5110e05031e1a288ed03ba01b2060c35f159e00dc51f8687141e208c16087470d563d147738341002a))) (q (q (ReplayFast.packedGroup 6 0x2e6c5bd8197189a015c3d48bb080c707041a084b1098a29f45c5837f053202bc19d82d31721017e25f811300bd003601d87df00ea12fc0588113001a017e7e38d7f107e05bc2c784f1014d003601d80b10fbe01d404c811f097e02cc18980b500be014404d8113017200340b7405f8fbe01440188179017e017c03181b5002102fe0de90fa801b044c5cd84df117648bc2078413006a31342c7819702fe152461a8c3d19060d2400640b980761f7c03a80b1097e02cc41981130fbe01d430e8169062602d408f805100220d3443d83771ace074a059c11302e205dc30e827a8163258401dc0b10fbe052c2bb8091002a0004049809903f2185402e8caf077e01fc70d85b91c1a1f443e983130f1e1cfc3a880b521ce0204029811d02b60994638826300762cec65a8235016502c63ef8074808b00147458080800718b4022883b10663de470787df000602fc0b78318809b1c842df402b809600e46c7804d017200ac91940458c560114698408f811e027e41d859901b216f41d98b6f0b7e041c8dc8ffb008a2204057408f820e16642de80d90b7e46e40fb804b2289022e35587ff1e8a0ed48438685084235a402d401f82f2007a027c0390096013a044c3e30951015e1f180568077127401d4085880200ea035c3ff007501a6205803a80cb140c01d40618a32151a02fc5190319007e29c801e809f14ec00f404d8a7a007a025c437003d011621c801e807b15ac00f40358a82007a019c4d1003d009e062802680630054003861700a61854000883300222a6c0328077003e01440338015000e185430b800100a6024408480310856010c3f080bb00b61a146aa803b002a1ec43d688150f823d5436080d5068e186c02488d51a6231b40308e610862228458440318a9200f2016c85700a5007600a8092803300cc0ef8010802b0d1400c809f003e005401d810700020ae48598865204e433425a84c900fe0efc1bf805f0df6181c313805b0be202c200cc019002a041c01688fd01da0d1415c8fa5236a3864189872e8033005400c83450572041c00e864b0062253c43c806d08aa35a40634031868a118c036401d802a0d1415c8107009a00744038abb0c9500661a2810700320592016c01500760d14024913b006a01d4092806b171d00566f68cff110200c4121802d019a23f409e8e5d002a253c1a2806d057242cc2318204802b2204095834511fa0ae400a84c30c4a0dfc57c858e805b23f436640158062092403e82b91a7e07a4083800119fe016c2ca801500a6022430981ce802b041c0008cff03d2030415c803104da34fc016805b046a092400a807d008a013c2ca83e304a2012c2f980688097052c1d5811f000a012c3f48313170901a62da811f219100b60088033011e022c3098260802b000403a80150be60044045841c802b01d403e85950be6005408480850839005603a80490f9a184c00a815700a614d4834817b070a0d3c0e4817d0e1e1f041a6816302c23d34034854d00590306018826d020e201a025c2dd1d161d1c3098fb700aa364c00a403191020d1403688fd0572041c13e82790292012c22e8dcd0bc5000600080308103000404040bf8002046a05ac00101a501260008048801f000400740ab800204a204dc00101c5026600080b4812f000417c405b8002016a049c0010ead023e00089cc811700044bb4089800223a2042c00118b901fe000882680fb000414640798002269a03ac0010639019e000887280af000428b4055800228b2029c00113ed014600089de808700044e74041800226fa019c001155500be0008a6c8043000456440178002291a00ac00114b5004e000898e8023000450b400980022612003c97b000300cc00b80090026001c0088833000228f41a2834b002a03b450f87510ff200bc34f89610155005e0098009000e00440e8869b06a6044c00a802121a6269400b80f303d201140c8816f027e032a010c013000e00040ff8014800f00241a2834b002a004c00386990fde1d240288021002e02640f48dcd10f20b74646804100e2022426880f2804300241a2834b0026008464680070fde1e7c1a280130f12026c00f830110fd008602880070fde1d24004802105be0d140a08d1700a6010c21f88330026348c5b08d5d1be2286c3fe87050cfe002412880130c323f92029c0090696005408980971faa0b6415f896b21aa026c07d4051800201444078d43061646ac06340518012014402981410d36008400990d3110a05bc65a82a080a700ec0108013024a32342848d2280a300040048345002e0efc43c80c7003332d476e808e802b00240098019000e1fbc3fb879f0f8a20cc019886d002a005c6e68879068a1a6404c805109a2027c03a8089021207f4282804b008227cc0648c8d0366487c223800480a3002400c88330066004c00a8099002e00045068681003e03cc83a8045019201060a0816e802b004c508886d068a1e2404d8015003d00f62a580b68033004c00c803310662842019c1070011006600481070032005c93380090002004c50689cb1c1603b44ed4019801200040098833003201e4506886d139628442278e0b13b50066004801f020e004c41990d3142200560338108801300040098009008207e450680170032272c4198a111c16276c046801500fe040a00cc04103f2005c004801310da) (ReplayFast.packedGroup 5 0x20a00ec091003a008c048801d001a338400a8125195e05dc0408c6e8047000c0488001001a0b743a687cf010e016c6f9805d004a407200fc549003d008603e8ef08033000c74c80288027005c03e400b9a2a016a004c1b50ade05e40274003802a005c00a80030c2e002403c80310026483c3a38ee71912002400a80790176474c005861b0185002e0048833002a000c30b804100b61a1403c86c3068e082a001c015002e002400a80792286002400a8079012200c408f8599108232242de888103d249dc01383a101a20b747dc874f02ae1e9400b91f123a6030c019803d04160134682800280130054657802100120064000861519e6009400580310132328a010c0190002185400a80170025002600a800880170b0c01840099066008400c80011b86016c00585950c2a005c0098041012e00241628209104218243aa85490a3602da010c0190002185401b88330972370c00a805b0082024c2ca86850be600640008615002600c404c9039047e1d1c1d080a1099e027200cc015002e006401080171aaa00c4048802301f6047c2a580650a3e21fc210879d1ad234c4773926d00b5008e04a80308043005c018809110660104010802f003207ac5d040198b3200cc0154017802e023400b8091000200dc031800d00ae1ab400c8055005a133c3a3826f00f6016a00cc0910002006400484cf07561e9a00cc6ad00f200040f880190cba008a00cc00103e200340ea401780ce005c03c807700c2023a00bc34100da018c08f806300ce018400b8019013e01aa00cc8330d5600ec00c8072802f018c41980370682005c34786ab008200ec54281eb00b101ae0498e8a80cf018c08f834100da00e40318037002e215c26786ad0e9a1d1c3a787310f4a47c443f80671aaa0004137809a80cf0e840128cf300ca01ac042800103d608c444880aa802f02d400480af00aa01b401c84cf002e18540008d551c4e425c03340179066005c35580a70db502be41980170d5600241f980a79e82019a04ec0390096119204dcdc300b5019e03382dc80c7018c03dc0370b0d018e02d883300221aac01880630002023c048859901160422039c08f000101c603d864a80cf07ac0044063802a0834003405f9b72042202cc1430cae3cba02bc03500ed00ee08f8010801b00ec3ef8075001a047c03390fb00b2070403180570b221574039809a80b300ec05887df00ea003408f90fb00ce017c1a0811302de01cc038809d0b22157404d81bd1ffa01640498304813703441a0835b01350276261803a8137454404e405780761f7c08f8067016201d4006805f00c616440e0814b022615dc278813b23e6)) (q (ReplayFast.packedGroup 4 0x3d32004cc210a920022002c015000e20cc00180170026001403a803b023e0c4c02880b5108e1acc1a682c50eaa1d94410800b0641001641980150026000400380031002003438e80810212068400281c91cea31ac05280a321d2012400d80bd062608440e3400d9066005400980170006003a000c01d0122001c0008019001a203c0928ccf02d6486a006c007002a024404981f900020064261800d0aee33ac67680210296163c2c88cc7006a157c0728cb3034a072c394879b0112410460d842319ce23d46744021906600340488007002a024c0fc8001003201f40018049008a33b473a8b7f02be057200cc4c3003100060038001097a00662a280708003024400a800703f2024c000800d00fe0efc672904b015231c45e08e1b010201a40914007800e00640f488330006008400ec015002d001e00a80170032005400e80230032001c02d802310660044355801903d2000c00080f91b29001e00a800710660044001809123a61664084842101163884025878d00a601bc0c44023906600443558015000e00640f481f91aaa16647ce804700a500761278cd8803320cc00e802300221aac00a8c89000e0004106805b004a370c00c4025802a32240494023802a20cc001802303d601043558099002e003a011c023023e3382011cb270006) (q (ReplayFast.packedGroup 2 0xc00880430d561f1c35987550eca005c0288d93096e002a000c015000e20cc0018005000201d404c803b06261aac05a800f0f8e2044004801700a1003e35580030159000600280150002001c4198003002e003400980510022042440087c7007e1c743e28811007200cc00480430626012402f911f003e) (ReplayFast.packedGroup 0 0x1f7c001800102260032001c0070002049418980151066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30499 : (runProg 6 (evenMask 217) (s30499,get4 s30499 0) p30499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h42 h64 h78 h80 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u106 := (R u42 Z2136 42)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30499 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5395 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z6870 u108 108),Z1833,Z1833⟩,⟨(R u20 Z2686 20),Z7503,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4342,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),Z5688,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),Z6965,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7721 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4732,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z6122,Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z7122,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩,⟨⟨Z625,Z5210,Z625,Z625⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6735,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7314,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z976 20),Z5447,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,(R Z6891 u28 28),Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7550 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5738,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R (R Z7032 u108 108) u116 116),Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4793 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R (R Z6342 u80 80) u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),(R Z7167 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3469⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z5261,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1712,(R Z6760 u108 108),Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z7375 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z5498,Z1051,Z1051⟩,⟨Z1925,Z6919,Z1925,Z1925⟩,⟨(R u120 Z2914 120),(R Z7592 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4535,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z5841,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),Z7062,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3232 u64 64),(R Z7821 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4838,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6518 u108 108),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2377 126),Z7232,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),(R Z5313 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u106 106),Z6798,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2611 u118 118),(R (R Z7419 u80 80) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),Z5564,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,(R Z6938 u80 80),Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u58 58),Z7636,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z4670,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z7085 u28 28),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R Z569 u28 28),Z4889,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1584 96),(R (R Z6695 u108 108) u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2434 107),(R Z7294 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3594⟩,⟨⟨(R u65 Z851 65),(R Z5339 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z6842 u28 28),Z1814,Z1814⟩,⟨Z2658,(R Z7469 u80 80),Z2658,Z2658⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z5401 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,(R Z6874 u108 108),Z1837,Z1837⟩,⟨(R u117 Z2764 117),Z7516,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4352,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5696,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6986,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R (R Z7739 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4772,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z6139,Z1389,Z1389⟩,⟨(R u42 Z2256 42),(R (R Z7133 u28 28) u108 108),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3427⟩,⟨⟨(R Z646 u78 78),Z5227,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),Z6741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7325,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),Z5457,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1894 u53 53),Z6895,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7562 u108 108) u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4486,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5746,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u56 56),(R Z7043 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7785 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4799,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1475,Z6366,Z1475,Z1475⟩,⟨Z2325,Z7182,Z2325,Z2325⟩,Z3475⟩,⟨⟨(R u7 Z713 7),Z5267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u42 Z1726 42),(R Z6779 u80 80),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2560,(R (R Z7393 u108 108) u116 116),Z2560,Z2560⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),Z5521,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1940,Z6923,Z1940,Z1940⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7596 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4631,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z5852,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2076 120),(R Z7069 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3254,(R Z7832 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z540,Z4844,Z540,Z540⟩,⟨Z1564,(R (R Z6562 u28 28) u116 116),Z1564,Z1564⟩,⟨Z2401,(R Z7251 u28 28),Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u14 Z771 14),(R Z5320 u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,⟨Z2620,(R Z7438 u80 80),Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4288 u90 90),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1105,Z5575,Z1105,Z1105⟩,⟨(R Z1974 u118 118),(R (R Z6942 u80 80) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2953 121),Z7654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4676,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),Z6030,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2226 107),Z7089,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3352⟩,⟨⟨Z580,Z4903,Z580,Z580⟩,⟨(R u96 Z1589 96),Z6715,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2439 107),(R Z7299 u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3609⟩,⟨⟨Z864,(R Z5357 u90 90),Z864,Z864⟩,⟨Z1821,(R Z6847 u28 28),Z1821,Z1821⟩,⟨(R Z2663 u116 116),(R Z7476 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5407 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1851,(R Z6880 u108 108),Z1851,Z1851⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7529 u28 28) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4380,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5707,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z6995 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7749 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨Z1393,Z6178,Z1393,Z1393⟩,⟨Z2260,(R Z7154 u108 108),Z2260,Z2260⟩,Z3437⟩,⟨⟨Z651,Z5234,Z651,Z651⟩,⟨(R u65 Z1694 65),Z6745,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z7337,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4031,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5486,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u117 Z1900 117),(R Z6899 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2857 120),(R Z7578 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1210 96),Z5821,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2061,(R Z7053 u80 80),Z2061,Z2061⟩,⟨(R u62 Z3181 62),(R Z7799 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4814,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,Z6390,Z1485,Z1485⟩,⟨Z2334,(R Z7196 u80 80),Z2334,Z2334⟩,Z3512⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,(R (R Z6783 u28 28) u80 80),Z1739,Z1739⟩,⟨(R Z2581 u58 58),(R Z7405 u80 80),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4255 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5530,Z1076,Z1076⟩,⟨(R Z1950 u46 46),Z6927,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2940 57),(R Z7614 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4646,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7074 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7838 u108 108) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z550,Z4853,Z550,Z550⟩,⟨Z1571,(R Z6622 u116 116),Z1571,Z1571⟩,⟨(R Z2423 u43 43),(R Z7263 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3570⟩,⟨⟨(R u1 Z823 1),(R Z5326 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),Z6821,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2635,(R (R Z7447 u28 28) u80 80),Z2635,Z2635⟩,Z3782⟩⟩,⟨⟨⟨Z182,(R Z4307 u90 90),Z182,Z182⟩,⟨Z1113,Z5657,Z1113,Z1113⟩,⟨(R u7 Z1981 7),Z6951,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R (R Z7683 u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4692,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z6054,Z1372,Z1372⟩,⟨(R u107 Z2233 107),Z7094,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3372⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5197 u90 90),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1598,Z6720,Z1598,Z1598⟩,⟨(R u107 Z2444 107),(R (R Z7303 u80 80) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3613⟩,⟨⟨Z882,(R Z5366 u90 90),Z882,Z882⟩,⟨Z1825,Z6858,Z1825,Z1825⟩,⟨Z2669,(R (R (R Z7484 u80 80) u108 108) u116 116),Z2669,Z2669⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5419,Z969,Z969⟩,⟨(R Z1867 u116 116),Z6887,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7537 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨Z289,Z4403,Z289,Z289⟩,⟨(R u71 Z1158 71),Z5731,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,(R Z7007 u116 116),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7754 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z4787 u90 90),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6306 u80 80),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,(R Z7161 u116 116),Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u14 Z663 14),Z5253,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7356 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4191 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5492,Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z6911,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2862 117),(R Z7588 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4524,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5830,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u120 Z2068 120),Z7057,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3209 126),(R Z7810 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z522,Z4820,Z522,Z522⟩,⟨(R Z1496 u125 125),(R Z6411 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),Z7209,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3525⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,(R (R Z6791 u80 80) u116 116),Z1751,Z1751⟩,⟨(R Z2586 u58 58),(R Z7412 u80 80),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,Z5537,Z1086,Z1086⟩,⟨Z1955,(R Z6933 u80 80),Z1955,Z1955⟩,⟨(R u57 Z2944 57),Z7620,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5974,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R (R Z7849 u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z557,Z4883,Z557,Z557⟩,⟨(R u96 Z1580 96),(R Z6674 u108 108),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2430,(R Z7281 u116 116),Z2430,Z2430⟩,Z3579⟩,⟨⟨(R u65 Z843 65),(R Z5333 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R Z6837 u116 116),Z1797,Z1797⟩,⟨Z2652,(R Z7455 u80 80),Z2652,Z2652⟩,Z3792⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4316,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u118 118),Z5681,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z6960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7699,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z6087 u108 108),Z1377,Z1377⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7105 u116 116),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3384⟩,⟨⟨Z599,(R Z5203 u90 90),Z599,Z599⟩,⟨(R u96 Z1643 96),Z6731,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,Z7309,Z2459,Z2459⟩,Z3642⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5372 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1829,Z6864,Z1829,Z1829⟩,⟨(R u20 Z2676 20),(R Z7491 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5396 u90 90),Z917,Z917⟩,⟨Z1834,Z6871,Z1834,Z1834⟩,⟨(R u117 Z2757 117),Z7506,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5691,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z6969 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7725 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4768 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z6126,Z1386,Z1386⟩,⟨(R u42 Z2253 42),(R Z7126 u116 116),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3422⟩,⟨⟨Z638,Z5211,Z638,Z638⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6737,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7318 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z977 20),Z5448,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1873,Z6892,Z1873,Z1873⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7555 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4419,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1169 71),Z5741,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),Z7037,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7780 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4794 u90 90),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1470 u30 30),Z6350,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),(R (R Z7168 u108 108) u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3470⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R u42 Z1720 42),(R Z6764 u80 80),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2548 121),(R Z7381 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),Z5501,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z6920,Z1928,Z1928⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z7593 u28 28) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4547,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5842,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2073 120),Z7063,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3233 u64 64),(R Z7823 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4841,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 Z1535 126),Z6522,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),(R Z7236 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u71 Z751 71),(R Z5315 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u106 106),(R Z6804 u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7421 u80 80) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4285 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),Z5566,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1965,(R Z6939 u80 80),Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7637,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),Z6006,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z7086,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R Z572 u28 28),Z4892,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1585 96),(R Z6702 u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2435,(R Z7295 u80 80),Z2435,Z2435⟩,Z3595⟩,⟨⟨(R u65 Z853 65),(R Z5352 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z6843 u28 28),Z1818,Z1818⟩,⟨Z2659,(R (R Z7472 u80 80) u116 116),Z2659,Z2659⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5402 u90 90),Z943,Z943⟩,⟨Z1838,(R Z6876 u116 116),Z1838,Z1838⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7520 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4363,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5697,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z6990 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7741 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4773,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z6142,Z1390,Z1390⟩,⟨(R u42 Z2257 42),(R (R Z7135 u28 28) u116 116),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3428⟩,⟨⟨(R Z647 u78 78),Z5228,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z6742,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7326,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),Z5459,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1895 u53 53),Z6896,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7563 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4487,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5752,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,Z7047,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7789 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4801,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1476,Z6367,Z1476,Z1476⟩,⟨Z2326,(R Z7186 u116 116),Z2326,Z2326⟩,Z3501⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u42 Z1729 42),(R Z6780 u80 80),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2566,(R Z7399 u80 80),Z2566,Z2566⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),Z5524,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1943,Z6924,Z1943,Z1943⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7599,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5855,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,(R Z7070 u80 80),Z2078,Z2078⟩,⟨Z3257,(R Z7833 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z546,Z4847,Z546,Z546⟩,⟨Z1565,(R Z6594 u116 116),Z1565,Z1565⟩,⟨Z2404,(R Z7252 u28 28),Z2404,Z2404⟩,Z3566⟩,⟨⟨(R Z783 u32 32),(R Z5321 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1787 u43 43),Z6812,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,(R (R Z7442 u80 80) u116 116),Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4291 u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1107,Z5579,Z1107,Z1107⟩,⟨(R Z1975 u118 118),(R (R Z6944 u80 80) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),(R Z7671 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4687,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,Z6038,Z1368,Z1368⟩,⟨(R u107 Z2228 107),Z7090,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3353⟩,⟨⟨Z586,(R Z5193 u90 90),Z586,Z586⟩,⟨Z1591,(R Z6716 u80 80),Z1591,Z1591⟩,⟨(R u107 Z2440 107),(R Z7300 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3610⟩,⟨⟨(R u20 Z875 20),(R Z5361 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,Z6850,Z1822,Z1822⟩,⟨(R Z2664 u116 116),(R (R Z7477 u80 80) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z5410 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z6884,Z1857,Z1857⟩,⟨(R u62 Z2789 62),Z7534,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4394,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1146 7),Z5725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z440,Z4783,Z440,Z440⟩,⟨(R u96 Z1426 96),(R Z6226 u116 116),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2261,(R Z7156 u116 116),Z2261,Z2261⟩,Z3446⟩,⟨⟨(R u14 Z653 14),Z5247,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1695 65),(R Z6746 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z7341 u116 116),Z2507,Z2507⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5487,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1902,Z6900,Z1902,Z1902⟩,⟨(R u120 Z2858 120),Z7581,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4508,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),Z5822,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2062 120),Z7054,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7801 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4815,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1487,(R Z6394 u116 116),Z1487,Z1487⟩,⟨Z2336,(R (R Z7198 u80 80) u108 108),Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z6786 u80 80),Z1741,Z1741⟩,⟨(R Z2582 u58 58),(R (R Z7407 u80 80) u108 108),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4258 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z5531,Z1077,Z1077⟩,⟨Z1951,(R Z6928 u108 108),Z1951,Z1951⟩,⟨(R u57 Z2941 57),(R Z7616 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5923,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7075 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7839 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z551,Z4857,Z551,Z551⟩,⟨(R Z1574 u32 32),Z6634,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2426 u43 43),(R Z7276 u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3572⟩,⟨⟨(R u1 Z825 1),(R Z5328 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u43 43),Z6823,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2637,(R (R (R Z7449 u28 28) u80 80) u108 108),Z2637,Z2637⟩,Z3783⟩⟩,⟨⟨⟨Z185,(R Z4308 u90 90),Z185,Z185⟩,⟨Z1114,Z5658,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6953,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7691 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4701,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z6071,Z1373,Z1373⟩,⟨(R u107 Z2234 107),Z7096,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3373⟩,⟨⟨(R Z596 u108 108),(R Z5200 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1605,Z6725,Z1605,Z1605⟩,⟨(R u107 Z2446 107),(R (R Z7305 u80 80) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3620⟩,⟨⟨Z897,(R Z5367 u90 90),Z897,Z897⟩,⟨Z1826,(R Z6859 u108 108),Z1826,Z1826⟩,⟨(R u20 Z2670 20),(R (R Z7488 u80 80) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),Z5420,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6888,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2825,(R Z7542 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z292,Z4404,Z292,Z292⟩,⟨(R u71 Z1161 71),Z5732,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z7017,Z2030,Z2030⟩,⟨Z3071,(R (R Z7755 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u42 Z456 42),(R Z4788 u90 90),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1447,(R Z6330 u80 80),Z1447,Z1447⟩,⟨Z2308,Z7162,Z2308,Z2308⟩,Z3454⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5256,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4192 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u53 53),Z5493,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R Z6915 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2863 117),(R Z7589 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4526,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5831,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2069,(R Z7058 u28 28),Z2069,Z2069⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7813 u108 108) u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u107 Z523 107),Z4821,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1497 u125 125),(R Z6434 u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z7212,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3531⟩,⟨⟨(R u71 Z745 71),Z5302,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z6793,Z1754,Z1754⟩,⟨Z2596,(R (R Z7413 u28 28) u80 80),Z2596,Z2596⟩,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5540,Z1088,Z1088⟩,⟨Z1957,(R Z6934 u80 80),Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7621 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4655,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5986,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2140 42),(R (R Z7080 u80 80) u116 116),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3323,(R (R Z7851 u108 108) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z559,Z4884,Z559,Z559⟩,⟨(R u96 Z1581 96),Z6678,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2431,(R Z7285 u116 116),Z2431,Z2431⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R Z5334 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),(R Z6839 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2655,(R (R Z7459 u80 80) u116 116),Z2655,Z2655⟩,Z3811⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4324,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1125 u118 118),Z5685,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R Z6961 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7712,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4707,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z6114,Z1379,Z1379⟩,⟨(R (R u107 Z2238 107) u108 108),Z7112,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3385⟩,⟨⟨(R u14 Z602 14),(R Z5206 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6732,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2461,(R Z7310 u28 28),Z2461,Z2461⟩,Z3644⟩,⟨⟨(R Z913 u84 84),(R Z5390 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1830,(R Z6865 u108 108),Z1830,Z1830⟩,⟨Z2680,Z7494,Z2680,Z2680⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z919 20),(R Z5397 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1835,(R Z6872 u116 116),Z1835,Z1835⟩,⟨(R u117 Z2758 117),(R Z7512 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4348,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5692,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6976,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R (R Z7728 u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4769,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z6130 u28 28),Z1387,Z1387⟩,⟨(R u42 Z2254 42),(R Z7131 u28 28),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3424⟩,⟨⟨Z641,Z5220,Z641,Z641⟩,⟨Z1659,(R Z6738 u28 28),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z7320,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z5452,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1876,Z6893,Z1876,Z1876⟩,⟨(R Z2850 u56 56),Z7558,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4420,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1171 71),Z5742,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R Z7038 u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7782,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4797 u90 90),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R Z6362 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R Z7173 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3471⟩,⟨⟨(R u7 Z707 7),Z5263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u42 Z1723 42),Z6772,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7384 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4226,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z5502,Z1054,Z1054⟩,⟨Z1931,Z6921,Z1931,Z1931⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7594 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4548,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5845,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R Z7064 u108 108),Z2074,Z2074⟩,⟨(R Z3234 u64 64),(R Z7825 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4842,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6542 u28 28),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2388 126),Z7242,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R Z754 u80 80),(R Z5316 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1763 u106 106),Z6807,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,(R Z7428 u80 80),Z2613,Z2613⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),Z5567,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1971 u118 118),(R Z6940 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7646 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4672,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z6014 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7087,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,Z3339⟩,⟨⟨Z574,Z4893,Z574,Z574⟩,⟨(R u96 Z1586 96),Z6713,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2437,(R (R Z7297 u28 28) u80 80),Z2437,Z2437⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R Z5355 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z6844 u28 28) u108 108),Z1819,Z1819⟩,⟨(R Z2660 u116 116),(R Z7474 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5403 u90 90),Z958,Z958⟩,⟨Z1845,(R Z6878 u108 108),Z1845,Z1845⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7523 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4364,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5700,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z6992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4777,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z6154 u108 108),Z1391,Z1391⟩,⟨(R u42 Z2258 42),Z7139,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3430⟩,⟨⟨(R Z649 u78 78),Z5229,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),Z6743,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7330 u116 116),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z989 20),Z5462,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u53 53),(R Z6897 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7568 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4492,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5817,Z1182,Z1182⟩,⟨Z2058,(R Z7049 u108 108),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7792 u108 108) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,Z4806,Z493,Z493⟩,⟨Z1481,Z6382,Z1481,Z1481⟩,⟨Z2330,(R (R Z7192 u28 28) u80 80),Z2330,Z2330⟩,Z3503⟩,⟨⟨(R u7 Z716 7),Z5286,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u42 Z1732 42),(R Z6781 u80 80),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2576,(R (R Z7401 u28 28) u80 80),Z2576,Z2576⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4247,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),Z5525,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1946 u46 46),Z6925,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2938 57),Z7612,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4643,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R (R Z7072 u28 28) u80 80),Z2083,Z2083⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7835 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z547,Z4848,Z547,Z547⟩,⟨Z1566,Z6602,Z1566,Z1566⟩,⟨Z2409,(R (R Z7255 u28 28) u116 116),Z2409,Z2409⟩,Z3568⟩,⟨⟨Z811,(R Z5322 u90 90),Z811,Z811⟩,⟨Z1788,(R Z6814 u108 108),Z1788,Z1788⟩,⟨Z2632,(R (R Z7444 u28 28) u80 80),Z2632,Z2632⟩,Z3778⟩⟩,⟨⟨⟨Z163,(R Z4292 u90 90),Z163,Z163⟩,⟨Z1108,Z5586,Z1108,Z1108⟩,⟨(R Z1976 u118 118),Z6947,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),(R Z7674 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z6042 u80 80),Z1369,Z1369⟩,⟨(R u107 Z2230 107),(R Z7091 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3355⟩,⟨⟨(R Z593 u80 80),(R Z5194 u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1592,Z6718,Z1592,Z1592⟩,⟨Z2441,(R Z7301 u80 80),Z2441,Z2441⟩,Z3611⟩,⟨⟨(R u20 Z877 20),(R Z5362 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,(R Z6852 u108 108),Z1823,Z1823⟩,⟨Z2665,(R Z7478 u80 80),Z2665,Z2665⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5411 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6885,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u62 Z2790 62),(R Z7535 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z270,Z4396,Z270,Z270⟩,⟨(R u7 Z1148 7),Z5726,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7752 u28 28) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u42 (R u14 Z447 14) 42),(R Z4784 u90 90),(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,⟨Z1430,(R Z6234 u80 80),Z1430,Z1430⟩,⟨Z2262,Z7158,Z2262,Z2262⟩,Z3449⟩,⟨⟨(R u14 Z654 14),Z5251,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1698 65),(R Z6749 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7347,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5488,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z6901,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2859 120),Z7582,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4511,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5826,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u120 Z2064 120),Z7055,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3205 126),(R Z7806 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4818,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,Z6398,Z1490,Z1490⟩,⟨Z2339,(R (R Z7200 u80 80) u116 116),Z2339,Z2339⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z5297,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z6787 u80 80),Z1744,Z1744⟩,⟨(R Z2584 u58 58),(R Z7410 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3750⟩⟩,⟨⟨⟨Z88,(R Z4259 u90 90),Z88,Z88⟩,⟨Z1079,Z5534,Z1079,Z1079⟩,⟨Z1952,(R Z6930 u116 116),Z1952,Z1952⟩,⟨(R u57 Z2942 57),Z7618,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4650,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5954,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7076 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3263 u125 125),(R (R Z7844 u108 108) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z553,Z4877,Z553,Z553⟩,⟨(R Z1577 u32 32),(R Z6638 u108 108),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2427 u43 43),Z7278,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3574⟩,⟨⟨(R u1 Z827 1),(R Z5329 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1793 107),(R Z6829 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2638,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2638,Z2638⟩,Z3786⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4311 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,Z5661,Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z6958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4702,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1375,Z6074,Z1375,Z1375⟩,⟨(R u107 Z2235 107),(R Z7097 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3375⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5201 u90 90),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u96 Z1633 96),(R Z6727 u108 108),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2451,Z7307,Z2451,Z2451⟩,Z3633⟩,⟨⟨Z909,(R Z5368 u90 90),Z909,Z909⟩,⟨Z1827,(R Z6861 u116 116),Z1827,Z1827⟩,⟨Z2674,Z7489,Z2674,Z2674⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3986 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),Z5424,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6889,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2842,Z7547,Z2842,Z2842⟩⟩,⟨⟨(R Z294 u78 78),Z4414,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1163 71),Z5736,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,(R Z7020 u116 116),Z2031,Z2031⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7757 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u42 (R u14 Z458 14) 42),(R Z4791 u90 90),(R u42 (R u14 Z458 14) 42),(R u42 (R u14 Z458 14) 42)⟩,⟨Z1459,(R (R Z6334 u80 80) u108 108),Z1459,Z1459⟩,⟨Z2310,(R Z7163 u108 108),Z2310,Z2310⟩,Z3456⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z5257,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1047 u53 53),Z5494,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1919,(R Z6917 u80 80),Z1919,Z1919⟩,⟨(R u117 Z2864 117),(R Z7590 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4528,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5837,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2070 120),Z7059,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3211,(R Z7815 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z525,Z4824,Z525,Z525⟩,⟨(R Z1498 u125 125),(R Z6442 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),(R Z7217 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3533⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z6795,Z1757,Z1757⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7416 u80 80),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,Z5541,Z1092,Z1092⟩,⟨Z1959,(R (R Z6936 u28 28) u80 80),Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4666,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5990 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2145 42),Z7082,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3326⟩,⟨⟨Z561,Z4887,Z561,Z561⟩,⟨(R u96 Z1582 96),(R Z6690 u108 108),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u107 Z2432 107),(R (R Z7288 u108 108) u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z5335 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),(R Z6840 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2656,(R Z7461 u80 80),Z2656,Z2656⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4328,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1126 u118 118),Z5686,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),Z6963,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7713,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4708,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z6115,Z1381,Z1381⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7114 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3386⟩,⟨⟨(R u14 Z605 14),(R Z5207 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z6733 u80 80),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2463,Z7311,Z2463,Z2463⟩,Z3645⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5391 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z6867 u116 116),Z1831,Z1831⟩,⟨(R u20 Z2681 20),Z7495,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z922 20),(R Z5398 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1836,Z6873,Z1836,Z1836⟩,⟨(R u117 Z2761 117),Z7515,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4351,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5693,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z6978 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3031 57),(R Z7735 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4770,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z6138,Z1388,Z1388⟩,⟨(R u42 Z2255 42),(R Z7132 u28 28),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3425⟩,⟨⟨Z644,Z5223,Z644,Z644⟩,⟨(R u1 Z1663 1),Z6740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z7322 u28 28),Z2482,Z2482⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z982 20),Z5453,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7561 u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4485,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z7039,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7783 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4798 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1472 u30 30),(R Z6363 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z7174,Z2323,Z2323⟩,Z3472⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z6773,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7386 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1056 117),Z5508,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z6922 u28 28),Z1937,Z1937⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z7595 u28 28) u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4624,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),Z5846,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2075 120),(R Z7068 u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3235 u64 64),(R (R Z7828 u108 108) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4843,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,(R (R Z6554 u28 28) u108 108),Z1553,Z1553⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7246 u116 116),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3563⟩,⟨⟨(R u14 Z769 14),(R Z5319 u90 90),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R Z1764 u106 106),(R Z6808 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2619,(R Z7437 u80 80),Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4287 u90 90),Z141,Z141⟩,⟨Z1103,Z5570,Z1103,Z1103⟩,⟨(R Z1973 u118 118),(R Z6941 u80 80),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2952 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4675,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R Z6022 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7088,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3351⟩,⟨⟨Z575,Z4896,Z575,Z575⟩,⟨(R u96 Z1588 96),Z6714,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2438 107),(R Z7298 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3608⟩,⟨⟨(R u65 Z856 65),(R Z5356 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z6846 u28 28) u116 116),Z1820,Z1820⟩,⟨(R Z2661 u116 116),(R (R Z7475 u80 80) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5406 u90 90),Z961,Z961⟩,⟨Z1848,(R (R Z6879 u108 108) u116 116),Z1848,Z1848⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7525 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4376,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5701,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6993 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4778,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z6162 u116 116),Z1392,Z1392⟩,⟨Z2259,(R Z7143 u116 116),Z2259,Z2259⟩,Z3433⟩,⟨⟨(R Z650 u78 78),Z5233,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R Z6744 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7332,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5482,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1899,Z6898,Z1899,Z1899⟩,⟨(R u120 Z2856 120),Z7572,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4495,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5818,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2059 120),(R Z7051 u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7798,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z514,Z4811,Z514,Z514⟩,⟨Z1484,(R Z6386 u108 108),Z1484,Z1484⟩,⟨Z2332,(R Z7195 u80 80),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z6782 u80 80),Z1735,Z1735⟩,⟨Z2579,(R Z7402 u80 80),Z2579,Z2579⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,Z5526,Z1070,Z1070⟩,⟨(R Z1949 u46 46),Z6926,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2939 57),Z7613,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5862,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7073 u80 80),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7837 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z548,Z4852,Z548,Z548⟩,⟨Z1568,(R Z6614 u108 108),Z1568,Z1568⟩,⟨Z2415,Z7259,Z2415,Z2415⟩,Z3569⟩,⟨⟨(R u1 Z817 1),(R Z5325 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),(R Z6816 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2634,(R (R Z7446 u28 28) u80 80),Z2634,Z2634⟩,Z3780⟩⟩,⟨⟨⟨Z180,(R Z4295 u90 90),Z180,Z180⟩,⟨Z1110,Z5655,Z1110,Z1110⟩,⟨Z1977,(R Z6949 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z7680 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z6051,Z1370,Z1370⟩,⟨(R u107 Z2232 107),Z7092,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3359⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5196 u90 90),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1597,Z6719,Z1597,Z1597⟩,⟨Z2443,(R Z7302 u80 80),Z2443,Z2443⟩,Z3612⟩,⟨⟨(R u20 Z879 20),(R Z5365 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1824,Z6856,Z1824,Z1824⟩,⟨Z2668,(R (R Z7481 u80 80) u116 116),Z2668,Z2668⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R Z5417 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u108 108),(R Z6886 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2792 62),Z7536,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z286,Z4400,Z286,Z286⟩,⟨(R u7 Z1149 7),Z5730,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z7003,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7753 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4785 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 Z1439 96),(R Z6294 u80 80),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2267 u43 43),Z7160,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3451⟩,⟨⟨(R u14 Z657 14),Z5252,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z7353 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5489,Z1028,Z1028⟩,⟨(R u117 Z1905 117),(R Z6907 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2860 120),(R Z7586 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4512,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1222 96),Z5827,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z7056,Z2067,Z2067⟩,⟨(R u126 Z3206 126),(R Z7808 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4819,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1495 u125 125),(R Z6410 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),Z7203,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3522⟩,⟨⟨(R u7 Z725 7),Z5298,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R (R Z6789 u80 80) u108 108),Z1750,Z1750⟩,⟨(R Z2585 u58 58),(R Z7411 u80 80),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5535,Z1082,Z1082⟩,⟨Z1954,(R Z6932 u80 80),Z1954,Z1954⟩,⟨(R u57 Z2943 57),(R Z7619 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4652,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5958,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z7077 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7848 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z555,Z4881,Z555,Z555⟩,⟨Z1579,(R Z6646 u116 116),Z1579,Z1579⟩,⟨(R u107 Z2428 107),(R Z7279 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R Z5332 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),Z6833,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,(R Z7454 u80 80),Z2651,Z2651⟩,Z3789⟩⟩,⟨⟨⟨Z189,Z4315,Z189,Z189⟩,⟨Z1119,Z5662,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z6959,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7698,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,Z4703,Z387,Z387⟩,⟨Z1376,(R Z6086 u108 108),Z1376,Z1376⟩,⟨(R (R u107 Z2236 107) u108 108),Z7101,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3382⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5202 u90 90),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u96 Z1637 96),(R Z6729 u116 116),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z7308,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5371 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z6863,Z1828,Z1828⟩,⟨(R u20 Z2675 20),Z7490,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),Z5425,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6890,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2843,Z7549,Z2843,Z2843⟩⟩,⟨⟨(R Z295 u78 78),Z4415,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1165 71),Z5737,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z7025 u116 116),Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7761 u28 28) u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z4792 u90 90),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1461,(R Z6338 u80 80),Z1461,Z1461⟩,⟨(R Z2316 u46 46),(R Z7165 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3458⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5260,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1706,Z6759,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7364,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4200,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),Z5497,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z6918,Z1924,Z1924⟩,⟨(R u117 Z2865 117),(R Z7591 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4532,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5838,Z1235,Z1235⟩,⟨Z2071,Z7060,Z2071,Z2071⟩,⟨Z3231,(R Z7819 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u107 Z526 107),Z4825,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1499 u125 125),Z6502,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z7221,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3534⟩,⟨⟨(R u71 Z748 71),Z5312,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u106 106),(R Z6796 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7417 u80 80),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,Z5560,Z1095,Z1095⟩,⟨Z1961,(R Z6937 u80 80),Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R (R Z7628 u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4667,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5998,Z1341,Z1341⟩,⟨(R u42 Z2151 42),Z7084,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3328⟩,⟨⟨Z564,Z4888,Z564,Z564⟩,⟨(R u96 Z1583 96),(R (R Z6694 u108 108) u116 116),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u107 Z2433 107),(R Z7293 u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3593⟩,⟨⟨(R u65 Z849 65),(R Z5338 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),(R Z6841 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2657,(R Z7468 u80 80),Z2657,Z2657⟩,Z3824⟩⟩,⟨⟨⟨Z194,Z4340,Z194,Z194⟩,⟨(R Z1127 u118 118),Z5687,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),Z6964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z7716 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4731,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6118,Z1384,Z1384⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7116 u116 116),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3388⟩,⟨⟨(R u14 Z609 14),Z5208,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z6734,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2472,Z7313,Z2472,Z2472⟩,Z3647⟩,⟨⟨(R Z915 u90 90),(R Z5392 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z6869,Z1832,Z1832⟩,⟨(R u20 Z2682 20),(R Z7499 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30499 ok30499)
