import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954868679756480519) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 7231979435594699227144) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 202317723467824)) (node (node (lf 9664798852) (lf 1144008871808172056) (lf 9664798852) (lf 9664798852)) (node (lf 130304007577771) (lf 1035933474257109044) (lf 130304007577771) (lf 130304007577771)) (node (lf 120960574849172) (lf 6124994653782087483412) (lf 120960574849172) (lf 120960574849172)) (lf 3178761)) (node (node (lf 10805715081) (lf 774704903586414620) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 9150639002936354357302) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 7231844337501482516506) (lf 140202833862875) (lf 140202833862875)) (lf 3309887)) (node (node (lf 14698127515) (lf 864785690750451752) (lf 14698127515) (lf 14698127515)) (node (lf 17114325151) (lf 9371981940512506298464) (lf 17114325151) (lf 17114325151)) (node (lf 135805189808295) (lf 909834889216999492) (lf 135805189808295) (lf 135805189808295)) (lf 85771235328007))) (node (node (node (lf 1204359) (lf 123154362794070) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 954857684774584364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 6272559594774731063308) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 95117487743109) (lf 1008906378532012056) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 1117009263874179124) (lf 4228259887) (lf 4228259887)) (node (lf 794709) (lf 7231844334202947633172) (lf 794709) (lf 794709)) (lf 3326223)) (node (node (lf 12013723795) (lf 1053928081825628188) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8634058116775067467840) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212113) (lf 7305649331493499338784) (lf 123710025212113) (lf 123710025212113)) (lf 3490133)) (node (node (lf 121506840682637) (lf 136347495333928) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 828743704423596040) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 8191291225207982391364) (lf 131407411962027) (lf 131407411962027)) (lf 1080949679992307723))) (node (node (node (lf 2483134469) (lf 1080990361923141643) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 7583965261) (lf 7305604284502109274124) (lf 7583965261) (lf 7583965261)) (lf 17114800375)) (node (node (lf 647215) (lf 1117009263874179096) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1053965465221333044) (lf 16040452263) (lf 16040452263)) (node (lf 1558295504352788506) (lf 1071957876316946452) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553)) (node (node (lf 116558702747794) (lf 8265006121918684200988) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819259563) (lf 1080992560946430028) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 891813892295540772) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 6375858207) (lf 128649974693928) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 8191029983444245594120) (lf 5704884293) (lf 5704884293)) (lf 69826572574823) (lf 864785690750451723))) (node (node (node (lf 188423) (lf 3489988632) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 9372062976718496792620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698586323) (lf 7453250294686092181516) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640382)) (node (node (lf 7600842271574581133446) (lf 1053968763756265496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 9371810780636921724982) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101305051) (lf 7305649325995941199894) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 13745439023113) (lf 1008892084881113116) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 1117012562409111638) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 7305793449980110340134) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 1035922479140732972) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436399625) (lf 7674584199774221926408) (lf 5436399625) (lf 5436399625)) (lf 140203773485263) (lf 119852807651339)))) (node (node (node (node (lf 155659) (lf 1053947873035026443) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 7674728314962298044424) (lf 42336231399437) (lf 42336231399437)) (lf 16175177937)) (node (node (lf 352267) (lf 116553870114840) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 116553870311476) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 5903651739295679725588) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 14027071633) (lf 8633850931400998748188) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 8043735284817523802176) (lf 1499191) (lf 1499191)) (node (lf 140202699612319) (lf 7453223280784909303834) (lf 140202699612319) (lf 140202699612319)) (lf 3260743)) (node (node (lf 1286173) (lf 1035922479140667432) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9150639029324633423974) (lf 1581121) (lf 1581121)) (node (lf 16712081639) (lf 936857586492899398) (lf 16712081639) (lf 16712081639)) (lf 9060024344))) (node (node (node (lf 1335435) (lf 136347495612427) (lf 1335435) (lf 1335435)) (node (lf 10773096719422698307588) (lf 8855392013067104190508) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448523) (lf 7231790286609372577804) (lf 14027448523) (lf 14027448523)) (lf 135255098540210)) (node (node (lf 702640716170477700) (lf 105558888153112) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 126450683002932) (lf 7449468971) (lf 7449468971)) (node (lf 696345) (lf 6493992585651732906004) (lf 696345) (lf 696345)) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 7822239228152575868956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9371954901322555981888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095056) (lf 7305676353091263610912) (lf 123709958095056) (lf 123709958095056)) (lf 3473755)) (node (node (lf 990878240020267148) (lf 105558888153128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 7453151213295266594824) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458493610) (lf 8191291226307494019142) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 100059182333963))) (node (node (node (lf 9463472261) (lf 1144046255204073483) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 8855446056262632734764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353743) (lf 6051252709085342334988) (lf 132506252353743) (lf 132506252353743)) (lf 17114783927)) (node (node (lf 1302673) (lf 126450683002904) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 1053968763756265524) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510733439179) (lf 7674737328758622568468) (lf 121510733439179) (lf 121510733439179)) (lf 3227941)) (node (node (lf 47832447000599) (lf 9150449837458353291292) (lf 47832447000599) (lf 47832447000599)) (node (lf 12752142506) (lf 1008922871206690900) (lf 12752142506) (lf 12752142506)) (node (lf 1859781) (lf 7674737337554715590692) (lf 1859781) (lf 1859781)) (lf 3309935)) (node (node (lf 14966595743) (lf 1053968763756265512) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 6051252706886319079432) (lf 1630279) (lf 1630279)) (lf 69826438291535) (lf 1008900880973791243))) (node (node (node (lf 1237127) (lf 123151745089560) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 100061329932340) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 7453277316283856453644) (lf 14698569875) (lf 14698569875)) (lf 140204243271902)) (node (node (lf 3288473613) (lf 774704900767809564) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 8265096208204882935862) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101304989) (lf 7305703369191469744150) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 1677910025) (lf 8634058096983858167836) (lf 1677910025) (lf 1677910025)) (node (lf 11732696719070564040734) (lf 1144037459110920278) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16577847527) (lf 8191291208715307974694) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 123705863954589) (lf 819749695282135084) (lf 123705863954589) (lf 123705863954589)) (node (lf 565257) (lf 7305658325498614562824) (lf 565257) (lf 565257)) (lf 9372026984762366017742) (lf 126450682724363)))) (node (node (node (node (lf 548883) (lf 119852807847947) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 94563771973676) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920055308) (lf 8191246156226359771144) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1085498367919390896)) (node (node (lf 1400971) (lf 126450682724376) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 136347495530548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120885333) (lf 7231817312605183361044) (lf 8120885333) (lf 8120885333)) (lf 3260685)) (node (node (lf 1543675923) (lf 819740897712701468) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 8855392024062220468288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9371954918371161129118) (lf 7674611231267590848538) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244363)) (node (node (lf 18143888187405) (lf 1144008871808172072) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 5903588682303826657288) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459)) (lf 123151744958475))) (node (node (node (lf 1597603) (lf 1080983764853276683) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1008900880974135340) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 8191020978444014092300) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 139275) (lf 123151745384472) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 139646433148980) (lf 11879702699) (lf 11879702699)) (node (lf 8120967193) (lf 7231871355800711905300) (lf 8120967193) (lf 8120967193)) (lf 3326231)) (node (node (lf 46732801155093) (lf 8486322014807327686684) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 9150639008433912496192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709823778976) (lf 7305793446681575456800) (lf 123709823778976) (lf 123709823778976)) (lf 3342687)) (node (node (lf 2214846487) (lf 136347495530536) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 5903633718300100444168) (lf 14161600707) (lf 14161600707)) (node (lf 1941739) (lf 8781650092559614853200) (lf 1941739) (lf 1941739)) (lf 119855827861544))) (node (node (node (lf 10000375941) (lf 819740897712504856) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 8855473077860397006892) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422773392) (lf 7231844329804901122060) (lf 131955422773392) (lf 131955422773392)) (lf 25233924214)) (node (node (lf 1433739) (lf 139646433148952) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 1080992560946430004) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245066907) (lf 7010456384819777716246) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 84023517546408279781031942) (lf 1008892084881031196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465551409306) (lf 1144030862041071700) (lf 104465551409306) (lf 104465551409306)) (node (lf 1613989) (lf 7305703377987562766374) (lf 1613989) (lf 1613989)) (lf 3441009)) (node (node (lf 12819095703) (lf 1144042956669141032) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 7305631303900850290696) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 110621361574202983892762670) (lf 1080958476085461003))) (node (node (node (lf 2751602697) (lf 94563100622872) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 1080963973643681844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 7453340366678639755276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148553160883421374)) (node (node (lf 5435957257) (lf 85767678656540) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 1008906378532274230) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034775) (lf 7674728322658879438870) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 2214797321) (lf 8634085118581622439964) (lf 2214797321) (lf 2214797321)) (node (lf 17114341567) (lf 1144040757645852758) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 891813893100847152) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 123708011454621) (lf 8264961094718503436332) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 7305703361494888349704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372026984762097385646) (lf 136348770959412)))) (node (node (node (node (lf 1138821) (lf 139646433067019) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1053936877918847020) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 5682263784414951669772) (lf 6376005711) (lf 6376005711)) (lf 811059)) (node (node (lf 80999653353768227677749252) (lf 139646432870424) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 1008922871206674484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272537) (lf 6125039689778361270292) (lf 6510272537) (lf 6510272537)) (lf 3211535)) (node (node (lf 10403094675) (lf 85767678754844) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1008911876090413120) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 7674737332057157451802) (lf 6510338129) (lf 6510338129)) (lf 3457357)) (node (node (lf 121506572230805) (lf 116553870114856) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624272048) (lf 5903624711100845686792) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630361895557480490) (lf 7674737351848366751806) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864776894657298443))) (node (node (node (lf 1409359877) (lf 1080987063388209163) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1144008871808516140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714439) (lf 6125012663782550487052) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 385035) (lf 116554004594712) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 1080983764853276724) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 7305703368091958116372) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 117108525670547) (lf 9371765730346996776988) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 131948912230476) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925347) (lf 7305658340891777351716) (lf 1925347) (lf 1925347)) (lf 3424615)) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 828744803935240200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941677) (lf 128649974317067))) (node (node (node (lf 13221666949) (lf 1008892084880637976) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 9150638997438796218412) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (lf 1933532)) (node (node (lf 1695879) (lf 1035951066443415576) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 1144046255204073524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999920078253867162) (lf 7305631311597431685142) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424553)) (node (node (lf 100065692762246) (lf 8634031075386093895708) (lf 100065692762246) (lf 100065692762246)) (node (lf 434221) (lf 9150621005030519259220) (lf 434221) (lf 434221)) (node (lf 65428391780423) (lf 909828290939273254) (lf 65428391780423) (lf 65428391780423)) (lf 3391859)) (node (node (lf 35736342732825) (lf 954857684640104492) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436399685) (lf 828752500516749320) (lf 5436399685) (lf 5436399685)) (lf 140203907735783) (lf 100059182432267))) (node (node (node (lf 79174032212100) (lf 1035922479140667416) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 954868679756480564) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960574963908) (lf 8191264172823892541452) (lf 120960574963908) (lf 120960574963908)) (lf 3318163)) (node (node (lf 9731940489) (lf 774704901304713244) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 9150566945342316298294) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 6125039693076896153626) (lf 69825364418639) (lf 69825364418639)) (lf 3424567)) (node (node (lf 10404368998033136959498) (lf 9150638988642703196188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292335) (lf 9371981937213971415130) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 7674737344151785357360) (lf 127008828350631) (lf 127008828350631)) (lf 3408255)) (node (node (lf 1008911880453079196) (lf 9371765739143089799212) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129207314768067) (lf 891813890416492552) (lf 129207314768067) (lf 129207314768067)) (lf 202317723713616) (lf 1008906378532012043))))) (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 7305766411889671651336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194321)) (node (node (lf 1138699) (lf 100059182432280) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1053947873035026484) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376054855) (lf 828744804740546580) (lf 6376054855) (lf 6376054855)) (lf 3211529)) (node (node (lf 11879456905) (lf 8043555121041219354652) (lf 11879456905) (lf 11879456905)) (node (lf 1466515) (lf 9372026953419035902006) (lf 1466515) (lf 1466515)) (node (lf 140202833862863) (lf 7305631313796454940698) (lf 140202833862863) (lf 140202833862863)) (lf 3350935)) (node (node (lf 14698143899) (lf 94563100622888) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833775) (lf 9150639026026098540640) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870067985174806694) (lf 936856486981271620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060319243))) (node (node (node (lf 1335431) (lf 126450683002891) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 6493920523659648335884) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 95118293082253) (lf 1080963973643681816) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 1144030862041055284) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 7305631310497920057364) (lf 8120967253) (lf 8120967253)) (lf 3195157)) (node (node (lf 14161207443) (lf 1080949679992504348) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150566950839874437184) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025212065) (lf 6494001599448057430048) (lf 123710025212065) (lf 123710025212065)) (lf 3359067)) (node (node (lf 720662262378037388) (lf 139646432870440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 7010429355525432049672) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 8781587035567761784900) (lf 131407411765419) (lf 131407411765419)) (lf 1116978477548142603))) (node (node (node (lf 4630618117) (lf 1117019159478976523) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 9371927868729675431980) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 7453178237092054122508) (lf 62128917192781) (lf 62128917192781)) (lf 16712130791)) (node (node (lf 81605370723245044590002182) (lf 1144030862041055256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1080987063388209204) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287405265141786) (lf 7305793440084505690132) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244321)) (node (node (lf 116558232961156) (lf 8486367050803601473564) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259547) (lf 1117021358502264908) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 936849888569327652) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 10805829787) (lf 131948912230440) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 5903651732698609958920) (lf 14295802051) (lf 14295802051)) (lf 69826438324327) (lf 94563100622859))) (node (node (node (lf 319495) (lf 105557411561496) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 864791188308672564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7674611223571009454092) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310)) (node (node (lf 1187857) (lf 1080990361923141656) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 100061330112566) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853205) (lf 6494001593950499291158) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 1677910037) (lf 1035913683047989276) (lf 1677910037) (lf 1677910037)) (node (lf 11732417495893667069982) (lf 1144034160575987798) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16040911075) (lf 7674728331454972461094) (lf 16040911075) (lf 16040911075)) (lf 3375481)) (node (node (lf 87046200935750735069642768) (lf 1080958476085526572) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 581641) (lf 6494001586253917896712) (lf 581641) (lf 581641)) (lf 140203773485231) (lf 123151745187847)))) (node (node (node (node (lf 286731) (lf 1080969471201902603) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 44535388872717) (lf 8191237149027105013768) (lf 44535388872717) (lf 44535388872717)) (lf 16175177905)) (node (node (lf 614411) (lf 5771788312) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 119852807847988) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426780905495) (lf 6051225691885624573972) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 14027202705) (lf 8855211860285916020764) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 8265096213702441074752) (lf 34638307680279) (lf 34638307680279)) (node (lf 1144037465621479630) (lf 828753601236353050) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3293511)) (node (node (lf 18143888236565) (lf 1053936877918584872) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592289) (lf 9372063008604333998182) (lf 4362592289) (lf 4362592289)) (node (lf 2040049) (lf 999907981276201030) (lf 2040049) (lf 2040049)) (lf 9060401176))) (node (node (node (lf 1597579) (lf 139646433148939) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 9150539918246993887276) (lf 11611185315) (lf 11611185315)) (node (lf 14027448519) (lf 7305577262904345001996) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 774698310208405636) (lf 981890277923356696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 128649974693940) (lf 4228243495) (lf 4228243495)) (node (lf 8120868889) (lf 828752501322055700) (lf 8120868889) (lf 8120868889)) (lf 3227927)) (node (node (lf 1220629) (lf 819740899860201500) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855473088855513284672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709958095008) (lf 7305703374689027883040) (lf 123709958095008) (lf 123709958095008)) (lf 3490139)) (node (node (lf 990879889489035404) (lf 1035933474257109032) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 7674512142180183867400) (lf 14161584323) (lf 14161584323)) (node (lf 1062978719843958954) (lf 8781587036667273412678) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9060319272))) (node (node (node (lf 10000343173) (lf 85764591550488) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9150593961442522431532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353681) (lf 6125039685380314759180) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943)) (node (node (lf 1433745) (lf 128649974693912) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 1080990361923141684) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510733439131) (lf 8191246162823429537812) (lf 121510733439131) (lf 121510733439131)) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 9371810766343270563868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752142490) (lf 1035944469373567060) (lf 12752142490) (lf 12752142490)) (node (lf 1859749) (lf 8191291207615796346916) (lf 1859749) (lf 1859749)) (lf 3342703)) (node (node (lf 10671579287) (lf 1080990361923141672) (lf 10671579287) (lf 10671579287)) (node (lf 6912925767) (lf 6125039683181291503624) (lf 6912925767) (lf 6912925767)) (lf 110621361578709332567834670) (lf 1008900883859898412))) (node (node (node (lf 1368199) (lf 131948911853592) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 981884780365135924) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 882806691430170636) (lf 981901281160872082) (lf 981901281160872082)) (lf 140204243271870)) (node (node (lf 5435957261) (lf 85765396955164) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 8855392018564662329398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 891813891356016662) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 18143619751945) (lf 8855419025868775440412) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575607) (lf 1053968763756265558) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 7305703380186586021930) (lf 16040911047) (lf 16040911047)) (lf 3473785)) (node (node (lf 123708011454623) (lf 7822239236948668891180) (lf 123708011454623) (lf 123708011454623)) (node (lf 663561) (lf 7674593206973476683784) (lf 663561) (lf 663561)) (lf 9372026984762366017710) (lf 128649974415371)))) (node (node (node (node (lf 548899) (lf 126450682920971) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 981879282807177260) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 7674755336560062316552) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 1663115) (lf 128649974415384) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 139646433067060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167513) (lf 7305604288900155785236) (lf 5839167513) (lf 5839167513)) (lf 3293453)) (node (node (lf 1812111379) (lf 864776894657495068) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 9150539929242110165056) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621381278) (lf 8191120065332397817882) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342667)) (node (node (lf 88521223397525) (lf 100059182432296) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 7674476113383164837896) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545429098570) (lf 1071971072872398928) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 136348502523928))) (node (node (node (lf 7158066364012550996100) (lf 1144034160575987723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1035922479141011500) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 253969) (lf 126450682920984) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1008926169741606964) (lf 11879702695) (lf 11879702695)) (node (lf 991257) (lf 7305658332095684329492) (lf 991257) (lf 991257)) (lf 3162395)) (node (node (lf 46732801187861) (lf 8633895967397272535068) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 9371999937318829768768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 7674737335355692335136) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 4228128799) (lf 116554004594728) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 6051207670890045292552) (lf 15235342531) (lf 15235342531)) (lf 15906726061) (lf 123154362794024))) (node (node (node (lf 11074117765) (lf 864776894657298456) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9150620983040286703660) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670224) (lf 7305631306099873546252) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130745)) (node (node (lf 1695883) (lf 1008926169741606936) (lf 1695883) (lf 1695883)) (node (lf 62126769446953) (lf 1117021358502264884) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610245001371) (lf 6125039690877872898070) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 100615985488019) (lf 1116978477548535836) (lf 100615985488019) (lf 100615985488019)) (node (lf 532533) (lf 8265123246295321624660) (lf 532533) (lf 532533)) (node (lf 15906414757) (lf 855785095410728998) (lf 15906414757) (lf 15906414757)) (lf 3457393)) (node (node (lf 14966579351) (lf 1144046255204073512) (lf 14966579351) (lf 14966579351)) (node (lf 126457193447558) (lf 7674566185375712411656) (lf 126457193447558) (lf 126457193447558)) (lf 140203907735787) (lf 1116987273641295883))) (node (node (node (lf 2751668233) (lf 954857684640038936) (lf 2751668233) (lf 2751668233)) (node (lf 1417261) (lf 1116992771199516724) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 7674737324360576057356) (lf 121510330785989) (lf 121510330785989)) (lf 3162371)) (node (node (lf 3288604689) (lf 1008892084880736284) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880016) (lf 1080963973643943990) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 69825498701915) (lf 7674737329858134196246) (lf 69825498701915) (lf 69825498701915)) (lf 3473717)) (node (node (lf 1269787) (lf 8855446047466539712540) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 8486511200076538052698) (lf 140200686117047) (lf 140200686117047)) (node (lf 15503777959) (lf 936849889374634032) (lf 15503777959) (lf 15503777959)) (lf 3416479)) (node (node (lf 123708011454609) (lf 8633895976193365557292) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 7453277314084833198088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372022478413690945710) (lf 139646432870411)))) (node (node (node (node (lf 1204357) (lf 116557292945492) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 1080958476085723180) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 5903624713299868942348) (lf 7449747535) (lf 7449747535)) (lf 1666396739890462770)) (node (node (lf 81000833945388945089052676) (lf 100060658843672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1035944469373550644) (lf 1433647) (lf 1433647)) (node (lf 991319) (lf 6272613642368306118676) (lf 991319) (lf 991319)) (lf 3244303)) (node (node (lf 12013707411) (lf 981870486713958428) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1080969471202082880) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338081) (lf 7674755346455666966554) (lf 6510338081) (lf 6510338081)) (lf 3490125)) (node (node (lf 121506572230797) (lf 5771788328) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272032) (lf 6051198663690790535176) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407546245323) (lf 7674737355146901635140) (lf 131407546245323) (lf 131407546245323)) (lf 85767007469579))) (node (node (node (lf 2483101701) (lf 1117015860944044043) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8265123224305089069100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 6272586616372495335436) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 385031) (lf 1008922871206674456) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 1117012562409111604) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275530) (lf 7674638249566820237332) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293467)) (node (node (lf 117108525670533) (lf 7822284264148849655836) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 1117012562409111628) (lf 16644513974) (lf 16644513974)) (node (lf 1859779) (lf 828759099465662500) (lf 1859779) (lf 1859779)) (lf 3457383)) (node (node (lf 6375596059) (lf 119852807929896) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7231799291609604079624) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 128652189450280))) (node (node (node (lf 13221798021) (lf 1035913683047514136) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732491784) (lf 9371999926323713490988) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839167571) (lf 7305658327697637818380) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 1433759) (lf 1080987063388209176) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 1144050653250650164) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 999920078253801626) (lf 7674566193072293806102) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457321)) (node (node (lf 100066162565254) (lf 8855392004271011168284) (lf 100066162565254) (lf 100066162565254)) (node (lf 434205) (lf 9150639019429028773972) (lf 434205) (lf 434205)) (node (lf 61029808136231) (lf 936849888703545382) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 53328528777241) (lf 94563771777068) (lf 53328528777241) (lf 53328528777241)) (node (lf 581701) (lf 7231862342004387381256) (lf 581701) (lf 581701)) (lf 140203907735759) (lf 105557411659787))) (node (node (node (lf 79174032212100) (lf 1053936877918584856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068262641749675245580) (lf 105558888153140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120960574963860) (lf 8781559983183671934988) (lf 120960574963860) (lf 120960574963860)) (lf 3350935)) (node (node (lf 10805715085) (lf 6715389547731715719196) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 8634085132875273601078) (lf 1499315) (lf 1499315)) (node (lf 105784551419033653416149022) (lf 6272613645666841002010) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522871)) (node (node (lf 10671595675) (lf 9150666010240467468316) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 9150666044325327929434) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 8191246178216592326704) (lf 135805726941383) (lf 135805726941383)) (lf 3441023)) (node (node (lf 8265006124671624773776) (lf 864785691555921964) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 981897982089117834) (lf 936849886690279432) (lf 981897982089117834) (lf 981897982089117834)) (lf 202317723713584) (lf 1053942375476805643))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8486367059599694495788) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 7674701293364533772296) (lf 44535388921925) (lf 44535388921925)) (lf 16175194289)) (node (node (lf 106507) (lf 105557411659800) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 1116998268757737524) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376054807) (lf 7305586274501646270484) (lf 6376054807) (lf 6376054807)) (lf 3227913)) (node (node (lf 14026940553) (lf 8264916049926136627228) (lf 14026940553) (lf 14026940553)) (node (lf 3557072917) (lf 954868679756578880) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862815) (lf 7453205266386399789082) (lf 140202833862815) (lf 140202833862815)) (lf 3211591)) (node (node (lf 14698111123) (lf 94563771711528) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833759) (lf 9150666047623862812768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1974503) (lf 999906881764573252) (lf 1974503) (lf 1974503)) (lf 126452897726475))) (node (node (node (lf 1597575) (lf 128649974693899) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8265096202707324796972) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731143) (lf 828743704692031500) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 95118293049477) (lf 1116992771199516696) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 119852807929908) (lf 3154468903) (lf 3154468903)) (node (lf 6510256153) (lf 7674566191972782178324) (lf 6510256153) (lf 6510256153)) (lf 3227925)) (node (node (lf 12013756563) (lf 1116978477548339228) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 8634085138372831739968) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025113761) (lf 828753601639006240) (lf 123710025113761) (lf 123710025113761)) (lf 3391835)) (node (node (lf 990879889489084564) (lf 100061329932328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 7231790284410349322248) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690250) (lf 8781650085962545086532) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1144000075715018763))) (node (node (node (lf 2483200005) (lf 1144040757645852683) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8486511174787770613804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096337) (lf 7674539165976971395084) (lf 7584096337) (lf 7584096337)) (lf 16712130743)) (node (node (lf 1187979) (lf 119852807929880) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1117015860944044084) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 7453367392674450538516) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 954848892909928580) (lf 8633941003393546321948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819194011) (lf 1144042956669141068) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 7305766427282834440228) (lf 15772442819) (lf 15772442819)) (lf 3506539)) (node (node (lf 10805829783) (lf 1117012562409111592) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 7305604282303086018568) (lf 14295801989) (lf 14295801989)) (lf 61030076833839) (lf 954857684640038923))) (node (node (node (lf 581639) (lf 116553870016536) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 100060658843700) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916691) (lf 8191120057635816423436) (lf 14295916691) (lf 14295916691)) (lf 140204310388927)) (node (node (lf 1140957193) (lf 1144040757645852696) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 1053942375476985910) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853149) (lf 828753600967917590) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 18143619768329) (lf 1116978477548617756) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719620923834398) (lf 1035951066443415638) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007367) (lf 7674737338654227218470) (lf 15504007367) (lf 15504007367)) (lf 3408249)) (node (node (lf 87046201075363972919787536) (lf 1116987273641361452) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 663621) (lf 828753600028393480) (lf 663621) (lf 663621)) (lf 140203773452495) (lf 123151745187851)))) (node (node (node (node (lf 548875) (lf 1116998268757737483) (lf 548875) (lf 548875)) (node (lf 6644097059) (lf 9371810775139363586092) (lf 6644097059) (lf 6644097059)) (node (lf 1495239061920104516) (lf 7453376393276635529224) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057660081)) (node (node (lf 1155211) (lf 119852807651352) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 123151745384500) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510272597) (lf 6125012668180596998164) (lf 6510272597) (lf 6510272597)) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 9150359765465805717532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 8486457142587358347328) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 7453232287984164061210) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663)) (node (node (lf 18143888236557) (lf 1080958476085461032) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (node (lf 16644964582) (lf 936859785516154954) (lf 16644964582) (lf 16644964582)) (lf 9328836632))) (node (node (node (lf 1335443) (lf 1035947767908483083) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 9371900847131911159852) (lf 11611185285) (lf 11611185285)) (node (lf 14966989007) (lf 7453151215494289850380) (lf 14966989007) (lf 14966989007)) (lf 8523817079)) (node (node (lf 774704907479523466) (lf 1080969471201902616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468967) (lf 131948912230452) (lf 7449468967) (lf 7449468967)) (node (lf 991329) (lf 6494001592850987663380) (lf 991329) (lf 991329)) (lf 3277079)) (node (node (lf 29139004497941) (lf 8043600157037493141532) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 9150620994035402981440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976714698912) (lf 891813892027105312) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211615)) (node (node (lf 1302559) (lf 1144019866924613672) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 8191020976244990836744) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 8781650087062056714310) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060401192))) (node (node (node (lf 11074084997) (lf 774704900767711256) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9371954890327439704108) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429430990) (lf 6272613637970259607564) (lf 131956429430990) (lf 131956429430990)) (lf 1144050661371723958)) (node (node (lf 1695889) (lf 131948912230424) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1117019159478976564) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733373595) (lf 7674755343157132083220) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 954848888547278876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752076954) (lf 1053958868151484500) (lf 12752076954) (lf 12752076954)) (node (lf 1941701) (lf 828755801064947750) (lf 1941701) (lf 1941701)) (lf 3375473)) (node (node (lf 12819095707) (lf 1080992560946429992) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 6493974564656153624584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110620845065368920025317422) (lf 1035922479140667403))) (node (node (node (lf 1630343) (lf 94561490010136) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 1008906378532012084) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 909828289194442764) (lf 1744981) (lf 1744981)) (lf 140204243140798)) (node (node (lf 2214731785) (lf 864776894657396764) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880044) (lf 9150539923744552026166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1008927827197329564) (lf 1071957876451164182) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211569)) (node (node (lf 2214797333) (lf 9150566931048665137180) (lf 2214797333) (lf 2214797333)) (node (lf 12953575599) (lf 1080990361923141718) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 7674737340853250474026) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 106113677893777) (lf 819749695953223724) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462) (lf 131948911951883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974611979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1008900880974053420) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 8191291192222633558024) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 1155085) (lf 131948911951896) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 116554004594740) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 794711) (lf 7674539170375017906196) (lf 794711) (lf 794711)) (lf 3326221)) (node (node (lf 1812127763) (lf 85767007666204) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 9371900858127027437632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144036915530023070) (lf 7453277323980437848090) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375437)) (node (node (lf 88521223397517) (lf 105557411659816) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 5534689829625983565832) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098538) (lf 7305793463174249873470) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 136347495104523))) (node (node (node (lf 1089541) (lf 1035951066443415563) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 1080958476085805100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 7305586270103599759372) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 385041) (lf 131948912148504) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 1035947767908483124) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 7674593213570546450452) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 83417800140907063963435012) (lf 8855256896282189807644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184567) (lf 9372026958916594040896) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 6494001601647080685604) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 6375612447) (lf 1008922871206674472) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 6124994647185017716744) (lf 14161633475) (lf 14161633475)) (lf 1974509) (lf 126453166161960))) (node (node (node (lf 13221601413) (lf 954848888546885656) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 9371981911925203976236) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1080987069898670224) (lf 7453205258689818394636) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712122552)) (node (node (lf 1302663) (lf 1035947767908483096) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 1144042956669141044) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410684874907) (lf 828750302432985110) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 819742003734659206) (lf 954848888681562140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 9150566961834990714964) (lf 532525) (lf 532525)) (node (lf 129757540286628) (lf 882806693175001126) (lf 129757540286628) (lf 129757540286628)) (lf 3482023)) (node (node (lf 14966841503) (lf 819749693805723692) (lf 14966841503) (lf 14966841503)) (node (lf 126457663250566) (lf 6125057697579801018376) (lf 126457663250566) (lf 126457663250566)) (lf 132507192090831) (lf 1116987274916986924))) (node (node (node (lf 79790579942186610048679940) (lf 94563771711512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 1144014369366392884) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 8191246158425383026700) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 5436088337) (lf 1080949679992406044) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564863632) (lf 1116992771199778870) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 69825498701911) (lf 7674755344256643710998) (lf 69825498701911) (lf 69825498701911)) (lf 3359031)) (node (node (lf 10404098780955983101962) (lf 9150593952646429409308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 9150593986731289870426) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 7305766433879904206896) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 864779649745649808) (lf 8855256905078282829868) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385855918090) (lf 7674638242969750470664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1974385) (lf 100060658843659)))) (node (node (node (node (lf 1335429) (lf 1035944469373550603) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1116987273641558060) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 6051198665889813790732) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 954863182198259736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1053958868151468084) (lf 3288719403) (lf 3288719403)) (node (lf 712729) (lf 6493974571253223391252) (lf 712729) (lf 712729)) (lf 3260687)) (node (node (lf 14161191059) (lf 1008892084880834588) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1116998268757917760) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 6125057710773940551712) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 88521223348365) (lf 123151745187880) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 6124985639985762959368) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407546245291) (lf 8191246189211708604484) (lf 131407546245291) (lf 131407546245291)) (lf 1035913683047514123))) (node (node (node (lf 4630585349) (lf 1144037459110920203) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 8634058105779951190060) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 828747003226963980) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 385055) (lf 1035944469373550616) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 1144034160575987764) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275482) (lf 891813891221798932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326235)) (node (node (lf 85771907383428) (lf 864776896133988380) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 1080987063388209228) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859747) (lf 7305703376888051138596) (lf 1859747) (lf 1859747)) (lf 3359083)) (node (node (lf 4228112407) (lf 123151745466408) (lf 4228112407) (lf 4228112407)) (node (lf 5167947843) (lf 7305586267904576503816) (lf 5167947843) (lf 5167947843)) (lf 62129856929895) (lf 136348502523944))) (node (node (node (lf 1105927) (lf 1116978477548142616) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9150666019036560490540) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 8191102043237306908684) (lf 6107603027) (lf 6107603027)) (lf 69826438225983)) (node (node (lf 1695903) (lf 1117015860944044056) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 7822284278442500816950) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 6125057705276382412822) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)) (node (node (lf 819742003734659206) (lf 9150539909450900865052) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 368669) (lf 9150666041026793046100) (lf 368669) (lf 368669)) (node (lf 13208400242012121219142) (lf 999900283486847014) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547)) (node (node (lf 53330676293661) (lf 981879282806980652) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294601) (lf 7305649318299359805448) (lf 4765294601) (lf 4765294601)) (lf 140203907735727) (lf 5100699659))) (node (node (node (lf 9195012228) (lf 1080958476085461016) (lf 9195012228) (lf 9195012228)) (node (lf 97318390292645) (lf 981890277923356724) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112082825364) (lf 8781650055176219508748) (lf 117112082825364) (lf 117112082825364)) (lf 3482023)) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8855446061760190873654) (lf 12282388643) (lf 12282388643)) (node (lf 105785658223678075989245982) (lf 828750302701420570) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244351)) (node (node (lf 10537361555) (lf 9372062967922403770396) (lf 10537361555) (lf 10537361555)) (node (lf 17114325175) (lf 8634112177562782056544) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941351) (lf 882809992917844030) (lf 135805726941351) (lf 135805726941351)) (lf 3473791)) (node (node (lf 1008911880453079184) (lf 7822284272944942678060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1053955576127045770) (lf 999900281473581064) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657386792661942320) (lf 1080963973643681803))))) (node (node (node (node (node (lf 155655) (lf 1035933474257109003) (lf 155655) (lf 155655)) (node (lf 3422855203) (lf 8633941012189639344172) (lf 3422855203) (lf 3422855203)) (node (lf 44535388921869) (lf 7305793433487435923464) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809)) (node (node (lf 221195) (lf 5100699672) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 1144019866924613684) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839052823) (lf 7674521155976508391444) (lf 5839052823) (lf 5839052823)) (lf 3260681)) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 954868679890862144) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202699612367) (lf 7674566195271317061658) (lf 140202699612367) (lf 140202699612367)) (lf 3227975)) (node (node (lf 8043492070650799079562) (lf 1008900880973791272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 9372026976508780085344) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2040039) (lf 1071964475802632260) (lf 2040039) (lf 2040039)) (lf 85770966892568))) (node (node (node (lf 1204363) (lf 131948912230411) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 8634031084182186917932) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 1144014369366392856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 123151745466420) (lf 4228243499) (lf 4228243499)) (node (lf 991317) (lf 6125057704176870785044) (lf 991317) (lf 991317)) (lf 3162391)) (node (node (lf 14161240211) (lf 1144000075715215388) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 9150593972437638709312) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890896033) (lf 7305658338692754096160) (lf 123709890896033) (lf 123709890896033)) (lf 3440987)) (node (node (lf 990879889489084556) (lf 954868679756480552) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 7305577260705321746440) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690218) (lf 7674755370644922777670) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3489988619))) (node (node (node (lf 4630683653) (lf 1144042956669141003) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 8634085127377715462188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298487312) (lf 8781343810401557757964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114783975)) (node (node (lf 1187975) (lf 123151745466392) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 1144037459110920244) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610379350171) (lf 7674728321559367811092) (lf 122610379350171) (lf 122610379350171)) (lf 3195173)) (node (node (lf 116558702747780) (lf 8855301932278463594524) (lf 116558702747780) (lf 116558702747780)) (node (lf 12013887643) (lf 981901273039814740) (lf 12013887643) (lf 12013887643)) (node (lf 15772442787) (lf 7305793448880598712356) (lf 15772442787) (lf 15772442787)) (lf 3285391)) (node (node (lf 12819112095) (lf 1080987063388209192) (lf 12819112095) (lf 12819112095)) (node (lf 116561454579844) (lf 7674539163777948139528) (lf 116561454579844) (lf 116561454579844)) (lf 69826438324303) (lf 981879282806915083))) (node (node (node (lf 1122439) (lf 5771690008) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 954863182198259764) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 8781415867995595816972) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 2214731789) (lf 1117024657037197336) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 954863182332723254) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 7305658333195195957270) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 2214797335) (lf 8486484144393913319452) (lf 2214797335) (lf 2214797335)) (node (lf 96114251527134608588390430) (lf 1117015860944044118) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007335) (lf 8191246172719034187814) (lf 15504007335) (lf 15504007335)) (lf 3424633)) (node (node (lf 106113677910173) (lf 1144008871808237612) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436383241) (lf 7231871349203642138632) (lf 5436383241) (lf 5436383241)) (lf 140203773452463) (lf 123154631229492)))) (node (node (node (node (lf 286739) (lf 1144019866924613643) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 954857684640301100) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104460) (lf 7674737322161552801800) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16174948529)) (node (node (lf 1269899) (lf 123151745187864) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 126450682921012) (lf 130303739076749) (lf 130303739076749)) (node (lf 712789) (lf 828747003763834900) (lf 712789) (lf 712789)) (lf 3244301)) (node (node (lf 1204243) (lf 9371720694350722990108) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 8634031095177303195712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144037465621479582) (lf 7453250302382673575962) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3195211)) (node (node (lf 15944730714125) (lf 1116987273641295912) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 5682227753418909384712) (lf 4362477601) (lf 4362477601)) (node (lf 1925227) (lf 999910180299456586) (lf 1925227) (lf 1925227)) (lf 123154362794008))) (node (node (node (lf 1597587) (lf 1053962166686400523) (lf 1597587) (lf 1597587)) (node (lf 94569074278532) (lf 981879282807259180) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 7674512144379207122956) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 774704907278172292) (lf 5771984920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449600047) (lf 136347495612468) (lf 7449600047) (lf 7449600047)) (node (lf 794649) (lf 828753600833699860) (lf 794649) (lf 794649)) (lf 3293463)) (node (node (lf 46731190542357) (lf 8264961085922410414108) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 9371981922920320254016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709957996704) (lf 7305766425083811184672) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 2214846491) (lf 5771984936) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8781316786604770230280) (lf 13624729795) (lf 13624729795)) (node (lf 16175177963) (lf 8191291228506517274698) (lf 16175177963) (lf 16175177963)) (lf 9328836648))) (node (node (node (lf 13221568645) (lf 85765396856856) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 8634112148975479734316) (lf 22542605918217) (lf 22542605918217)) (node (lf 123159329751184) (lf 828750301761896460) (lf 123159329751184) (lf 123159329751184)) (lf 2039929)) (node (node (lf 1302667) (lf 136347495612440) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 1144040757645852724) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066955) (lf 5903651740395191353366) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 981870486714155036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11946770586) (lf 1117009263874195540) (lf 11946770586) (lf 11946770586)) (node (lf 1941669) (lf 828759099599880230) (lf 1941669) (lf 1941669)) (lf 3408241)) (node (node (lf 14966579355) (lf 1117021358502264872) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 828750301493461000) (lf 113263053914246) (lf 113263053914246)) (lf 110621361578709332299202606) (lf 1053936877918584843))) (node (node (node (lf 1122313) (lf 864785690750451736) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 1035927976698888244) (lf 15771984035) (lf 15771984035)) (node (lf 5704818709) (lf 936849886958714892) (lf 5704818709) (lf 5704818709)) (lf 140203706269886)) (node (node (lf 3288473609) (lf 954848888546983964) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 9371900852629469298742) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 7305793441184017317910) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 1677893641) (lf 8486511165991677591580) (lf 1677893641) (lf 1677893641)) (node (lf 12953575583) (lf 1117019159478976598) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 882806693846089776) (lf 16577781959) (lf 16577781959)) (lf 3187075)) (node (node (lf 123705863938193) (lf 8043600165833586163756) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979623499) (lf 7231916385199915925512) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762365821102) (lf 136347495333899)))) (node (node (node (node (lf 1106053) (lf 131948912148491) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1035922479140929580) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 42334217805837) (lf 136347495333912) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 981901273039798324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120967255) (lf 6051252713483388846100) (lf 8120967255) (lf 8120967255)) (lf 3162383)) (node (node (lf 10134659219) (lf 954848888547082268) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 981890277923536960) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 7674701303260138422298) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 121506840682651) (lf 5100699688) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 5682263782215928414216) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 7674728344649111994430) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85765396856843))) (node (node (node (lf 872488965) (lf 1053965465221333003) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 1116987273641639980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 6051225687487578062860) (lf 14966972615) (lf 14966972615)) (lf 8523800663)) (node (node (lf 647185) (lf 136347495530520) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1053962166686400564) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 828759098391920660) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 83418980732527781374738436) (lf 9150404801462079504412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 9372062987713613070400) (lf 12886417590) (lf 12886417590)) (node (lf 1892579) (lf 828753601907441700) (lf 1892579) (lf 1892579)) (lf 3408231)) (node (node (lf 2080595991) (lf 1080980466318344232) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 6493929528659879837704) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 128651921014824))) (node (node (node (lf 11074183301) (lf 85767678558232) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 8855491092258906521644) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131956429430928) (lf 7674566187574735667212) (lf 131956429430928) (lf 131956429430928)) (lf 1941725)) (node (node (lf 1433735) (lf 1144034160575987736) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1117024657037197364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999920078253867210) (lf 7010483406417541988374) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375401)) (node (node (lf 86871553228934) (lf 8486457122796149047324) (lf 86871553228934) (lf 86871553228934)) (node (lf 532509) (lf 9150593983432754987092) (lf 532509) (lf 532509)) (node (lf 1892455) (lf 891813892429758502) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 1318945) (lf 864785690750517292) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 6493992579054663139336) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192090799) (lf 1144008871808172043))) (node (node (node (lf 79174032212100) (lf 1008900880973791256) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 105558217064500) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 7674755338759085572108) (lf 121510330671253) (lf 121510330671253)) (lf 3227907)) (node (node (lf 5436219409) (lf 1116978477548240924) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1144014369366655030) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 6051252716781923729434) (lf 69825364451415) (lf 69825364451415)) (lf 3408183)) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 9150621008329054142554) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 7305793455477668479024) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 1008894837821505680) (lf 9150404810258172526636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 882806691161735176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856716849) (lf 100061329932299)))) (node (node (node (node (lf 1597573) (lf 1144030862041055243) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1144008871808434220) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 6124985642184786214924) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 81000834017453136196747268) (lf 100061329932312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288719399) (lf 1080980466318344244) (lf 3288719399) (lf 3288719399)) (node (lf 8120885273) (lf 828750302298767380) (lf 8120885273) (lf 8120885273)) (lf 3293455)) (node (node (lf 10403111059) (lf 1035913683047710748) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 1144019866924793920) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223393) (lf 6493992592248802672672) (lf 6510223393) (lf 6510223393)) (lf 3424597)) (node (node (lf 121506840682645) (lf 131948911951912) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115221553312) (lf 6493920521460625080328) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407411962059) (lf 7674755369545411149892) (lf 131407411962059) (lf 131407411962059)) (lf 1053928081825431563))) (node (node (node (lf 1409392645) (lf 1053968763756265483) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427555) (lf 8855419034664868462636) (lf 127005338427555) (lf 127005338427555)) (node (lf 6510223437) (lf 7231817308207136849932) (lf 6510223437) (lf 6510223437)) (lf 7986667575)) (node (node (lf 647199) (lf 1080980466318344216) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1035951066443415604) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224209946) (lf 999900282278887444) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785)) (node (node (lf 954848892909928580) (lf 8043645193033766928412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 1053968763756265548) (lf 16644571321) (lf 16644571321)) (node (lf 15772475619) (lf 7453277329477995986980) (lf 15772475619) (lf 15772475619)) (lf 3391851)) (node (node (lf 6375596055) (lf 126450683002920) (lf 6375596055) (lf 6375596055)) (node (lf 5704818755) (lf 7674521149379438624776) (lf 5704818755) (lf 5704818755)) (lf 69826572574827) (lf 94561490010123))) (node (node (node (lf 73735) (lf 94560953106456) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 9372026947921477763116) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107619411) (lf 7010528436916257636364) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640414)) (node (node (lf 1695919) (lf 1144037459110920216) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 9150449851752004452406) (lf 132503030849709) (lf 132503030849709)) (node (lf 999919527894007962) (lf 6493992586751244533782) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)) (node (node (lf 18143619768341) (lf 981870486714236956) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1035947767908483158) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 1071957877524906022) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539315)) (node (node (lf 53330676293657) (lf 1008900880973856812) (lf 53330676293657) (lf 53330676293657)) (node (lf 663623) (lf 7453223270889304653832) (lf 663623) (lf 663623)) (lf 140203773485287) (lf 5771788299))) (node (node (node (lf 9664798854) (lf 1116987273641295896) (lf 9664798854) (lf 9664798854)) (node (lf 97318390292621) (lf 1008911876090232884) (lf 97318390292621) (lf 97318390292621)) (node (lf 990909030104334484) (lf 5903633724897170210836) (lf 990909030104334484) (lf 990909030104334484)) (lf 3547567)) (node (node (lf 14026940557) (lf 7822194192156302082076) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 9371954895824997842998) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 7010483408616565243930) (lf 123710025195727) (lf 123710025195727)) (lf 3277119)) (node (node (lf 120407060603027) (lf 94561490010152) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 8855473106447699329120) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 891820490707484740) (lf 131407143297191) (lf 131407143297191)) (lf 3506559)) (node (node (lf 1008911880453062800) (lf 864785692227010604) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053962173398212746) (lf 1071957875511640072) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1657386792661942320) (lf 105558217064459))))))
set_option maxRecDepth 524288 in
private def p25985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390e0e38e429c2702447094e1181223842700c0571c0137260368dc89bc304246f043fb81260fea057c08d015d02ae04680aa9b8701ac6e1424380d6090a1fec09307f910060498400849701ac125424780d6091a122c06b04890926035824884e30244138415b80d2056a0aec06902b9029e04680a6815b0234056415980d205620abc06902ad36f60478dbc830f023c0c343d380da0f4a1eac06d07a937be1d78dee9dc3013c0ff4db980d636e20f0c1e100e915162a280329cdb03bc7364edf81f602a604680a89dbb0a84079838d05ad3a1e0dc8063061a3a1a1e8c021005e0f4235cc0870d710f5e03683d68d7305e435c82649db716cc14a46e38ba619ba35cc6e30d711c0639787008e271c0c3894ed98d161ace3b786b29daf021407482790082026276ac11102be052a769c08f039e3b2236fc6df04c93b4615e85f280f3012403c469d809a3732061c69d018538a602480671c513b3e02681fe9d9b01346ef407f8192035403f4ecb821610ac0704ec982163b1e21680e09d8b398404e4ea582061aae033807e8103013c040469b80be030c02f869b0ec21aac752814a9d8716f44e94ec1811239c275fc6b50e093af6035857307a93aee3ac87369d4f0e9475342398472030a71ac2a51c693ae60858e4e9d6f1c14387c7710e1d393e04882b101c10ffe04983fe85cf0b9c07049cd8186393c0a644038126100a4e5c9cb139a170c4e94eb580d60acc0704eb3885a1452369c30d0da53ac61868e709d5f03341794ead806e0272755c6850dc11a8635080c29d5319741b44ea78b220fda752c30904851c760b2871c8d2f1a5c0614e379c6e08da3acc7730eb2186a751c60f05e53a8602b813c9d3f017c127803b00e93a7634286ee9d3705940768251053e1b4a72cc38d05b539060d680c901b619742e783670bea0e2417946d380be393439786d3046a003c0028e409c9b017c34486af1cb108e672682389d3319741b346ff8e8e1bfa74bc60f05dd3a5613982ea9d27394435b46e58e5e1b92748c06903a6055a747c6051bb5055608b81548e1b1c0c3864e619cc2030a746c05305063a2e108822e8d331a6406141e19ce60782724c20f1c913a26327833a9d0f04540a54e8588be13c425e475380d61d4a130c08904c11c7602f80ed036207840a58e510d851b8e3a386e28d2b1c7438186949d071b9439786929cd7023407e82891cd519ee33d871c9d030acc12146db8eaa1b6a3a9c2b30ea539fe31686509cfb1de4392c7730e491d9e3b487668d3f1a7c0614e2583e20e723bac7770eea389273dc0191c0939e621780e082ab01a40e881549c870e4c08081f48b93018c34e86d10186172411d46df8186390c36f46dd8ede1b7273bc04d1c0939d6033810500fd1b3e3b086ce9ce71b0c342c7610d0939b603182511cd901f6033804b00f939c603080c31c9e0542737c04b03fd39b601c80748d1b1dc43464e339c660b62735c053014d397604480630412397413186cd1cd31dc436f4e4d9c9a1b3a733c1f1073d39960318e5c9cc706bc0c680c30136398634b876f0d1519ee061867b0d41397e34d80c28e0f1d843834e5d841208da72dc3a509120f3272cc0750006052a72bc04d1bb901de02580769cab10a40704e539c9e030a378c6f1018539463b086aa9c9f1aac726c7610d351bc634e8df5029519e633c86f08d4f1dbc3534e4b80c200ec07681651c6301d40618e310d01392615f806b0632090a71ec7470d711b2e71e86ca9c8f06dc0a54e458ede1b2a35ac7710d69390e3b886988d5b1ab43a386d09c83052c03a8e3f8d4e38f63b786808d471dc43514e3b8cf21b4a71cc7790e7f1dcc39f41558636055271bc6d3018619e434f4e35841208d2719c0c30dd638c63b786969c5f01ac15f8753841e090a33ec67d0ea538b600f8031045d38ae0278dcc9c5303e403d4dc18c5a370237dc5d90cd519fe33f86fa9c4f086410d86289c4b18b43314e238c8a0cd432a4e218c72198a37ac7770de936ae2e083cb1b551d6e3ad861a8e3f1da438f4e1f8c8219aa391c7770e45387639187770ec5386e0f885309c33186c39387690eb5385e1a5834d060209c270ac2e905c20382709c21f057a09c2708c2b904e1383e32f85f908af1dd43bb874c889b113406684569c1b006c01783c69c170d2c1a78e098122084415d82709c0f0dc41a54e0389ce380a702c06700f9380e0fc81f7038e0e62700c11b0279375e1d78dd69bff024c21883af080537f608b813c9bf71b2c3b786ea9bf3033406e81f6879f01b41e74df78e1237d63a386ac9be70f446f8c5650ade18a210ac0d301b200ca109c213042a18a26f7c06d08620f3a6f6c6410a1501e6033810900f137ae21d80e09bd304742354de7839214326f2c1c503ed07fe0808ddc83f307fc06481f89bc7190432a4de18a4a10b422a4ddf80ce040c03d4ddd80ce01ea6edc107072e0bca6ecc2b70be1375e049843107f5375629386589ba7148432c4dd1839207dc29186589b97024c1d48dca8a1f01b41d383d08a17143c06e850a9b9f0724292842d0a213736033810500f1372e21483fa9b9310ac1e74dc787de165a6e2c3ef0981370e2bf8db89b83194433087631b7f1ddc3ba4dbd824e061a6ddc46308ca00ca6dcc2170572092a6dbc4f108be12ea6dac49b095a2c626d9c23304a9) (q (ReplayFast.packedGroup 6 0x1c7c40e84e310261c6441647cd9eb21e743e648239eb6208c3cec5b90cb11c9e2d986588e3f128441a8f6d09c213a43938813105a1e7438f83c108ba3d3c2384719887e210c3948719081d3e0e271846108f5130e27b84c29f03118423f4f7f830206a27b4cf691ef53df6135834e9ef716fc2cb4f778a7216927b8c1f107353da639e8714908713cc25f483f89ca060426c48078a7a14ec01947e988c2135a2cec83f0cb220fc2ce87290e321fa441a808b010a16e440987cd081e0d741aa843d0f3a386c403483f8fd220d4411c4e91ed11e1604580890b2d0b9e16f82e68b3b021c045883f08b21674260882c8b3b16743f48835104620fc30f86690ba6176c7b687850106022c042808908ce210c1fe84da9087187c33485db0bba19b426a81cd01c2112c1a2852d1e8e3182420c5dd01c107a60f781e901c120fe2ce87e9106a208c7b686591ee216dc41687cd09b20d740c0879c9047021c04584ef0a0220b4411845f0985167642087e9106a3db4045808501123dc441685011026210c26d84d70c3e19b433485bb0b3a20fc2cb8f758e8a1c6c7bb459d839a0b0c3f488350f0a020c04580850112178407086590b3a318407f8f470a59210e7ba881d0fd220d428088431ebf16c432c48439ebe10d42f682c30cda1904411849110853d7e33786590b723d7c3e64f7590823dd43158641108619443b2871710263de604580851eef11042074f758fd220d4280846109ae19b433482c3086a3dce2f6859b0cb13dc6043808b0982117c4114f6d810e022c27084e7105a3d2440e4f5585ca0e727a8c26b0b4d1fa63f487450e36022c0428f6f10251fa67aa883f1ea2022c04485970b761fa43354f559eda3d5432c4f5d84d60d223f4c7e906a63d727b6c087011602147b6879d09d6139440e882d10263d2439487191edf10fc2074f6d9eda0d5c4034f6d9ea20dc433585d310823db47b4cf690f393db6043808b09d6139440e882d10263d247b18f6b8e321ca27b4c35b0fd13d9e17286109eab3d5442085b71eb53d9615e8f61842209c27aacf511eaa3d827b1c08b010a3d4a7b0c08b011216e42d887cd107e165c2dd866b1ebf0d547aec371100d3d5604580850e8a1c6c7aa4f5b8f9a3d661ac87e89eaf1d9c3a04f5590263d4e221840e9ea3208c320849710853d3e09987e89e9b0dc43354f4b885a112c0704f4988ba1302385c0630e161c1c71d8e5f001608da7a3c08d01f603827a2c01b045d3d0e1d383ce9d773aec2af4f4180aa02a20fdc10903f53cfe0e481091d8d37de03084890ec237dc0a84f3d85420e341b14f3b8a7e169279cc2a1071a1a7c79bc70106c53cd627481aa9e670f8c1f48d769e630ad41c88ea29e5f13840c3801b01513cb602480a89e5713446de4f2982060202793c1bd061a052a792c3a71de93be62d88ef88af70bbc06f84508a8f071c0fe45458a8e15122bac5750af618a2791c65b0a293c8602880a89e3f13ac32c4f1d838e07d21d9c3b3076218a236fc089054e1b7a0d0c1a101513c6e1d683c69e3310ac1eb4f178bb619a278ac30502691b2e1018e9f0d9608d2751c10b1d453c4e1d38dc89e23006c6ee4f0f856e1814177460d8c1a1962786c0df089d3c2e6ea844e83f714940fd4f09870e3c1e17d834e86df0dbc0704f05856a07547644f0383aa37aa780c5d501c13bfe2d982969dfb00bc1e74ef388763bca6f5c2c31bd53bee21b83d49df314e42d54ef78d4a1a3a6cfcd9f0a1e369a739ce7303c53bd621b83ce9de7199c7724e8381e6064401f8e829de3102c04d4e8384ee3a0a776ceeb1dd93bbe215844e9ddb03ec2284eeb8c121962774c54f0cb10a3e14786589dcf12240a84ee5858617c276fc46f026d008e011822e9dab155c1eb4ecb8872143a762c309066d3ab61c983369d4f199c16183869d3703fc0554e8381323a0c1314e63821207da72ec1a10cb10eb61d683ab0c510a3e029828f0155396e03a8e3f1c8d39660258ddc9c97050c27581a69c830424227433180a2067476f432986521884198469b80d61a6a71bc4271c81380e0428ec49be7018c71b423980c608e22e4c2ad0b911dde0738e628ee701b46f947718362392a3b7c2a11cb11da60458ea68ec3107c72d475f89d6380a3aec1b11da901ee036807a8eb701b4765475583623a6a3a5c0851d591d261528e5c80eb017c03a4175810e05d211ac06304690276042809c813f021404f42638112098a0bbc08702ed05e604381788133021404c43f381160fca1e6c065079908ee031823a846f018c11b415180c205420a6c0610299053e030814e829701840a543f181160fc21fac08b07e9026e042809a8e8f110c2064265811209921fbc08b07ed01de03480768e731da43ad47338ed21ce237cc7690df11b663b486d88e2f1dcc38b46e98ee61ba200ac76100291b263b086c88d4b1d8435246978ede1a5a339c76f0ce51cae399872a8e431ccc390471b8e661c6a3a1c7550e851cee3aa873a8e331d5438c46778eee19da39ec7770e791cd63bb87348e071c0c3a547318e061cc2397c72f0e911b163a386c48ceb1dc433a46c78ee21b1a30dc75f0c351d5e3ae861a8cef1d5c30d40158cee005233ac675002919ce339801483c303b402f81e09dc706e415383629c6b018c71a4e47822a01847234ebd88563af2740c06b1d01) (ReplayFast.packedGroup 6 0x67e06a80c7033e07da849c021002e13a4273813ea12308345d684ef0a521e3a847c0ef04a20a7c34b89cd0d02000c03a5081890a1eb2664c4850f152eae0368bab07c633225d5c06d00ce2eac5d3507f87c60fac6c448218b6a41f228fc4ef00da01a40338bd10a3e2ef42428820841b41fc1f1820ca0df183c2284789841237ca106d07f00da01a41068ccb07d20fac6cd8cf30aa205a43c48d489ccb0a94732420da0fe1e3c106906f21011b2e12786caa11b0b141288d50a1030364063806d07d20fac6ce8da9210219da83fc20d00da019c83f908f181e0f948468c06a11f019c1ef83db211a30223bac7751cfd42368409060a1172fe41ef8bfaa0ff1e3c106906f20fd42261ed8bf0a0df031c06c906ea10f005c74d90858b6e196281ac24d2069420e2ef866aa0ff01b40338c1107b6302c83f9081804a005c23b83c6a0ff019c0368c1107be2eb460a507d81ae031c179507b830240c283cc36b1c4941de06c80c720eb18242285073804a005c1e35055861a3662665c06d00d641546b24cb987d63522106c20d00da019c5d38cb919930fac6644cb980da083466580d9018e32e4837c5210ced32e6379820d00ce01b45d3806b1966036406384550c1e32e412887b2841b0f8c1064bad81b2031c33bceeb08a108360338bad0f1e019c0348b9520de41cc5cc420b841a082c33b507382ce41c6243878aa0df14945d5c3df175541b638487071bea397c004814c8de7145c3c742578de61b6c12b5069a0d21962835c58d0a6e1552834c0d7018e182c2dc82ee8eef021c3bb506785561b4a832c3dd1b053bde0c88ef69a074194681818f18a541960c8818b1881418e353814aa0c3153432c505f80da01a466c816119454176316865e8f13093c3c44fb188c214325e1c3a507e12e5e0db8fb09723138c32c4b8f971e2e645c6818d172d2e3e5c78b91031e2f0a5c7c19103162e3a77bc09b1dee04da82dd05717f14166172839e997b0f2c65e505787c20f9c6bf4cdd890e33726a8c06d00d6019c5f48d399a72094c6a8505580da01ac03383df07d62fa2829c4a1091e2082828c58b05e5413e5cd816317654136128816f1951412e5db8163173d1e3e3c7849d095e20823c7c78f092a1e2a824c1671771327e64f816502d6320a64fcc9f02c23352823c23b0d5a0542822cbbf02be2eaa643c16502d6321a821c4eb078d41061b8839ca07f139432c503d85f60cca81dc0d9018e113a81cc251049e34ea81bc06d00ce2fe41278d409e7b06cc79e5035853e37ca819c6230c4e0882818c2fb069540be0e58156a05b080c815c2ad046d40a62758478809f013c7025027803e009401580311b7611f2812c21507ad408e21c83d6a04315cc7dc501f81ba03340fe501d8572085c1408e110b5e0bba80dc0cd0196199c2f9501987520fea80bc6490cd5405625b81789d5307041578ea8a02706dc08a8150a02301840df869ea01f0edc314500d89a6375a7ebc2a504751b9e0de81508597022c2c88209059637cc11b87490daa0b4438185cc85970b2c13186e71cd21c0c34c82d50b990b2e16682cb1fae1732805c629086a167c1db83fc83d307a47ff50098e861ca2803c15706654016035824500520382801c5d92003191c3344fff89d214b27fec64906e619b27fdc1c71f1918562798ffb0c2e18542c98e390cbd3fee27982f51fed3fe632b81a7034a01440554ff789e612ea7fac5bd0a6a164a7f9c055015d3fc65f28d5507ba355a7f7cd4d1ab216446af46fb8c8e1bea7f6c63d04663aea7f5c4410bf13fa6049808f09ca136a7f3c02904853f9621f83c11b053f8e6df86609fc3050c0d447218e421d5a7efc5b50cb1323e64f8c8f031a30927eec5bb0cd53f16046809105ca3f127edc65705293f46046808f1fa13f662e78fd78e5e1a7a7eacc97031a30727e9c4e103ed3f4627481f1034d3f3e1f785929f9b0fbc25d4fcb8126023c2718fca9c9702340138019011e392c0d14fcb88c213727e4c019005208ba7e3c5630c513f162db8294988b06440c58c449f87034406282ee9f830ae410b82449f7f38fc0a54fbd85663ee210ec21d043e18a27ddc089053a1a7a7dcc20f04893ade20e83a5079a3adc1fb4fb78216114a339c063040619ca7dac107072e0baa7d9c421074a156c1e64fb1822a27327d7c08b083e1a5a28fc51b0a3e30527d6c6350cc13eae0838fa9838e03827d3c107039203827d2c43907a93e8e307842b08a11dd63ba87629f433e34070808f069d3e7e203840518513e767ab85949f3717ec7ccc67d0ed539f60b48c16897b39f425e4f9787f616b27cac3370ca93e4e08480fb185d3e4601b840701353e3e02b814282eb06dc08a81749dbf011c76f4f8d81220aec0704f8b8222045460c49cd80c22732749c1b702ea3a4c0a64eab9d56098213bc2771f1308241304f8780b600ca2a0c5411f0b192c3144f6d819a032c33385ee9eb7072c08f815c8e3310c438c4e538362394c0a746138b2a0d7c12e834885eb1cac3bf87290e8616fc2c986130cbd0bb617a80cb05d93d661b582fb069120b6416839e9e9f1704422c4451c1d20d62218e0e905b3c14298482389ce19620a3c4e708f105060a3801b0281207615d83869027118423c47cd8b5e196238fc0ff08a51c661d783d68b3b167442280870116021441188350f9a))) (q (q (ReplayFast.packedGroup 6 0x512410c35b06ba27923dec4e708f51ede31d86310c6e2e2a3d9cc9f1772327c0b38bce8f63040c17947ad869e09f470547ab80ce03e46f5479384060aac11a478b81f23cb23c3c46109b11e0e075841b1c051d761d1840507e11d2e2b590228e3b085c70846f99a7209445d546f382021aaa36ec56d04911b4e21984d30a211b1e0cb8fd3030d1a4e08381f503fa0bac17985eb89d242122f4c5e901be17aa33dc26b052518662e086610ef61be4399830f0c32157a339c2b304890efe36386cc826f124c24c849f16ad02663558e05019a007c1e740698ab640aa00bc137002e0f8c034806700d62ed41ef83db177e2eec83b8099176e1e3c6e98bc1090615445d9824d0f590ef61ec8c14851f080c81a42898356061a13bc4d3030d07860d880f3139906861178554833f11ac3144137833e005c0b19070814f187c313833281330364063906e804706fc244814c802f1e2c0cf806900da005c6758161004641fc81d85251992362a00bc0230f16067c06c80c700da01a40538099002e33a41f58d79089e14942a88d7b175a420200bc0990046067c3c580390342058408881e1026e332c73686830d46031c012801701520f1c0c4828e83c306840b080a7007201b40f08ccb04a239b434186c70aa232e413b83eb18e509de10182790451078606c80c708a2162c2a88bad0f5a126c3de41a181de00e4036806b00d2339c12883eb02de33cc03a86890cf204dc61a806900da01ac673829f01b2031c22885f50aa20b6413c8ce0826f0364063801703423bb204cc0230f1601b404c80d9018e41d406c80c71e15029e05383971041035e2da85b905e1029e095839701ae376c7478ea301b201b40128017199602641dd83c71f0615442c2854907f632e42d2824f0f6e1eac3d883ef07d6367a04cc3eb07d2366a011c78b033e01b403581e11a5a349c0538d2b0046026414682891a42093c0638017015201b406c86590f5613a422787b3087e34ca04cc0c7002e02aa02ec6590c160bba011c06d00d23364088806b1a4e04ac82f803900ba009400b8c53010a039413b83bf0d1e026404d82730046348474f82030d0619d435183bd026e34c423683c6877f01b462980e500d23364088806b1a4e04ac82f86851ca23a7c7938d211a5e15447988d3107ce34ca13bc06d18a603940348cd9022201ac693812b20be00e406b80c71a060efc69781bd05560c3479386d30d5e093c3808d2106c60e24175827304fa09dc69443bf81ae031c0368391068a34a474a827780d601b46938209054a0394042805d04c21b843728685002a1a4c74f874b1a420ef42a88d30814f067c036806903c23364088806b1a4e04ac3c5905f1cda0a7c34086dd0d4e3c9c69783bf014e314c681834504ee34a2053c19f0f16078403683bf031204ac82f806b1a4e39b43448679053e094407780c7002e029c139835705ad0efe036806919b20444095905f00d6349c73686810d061a8c34680ef0072017409b846d20e634c41e083bf01363bdc6298d291d1a34843c1867283c31e2c03680690f2635440f0867b03620fac679467b8f16067c076803900da01ac034871d1aca33cc6bc82510de619ea38ec78b033e05ac076803900da01ac1f386f303c61b0c3428075175a1c7473685511ac11c7603685511aed0a3e236813683c335443c580ed033e00e4036812b018e01ac03487870de607846ab8ceb0f1e06c433d84e91e6a0a3c81b41e19ad61bcc3c583e70f0e35440cf816b01da01746a281b103c20e440f186c31ca23b143ae41e1833e1e2c6a88d6b07ce1e1c38e8d45022207841c480d7018e41f417585b70cb213a43c7471d80da01ac01280170e3a35826a2c06d00d2009400b8cef0e3b410c83441e182d600e403681b10e3a0784186824f1b2a15446a24d6b8f0e35443c9878b033e01b403580691b12359467981111ad60e241c890550e3935ae0368025002e41f430583e90cb2410c6cd47879aa21e2c0cf816b0f0d35463c9878b033e05ac07680c700da01ac0348017031206440c58d6b1aca33cc6398d190362029c1398d511cd609fc6a48d6d1d3e080c1528eaa9aa301a40368cf300d635946bc8d511cda094436986811b321b741a28f891ad935ae1f5878a9aa301b414f82ab054a35d41a28d6a8f2703640638793089d2eb6846806d1aa22eae1278d3c8f271e2c0cf8bad0f2605ac06c80c70f0e13a45d54bad8f16067c0b5812b1e6a2eb43c34023802e008a5d6c0d503120084036819f0f26340c0c384e117591e4e0c480c7002e02a23c5c19f0f261e2a661c19119853bde04482090ce9330e073809a8f17019c0368069177a058c3c5479380ce01b43c78793181e0f946618c069ce71a9435b4cc3a0c2009400b84e7078d1e4e06c80c70f2611425e8c03f01ce3bda3c9c19f00ce01b40348bbd0f1e330c5e8815f0936162c3c94cc380ce01b40348bbd0a4a12146084baba10e11425d3c3d9177d2e967cc85f890370c343aa467b82ca39cc03a409d84f2027228fc67b088d08361068bf907d235fa106c3e307b62fda0cfd091004a005c0cf84e909ce0f1c0108017028a01b4033820d174e0fa4661420d87c60f6c5d2419fa07642441068bab2126067c84a851f00da01a482983e907d6366c6798477090a206a84ad09300ce414c1f183df09060f6c40d84771811) (ReplayFast.packedGroup 6 0x2a04531899504660f046aa4959885214a2264c4c9207e10344e78959213a25e24acd09d06ae132481f840d139e2562264c40d207e273c264897d0946252216fc0cb01be0b7c1fe8295003e02a24e7c2e51dee0a4c14a80530152032c07f8e831ecd25f62518353124913261ab84a3099125e64a0897186a624724acc35b14fd13261ad8a84881b40fc84e840d2016426c49d8db709923a54251891c89930d6c26447b389461eca264c357094629fa206d09d207e162c2068659099225c44ac8a9c92e3162c4b88aa106b625724b8c58504ba0fb449d82e51dee0ff474683b7089e04241ce83410c5218ac32887650e7e166429a8a9b12a70d6c4ab440da07e10344a98971168625e409986590b0a13345c4835316620b9480a8ef7160236e41fe802f003e0ea44e7814504660f046584971881a254c84e903f06b6128c4b84953a13a2b4c2518ac0881b427481f83ed20561964264895306b6161481782e51dee0ff474683b7087a113c084839d06be0d04314862b081a1d943bc865112fa42844bb502f86b63a54817495386b6427c4a9494386a6250a74ac4a31d29427e2518950a05742741f6909f20560b9432c8ef709920ff474683b7087a16142278109073a0d7c1a086290c5610343b287790ca22b6c56690a18b861982206c7170782103284fd09d1522128c546509d89c21962815d03f094e40aa77bc4291ded426e1b886590cda133484cc6211c0d425e21483fca017190456886590cd20d04264900aa12b0df4849c6490cd9424617d8540875f0ebc21883fca11b061c78447458e8a19b2843c2fb06f60d22840c34f069207340c3507d810e02142ce8fc10ab630e283bc0931b7611e423d83a920eb04e4019507389ee12ea6dbd035205534ce0498033027a34ca591c0dd070d2c7608c813c95bf2c8c5968b27163a2b7c22e8db6a0d32b645638acf0b7a3fd483484450bf1414e0129052964b0d4c5924b3386a62cca838c35316612cde1a98b3696430d4c5904a8795ae2a1c56250698e7a1d3282fc63906c2198282ac02f003e050a829c0d9080519c61be86490ce1410e80484c09f472a5c7d18a9ca077247c1ab8a80a06f3eac3b3c7670ef538660e5811f030d36de6db82f90a6a3862747c3711d1d40d61ad902f86a62522815c92506ae2a124adc35b12b540561b5903092f70d6c4bd4ff786b625e27d1cfa315452a1e55d861515b5252e4a58a869fbb0d4c5874fd782e60d7c39c82f706953f4e39f874f0bf136b627b8dac9f5718d42e0865e9f472a7c30a8a989507042c1794945928a2a0a49fc35b127d36b61e58dac927f0d4c49f494b86b60d4c4a54b7f8b7e170c5bf4b4789e613d45a34f898b7e170c5654f7788ba3fda70ec45d1fee18b470e4f758c823c5a7abc5c31b813cbe27b8b649e5b36fc6b54f2b86ae2472793cb2509422c3a70ece1d0ca13c2e0e1839c9def10d43084ef185c60a62776c3cb0ab93b767bd85bf0e861df43304ec5958a129444b4a87924e0d5c5434eab845a15523b3c7671cfd3a9e2e08fac9d2f070c0704e9586b60d4c4a047b38f66123c4634e5380c2394a4acc35b12b13a4e7ab8f7a92773a4c1ad835312753a4e48b835714f12a0e490835715053a3e337866d0c8e2eb26d5c33b07352b46320866c95932b545688ac9155611146d54e8d8c220af4741c5850be525161a9835b128939b615e85ee8dbf06e436f4df7837e37da735c29d1d051eae312834a8d8f02343d5467b83861b1a04ec5b30cf50106020809c8c2b16fc30a4e2183764052709c0eb1de138460858fa29c170ad47d54deb822a3a4a6cfc4e91e5d35ee0858e968987117c2614d79854e09823b7c0f30edd1da620e87688ec301943b04d2d89ca34b2673c4e319cd314e10c8c528ebb10543ae46dd85661b72369c1cf0da509de0e78276998700fc6614d77856e3a3a6bac1c502ad35b608f902e9ad70d847104d5183aa3a9a0fdc1c903f535162d88f769a7f073c7954d398b42384a3ecc7d91a6202aa699c3a908fd34c600e801f1a5f09c406f83fc9a5b060426d4d2b830234a626c8627069d1f6606580cd04e200c41fe45978b2e34a43ec4bf388760af40704bdf97e62f7c1288d3e97e709341278bf29a530d642dc85b50fa1165e2cb87d899930d141ce459786b2165c38d47c186a60d643e0476d811620946db882e8e8b18841a4471b8b7216c43e7459799920d642cb85b90116021404487d71eea3dea2cbc35319920d6404580890b721f041b88d290e361db43a28d2b1fba165a38dc4ef010e022c38d872b1ec612fc3e485010f8d34ae31586410ca21f4a694c08b011219bc33685bb0c5619042cb87d30e821d9c3284d2183e23ffa673c1810f0d33861078242999316e46644ccb86b21f42664c3590f8532e617d832a8fb316d43f687d90b721efc16687a68fb31f642da87ec8fb332e466487d90b393326664873f0e9e16f42fd47d98fb2161c3f74cc98fb21fbc0458ff50fd7161c2ce47d999921f6466585bb0b621fac2df85bd0fe6167466cc6471e99332e04580890b2e32e62d887ea8fb31d043b38cb90ca218cc3ec4cc98fb616e41aa87be99731d0439f87670e9e39fc2fd87f30b76327e1b9901698e70acc1244c53862a091a61ac20f048d2f0607f80ac977f09d476e4bad886a0af42d185ec975708247eb4b8b80ae)) (q (ReplayFast.packedGroup 6 0x3b14699847f032619642db82711e4e385c78486211e2d244e4898ab71a632b145578499112d2ade5808401003e00c4829821f1c3a2c041ff8435085234c430d8ab69a632c0410f8d311b6b1004275803120a6007c83b4d3192262c22542d0a315092ade4899034924f0d6c4bb49139602087c6da83ff086a249c78b866f0c420dc420083ff1226279e2758fde92270ea41db802f01ba061c48985b7069e3ddc77b49279602100400f80311b6a414c10f8fdd1c3a0ffc06f8401006210d4214861b04e23d641db802f01ba37fc04983ed030e385c55b835f124e25044f0cd3113c1249e4f3835d124d3f765808401003e00c4829821f1c3a2c041ff8401005e3dd406e80df201e10041d483b707fe10d421485b70aaa09f43084f75960206842004f678e3a0d2255bcf270c42160c55b871d057e0d32793c34f06960aec1384db596021d5c6da4ec589ce34846994db59602414c10f835b080200c400f8db49c7319642db82709b6b36d470ec4eb20ed36d61a9849b12792d866ad825117f52cce06e8186966318941a44b0b90422492584c35b16612c0610f84e31fbd273e13482968f6716dc5c8431189c6118402d805708fd06862da81a0843f1ecc18889cf043e1ecc18883ff086a10a454e85b71ece3f72188c58b062125062e189411c723eb24a4c2fb0c8a18a2188c21f06221d5e2da902e8cff0d64515461b8b6e3d9a188c7b3043e2c044a49003212a2ccc5898b0d15ba14d417c863316120fb41ff84350cde0d7c583845f0eae186c395867f0976121418849498f66087c4a48b3316122c5458584f307da16144908b0c96670d4c5804b2d85f60d42590c303069125262da909b12912c063d98adf95422b5624d8a949243250471c90a68f67087c4908ad515be16d44a4865907fe100406e8f171dee00bc1db83a90c42155413e8b010f660d4c7934adf9242087c56f85b50cb20ffc20084e901ba3c5c77b802f076e0ea431081870f5a1552580c4e9030e0d3a22dc45b16c12b7e490821f07fe3dd456f49498b6a252256fc92115aa1ecc49090952006087c1f683ff1e2e18ac1a98db515bd1ece490821f0f663dd41ff47b392421ecc56ac21f06e219bc21a83fe8f6716d44909095043e0ffc20080dd1e2e3bdc017801f076e0ea432c86210aaa13b40ae83391d9a1eb40a181970f663b1248acad5122724544894ad586a60d6c58049218b6a248255bc2430b0524862c5821f165a248410f8b2107da2b5455b902b1c3a2ccc5c14e1d9c3a41c2815d02b156d41c61ac8a46956f28f41ac8ab695ab2b541ac8a5a96673874592c35914b12c8610f892107fe10a421a8f6707da2ccc8508b21164a2ccc8508e1d20e1428655b902b95a638745604b3396662b52490c58b12411cf6391873d2055248610f8921165b2cb484dcda50cb213a41ff840101be037421a8ef7005e0edc1d48f67201e3dde13e85549b4b10a41ff4a0b86a6282a490c21f12422cb60d0840096530d644814b27a14229fa490c21f21362ca449084a7164e087c1f683ff080210a421a83a90b0a36947bb84f30e561dfc85383531659429e2e186350cbd36965bb8b3b166f170c1e0843f1b452486594821f07fe100421a83a90b0a129c55d8ac51522248427983c11b492ca68538b3709462ca2853cadb09462b1a852c359147529361ac8a4c94170d6450550a386aa2792850c35513bd427e53e835513b9426e1728ef707fd2c9e1a98b2696530d4c594508d803e37724a4c1a11292100a817c3ff080210a421a8f670341403e0c3900ea057250455a8f77157d403e846834ca01730ac2448c309fcb27641ae8916843f16d410f4fe186e21d127abc28f183d3a5612e8f589d1b0bec7ac836b0c8a0cd438e832a9d070d744884d3186ba247a0c1c1830702136430f866c9a5f1cd43b14d2b8a6a170c7764cb985f6192c19744d589aa18a25c4c0db03e92d0e38e8cb895030af41a4492195b6170c5664909958e170c55f42df8c8219a210fc2df043e2424490909b207e2a02580c35911f9248681f909b122723e41aa891292130b7c10f835b2136245210fc21f14ee0b7c4848921144f281c48b49cf944e0d6454e492192120b7c490497d80a602ba490c35b12f9242610f8a7705be273c490890905be087c53b89cf124216142c58b0116630d644864b018cb213341a6835f06b2243c7ab890695030d641a988fc9243024c1f68927124206841fe80df0b0a247c2e189410e861df47d6835f1c2e133432c4a7789ca34aa531c3b5201d273e1ad82df139e162c41049cf86ba196427084a313bd0686018801f0341252606f80cd1291250629a85c30b2524561ab89408fb3245469887d9139d281e1ac88fe93af0d4c1ac89fc939f06047f0497d86ba276210fc2df122a087a484c359121125e61ac8a0692930bac77b494186ba275a48ac02d005e34ba10fcd31043e00c40d0c3b70752068210fc3fd042a087c10884c9878e1552206c05301510b7e2c582df207e103484d893a881b0b7c81f840d139e24ea16fd03f0992427484d897905be2524251894085bf103481f82df09921d141c0909d12f2426c84a80930cb20ce4266834f0c423c5c1fe802507520b9c070829501fe0d4c48e8fe5122925e6264840d21364254801903f05be0d5c32c8249099a0d3c3108f1707fa0ea41ad833914ee) (ReplayFast.packedGroup 6 0x27cc5078a4e9307260c1ac89e91436285c50f85bd0c7a21124c1cb45167e2d0457286391e9d24862c585871d1a08741ac89831a62284c2508a23145a0fbc4904a13887e296c51e8a5713e6293c2798a0f8c7240d24c1ca0f143227a450d8a131306285c22e82f90a6a16f47f649d7843a0bdc25089d6949b0b346d941fd830219fc272821d20d20bec0fe8948949316fc82f4a478e3a285618c8348903b20740d4c6270606137421983fd003e050c0d4481d869e20741a542f78cfe28543208a491eee40bc1b88a090302387c21d85bb043a162c2c385ed057a0d2417b8359148e28944f88987148a28ec11985350c7a117475d41fd88d23c9c00e81fc94930df47624a15949a19fc7bb858b1d1a161c1ac8a15148e29244c38a4513e22dfc11984410c6a14d42fc855f21671cd43a650b18b7a2e02817c371205d239e21983fc8fb3060427287d909b5129625288e69f3b084483b467f8cfe08747c4467f9f3a0874679867e835306940d480fb01553e762538f9ca15f110c2df85f8a157007401883c69f3b087425690aa9f0b14dc7c24cf3895233ca542cf9d0ca1282e5058a84a15b275c7f050ab86b22892854c3010691186631c8618a0eb0be4319830ea0d3189429e8f2683fb050c0fe4fe193b20d5453c4f8999ea2b142508aa099eb12b42538a9895d3129c5744cf391ba12844604ba5819e3f825abc6710691279e4f384a1095a04de4608137169d279e5ab84a713cd2d5e5a4849b16ad279e2478b66843b3f742758813043921c61ee8cf2843b279c2758ba510e23f7c10e8db1157a33d2698c64106e2282470f843b0a1a033c83a4cf5889a13ac5598aa7151a2b045618a6d111e0fbc0a4844119ea34c40ac813908fd36c61ff8dad886610d416f4d3188c61194200815919e92e9610e90a31a6129ee29a85bd0b2928064ed835514f5279e2758a0113cd2b662198512959316fc31c8e0e957b12bc24a888a93cf13ac4f3847895272e9455e84f11561279e4f384eb1fbe08742858463089a42a42c385e907a62b2456c84451b5a2af454983ef20d136b62df8db1174b13d42798aa495b32ab455c8ad915963e246d64a8788822e924f3c21d13ce428c54350a995662a9c5468ac1158e2b0c17ac3ef05e926564ca835512fd428e85190a5911e127c55350a38962428624b888aa1373c9c0d281a9003a07b405541fd83fa0d2c0e381a495a70ac407e82ee950f2b4c55d8a9107de2a1a815c34b069a02443384a3790fe126451b421d843a3f7627590609ecf023c048834c9c9710ec6f348719d1e05f44384ce78966126c46348719d1e3d9c0bd81568f1f0334286467186020c0c01943b98a7a088210ec4eb1026339c3388ded0f1e08744bc8e4b09d611fc09d813901a610cc21b821520560ee210ec8710ce2339c6f6821d1fba0dc47ca46718ce240a2817c34d06960244310902e8f97037c06682ee8ce3339c43887cb1fba0dc41a986711415339e2758ce708f1426684c8a08a0e70dc41cd4d8f86e236aa673c871043a187c5048f9519cd34e646583ef115d339e438861f1412282c438861f14121f2c1a98671892e12c445441fd834a06a407d81fc843b0bec1be86491d1e0d240bd867104e208746c790948ce30df417d834901be0af428686708f9713ac4388ce71a721f2c8395077856209c23e5c87106b23ddc3e58a4b06e2387c21d90750a19392e6f3850d1c9641d60e78fe0a0e734e443883591eee292c7e5c6411411339e2308fcb19ce060428384dd07fa00c479386211eee40be1b88e17069a401e15e866a9ecf0bec1be86491ece0cca7eec6270c3e0d2c0e78db58a1a10ec3354daf81be14326c7c4650c4e187c1be8e8f0692073c38e90069a730d64517c877093e28c2508c3491a7218a2504c3710cd921c62758871140311847e58ce7030213742198fe10a2527ee1d483fc90e3142c43849ef86b229724bcc3010a7a18a2440c3ef0c2921c64388fdd06b228e424c888090f712c446846138a6a170c3098fac90e321ec7ee84eb10e20d4c1ac8a3d140229047468fdf13de28bc51f8639142613d42df883490e321ec7ee8db509e6279c1ac897913f618541f78a11093221c24fdc4f314360fbc504497986b225e452b8a591d1a27cc31c8a190886161c81a8a4e90f736d47ee89e710f60d6424b8a2e90f70d4c1ac887b13f6363c30a83ef096221c26c7c35909e6286c1f78921205e3a246c74a09889a10fc6d749fb93f60fbc504487b86b212c443d507183da0e72817d0151eb2192c0bd817d0e3a40ba829c359147d40d62e08e0e9fbb29347ee90a4a05f0dac17d9006a05713ac311853d0a7641d423f4fdda0e2279c1ac8a49142a0fbc7ee4f9b9f3639fa807c5c10bf136d60498db508661b4c2888fe181b6075470b492189e618544908a509b6b339c6da4a098c2a0d4c5044fdd94620bd622f84f705ea12ea109c213045d3dde1ac835314053dd622f90729d8b191417d834906961c740bd817d200d3a3e17d837d0695387617d837d06911f6627287d914ed2d0e7ac836b168536861d4840096030d6451e49139d1e3f8210fcb0107fe10d42148f750c3616dc489821f0cb213ac4a24d339b4236a41ee8c1492f30d4c4bc4ab786b22912489c58b043e024c58090531226139c6d2852d07fe100406f80dd006200bc00f83b50752)))) (q (q (ReplayFast.packedGroup 6 0x12ac51250e19b823e6c1af90e0a1f71cec3be50c38b7e430c1ce82c51f353f4e7e98592a1f3016c85e4e558386023c0848e54a1ef389c12350f58ae6143a10ecc5307ae0874018831f048d3b1e082806703aa3b1a879c1010a6143c608981af02ed3b9e0df8ee6a1df168c73650ed8a72169a3c3c4e30f0d43ae1198560a1d314fc7a850e78dfe0d92872cf990ca1438e5f2855b17f143861628398a1bf3d441358b309ea316cc7a846c783aa1b1a020c0e9008117ee27285fa9027138c40950dd822e35d271bc2af1c6d1bc603086f09e7306cc79c506d80c241b2826c24f2099436e368868700ea001411b50d985c60b74070413f80b2383409f50d78c8219a41618ad08bcf191c2f3866a9cf3042473c50d58cd60af470b834d024a061a420c5db1081434e15b8fa6a1a307cc1ce4ef181463bc22f7c0db01ba17ba867c61f0c4204a2055c0f901551a0e35a86828afb15f4314447188ba11c23dbc1c70345132629e84c8894b1edc2524a4b895a267251bca37149543362da9006a197023c048834e899316d42644d7d9afa361432e8d86a17b024c85e50c989b610b428945fb82fe17ea863c51309b5431615882b70b4d260e0648982a1870d7c6e050c18b6a401c2da90b89c27010c7094f45805a3d1285fc2e520b20e741b5833aa17b0ea401950bb802e038285bc4010a760ea42aa44c9803a00c426450b58222053284dc2e50531423e19d905884c716441315087876a0fea574c4ad15d13dde0648f76a0d30afc1224ad995b2137282ec2c30be52e5e2448b96a07303f4784472989ca11a40bf87291d1b239c26e472989ca1ca426c83fd02fe085222dce8d08b62d52804c64b1dca18a259dcb3b17b240e469b4ce7895a339a7fcc32f1f43048c3144f09970a1842772c2fd1dc92e1606580cd0be504de7f6813696772e1459d4ee585fe00ca694c353156133ce160824485970ab41654b4780c6423a54ecb47153904de6798136970b094c1268be4952b128424a8a94827313ac6dd8033027211ea5bdc62706552d4e44684f711152a765a484f716a5234e54e88d309ee231a4ebc4a113ad2dde46b8b5d89e2234259dcd4f20722fb257cc11b023a18a23b3c1c90a251ca627284d68bf711a426c44a58c5e2dc21bcc2b705e5009629c85b304d6169c7fc802503021394694834d0586199c0ea8f08804b16cc80480250b1642e2012d0090a7216cc13585a70b5610d41fd83b507520de42aa802f004a00c43b38ff901260fb42dd8ee50bc6177c83490bd0486028c3108295058a3edc083865909d63e5419c8af9094a3e3c0d144a5a1761ca433e85fb170a12945ae4af9967627145ba8af916f62ddc22182331ab53b9680485390b6609ac2d385ab086a0fec01280930e4e3b942c390b69dcb17c477280cb21360d323b3c5b3200e42d22a0c76720b90de6012826b0b660bec70e90870a820d241bc8ee51f4218140518294a17b0d243328628a17705cc1a184bf09de1d1285cc659216f13ac4f350b58b6642d2834c5e301c20e0483450b58cb213ac858c64f13cd426e0bd819b01c20adc14a4ff98b6640fc13585390b6616ac2d384351ff2024c1fd802506de0d340bd80e105ba0a54838c19b0cb10dbe1b6836ea0d305ec1a650098b66401e27486589ff3028c171829499e333c42488cf1095622a2696c83f1a5a119c1fe4b4f969e12a467748b9894e12cc45c4fed894e126c5104b4d894e126c5a64cf189362c1a5a7cb4f093a2302677c48f119d2eee6788bbb07c233ba7f1c0cb01920e1a7f0c3a707a5262e1ac898a828700740a18f349ddb0ad41c34ed99db205d234ac5bd1dd9111e34a84469f470d644c64f77819a14527a7c38102f60d2a762c5030cdd363e0f88d8e9d1b117422f8b4e9c2f0dfc80383489b8b13ac23d4da3a012371225ec361097934c62c99009097d261e1ac8986974b06041a54b87893e237a5a2c4b1092e21d24c0c35306b22602520cb4514812dfe1ac8990968b0d6455d4b4186b229e259fd07101c12cde7f1874c964f01cc12d44bd8c6e117c27b84bd0cc52b96568881d0a192b267bb8b2695832dfc8588b86953b13cc27a88c4952f16f45674a55820206aa527c5350c7a16f42afc2330abd207670f843b15a11f66219850c8e7b3d2433fd0090b2519ee33d839c85ef19047ca421d87660f5a0fec67f0e7a0bdc10e81fd030240bc7f0467f8e7a07f4250873d05ee06048178b2683fb0604272821d0fb22e9433f81fd103919fe10e87d90cfe139432c8181174a144c06980df019a10cc70b8ff909ba0e4c30f865493070374227473d843a1cf417b867f130628b654c84a9111d260e69889829447048c0ac4a1981ba114a484c5fb0e9e24243a64a1788660ffa39ec73d0cfd284e16685fa941f0eec83549eb8b7e3e6a484c73f1b7e184a39ec2f7043a161c2c589eb09422a345608ab315862b1c1f7890908821cf43a685f893d72a2454b8a9d07de3e8a4f4c48f0952231a4ebc495095e22e24c1c4a11fc106a60c084e50fb206a4793909b124300740168142835313940c081a8908b16fc42242f78cfe275c74682f7043a162c2c3844d124213940c08659205e15342f487d909de260c1ac89e9141e110c4f58a1314aa0f042de8da2942716fc1e08da293d728b456489ea941f297c5148b3714a127a621f8a5b14ae) (q (ReplayFast.packedGroup 6 0x458e2a88c28a08f090c01681588e07155c3818c2f0572308404482b318460b0461980610536037c0658fbb0d2e1cbc35f90470b9e17d4228504781be036c32d865d1862144c28b852518360e340b381e48e070ae461080890566308c1608c3300c20a6c06f80db01ee106c2fb86a10d321c0c35a85cd0b9e164432d865d185a30c428a84b509a630647c58178801f06f4030830d1bf6397c73886cf001e08ea6fdc0090016411a16cc5f701ee0a6c15f82bb183e30848b19167183a39946fd82d8a0270a6c15982b5183e309c104830d04761ab480942cb88420b2a8cfcddd171946768c581e4a3371a7c38083091e7946660d881b32327305c1918c269f4304847d0518f81c6040c5c6810b185e041c60d918f183e032c8cc8c2b232609128ccc103232f2e34085919587c230ba8c9c031019a0f5a8c8c415082e30b438c8c2aa31f02240b281b1054a093c365877120ce0c2420c841b184a309c6188c33231b0e446a8518b82ca45ca8c4c48922e545460ea86670b46454428a518780ce040c070518581120a9c72f5183882e105420d8c2b230330b4619917f8ad61c6275cc29f054a308c75c8c20a2fb093c612831d183d3e1e1d68f86a2f701ac88c8075183a00d4107803d00660eb46145179984a45d618e8c16a23f06c40d78c171ada30627cfc04f1f3d3d5e77d85570ae63d5a84bc29b053a0a7c1518c21183e447c6194fe787b2013c614427584ea308236ece391f2508fe11f8219042e083c148829706921b74083839501ad1b7610b820f052e16cc32b8219069e0a44610823f0482155c018802d005201ac0d58187096a1b74617810b1d92425c7f38c31185a10bc0ae8c33182e16442448eb68dbb085c0168c1b04e630841208201082e03d436e8c33055245d236ec217041e0a4412086dca2ef0e44612517580ca02241308e690d3206c48b9c15d182d457e211915f18611a4e0e38692a2e30e5c612516f803607fa71cc3e107b22e347708c28975b0af421a85a3175a0ff41ff8031099a38e216cc275049a0b628b6c31d184945ae8859169863230922e5c3410cb6033415d827d0f5a0bc42c785e10bea172c619478981121e228b3c24d04a230745c69165a2c61a74617516387c239dc5c651618c0611428afc41d082e30b461780931d8d45762698dfea2b702240438c2122b30d1460c4e33853e018c6f9869f1c660804104872f04e630842e683450b1e0d0479351579bde30aa7e3cdef185933560d6815a991f156c1d08425079915a62b48fc6987b16e48354bcf987a323a47fcbcf02d2335247cc16902de05c463f487390e6455c47f813111f1455e096812f13b121ce439884d026621b2663cf9f198d33368ab8ccd081230ba8abc40b080a30b28aac165029d325e0448c969e2f140c78b5153884e1a5a0a2c0590289255e1a781cd0691247e42d89570262247a2d0c6250b420d3a67bc51119ee0382891c2450665431e0828e589fab13148914d0381a20314046809105e60a5233fc64f218112ee1f7867f097533de06980cf0126023c8634c97854e1bc2645cfd5191531266248cf7031e325a625c18f189532366818c8ca2a3144c27084dc9e0f02440478f069d7f06340f143078ec23afc710425784ae0c1a664ccc90529453e29c802f04d60c0c7a88ef9069e10d40c283faa29b02440498ef89d5716e41e28eaaa29709ac04e829701fa02a28a4c3470c51451e44e813310a145160c09014967f436459f514383e214aa85ac26b1eb1330e3468cc288a7145c2295043837a42d258ccaa706a62c624aec95d026224925bbc0ff0a61234e4698b7711bd371e32583329a6334c41f78dc70c2e410a698c3ef1a613fe629f85a68abf18f42af4a858a6a16f45424a118392070c84c432f868e34fc508432b86560cbc0e88ff902ad45061b883989a9309a41a74be197c20f8c6a4513f8bbe327a89ec4410c01434e21d90d29d3b44641298e9c815713842748186809301240554dfd88f201646fe513b80b211e226ac4d5069d44d6319865099fb16cc135834d0692189409282770b5530f689a8cfd187944e608c811d09b144de275847ea26b064461e4c398322062c61c4b7b8c3e2dea680c5e90bda10ec3364c9988560f52628c529021214aa61fcc3f031e062c6284c3f987e06446804c8d991a30aa627cc4f183d324e648818d19413236651818d1925313e646818d193130f6627818b187933f60c78cfca1cb43943004213809a084a7f3cfe701c1446601d9118a22f14ac298842d222e0e72824c171209144ce0b88167176d44c60b88167176544be12890daa25b0924122831f1c4d44ae016813c99d32edc1f18ce8a25304540a6512795f204f20bbc11502ed449608b8156a24710cc80c512189ce418288fc217223b15b4122511b896a061a74ece9d05ad33460d98cd0a233094c03a51178c1a44560858450a227032406e8450a223074c0ad510f8112021c61d415f82be3092886c92f11e608cc4b7510b842e0ae412150f7a1ee092409180db02b93c460ad815901923c4249ec00d002637ca454c8a903be077442b48a99152076c49e50ed8b6243b2884c4270ba1441e2db8292a20b138428084d8a207045c0ac5101858209224acc1d102b513fe27f895909ad43fe31184d909ba0edc47350fd88660fea512ca2510ee128c4394a258962) (ReplayFast.packedGroup 6 0xa6e008815a816b1d7461980b50ada02d414d802d04891d7605a829b005a090c1578c2722d202d2341c02d048515f67108c2c8aef30bc2b4cc2b07ef0f847f38b8c817715dc2be40b5816a0a6c087802f00360084013802d0022307c15682ab053e0a946198c271846308405d8e0b01c2461c60d8b8d0ce20d1460c83f704e21eb41738c1d1eda17b46188569024611a460b840302ca30b474f86831c410fde60f82a518420aac613834501760ab4619801107ee1c4e61886bd8cce4544234851487ef307c1528c21055a30cc2d18c2d0b1e0aac613834518320304087802f096e388435e871307ee0e943a58c2a8177307c1568c33086a30b421c8c2b074a10ec61880210f2630bc1528c21053e308c1558c27018202ec05c810f005e006c0138671068a306425b8e210d6e1af438983f70eba163c61487ad183a080c00a803b1e522e323c9c2ad186600442178eb8867b0b7c19e459f8b3e0ff23b8c1c119aa0c6c613476f8022055a35fc157182d1a9e01883d28d37106c2128421185e30ac61680930eb51a2632d8c1b03620c2407180c518460b04008806f02ca04346128319184e46941c683670dfa15b43428fb923611a1e0de868500c201fc8c28c210d02002434b82ab0542307c6118ea5171a3f042bf867987c230aa2e4c3e718520eb41f08c2b0ae60f4a22ac1bd00c201fc00080030076052c60e8e511f7a0f84615857f1866114e20d82af1cbd0c8661381bd182e335418b834884c70ac433c421d81163f1a033c2c300ce004408183911cf60bcc1c385db01c1079608586aa83a7308410082a904c5071e3798c1b01e6447c7ab8e771839053e71d8baa802346ec0088c2f029e30ac06e80f587ce087203fc0f101ea01fa0a7c011185e0f848dd40ef8846074c6154011a376004460f8063035a03bc61381c7039a07541908c1b183230c40768087029e30ac0e98c251e623c4c6118c29053e094401e8e3083a7109c20f918082a745fc616414f81de309c0e68c19010e071c60d80ed03aa30c40e88c171f160c840088c1f035a036c211848900462d1c5cb8df518460a943438c211d3e19e460e40ef8022307c0d680dd0192036c15580ef182e072c0e981c5183230c460d808701da46e40a78c230c1e054c22a86bf08a6079222ac011183e018c0d68faf0d2e30b42138423186645fc615415387123a8a0a7d1b901de305c0e28c1b01da072c60c808703a630c40088c1f035a03740648251071a053c0f2851708aa004460f82ab00c606b42fa86030ede30cc8a986ea829f46e40778c17038a306c07681cb1832021c0e98c310022307c1558063035a1afc362869721b6108c2ab8153185503be8dc8011183e0c340d680ef1d0e053c60c81cf090a30c2077c011183e0c3415581ad01ba036c3578df50e0238ec077824f04a230746118c251af6183c7518ddb04fa0e2460d8c2106ce03b404482091756196c2e485571bb230ca077c011183e0c340d680db20ce1e4c71a80ef183a3084611867984fa35ea190c1c703a2306c0b28c16843b3d0c6144153883e1c6461640d581e603bc03fcc1b0de62e32008c01101b6411c612401180fe0042038c5730489004660b8b8d2372004460d81c7184e072461881c31832036c0388245048644742ab83091866391c21382af0d5e1a6c380872f01de38da038cc1b038e070c10c821706a100465c6801101da05940388c33223a083c10b8c1d184200ec03a86810d121a9c33c80d5184e2efc77f40d5835a07348d38f8b029901c65c691b500e200ec8108c1c80e30594008877101da06b4038807500123efa038d1b900be00440d680ed0ee2396c7188c19055e0734613401180fe2e3403981ad01b62e340088fb91f82092460e91bd18420c24129917d186602241548c23182e30948b583191d4608746178c1b232203c40e18f8b0de100465c6805f035a032406d85570ada15cc2b88c33185610940088c1703a2072c0e981c5184e30646188c1b055e197404380ed07ba1a6434f8c291cd21cbc2e785f500e2090c8858201184235e413982cd05de308a038c0d5019e09048be832102a63e1c60e40118ada30cc2b98c2b084a2e348df8011186207540e48070a37f2e3406480db0486083c60e8253184630948b582f30b120ce28b5cb8d184a094c6118397072201c610e8c1a802330ac2448c330aae06b4184814f0d621c341e68071001a004437882af055245ac613511d81b644728decc1d04a63bfe77f8c22a37701fc5c651b99cfa05c40e28c1aa36f30ac2ab83d4a08f0c7482351b5884a10847e38c2a9c6f38dc61147718612442c61082a90112036c121820f183a007412480c91bba2e343b884250ae630aa10ecb8d01b6087418482490ae641b61f18c2a843b2e340768c2701ba408460e82531846309477f8c3320da30ac2b9821c9dff037406480db0c0a15b478785ed1f823bfa836c1ad055e109483684891862073c60c8f8b010e1bc2836d06d1ca602248b1c00d18420f342ab8fc0a0432e3406d902118560f748b151b38e023cf28d8d119183946be8858089184146b613e82ee8d37045404381ad01b61a6a8d5c309048546a6617919f87c2467a8d3c56d0062408c2438c2aa31f0aa4619829d184615b48c7516ba2d630828d2c2a1055e308c619810b085e3ad28d1d10b1841468601d803d183a))) (q (q (ReplayFast.packedGroup 6 0x2a0c8ca420b82fe0a6c615412982fe30ac21281e5183e156c0318173182e06dc0438061016a043c18482ff025211641fe869f0de239c411c8e3b0916459c11d820304161b5c59343fd82fe30ac0318c17021e0084013801101c601fc0708c2f085a10a46188df71859079601681e507fa03543398c2287fb05cc0f284f9005a0ff416544f982fe30ac0318c170042009c0168011082610942118417186630c461782c11cf23b2412580e105fe04140948b8d08d21a247bb41e5805a079415f8261a2d2090a0f2c06302e6433c016826100fe03546178c231d020acc0f28ea305fe0cb45c6839701da306a130c5570ace15b4130817f185630cc14dc42505350b2e0bf8c2b0537018c60b8087036e043c05a84871ce109860bf8c2b186610940318c17036e021c03080b5021e00bc01680110612099461180d50486442c34c869f01be308435a872f02f212d47cb8403185a164471085d11e4630c20bfc063182e00bc0bf81bf1dea30c20bfc063182e09840bf8c1f184a0c3461384f9171a0a6c16585570612018405a802f0036008401380110af215fc611875b072230bc1c3807f0cb6191c3388581049e30742b2856b0c5230cc0938c19010e1a7c39785d10b1e1eb22c0c02f004e018c60b8261061a309c05a82cb0aae0a6c27c8b8d0af20c240088c250afe308c1c8875b185e01fc1c380610f1230841a28c19010e37cc34f82030e5e30742e583ce8aff15fc21c8efc8aff02d406a829b0596155c27c8b8d04a21e246108063182e09841868c27186615fc719808722b115fe619802f0bee37246174579856a0aec6118c2101aa09443c4417f84c20c240168e812216090c6118c21057e03540bf8c2689f3006c70243d19c0a2e321b4cc271f1a30821a8c063182e008401380111e0a042c6138eb5061a307a192c34518410b2e01783d284c33bf421b8c3100c6305c20981bf085630bc03f810f016a10c4616808b090a39c20ddc6ad175505fe0448063182e02d40878027005a00440de817f184606ec60f82b304c23ad48c38107171a306c0b282650de21a6c619857f04890996159802d235509860bf8c230376307c1598063182e06f40448061016a00b42098437086210e4061869f186230b461986ff0e5e1644754865d061217442ab824a8377018c60b81bd0112018405a830d0376104c21b8439018630c461986ff1d5106ee0318c17061a08240bf8c23037a022403080b5005e0c9437086fd1cbe09941b4858f0cb6171c61982b70ad617ca0bfc063182e06f40448061016a00bc1658c19037630b41308c1f061a0d4419286fd1cbe0d8c1b48f3d082a107c1c4865b183630bc61881fb02fe373a1a8c413086e10e47dd8c3106a230ca130c2cb1832049c0928063182e06f4030802d0af2098406f8413086e10e41258fbb186230cc18483518e023aa2130c2cb18320494093857907a106ee1658c19024e0494017843104c206ec60f426188620b2c60c8063182e06f40448061016a043c0178209061a0c9437086fd1cbe0994130836306d2163c164915d1c6a30c436884f91bea1b9a192c6cf1daa2eaa165c063182e06f4030810f005e0c940bc84b50b3e160460f8209059630b46ff858f0dbe1d2c1a842cb821e018c60b81bd064a05e42cf8581183e018401783d70aae0b2c2b58c328b3f10dc2188c31096e30b22c0c57307a115d673883fd8612091a1a8cc330842375c616432580c6305c0de808900c202d471e80c30537104c77e407b8d761c0437286b70d9e08241868d79046a0b24771406380c601ec61982bd023e0b0c14d407b80c601ec611811f056a0ac414dc12106a106ee2bc83d680f701ec60f8c25063a0a6a03dc0630196006c0dd825122ce2e3403d8c2a851f03542ad828f22ca30720ddc02f0d0603540dd811f1832021c05a806301be00bc00883cf1856156c11c830902b506ee03180df023e30640918121005e06bc60d86f3171a1dcc8364063805e335403183cf1855018e0318c331cf6009c010801119aa0384071875d184e160460f811f183202d42ad84250375018e08f812302420ff403185a10c510b6e3668e6904c9018e0318cd50aea17c42fa8011023e04843ae8c2707fa19946168e7b004e008407080e3183202d40878325069e0e1c1c48e1518460b6c37686b51c421c4a2bac11f0242048c1fe8665185a155c2ba859f185519962d1834e87fb018c66a875d184e048c090802f20ba155c2ba8c2b0b3e0ff4616459f9cf6009c010801119aa0384071875d184e160460f811f183202d420e81bb837606bc36e8c1a8377021c11c830912b1018e01380210022335407080e30eba309c2c08c1f00c6047c60c80870246048405a810f005e19943338629186206ec2cf8c2d083e391a73dccd5024604840178e7b0ee630aa73dc0270042004466a80e10b02307c8b38c23230e465a6bdd195171933566bd8cd49c8f030c71e8e209af701fc617842b185635ec71bc3e3171935ee03f8c2f0de6306c07981e5184533563ae8c271af6309418d8cd49af7006c6bd8431085230ac61780cd233d35ee08f8c19010e02d42098581183e018c0618e3d019a043c00d8c2d1c4230c421b842d235230aa5dfc021004e0044071807f01c210bc617475d823e0d7c090834a8d07106c2128c2f1b9230aa2c0d16d0d0515e62bc85810c51) (ReplayFast.packedGroup 6 0x145c7a5919d1de61b142ab912e8027199c2098512801f0b041618c1f1036309a006c02f02fe30ac0098c19001a104c211841d00f630c2006c0131832018c60b80b5021e00840138011001a30c40a4800f00ce30cc094843b01c201a46178f931da6041460d8c23171a05940f0407b80f630b2034c17f1856006c1f083d080cf0034618800f002630640bf8c2b003600840338c231da630bc1f08ddf1719019e0bf8c2b024a307c2ad800d1862003c033814900c6305c05a8021004e459c03481b118361bcc79f8d7a801f05240928c1f02fe30ac0318c17016a057c05981791866156c0078c27056a0aec6118c2122ce0b647328c2f0daa1c347d98c8f185a372c61440b381be05240928c1f001a30c40bf8c2b00c6305c08780b300fe03546178c2306a20adc158815118663084357855b029d05e60a48125183e018c60b80b5021e0b0c15e8c27184206f41868ec082bf05240928c1f001a30c40098c1900c6305c05a810f09a630b4045815f02f230cc1618c27037a3ac20bcc15f002630640068c3109a630b425a8149024a307c0bf8c2b00c6305c05a855b001e3adc6138591057630820afc0df029200346188063182e043c059807f01aa30bc6118351056e0ac40a88c3318421aa4387815e829305fc6158063090e305a092c14900c6305c09282b31846035415f8c27037a1c0a0afc013183205fc61584b509a61da4616414980c6305c0bf8c2b090e04941598c2301aa018c60b82bf184e06f415c8c21011202d4087802d0ae904960098c19024e00bc00d8021004e00b412182450ace402203dc4d307f5019e01080270022038c03f80e1085a30ba006c02d00ce307c00682bf2356019c60f800d057e018c60b81bf02fe30ac2448013183202d4087807b1ce20224192407b805a0492006c067183e00b4613807b001a035461182b3024b0ff42ab8244801b309c0a4817f1856043c0318c1700f63b9c358870d1ca2019c60f81bf0912004c60c812500c202d40168e71230a003461083cd0572155c094824b18660cb4324865d105505260bf8c2b021e018c60b807b1dce1ac43868e5100ce307c0df848900c202d40a48e71230a458a0a4c0131832049c06a8c23056644b42ab83fc80f7019c60f8265184603541848063182e06fc01682470e06090a033c063182e019c186815f184d019e03d8c2302fe30ac0338c330ab605240318c17037e122405a810f07fa37ec738415f80f6308c0bf8c2b00ce30cc2ad814909de00441848c2507220cf41c3414982fe30ac0318c17021e0ac415a8c21184e0c340dd8ee680cf01ec6118063182e06fc0bf8c2b0912004c60c80b5021e004415b8bbf025239c4033830d1836309c1ca810702fa07d2094c013183200bc094406780f6308c15b8bbf00c6305c0df817f1856122405a810f139a39c40b2815f06120c345c68067184d01ee00d83d101aa018c60b81bf02fe30ac2448013183202d4017825100d2156c619807b025302240458c21185a10d42d18185080501ee0318c17016a06fc0bf8c2b0912043c73e89cc80d31c2c49e83cc802705fc6158063182e018405a8087036e079460f829b1846052406a855700d230c424484230d421c341e68013074237cc6148251009e2e32034c129184e009c010828f00d230cc0b9817f185600bc00d866700f6107420b8c2d185e180c877820a80f701a46198129184e199c013829b184601ec010801101aa0a3c0708063182e06dc0438061016a043c34c86b502f212d47bb41298536308c0f28c1f00c6305c1868128853701a461981e5183e018c60b81b7010e05fc61580b5021e00840138011056e2efc14780e1230e041c0858b8d183630bc0b28417184a2e5c3788c3106120c348c68c26851f01a4619817f051e30aa0a4c069186605fc6158149051f10bc11dc3f7185d05260b9802f00360084013820b02fe30ac0318c17002205cc0348c33184601ec0a481e5183e0c34613828f18621224013802101c203540db80b5010e018411d86a10e621a6435a810f005e0a6c32d84fd096a12dc61685a308050a6e5c285a30af90a3e013802101c200bc00d901b0ce21af41a7423b80c6305c0f28c1f02920c346138c2300f601a4619817302fe30ac017801b0042009c0088413084610740708c31185a406c2d1820b8ce20d3a0a4cc2300f6079460f817f1856018c60b8021004e00440948c270292104c20b915f01c23e4c5c687551835052661180d5059504a603d80d503ca307c165817f1856018c60b8021004e0044209841701c230bc0828f93171a206c60d407b81aa01a461981e5183e018c60b81b702fe30ac05a810f005e004406f82c3057a309c610830d00f60b2c0bc8423083a12d46188c2d0806178c28a406983ca307c0318c17036e021c0bf8c2b016a156c21280690252308c06a828f04162e341868579184d04a6034817f1856079460f855b00c6305c1588c21090e404a034c17f1856079460f855b00c6305c0878021004e004403480e300fe0384617842d085230c41838c2c80d305fc615842503ca307c2ad8063182e06dc0438061016a1a7c3508e3b0e1a082c0948c2322ce0a3c0348b8d002600141e681491c6104a60318c1703ca307c1058c25061a309c0bf8c2b084a06dc05a808700c21a7c39781290ab600441c883870cb6173c2fa87b1171a)) (q (ReplayFast.packedGroup 6 0x59406c40b78026033405b40d9829638fc88c40d7802605245c680d71846042c1f38c2e81af0354004830900c6305c0de801302922e340bf8f93183605940a591b30d5d035618480b301a7004c0718149171a017c6178f930216306c79c8c22816f1b7487a8c2a8167052405f8b8c80d30c240318c17184e06f400980e302922e3403490670d96094460e806d184501fe1f085570a1e30aa036c013021603b2034c063182e004c0668149171a059460d8f9307ce019e6148f430cf1004e0348c2b0026019c21b81291861019e0368c2f005701a4615814901ea2e32009c06d185e05245c680d700d230ac1d3806918560f3c0368c2f00fe01a46158149171a004c0158c1f04a2035421c8431186630b42fb808b07a6155c0338e33184d01b605980691856036405b8c2d186601a4615842b002201b407080d31f1a30842c8802b183e0824009829f02922e3412882db1cc9038605b8c2d011601a4615842b00fe01b4009802b183e0a7c0a48b8d04a2035400880e10f12019c1b440e180d230ac06cc5571931019e03f80130056307c14f8149171a094406a800d0022019c11c40d3984e10ac00881c1036630c460d8efb1bc2149437d8512816f01a48ab407fa36a30cc0348c2b00d715ac7d2405b816630ca015c149171a016c617867900b630bc01580df02922e3487a80d680b701a475e8c2a805700ac0348c2a8057016c617806b002210ac070802b0ae63c6202dc05b0ad1004e611801300fe307c159805b8ae6016a03fc149171a01fc1278c1d01a60364617407f81a630bc03f8c23002601b405b8011184a053c72780ef082610dc2188439183a30c46168c330406022c81682ad1c76057c6f9414f984a034c617807f1846004c03680b702922e3402f8011184202241528e650d9e38ec0a8814f01c2104c21b869f1862057e3b89011182d053e61080930f6a053c61641519842022403f8149171a017c15b82b51866309c1908452829f15942b585ad186616443dd40ef81a603b66178149171a03662a880d787ce30a2069cc231c22004e009906f0aed01a60a48e3680cf0c24186917280bb0ac48d640139856037c009805d1d4608ea02ec0b700ba307c11d8149171a45c460d80ed0826037c06c80d300be00340088ec908521e4c6188c2d036a022c72f87070ec21afa02ec05d05ca195c1fb8c2f00ce442c3a9829680cf0034008844d0156405202ec0df05de05245c6860f2329004e61580df00ce017406f8149171a004432c860b01ae0a041458c21183a093c60f8c251bb60e4460d8c27002631cc11f8e8080cf30ac0a48b8d232a02dc20980df01b2034c0a48b8d002202cc3078ec9085230cc1778c31185a46841398067183e01a460e8263184216443a44069a05a0efc0a74067874a3a8c0a48b8d02a20f3438287091cd237d437f815f061203bc0348c1722aa019a0afce812216074a034c0ef00d20c8c1578c2682a300340088150829f09cc1018228816f053c60f815f02f230cc2ad8c2b016e06ea0e3d18b183502de0af81791866053c60f855b1856155c0a48b8d07ce02da0bcc60506f1057e0a78c1f0aae05e4302860f05c230cc61782ad0ab630ac03f80110d360e240a48b8d00be057c38c8437185a30c40459177184e19740e090e7018505e60a78c1f0aae05e478782ef1866037c2ad8c2b0a1e30a40bf81bb9c2230ba0bfc14907ce2e320bcc14f183e0b740bc8c2f02922e3433c85570b1a053c60f8179185e004438c815f086e05fc21c8c3282ff30c46168415011601fc1c48149171a017c2dd82ad1a8a0b7c8bb8c270cba070434f870106ce08cc76189d082bf01b40af80e082f3155c00880b31866156c615842b0eb6057e01583d6829f155c1598fbd1f82053c617860f05de16e414b414f8aae053c2b44151984a12248ba9188829f0acc02d4149829230cc0a78c2b0e96007c702414f9cea3f9c6174149829e39d40a48c2e829f087473a8c2f08363a94611814f038e30c20a7ce75185e01fc20d8063182e01847528c23212e1bcc60d81b10bee147428f8fc71cea3e7c61741499fce30aa094c1bf00c6305a077c1bf0382464a05bcfe11851016e35380708027309402d8c2305660a9c0448129233203b4184806b00220c7405b8c17185e004c7298c971f16023c769875b2015004e08582b30022104c34d8eb5002630ca02dc2a704ba02248cc80ed00d6017c00682c50292094c60e919b041e104c0778c2900b642f487a8c2d083a30aa077c3dd01de30ac61885731df505266119169184e05240478b2c829304a48cc830901aa003417d8f3d0dfa1c043428e4d22f60c9c60b412982ca45e2092cc73021630bc05fcc25016f0c7c18a85c8816b14e42aa40b3816a041405940b5885e4582059cb8d085e0fa41f18c29185615ac287407b874e1d2a034c3090c1e0c8c5418c2707123a62033d1711835018e006876e80430acc130400f802e004c008800f056e3b22009c00d005200640158093185a1074615856b2049003e60d8b8d1846003c209801101c2004c60f802100c61a240338f4b0ada17c2033c4130022144a031cc27071a2e340078165016e03046708c1d0ada3a746dc82748043306c5c68013183e104c008800f0cce144c0088f4b0ada3bca009c00f02ca02dc05f80c1001a00443aa881b0612309c6a883890026) (ReplayFast.packedGroup 6 0x34a23fc4e109fd0f4601683d088b310745e1445784fe2b4a006c10b00191156172910688a710a438f4431831643c21dfc64f077d108e2db909a882f138c3f4412583260492201c085221d0ff607f8f4087ef0dfc86a43d180361ca21dfc62d09490ede1308b4e830714240c143a1874e0ec423f438781f63d02059c4d301650de60738ebe86d30acc7d34367827a050402c881286a306dc894434f838219747ec433d867a0f8c1ef83db18110cf619e83e907ca303a19ecd9b07d6301a196d05b1b110c9e2738528864b0afc124432389ca1e72190c5b71e3d0c7e313861f1412134470343078bb2327a178c5c104c501d60e480748443090411042eb80fa013c24042dd8c7e0f2c87542db82b635b480a42d989d220b47b842cb9c320d2a15cc4e91c350ab633084570bf90aae449849d15550a9e2749142854b16e4803429f885e004214dc4e71fbd0a3e62884510a510a2e6dc834884eb2d4425588d084cb16ac2d282bd0be1098e59b85f884c3126c45c424393ae27a411fc8bb093a2d2211dcf45171508e612482bf069108de1378220846b0dc42ef8e1e843b16c40fe41659a4a33940b28be484330fbc6d1859284170d4c436420986e206ee0dd8a08816b16c405a42038ea21ccc2af41e5830214520f1c1b103c507860b68ede83a715b488041c78c8e140c2f2866883770e6c1cc90d30cd506961d983ce82ff032c5c44179923e05e40978133112105e645e812d1535057e323866c82a710a41fd4151883e146c27d414f834e01440d2414b84d6453c012908082933b4482e8348825304640c341258232070c0c3411f87660f4a07ac0df056e0ac47cb40ef81de03d45e6824f1a4503d6129824d179503be68f8bc904a23472076c5b304d60a5a070c4430bf10366055865881af0edc20040d58ba619aa069d0151eb20dac08f8fc10665031e2eb8f00818300bc00f813c817f01840328c84817b07dc0838398816f2d7c27a8b728167073c3ec407f80fe320c0b78bb880ff05a40b18ba080eb37e4289406d99e6169a034c3cb0ac1019e172839880c735b4196405b8b6e114201ed04911fd00ee2dc8554805713ac3ce402193e20d6453640138b6609ac2d5401185863ea2007c1cd0f6d003615b860705e100262f485f1086a16aa002c003221609fc15980fd203a0bac80a907101fa09fc056400380120c240068c1f00c6305c0018013000a1d4c60e918f234500160a480050006003c00940098292001400180130012003e611810d0546016a004c00d183e000c0318c170026003c61380091842463c60e820f004100260078c27001a307c0048063182e05245c680051836059400980e3042e0d1460c8e5b006a00ec60e827d045d003e009810b185e003460f800900c6305c0a48b8d000a306c0b28003018202f407182af08aa30cc03a86810d0e418a006cc2500c6305c0a48b8d000a306c0b2801301c6003460e803b00060aac613829f18460e441528c2100120cdc1848e5b22b1003600182ab184e0a7c6118391054a3084156800d186500260018149171a002460f829f055a0aac152824f184630cc6138c21183a30941c8800d8c0a09f417640098006004c0628149171a00440068c27054246946118c2f017e01a2002c013020e308c00286dd1855001600182a1184e0a7461082a318660a7c60f91691b85000e0098003000a460c7c94005800605240078013021a0014616800922ad00160318c170292108420f8004801f000c0048c2b0026032c008810b0d3630bc619841502a500260318c170026052420b8425084630bc7c980059866003c61840038012001460f8003001b45a400980cb02922e341248e2f183a094c611810b0ae619e46174003800a307c0048063182e05245c6800302ca309460d83191d59000e0068009000a307c8ad8063182e004c0718149171a017c718800300761bc460e8309016d00160318149171a39f4004915b000a00360098063182e06c460d8f93037e30c40a48b8d07ce30a471c8f25185500160158c23001a018c60b801301c603340a48b8d00be397c7188b470d9e001411b83cb236d00ae006800922b6018c60b8013020e306c0d8810b185e038c0668149171a017c718803d00cd00360098149171a0944611810b185e004c066802a8013018c60b801301c605245c68c27001a308c0838c1b02ca002460f830d0d9601b460e4009801a308c004806982922e340098125021630bc74082190ae21722006c00902922e34006825304a2035460e820f183d003600980e302922e3402f8063182e309c0de80690d2e1a0400480cd016630a40068c1f061a08e403f80d2801b00240a48b8d001a00ec60e80b7841e004c0658242801b00240318c17184e06f40a48b8d00be004c07180690d2e1a040598c29001a0044718918b016e306a059c149171a00f405940698012309c0318c170026032c063800d0112022c000800b184230b40348c1d042243e461480d501661a0472280d719c2307a06bc30d0469035600980cb02922e341288243183d02ce00980e302922e34006801107ce01d47c981c680d300240318c17184e05245c6825300d2307c18687a880d346bc004c063182e309c0de801301c6031c0a48b8d001a0c240348c1f01aa02240458009184230b410b80d7185243e460e80b3185e3e4c0858c1b1846))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1a501c4b31406082c593485990b2125c42b4ad3893622ba501c4b315a6280a4b8c35712e12b4e56984b3054a0d4c850888e95a700ac6784a0395a62b520edc1db1405082e1aa820a964f21bc1ac8884962f0b2451a4af5859a27fa569c35315a529563558e2900fa2952576c01d1c092b56429835b11092b4e1ab884e955711143314aa78dfa09a48194aa5876211e2365cfe90d9516062728f7e87570eac2c043d1805e0f422e8c0870ba12a8602f8e3087ef161461e41b581b60fda0a8c1b502a12a4e2d9914a8ed341f420146959ece1da231dc63b0d2926567f6835519e113f630f84fc919712cc24d88ca917f129c25988be930326044ca4a8582b2440c23287bc82bf0dc40af4a0786b6281a4bfc35b150a23ea1b3c11906cd24d61ad8934928740ec1ad89428e3b16dc38e845491d7313c61c8c4b19f1229e09888a6816f02dc2798f2e91d311747e64427884e23a41ac88ea884f0d6c1ae897e869f109c1a74a8586b23a0a541c71d052529de07d8294937b139c3ce452d9eee14b2491c0ff0819196e32d89bd06ba248a52fc133000528660f881fc93d3036c6d749e39ada40f24ebc6dd0a5d27468768ef90bc20fea159cfc105651d863b090d0939b0bec78d45dd8c9220b433582c106650e0e1c185dd202d25661e18958937b0d6432d49b585f6184a4aec0db01920bba159c2b3048923364cf835b11e9105620a88cc92b314dc1e2890a8bfb17f4298406d9f8201b22eac5d520310ace159829291ff23fc58b47b591ce087a38ec40d05290e163248e1d0e3a2102086c649070a1ed2057c0af021924f617d836b202a3d6438e8d6d1b8d247e230862892171bf43c448ff86a62a92466c9b3092e26d2461c37b069522ee4d18353135922e66b6834a80c70bec03148a5a27611ea449c6570a61124656a84910956222a13ac2750922127c461487b912621ec5b44893892e2e1a444cffd0876327a165c2cb0665018e031834a907f0bec41f834a90830bec747837d107f35b4199479388761e4a16cc1f11fa20b6415346b78d6e1dd22c1c5831e750c8617d85b706420d241a58b911f823864199432f86e219247fe832f193d02ce2e985af01aa1b8c310861d01660d2a197c32f1eb11ac619084eb0d6120b6680866a90371bf423d48078cae0a623f4d13906cd1f660e2815a8dbb033406e81f483db05ec3b041e783da079c6f380170db91eee3dd87d9080e101463547d99b02102c63647bb98de36342048d828f6f14142f6866e8f6b141433647b18cda392c33547ad85f60df47a78ba515c90a7e320829f05bd1d6e14982970e0703f417944fd8c46189c27e41e99c523cd2067c0cf01b607a2174c2e90e061d6c76247a986e236d450446cf8a021b3a2b3c0fd0159005e00b85668c7f005c31f459f802e167a251c0170945082600b8208853f005c14f4369802e0da216cc01705b106ee00b81ba818f005c0634011802e00423c9c017167d1e2600b90088ee3005c403476f802e33da3b4c01716ad1d8600b90d88ebb005c72a475b802e21023aac01721a50dbe00b836e8273005c09c4753802e3b92338c0170ce11d2600b902a8e63005c7fd4729802e3e9a38fc0171f191c4e00b8e0a85cf005c173470d802e3d1a385c0171e051c1e00b8f048e07005c70a4033802e00ca37ec0171b751bee39f87368de3140469646ed83023a3a373c5451ea1160e6f7858283d3005c06e911303d11b9632390828dc309ac59880128dbf02bc7f9805301691b760c0834c8a8b005c2a245df8bbe43a236ac5010cd102ce05985a48da30dfc2f1866a8d9f282430f837102be19bc3a2909909c22eb426b46cd8a0214aa365c01714ee20fc13484a28d7f177c8004693872a1a4a35ecfa102ad1aee1ee8d628d2b14d434a46b789de0a9a30cc2330c311ac63e681fc8d5b16cc2d346a7995a2e7c1278ca88d430f2c6b2469b89c21f32344c4e31f011a1e5da824d17651a16126904e82e303bc899817102ce44c41268bb48d07093c67146818b72375233cc5bd055519ce32186548ccb42245f746638b7a17e232dc90b06b6278a104c3711ece0822305c60b1915063e32d818f031a329232dc0030316315a31fc08f1d2d182e6248191031630da303ca930a262aca2fec4e109ce11aa2f2c49b1309176614c89148baf025c00145d1810a022c62145cf899e10cc84345cb94be0b2459a45c9811202140458c608b8f0b4c16788e88b5b139c24045a18b7a27422cfc629094711a42338032882b124425189bc8187105406145938a620724294458188ea37a214fc66d0a560a7c294457f8c5e2a122bec013086a3d422bcc09d01da02d407e8f408aef3d4426980128aeb03741fd45718966126c46641b9837206dc0d881bd19fd06e62b881af0372335a2b8ccd1199d15a61358eda8acf02445f94561890a0d4228fc42f08a1146e0648a188a272b1c27b8aa68a1f3a4419945098a12143c4528491113d143e24984ab15e9142644e8ae7093e2bb227fc26b21d913f60d2858289f718d4279866289f313e425784a9153113e644784a111111296317865081d703ac25244d3886a0fea268c16717290a460468290804f009c09e44a5880e1054701448b98a207d4295448989122574097812d15411226460885d0266225a1bcc2f305210bfe0d78378853f042414f40d385fe) (q (ReplayFast.packedGroup 6 0x2ba21ddc25d0afd08de04a84e90f3a0254501864f1b1e0eec4b98095140607c40d4823708220d6415590c314e910464f990c313f10eee0d4874715d108de538835913e906a604a82370b723c7c0d486b7082908de35b809503fa18cc327809521821adc32880b5077614e48a681a9046e256c5128359133e265c208899c92b70f141e181388d6f02544b9895b0b72280c77886b692b702543278a031b1e1d1c4b981a91406256c7d1898b13ba2dfa4adc2ab134627744cf47478b62401c04a41a9835202543a38a0711d300ac0fe4747835202548a680b50a720f0c1e2823702711bd604a8a2719cd06a604a81a90b72401c85846b7854e22d415c41a98e8e0d64525809503fa280c15c843d03520a9c50b84ef0c9e256c6c78fd10e8e18cc32887650ec61c9437a88e9147a43941628e2506be0db483a86b71d8e2f7c50f83ef14b523a652b8a1b145223a451f4a3d947a27745214a4b812a289c3a383591449289e2d8900692e7433404a4747812a25cc275879d012a1d1c507c1fd140f0254501864f06760b624b9c09512e60a9467a49738e8e02540fe895b0e8e02545018973012a193c6c74973940607c415584a7153e430c551495b8c9e430404a4747816a0eec2d88633012a193c803874721823c7c54f8a891532104432847478b620254803864f08da3e22208c76b0cfa1d9438b8746812b025420884a70992280c4b984230f16281c2c28a0312b623ba503c35b140d256e172895a940f025420884a70992280c4cc8a0f140d24c61ad8930941f108c3c582e50b0a256e123864f149502562088095094e256c54f409588220254253892914cd2776327894d8b7e0cec87040958c662774253835b0822253451386510eca1c5c04a49dd894e104431986510eca1c5c5448a07012b16e404a492986b624a24b9c411095525464ee835d123523ce081829886630e1c1988b368823193c5018c230822115488584231c5223cc1728a4a8823104460f8951095a0d6c49749518822307c4b984ad12a125ce6118411183e12b431986510eca1c5c2dc8973012b1104327809492a30d6c4a8497386b625ca208cc1f082212b45364411983e23cc5018c230c9e18cc32887650e2e309460785b90c9e30642208095a1ca0b1414c8095141e1042612c42308aa0b94714910b14970cec59d48f3949612b460f835b11e5292e60f8a4a9847307c4824c218ba643b2059c3710165031e0f980c6983f139c3ce8c16983b16c44114c0b8b7219641c381eb03e60e4c01d8d9f0f552476605891c8957213c2558a07940e3f9260dc4a7153d30662568ac2982f12cc427c84f06b60d64426484f90da0d744274c0f895a2a32482c4ad181624141ac891c98170d741ad89de9527141485d4301952601540764237860208da3a3c74701c20fb4605475b9f8208f43ad4c0b8b76351211bc1d3046d28567e08a148acf02b45c285669813180c6e58d44980741dc1c88348946f16c429c8c028b3f180c19e43798ee2167a068c091011a0314068837891db23b451b4c07a29a1782602c9231fb51e3e064878e97e30a047124bc18bc219ba5a2c8f71362025c4c74b2d8df22fa41268bf08b0714fc2c14a2f9c122cb2450c2cd04f5178e11988a08bc3178c2f090ba8bcf31cc1ce437586ea179a4b0c3ef10b33fd437d8a4e896344d46978a4e893f2164258849f12c123b65a28a2e8b8f171c47645678ace2f0430847b783ee0e721bbc0db01ba0ddc3db4c03833e1552600d0d70bd927464e883a91df12ff661f8c9300052fce6439044833f0eb40cf4be7818e169a0efc1df03b224124abc0db04e2255a0e8c1d106952f3638c8ecb0b49092e06f824a9647037c5914bc9819603342f840b7816e2f225bcc49511410bc631a82f095b32b6426c40b7816e2de42788b70979302dc5c04bc38f963eda44dc89b046622ca306c5310a56042c30688b5885a1142305c60b171d0f765e188b507ba0f9c6cc4bc39b2e30041f08d94973708cc42d418d991a2e3c1ee8c3f00062e6c0c68c90977f1c648118d44977740641324bad999a331c6624b9b99420f7465148eb973609345ce48db88f2195c2aa40cf83aa033a305c60b049e23aa45acc0307b23012458c8b511b611044584ba79bde3e946a241d3a216074c87645a98b522f92438cbbb10e22e9a5d5c2b505dd2e9e5d38bbc916b10fc22288b4919f339c4674ba582d233925cbcbe907b62f9a5cacb9517d60fa46b14b9587d60f945f345a99aae0f846ad40098012169a1decc0b077a30422a2c5a70b52024c2a24b8d8aa20cf25c5cdd51cc52e266a083e11a852e1e2a8832c96e72dcc5f583df17d12dce1f183eb1ac92d9e6b88d6f07ba2fb235dc6bb16cd07de06580db03ed0ece13e8f9c842b0ecc10a81a496cf2fac5f383d917d11aee35d83e707c2358235dc6bb1ac921c61f3887096930fa41f18f3304a6351a46ec42d0a5515ee085857a84c716fc131432d865a2d248328bfa919f23742578495119d237646e849d16cd2d7e83f908a96af113419e4b519b220fac5fe4b4f9df63e9416f49c593620fbc4e24b49a0ae0f645fb4b4784820caa59fc2b70bd9080e10180e08f1b12cc24d878c8f0f11843c383a909b91b3627086cc966f155459ac62308f92cc62dc8b90965b3d943374b279c523ca414c4ad58b7e3faa3c3c4611d1a) (ReplayFast.packedGroup 6 0x174e7168f4516660fea286c22d045600ca19fc3370c8a0cfa188ca6d14ce1234534422f890a2ef206aca2901aa190461086e30ba616d451582110a1a184413e8e2d045e43f4188850113cd14365148a2b0aa2035432086e30866187c286852108f20eda286c9830a1a204c4f34a2b945214e437185b50aaa3f543e64a29843e285c2628fde93bb243c7aa42798b0a1c620ecc2c10ada44b2079c0f304f23b5c0ec82d693a3162c86041ed86e207b425549c386b624da47ccf7d0c4a004a456c9f706b229ca43ec8ad10fa21ba341c68311f2270c1268b2d090e2ed24e1cbdd090e2eca47cc6f904a6094466e416982de41340b48c8089a323e4268816302da2ec2268c8f909a22e6243ec2d3059221f2456c2cd059222b2341c9d1090e337c3418bb6915322a4463421588ca08524d4c9dd130a26a416789c293bb277457a8b1a944b2d244e883db17dd287e254849d1365286e06f8eae920f08cc4834a0f973621424ebcefb07aa32644eb4a0794c60fea4fcc10705e523ce71488f30d5527d6355810521e5255e4ab81871e4d27ce0658f0c856b0ad470f49e387be2fd24e8cb2d1a791a160398b730d0a27424eec2d3162d27465cf816319d1268e19291011c3d0f86217899482c332945e9816119b5063e5c7818f07c232324cbc3d507a6033484646699df63e94334486b8b6200223afc75f073d0cae30f832a8f1b0d6c3c645f38b4617ca431c86b10be0b3c431422184d208824cacc0105bd262e5fe8c8d07b2063e0c78d07031e311464a4973a0d233cc70f495f9f8241a41a443bd877a34ca05ec0bd07351e36279878c92b716e411683c520d50ef61de83e107ce367229ec5b90a7a08ac2aa46fd8c463aac37e49518182409a487ca77150512ee27884ba9207240c48084f7121d24f677d871907a60ec426b48b78c8a1952056c0ad10fd175e5b7848f16b102b645b8141091202b42eb885c801314e400446fb8df61652107c637214e43ec695406d841e01b249cca2b0266243248fc84b06b621821d0c0c10741242e5318400920b22242868ffc8657188c313832a86f30bec1bc88dd85f60df47ae4449821642ec22482ee802315142d5843500210a4613490a881230244148479386e23d3c70b8a090f2619aa0f6c1ed0ad123461ad8938917f0cec03348b592a20d6c59489508fd30d64488478d89ea257a063c1eb018d1e2601781868f0f14fc3c44775896a375a2c1c5bb0b051b961b886e48ec30414228454389c61e1a110c5430441079e21d81e6818b03143b0434f855e0d3a32dc1fd0cb51c76172871c865f0cbc80a475b8c922102349c2b50d251d1e27187e91f0517561b9864905f6405450a89e28a5b3ff464f864906e642d47ac82fb202a099c69f8d01017620fa255c26b19fa1d12194c33b22810a6e78f836b17e23d620f6c26b0dc20d3486f843503d909062d9882281b317047f540d186760e62050c249057e0e6204ac64f012a028414d82410a6e00ec2c280d101b23aac1e187530c9614dc19f8b4712b1036614d8537048200ec2dc8e0d012a192c2c280a10c9e0bec78d805501da0a5c14c8267058a0bcc06483291d1e03644f342418142025414d84ab0c9e0cfc325853705f63e14195878d19ce09044ac86fd09ce120409d8914895702844ca43f785f63e121dfc78f002d0ace3ad82b286d32374298429b85360c8632788b485370da404a829b0642192417d837986fa405c540882c853702541b486490536453405a8539078a0f0c3a98629123e1bf413789d08643025414d83690142192448a837d06410cc624d84b311a10b2e29c85b10b561754876429b86d20a6c04a8331059619241be8e1d04ce20b2165c09505360da42648383048a192417d837d1d1e425484284c705950da61df80a1012a0cc432887650ec61cfc6df8945129626d44a14331816a0c0414dc0a11229034e37c8b2d17b9028604a80a106e6034c67381a99c4a43341b440d3812a02844448c9f0352193c14d80d313ce0cc459f853706f20b8c01d8f410e8d0de64448c9f127a2cfa198c64f012a02841b9829b13ce305c2dc829906620e72069c29b012a193c60b858501a6108a14dc64f182e16e441183b68143193c050829b21820da41bc802b13cd0de6050829b0c9e43044858369857214b4153429b99ce0a6c2dc882301420a6c17282c503520ca645f8b4d13d609d214dc90509560284273809505363f0c2bd87cb064e14c41b48395072e0ca45bd8dfd0f790286050809520f2339a050c775035202543278c170b720a4c05080910a6e0de41fb47758c9e1dd44ad80950c9e279c2dc829906d60e64605839c92b7193c255877593ce3894153835f09de1dd413a490b835207f245ad0c10b191d1e2dc8297012214dc01d83799d560de2296c10b11690de61e1826912150bf6273852c84430bf411040a18b72208c2dc82990142187401d83fd1e823c242c640d386d6028430e803b070e3d542c640a19eb209a42dc80d31e0e0dac17d82b305960ccc1bc8055014241ac6f28f548deb0dac1ce41a98352339a35bc4b315a506a660e81a8882b0dcc32481ba835316c484e80950352193c17d80b50b1a38343258a368353025405a8e0d0b621f3484e8c09202a02ac0e781c30a5d025604a81a900561bd45078094882316c478f42378c8e16320d4c1a9046e))) (q (q (ReplayFast.packedGroup 6 0x1be087806f18b1043e1d3811719ca046468581b7023a046c087816f0a2e03cc370814d1ca21b0c17f8d251cde2f941f58d5b08561dca037c0371e4201060208c5900a201bc6aa81751ab60f9c0d88be482eb01bc0b784e9006e431c0bb8ff080df05bc01b806f032603960d780779c562f92037c037010201bc0208c59033a05d40b7404182de01046aa807701ca05d403b8be502de00dc0c981af87c6355a0c9c4e902ef10ac33b41759ffe3c942d440e580ee01046aa818902de064c68580e521ba3392072c0f3036e03942928d5d0ac21aa435a8177096a12dc6e58d5881cb05d46ad8be501ca1a2c7c88d591bde16a203bc0411aaa00dc34240439c563552020c04101ca039c2058be4808300dc0208ce507d201dc5f24041808606240b7851701e60ebc24384851aae357402081931a4a078c360868d013610240d740419a16010c0c480411db2026a0bac6b302e901062048040875f010c0c486c50d220f6c709809b1aae356c2048d59075e375c215816f006e1a6c22846c5831205bc28b80f31bea1b141a881e31a16064c6924697887642ea0b7c24302de1a5c6ad46e1890a3bd46ae4697806e0f941f58d5517ca1a1602c8ddc888f39645f2416f806e05bc77790c71fe1106e69c88c482df11dc1ec408181022f92079c0f31a4a05940b78be4881739bc69243d99dd611320ffcddd17c905be5d2816f21ba32ba0e8c32b1be106c601b8ddc81e703cc0b28be482d738a462c4165806e1aaa079c16b00de075c0b281b103a201bc0eb80f2836301bc0eb8d6d02c905ae03781d702d632bc0b282fb220503e60908d7481c7154459d4061896a4062020cdef1ab100de1ec806b07b203346af80371e86355201bc0611aba00dc6ad841b01c60f9c5f2810301f204046a78c591a4a17dc20580410a3a111a030c0371ab6106c1ec80e3019a03247928def1aaa35641e783e701161014017801f17ca07fc08180f902ae34946a78c5919ca01041518061036239821ecc0371ab616a46ab83d90d03013c6aa4041808239dc69b410580d6357a01bc0371abe04145f2867b87d20f8c6aa807b1aad03ce0b2816b01e500de01b8d55020a19361f48be4884b0d146a641afa01a356201bcf131aae10940858d4f0546041407f8c590212349407181af0aa200da079d125195d00de0428be500be1a5c37586990d1a00dc6a78b3b1a6e03cc55041af821234940d781b10bb3342c6b68ce48a1f19242878ad0817b0cec05e45d793420d6c47b45d3a18a2a0a2d7c0ff0ad1109e5668427124d15de2d9826b21be1b8467e8913086a2f246ec8a82884f109c01585d68aeb16e413580088a7707f47aa81972109109e566835914a5025e0358529064e14bc04b86f30b0e35dc880852f0fb213a40a08657067a0e1c2a882990a76109c3428b73113e08cc464453b8d06287c2478864812f14ec29484e9012e14bc71186dd02fe161c2f8453b8a5214bc03584e915a2378c72183930cae0cf46f18d77070e15442ec413f8ada0b047dc4097812e04fc04a4097812e04fe2978ecf0aa201ac2cf40978b160c9c264858519e614a427486570a5e181429d8387027e3b2c770829902a615d42bb89a1124a2794596809707be0f8c5c945778aee26e447b8b4514bd15de0a98b2d044e2dcc1ef8939049a32ea2bac9b11522089c50e453b8a5e14a432b85550a761d2c379833c8977117c25d44cb803a44aa132c4b50a1506160fe80c7830a16bc17d90cb06d6388c29c90c104ca1694302839d018e233a132c1851fbe405426690b503423d64137836b0aea0bec6de8f8512be01fa0c2cf5f216a15dc8a2832f202a13340c284cb0cae0dac17d85391f0a35141328bc90f9619ea2bbc6571c4615dc2bcd007217115de80a90b506d615dc0c3801b05f6432c6de802f0f0e388c2c6457792ba3c2a255c4c70a150fee5848b0a86df07c427482b9054e183421691131d660e741b7818101fe069a1eec0250af10ef61b882cb0b7219ac5048339167e032c15e839d052a39746e84339859620b2186c641066a0822180c33508290b2e01284aa84ef0bec50a883e831f192c4ac89cc82a72f841f583df17b902b65eb83e31a7901fe03f858b218202b42e99030815b01fc0d0840107f603742c590c10b6a02d481881871c1a208c467407f81aa162c86085850e32024c2da827700fe15442a580ad1c5a25f47a28153080243f41fd80df019a037421a8e5717ce3a2c02b832d218216d43088fb5031e0f7435d818d02ae21c418687e8831f0ef40c68902815b162c19d80ad00ce280a056c07f0aa2161438c858b015a03341fd83ff03420cec0c7860321bd063e2c590c1065a1e2c37140ad80fe152c2a880d504ee162c86085850e32024c2da8e57081a02b4716815308020fec06f80dd086a2f9c7458057065a18447da818f0d7624dc4bb823311ed02b603f8e570aa2161438c858b015a0ce4196858b2182103430785691b4902b62c590c10b6a1d5c38e82e51eaa168c77b86110d02390203fc58b218216d485b80b5060216d485b80b501aa162c8609019019a020406e83a9012a09dc3a4801b00b20f140ae833b00fe02b213bc58b218216142da8277216e14e405a9019059603746de864d229109de2a585d30aee00bc0c380c9081a1b8c13b821e8dc716d427f826b0c0a0a522bbc5770801) (ReplayFast.packedGroup 6 0x2af4447411b8882221a08bc49109f2225c08d8887023a225422088990c6a045c17890350416213c1af84ef110a38942bd8d20826b16ec088411d957a039c44741198232046e2c388908233222c31b84e70bea40d42778b53051e118423f405b8882016c3004117888218d481a85b9022e42745a941178b72223c279888d172213e2089d0b3149d044627f82aa821f126c4454105944e03e60f890c30555025e6f182df07c2025a074c6350b8603a2079c585027e132467940f1862e0562074c5350df61572073cfdf09ce162c1db40e59d4e43ec31d40e3825e04b4533409f94d229d427b8a6a8087069c0a780ff0085026e0ea81e4811b0dc4165406f80de306a040c539002608ac116914f07f200ca037c06f183101de2758f1f0f3a16c432d406f812a01962738ee880bf08cc003405b85a6218200ac015139501568718bfe809339dc479404589ca1c9a020cf5b2222288c26c403f8a021b54161866c8073263c1ac89a0806f32ac65b82531741008e1cf8bab073500562e085bf1391001e0038d5502ca1932003c015074e008c1e7874b1fc2001c692803701f207443ec4037802a10dc6ae816517ca3c4c6ad80f11abe104c2ab8041195e00e40878d59011603cc67281bf007e00dc6a782a301c62a8201fc1bf02ca2f940788d5f00be043c6ac808b1a9a3fbc15490110d321cbc38791090b9a13dc22083f4806f357c00a84371aba33940df816517ca03c42ab8041195e00e402f80071a4a043c6ac808b006e354c157834f0bea11043e5845704e61e0c62c403781be0e544fc900319722c8a011c03f0046356c0878d59002a01ec0798037086e0e9c02a84171a8a106a01fc0f3115d00de7a1801480473c4c00ac023002a001c69281c5006e0b6c0fa4023800e349400a81c50082056c19588b71b8a0eda00acd5719ca121c02d8049008232bc6728111021e35646ab83a5083a01940038d2501160054354870f0d1a11641f984b50b1e008c6ae84b71a1601140c4819518b200fc04d80e9013e19d46a782730402097c83b8d4c808b001c69281c322de061a011cd57021e35641d2841d19ca012403b83cd002a1aa438783f30a6a163c22c84b50d5e1c043468557000e349401b81c90046005c6a6804500de01e46a980811a162c840c34081871216ec0878d5909723b8c31e830b1d7501e621d866720b901160c48079008a342a03cc189000e34940208caf011e06543aa8c591a9e00fc074809a808b03cc6f540239aae043c6ac83a5083a33940248077079a0054354870f07e614d42c784590d5e1c04351805b008232bc0888065011603cc01b8d5f1fde17142ac85bd0b86395c69b80450cea080410380231a1606dc25c807900de062478a40798eb21bdc0038d25006e01e41af873105760dac187842d04e20dc430d8b0280f30e241b28d5280df001c03c8d24804701940878d59011601046578111074a011433a80071a4a0d146a981bd004601bc03cc1fb07be356a037c041195e0114351868d000e34940798189032a04d462c8225013d008e1c48364802b043c6ac8d5719ca01241d2841d00b60104657811100ca022c079803700460d448218d5d1a16354c72b8d37008a01bc1f98711002a0814212406f806e023c385810f00dd01de0208caf0222043c6ac83a5083a03cc01b87050e121c3c6fa83f300460d448218d5d1a16354c047870b00df0d147f7405b835e2f92024c10f1ab201246ad806f1aaa102462c8ff1000e01e46924049821e35642028d55087a045c003c0070231010e02d8e9a800f043c6ac80771aaa001c0208caf006e0fa45f280811a16023c02181cb07b6355c21590bb13e601dc6aa810f1ab2010465780070102342c1f48be50086012425a8e1903ae07a2024c041195e043c6ac800700ee35540408d0b083e0fa45f283a3006e010c04681510e5a0f6c3878048811b120c7ad8d57085637241ea83b1212101261f88d57081210ac777845100923162040c113031612dc0f08e730861011e2c5844c800f043c6ac8007083a355c210810480870104657846f021e35640798ce502220232003c0071abe19ec5f28081000e357c33d8be50086001c6af83db00d6355a003c0071aaa357402380e517c9011e3408007821e35640208caf01e611bc1f48be5008e001c046c16b08122f42023c10f1ab2022c0238d5303660abc1f48be5008232bc7148c5901ce10246618698808f046c6aa864d008232bc08d8d5508de35740878d5901e600dc0238d5f0d8e1c2c62c808f08122f440898d0a808f0104657811b1aaa011c6ae81d5006e0464216871f1a9a075c0878d5905520474383808f011a342c0d18bcf18b21e042048776823b043c6ac8d4d0b22010465780371a9e1a7469b82051cd63164227804908a1046e08c807780ee04641f18f131aad04666ad808107d62f92040c16b008232bc0c8808080931e2c2f58048822f349477085a8821f05945f28def035d02060408d5b008232bc01f80f3006e35541f38e1317ca1a3c352810f1cae04d41828d36821f0104657811102261762040cd5b006e0fac04040e59e4a06ba02ac407078e015462c40418082355401b83e9088d0106020806f9aae0f7c1f180771ab501060728477008201bc0a240e5822e356c08780e4822f043c1ef8d56821f016401b81ff07d6356c21580370ced)) (q (ReplayFast.packedGroup 6 0x38e71180e3022d07fe1d083ce83f734a458f41e988ca118c286809483cb339c0f488cb0662079435b8e7f1f322b520f4c26103f6208c27380950f3a154c0a385ad08ca015c09e81e9140507ee32790a306b20d6c476802b093d07a6273810e83cf1924747837d1c3a42540e783bf0cd50796073857082d3079c0b481e502c61a1a0f3c6a711d6094c1288ca683cb05a4825407b80f63c9416f41df856e0ad2077c0ef0d0622a20eec24d17b5076e0ed884d10de077443b41db83be076c47e41e382ee24ba004c5390d5a00245e485d283c32b045be41d79e6619920e8c35b10a906fe25784a9047d06f602c813d0a922be20dbc3831f29046e183811a832b016c0ca835b06b2212c152885e832b21a40ca8865091a219a0cac05b06b20d6c42f802b109501de0ca81b700ee23320dbc9b7032a12844e34081a29a0202090c0c7168503c609080f0836701bc56b41b183e2079a0d7c3151429031606480c4833b07c48a2836b1eb24054063829b1c4a41dc136817b070a112417e82ee832b267c1ac835b131a0a9447a4193843a3c7a0c5c45d0e4211c2076c0ed0b16059c1ad89d112e906262a88f41084505de1ad816681db193c19d858501da05dc25988d882ef12cc2f1886882cf030c8528ac482ab14d47e7413587260c945e5816d02ce2e740aa8bb481db019c19280068187065404ec09d01860aac0c48abf026a08d4563817714da18e402a80c30556062455f87270a7e03b43be90e904d6004c2dd86610cbe0d7c1a684cd0c0d062604e8189158a388c06182ab03a62674536823300b6267403980c3055614e42fa8055151a11342208beb09f23aac702418981da1dac252413581860aac56280550bbe04d20bbc0c30556027485a805481db2a3406182ab00aa19f40bb8fea818703b4184809d07121f8c3f281890a6e192c2c3899d158a3d6480a825d031605bc7fe8ac70b7e27ac6e085411cfe0b5416381c10eca1dac1b1873f0cfa1bfc7bd80c30bf1062e076809d00aa0bec80a81890b0e2b1432587e70f2606045638ab30b7e144c2a0418981da02740c48e231589062655f80ed013a3a542bf40ed933a2a340c48ac514da12c455f91350ed619f456a80ed158d06265168a8d00aa16e45c88ab307de29b42c38abf10b2267204ec189157e067456181af055629fc4ce82d3013a2b1c4f58192813b26740c5819d15862a3453f82d3088202720d7ca7f12e2009402a419d8312161455f4189831606240cac58b1585062e5018ac48313015453f8a8d0882062401289708313015415585350b7a3f4c1f78ab306463caa036c64106f101560c48539159226744ef819d15860b340ca8abf0312062c562806d0b6202d45e68055066a29b40e9805b009e08cc0398be317862dca02ac18903162b1402a8e2303a50156003818900da06bc2d88195016a2f340c58ac5033a2afc3f38233049e29b40278b3b00aa1f2c86283010be101b60ce8195031238b42d88bbf00da06c45e18ecd170e06c4766819d178606540c48e2d177e2afc0c58ac5066a29b411985510d7506c64ef819d15860b340ca8abf03162b140d8833514da016c73b823300e62f8a0d8c195031238b45df89df033a2b0c16685511cee2d9a0d7c19d1586277c166818903162b140d981b1035e074a0d9c1b7033a2f0c0c481b31e5202d20dbc195157e062c562833514da31cc02d8ea5046601cc5ea41b3832a06242d88555179a2e245ec41b193be067456182cd032a2afc0c58ac51a6a08cc53681af866a34ea0cec18b0b162b120cac18b0327161c562418b923a062c4e88ac28317062404a822303162afc31786510ed61b6c4ef8ac9018e29b4526899c8317062c563862d13be1614561899d059a43942208a8c831706243728ac8831307f448e4135826a16145614135958e18b4328876b0cfa2a3456a81351fd505de2dd84fe81db16145618647133a3fac89e85bb05a63d3453f409d94fe25c45648a8d013a425474788dd06fa1bb470e901709de05cc1558ab304ba05da04ecac9133a19042fa8a6d0c021d4436c87330b0e2afc6d98a4f04460aac076809d0da21c0a0bbc5bb1a6105d6523883e82df34fc8a4408181020f720b5c5cb13a5059616682cf1359056643e8862802b272c00a85a082a3286c88a414f8466001c050cc73014105362e08f9a828b0d9c7c1403f8d9e280c0a2803f0d9e36da01fc587007d051601f81c70a021afc378403f8d9a039c367850109c2051426d84d70c3e19b401f86d5068a060477c86dd0bd9051628081450cde1b5430f9105029a0dfc3ae414d8a021384294414581ce138421a8f7309c21e7428090d70d9e04fe5018a0a824719e456b411d8bc21b9a08dcfc50baa105208cc857022f0d6c02d410f86e207f450c911680b7016c08e889480b7045c08788970c82221c2c388611122046c02d82310466220c17d8119066635b43d5405b822e161c08d8e1f0b762074220889110c219042fa805b061a0ef4441886d059a17fc3a8873305ba222a02dc1170b0e046c43085f5110a0b4c02d87510db20964091813f1f82387209fce1f15a220742c381190a72152477d8b3f1e65048e19b89a3000d046e4488861022e0dc41be8883066e268c02f411992920df417d80a70246143a08bc117021e225a08bc117023a046c44a41179132045c08e88950232) (ReplayFast.packedGroup 6 0x27e04d802f002a388c04f80e3022e03041e984cb048e04cc11981e114d104ce09586530379045e03984af0ca62bc41198b9d049243dc0fb84d081c7013c355807d1cea032c12480e3046612bc57840e3996a0f94658409f805e038c48c809f0136005471180e314d208cc0398135022e2e74097cdb918a60d2208bc0731c46026c5348233005e0504273811713b6039c55682cd04b21b5c39a8a4f1ebe0aaa08bc9bd0281038e039809b005e388c1ad892b04660be412b8227120216e4254882312a9027e0278e290d5601f470289971cea03240f9801b131602ac4fa409b955204cc017c02f008713a40f882a705720da432c860d00860e741b8809a805f00bc2c388c9095e2d92017c02f008316e478f9007048500be01785571c46010408b8a2301c613a40f889f50cb2183404f854f02e1038e017804106b2038a08bc02f0082045c1ac8dc50952288208bce23002a00bc02080730aae01f41ac89ed046604d40d480e3895e28c204fc3250bcd02761af861880830d6443a402f802a388c2ab802f006f36e46298238805f388c53482330aae016c01786570a9a29540958c99172900be78f9007037d00562c58037002a00bc6f18e2301c629a453a85c11326125404e80411f56083c3be82ab0cfa123c5098a6704822752020c0151c4629a46f1802f092a02741e589930ce6027c270893d00b627d40208073045d038e00a805b1c46378c33986550c4200bc00a8037093a2ac44cd861900be0d7c1454037802a00bc3398e23025e29c200ac58b002a01dc08b802f01c6195430f86731c46053c16c8147028200dc02f8af31146124c5754037848e30d41248c73003a032c6ee8036829f01dc0a78af31146126457e420586b623c20f0c35b1255045e2c58015005e038c3398e2303c22bcc2a68fe1040a045c16c8823028232f208bc6731fc2045a0f0c015005e19cc711812f829e01da00ac0150ce604bc0178e230142001c119815d893a065200ac015009e04bc3398fe116be17d40178e2306b602840038233089a0b64478412f9c4604bc16c835b10a21274495412f802a388c2a6835b0cb204bc2758242825f24ac24a892e822f11345af40e596d2127446f4015802a378c71180e515ee195430f8495091e2bfc0a38aee81cb0054711811701ca12540974117805e170400a86550c56187c3398de31c460574573814708f2204c2758af1022e2b8a0aec5f515c611041e08d871b062f2428f412f86b225fc16c89f081cb195400a861d007600bc24a85f50caa18843398de31c460d6c097835f06da03942ba8afb05b224ca097c39904fa0d2200ace230ce600bc2fa814f002904ae5cb83e907c6358205bc3d307aa00c41254015805e038c32a861d0ce6378c09580b71d9a040c01d80b51bba3c3c00a804b198102de6f18673005e04ac07180b71d9e0e7a095c20d19323e945d380151b0e0f946c940b7816a0e7c00a85e91b0e33041f48e6f17fd00be32a861d0ce6378c711812b025e02dc2c58207005e082c0808103073d00be5b2820d1df60f4c64c83d51f4a2e9c01780dd03c205745a8848519d9082e72b835900762912103c6730b16081c24a8b6c840f378c339812b025e02dc2c582070caa18ac30e8621088a1254105826316d62e9c05a820d1c523b341ac85691465082e1af834907320e6c158810705de017401d420796e212545c040b7816e04bc0958673156e02dc095867306b2125451940b7816e04bc12140b78ce604bc0718de30f3a138c23b850b016e32fa097c6550c3e04bc0bcd121028d04be16c812b0ce6254c2478132825704ac24e805a825719cc55440e381c619cc09581790ce604bc071812b15360b64103412f8256038c339817905b204bc10588bd091a2362105c131093208fa095c58b025505de02d835b10b504ae07186731bc604ac32a861f0f7a3e0c23d865708fa371430e8177159e030c55a8a8f159622041558bbb0afa27820bbc12b0caa187c23e80e30ce6378c3de8f8308f6195c6e2812f0c3a05dc09688d511ca238c46c88b3110223841ae8bbb0afa21e20bbc96f0932216a097c0e30caa04ac30f8673155204bc5a58dc502670d6c4b1412f8ce6038c55481311191038e2c586730256195430f8e2301c604bc099817708fa3f843de844d16be08167948ee1073d05de0a789b2826704cc32a812b0c3e08143de849502ed0816099812f01c6388c33980a1000e08cc1ad8998826719cc71180a1026604bc07186550256187c3398e23000e08cc47787bd221a126448f4133825e038c32a812b0c3e19cc71182d91b8a08fc050800704661264432412f825e04cc249805a8267038c3398e230262053c0ca412f840a0b6409781330262215a097c20505b22464097805a840f030c2368a94840b11b412141e39f8242a412340e39c46081407181e3026604c442841e3840a078c0718e23125108160f18e2305b20814573823f09322272102c2d901c6388c0988b79113d078e071812b0caa187c3398e231b8a24c432a861f0256388c7c187bd1b8a038c2c582050c56078c49a8117092a2b8a08bc5c108861e3470740e38b16081432a812b0c56187c3398de31c4629bc53885c101c61ef47c180c314ca181c41a40e381c6045a102cde31c4629d44688de30caa04ac7118a750c3e37144538aee822f388c48882d90621)))) (q (q (q (ReplayFast.packedGroup 6 0x22c0448c611cda144463d8c790cba04d2008c011000217440cc81528023002c0008011008a36b401280d708020ed44a4809b034e13ac82a409b80160664842816102d20572022c02507fd004604380850112049480f8c3b04d60ffa005c00109ca060402281a7203e00ac0418581030217442cb905511ce13940c081a70b0217ec26c8f8f0c4e0a64389834a800300440ad80a3014a09cc058800b000202e4041808701160224747809b023a36c46878287050609fc72e8d090b0e34546828db91a1a093411486c90dde0e3c16b411d814602942728183207e1b2c1438507069a0dfc85d409b9efa09ac181834d07020472008c58b0136004409ac83d03162062008c15b013604d405180a5002220141a980c28023020c043808902c63df42d988f904d6189418184530a8a34441a680110e1633ec28e8d1282c7022c0b688110c2a205209ac087011620e440588491062210c279872b0efe35ac3fe903106be13ec3f5409b82b6064404d880b102e212421f813506be0d8481887fc826b139409a80a3014a021c04580891a36344468b82bb0d9610cc0ea876e8137029404d413588a6146c864409b89ca020c02286cb07a243fc277809b08ce25240b187ff101204d4407416382c6022c044819b102a1fd431c83611db9066e7b181350e2a3cb43fd419189ca056c052808b0112201441c883d0322011436590ff106e173c2df8f7b12921d0c3fc877d20bd064604184dd08d2119c04d418b810e022c0428849106620ac7a98f6b1d0905a60b4817782c6203a0b4c16d02d2202a0b6c08b010a3d4c09a87150e461db20b4c08710621ff425e882682c70d4c3f94161811602244028837107220f47bd87430efa29243fc81810c8a0bec485415d8116205c40c88150c2a0604408415b8336054e2cb8658828b44dc3448463080104f662e8c7d0ab631d2099c015027a04cc3d1413d8fde0514274879d0279053e2cb9006828b00543ca8145002a12644144145802a20ea09ec3590fa504d6045808501123da47a9413386b61fba097c56d19e5009e1b687b680330064013412986ae1e5a08ccbf302c1045e0a98b73049a093c4f180d281c71a543c4834c818316dc172890f20b1027e2db82e513b9026e01986711a9102662d384d30b5500de14881fc805f072434b4015802a00dc1214015802a02640178037016a23a204ccfdd002900be00a854f1e3d005600a8e77002a15444a8802e802b005404c848108fa195c04d409980fa030400a802f806e161c1e9858b16ad005609a8e23002a027c099804f025202643a38fe101c600bc329812e81c711dc830402f806e045c01780151c46038c4698119092a23641e582331acd04d67118015013e04cc027812901321d1c01b81170c861624226812f037a038c46988b11a9630541278d688267161c639409f8266161c04f4133802a013c08b8653005e388c09786830b0e3f82097ca2301e204b62a4862882533f2c04cc0990cae00dc271878f1ba2142c82080370132138c6f680150f1e142c1c88e1f1e1e18144f485870671026e3118554813300dc02180990c4e1184703850a81330054021802f1c46444401b811708f2229423d813d0132150c26e872708663d1404d82eb1e86074c341409b8e4e13741c886590f9a166c4ae8e1f15b1026623d8479006e37b40de40439a7e229458e847a806f00dc27380430136051409680991a7e04a423d412d802a00dc2738117005e388c096409b802a00dc273802f1c46045c04d812d8a5231442958659072e139c1758a850b0e039c64c845101be0924097409b802a00dc27382eb005e388c542811701360e4c1cb86590b0e3bec096812f8a9e1a0a096cc530695026e01b84e70f3a00dc273853106d2039c22880cb005e388c54282eb008607fc30681170b0e09243418f451d4215442d64099806e139c2c980e7222500de0218e23006e056c3ec91110192037429780e708a100de2c38141022e00bc7118037013237bc1ea80b71fc20f4c64c80cd003e02a4096849d00b62e541199147013500de0178037025b12740bb4037802a050408b802f1c4604b473a8135026600dc1e590ab025e123c123823310aa32cc5f48c5b0aa21be40c883971a4d04ce0968e75028213446ea854f002a05040968e75022e388c0994037802a39d408b802f1c4604bc1198037025504d600a8e750282045c0178e23124603fc1fe80a9003a091c071812b046604be247889c825b045c0178e23025a38a419e8e2921563d0412380fd0aa21a0a096c0150282045c0178e23025e383402790ab048e04d41e58b730aa2034c50783970c1a182c096852e826b005402781170aa2038a099c03701c504be19e89f50de61aac75284e10a5e0e741b88f76825b073c0554119893a2de208bc15d005d043e1348348805f00bc4cd8195021e26cc71189a5135e045c4e0820506b200944c241178b0e26fc31e82f90a6a04c41e0818b06b626ec478835906462612087c02f0232045c27587af1e3e1e742d8810f06de07f208cc11709d600bc4cd908506b2261208bc02f040a266a017c587005d038e268839702d1027e00a8e23006d026e5d6889a805f00bc08c809b005e388c039809f01c608cc08b86ab1e22032c080824902da058c6694117802a388c09a812f02da058c5e587d91769038e534812d1255) (ReplayFast.packedGroup 6 0x2e43178aa9227e030a06ac0b903ca1944318835901ae44fc1a980d481af0d6405c81e50ca218bc31888dd1465035646e89fe8187237450040b99cfe09d473f887b1cfe19443188ab106b228e412081e481670c74106400180021a7a058c16b02ca28341698990814b039c2c640a3808a22fa050cff9084d026e0898aaa81330bec19b408d839a073c568408b802a022c02d83531155022e00a849d11fd022600a82f6801f0dc400785df0aed021e00b8185065d021646b849d16c5020e2d190931da101fe320897a80bf19041fd40558c92190419d80399ece187c1cd8399020e008401c82e101aa015433784df0bb618fa02ac5070e5100861cc80210c8e19247b3839b03d60ba40f880a1020e1904310807f084e017c02a82ef05620d2202fc05f0bad01fe01083991ece0e6c0f582e9020e025403f879d0a462f040f2407f820e18741778e2d01ea079202ac79d09ce142201cc641046d0086320807f004200e432386490c820284003802100fe020c02a823311590086323864900fe020c24b86470c92028403f808300aa0214003823300410216324864700fe020c24b81670c8e192403f8083092e261a02ac6410c8e109c042849700a902163238641084e125c55b40838142020c51983591551020e0038083130a0d644cd4083846627b41ac8a6880ff190432380670b19005e0868c9f06e63ff44448f59018e005c0628384804f009c02d835906b621fc015885c804f33bc460400f86e207b4135874521be028c1a681cf0bc1002e040814a800300040058651000218c431987f70002026c06381e48017026c00787650e4a1c5c000864f0016009c03f82e5010a020c19480850102000404a85b5010e103449185852071021e2da86590102022404385d08113131410f40878b6a0b9414a80010c9e0d1445f40858cfe0002041c7650e4a039c03f80ed0106021c04587e10982117c3ef40838e2e022c042835b1ede1e6a03fc0830a72000432790c10b6a1964043808501121b7c04681a100fe02642668c3a80ff0234000864f21821b7c2da86590b46442c2c28279014a0d14266807e814b021c0428c410ed2311a046c0010c9e430436f85390b6a169477c85d1068a181406840838106000432790c10b6a039c04680a5012a38241d98f61073a037c15e8e410c2102962da808b010a022463085850acd02360d087b48107000432790c10b6a19640738371016640bc000809512fa03547a285c9068e084451784c712ad009e3f68ccb0b72022c042835b0f42401c40b8f6f1071002e043808b202a009c3f683590fa216e41ad87a1200e06040bd88391062241400584be804f0dac80a80c70002039c29d8045012a3d641d980271ec101160739015018e0dac29d85b505f60b947aa81c31bf22e2c308858502360522007c7650136011404180a5001e0234392871701160214058882f007e02e2058c0870116130422f8824801f1d9438b800f1ef21f72007c00f010609cc3b280a50e361c5c04580850162401c01280b9817220da058c5bb0ed619f41ad85f908821e6a004c26b0011003e007808304e61d94052871b01620442007c0830eca02943b5873b0a6614e429b87fb0b3a003c2af87b8816302c480380c281631d9438b808b010a02c47a980d681870d6c06140d79ea22052061c4ff0f3d02c627f8836814b1cfc04580891ef6166453d87850c2e16742dd8cd90fe616e4392808701161304419835b207e1e92041c7650106000404a82230e7e1e142dd808914f616740458f7b014a33643eb40a58e7e1e1438b86e901160214044827b0bee0d6420787dc8107020c38d80a50f8e1f0c04580870eca1c947a487c50e2e3d8c41187c8814b1d9438b87c31ec642743e4408386b21d943d386e9000202c41118094808b026c3b280a5008a031c15540458eca1c9404180c706b21c6c0618837213a0112061c0c70e2e022c04280b99ea62052041c76b0cfa17d404182fb1eb240541b580c7108e327c3248ffd1c2e16ec68087b9142614dc3e7879302dd029639f87250002020c043808b011215fc05287850b3a16ec64f87f306b21f5c17d8f5906d609a47c286fd103e0d6c7a487a520f620ca058c08501122282052c001011602247498e7e8137280c0004045810e022c41784c3104900060008133008a1e641ad87da808b00041a98128800300043f7813300020d4c40640018266053c00040118c8a09da000c00100220d543e087be802300043e087da801f17042de88468017212427a882680070c4c70f40018016011400080251b61000602280110016000404280890136029400780b1080631941a1800307fe281c2b486451dd9000e000808500060224214901f18c606ac626851d09d608fc3c88131018502c61a2826b0346407c1ff40a58002002c022809b1bae02140088003004a035c6d0840107fe05141da8435203e05dc4a481a3014a0d1c48586430b3a36e409e88d3153a04c430340a5810a02246338c650cba317a04dc087010a022450b86d304d630ea022c001010a0044005808b011231842e8834502f631c45728045203e06ac62a8177013612ac63c409b8116021432e8c7b085e31dc28e838b100901160008085011617440448c61068a31c40bd826b0016020c288804518f242141738177032e31a462a838d100613cc4024045810a)) (q (ReplayFast.packedGroup 6 0xa4c2c38de3002a19047e08841066d01fe0e38641067a15ac2b285731c3e13f41a0862880f30a94048803f0c820a7c2828503036a1c345bb90ba80eb04ac0698a2516920f6c0ee4039802a19040db40198c9e0cec50180190966129c85882d90071006604a8e77003201d460b40198c9e0cec03a80950092256c11589bd089a15442c6832d003201e4313847c80f315bc10a8df0803308ac00c8e010dfa37c203ac41103c901be358844c80cf0f4c7f08aa480c70f0c1e287528043022c0338a0300c60084513807500ce01bc2568a3a80df018c0108a2706b2428c033402180ea018c037807903fa019c010808501f2018a03cc06f00f2039c55c407980ea07f4031406f80ea018c03781fd01ce414a037c06f00eb019c0f2802500c501be0338021010a018c0fe8a1900de430c5804067948216e4031900716ea3c7c033406986d607f47b88e2514320bec7ac90151806115c0be819d028501962dd85c10141018e032835b06ae29f445a80451572005455d8021010a18b4328876b0cfa018c15584ff0b763fac545406380ca0d6c45a835714fa005455d8021010a011455c80631299019648d893f00ca00544b6406580ca24b445a8633009225ac034896909fe16ec4a78a870ca101a6032804912d6246c49f8021010a24b431986510ed619f456a894e80cb246c49f80c71c4625a44b68021010a018e06187631b7e1d9439f82fb0c2601941ad80df12cd017e01280088073074402d402fa00e2452005c039005e16c4803805f004200e4310800b1229017e01780390b621884803800b00bd00e601c805d8042280a01cc0390c8200bc07381b313de190407381b3054a01fa01cc05d005e190401c82ab14b20a947fb40398c8200bc01f805d08b6191c21386490c5600e45398abb152225844d040398a6a00fc01c89f7054a270a02ec02f007e190422d8647084e039c310827306b22aec09182ab0a6a2a4410c81731c0e282a00bc01720e500e617c87390eb21d0439b8ff5149e2712017c64113cd005e1b88f6700ba00fc0f881f3002e282433581b5005d005e02e801506e2005c01c405d802a0dc402e8ffd0072282202ec37100ba192464f8063107e15b40d7405d802a0dc402e81b10cd600e601c80d080bb0dc450880bc80ab06544588b611ae5008632780550f3a008402e852303ca1afc052405d80aa008404a822d054a011403483711ece003c036839d06ee0b8c02e80e2804301d4034864f06e201e419d802080f30154022837100d228243d887a90f1e0e740e7834d00ba025203ac06903cd015602a8209010e3a2202ac37100a900e61cb803880db071c1ba837102be3d9c0628a9280d30dc47b3831f0c9e0154034866b06760bec13b80bb108101a602a81ba8093039c2c588ce808b01140244067895a12845aa4049809227442dc865900ce186c2c580e705ca13b40348109211d01a619d875e80cf162c19d85b905ca025c034858500da180c4e8806720b20d141a088f902922e1421c8189065a3b3c714842280db0af477b85f280d3162c4e8806880930c8c2dc8659012e0b940248fdb0e3a01b42c280812071012619185b900ea020c82c858500f201242118623070e1552041c045013501e603a8fc5045a08ac25185850093025c02483450b720b9403c84df1dee168c82e4079810201e203ac58b217e039c30d89830b720c8c5c540498646027c7aa85b90f66025c17280e7014601246fc81f700ea3904308858501e63e9404180a701f6108c2a8859e814f379431f80a709bd028e033809b8b160cea04bc58b06e2028a036c2e5180a1152034c33b018100060348001161a01b406f8b1280db00042c38b0c800342b40908b11000216f408d4001a15a01a417d8097162619140368b1500023eb43bd877d0e6619f405c809b161d02e629c80f4813701b458a863502422c4429a855d07be198a000c06905f60d7c7ae8b0f01360a84000409b82422c4403482fb00da242458a400180d20c240908b1100da2c5417d835f1eba2c3c29a834904ba16543a1877d1f5607041b187010e7e1d3c40085f901ee1064000409780da2c54034830902422c4440080b91b821dac1af867d05f6025c4fe8f5d06920eec5874097a06e07040a6900f05420b4420c809680db044c2ab806902422d0403689fc812f3cdc0004069824a2c3456e80690466269a034cb05024a2c340908b11012e2c5406c87510e662b7431e85c100d22c1a04bc12116222c142208a03162604945868add14f2269c4d1823306b227f404d812902a2444c5838b4f0796025c281876101a61544095409785be025c2d78c068253280c5898125161a2c1c5a786a0813704845888125161a29e456e89a706b227f411f809b0237046c58741258b0e044a090c58b0225047639f8dbf1369046e012893a8227280c5894111820a1bf206bc0d702410416115822081db405432c8127015607ac66440df85f614dc32581e501be03b47f680f584d615f400984d5140d03b606f81e5229a14dc32582fb0c5207a42f280df03ca453429b864b05f618a40f4858501da025411180c70b62030c3b5867d0db6079424d89a904b609541f582310b0617fa076c49b1469037e1ac806481af0bec063836b02e90196248809500ca428a06ace77009e1552037c0e700de427c08288b481870354328863103ca) (ReplayFast.packedGroup 6 0x12007c005003e11f423c80650cae40a4007801500fa0cf41e4877500d6152c2d280490b0e2d3c1ea80cd143602a47ed825d129625140748942803f007c30e88da803f11f403e833d003e37c408f401f88fa003c8148625224d003e00288a509ce195c00f8015078a11f4025805700a2003c4038297079e0f4c15880cd0b120bca00bcda907c63052007c05900ae014419e88070c1e1132005c005000614c4889805c800b00140054009811e0222002c005076e0024273879d0012008c1db8009137a0024073800f016600240f8833b1ee2399c06787cb0af6022c7ff400f802e192c06b4009801201ec0074009801202ca00bc05301321632006c019005d002e04180aa800b001409f8087002d00160508005002d0026048802b03f9001671180c70146003404d8e2304e600fc0058f070012031c80a80a52236037403f800d0146192c0a080ad06d63d6417d81cb066601142f780a7000a0a040d6809d004e099c1348537007601c4593818f222602fc01a8119010a01cc5d18baf17520abc075408580ee110404240a7a02a09cc711803f0012029404e86f4814b028c80a812707ed003600680a39c46014a04dc0a11eb20ecc141828507ee03b44f340098012017c3ce4009801201ee015835b0136125403d40a1805602aa04ec1c32235026686080b2812b304c25b8c1481270fac5fc408d811a34641f58bc4811b0f7c04640918b6215e2046c3e3178d0226049807880bb14ac1b4808a807f0264513802b011a028c01f809903e236ac04c802b01420234051803f011202541af83710122017431c809d1cce0b1422082ac813b00ac046809d0147433404cc02b026e00ac0c94083827e00ae01582a513cd008e011901500d202ca011c0a701ce008c04180988047017c0f880690046069a04fcbb907c633aa011c1f109d20cec011409d807e0cea041c3590105008e1cf865901fa0a34011402f80ca00ba04bc01900ca11ea045c4b50a29020625a846a80ff12d41ff402189b2008203cc4dd004101b6267802080d30604010406589c6008202fc4e1004100fe063806880730124416401b820a006a012c0491329004e00187ac8017012429640098b72002405a80130016059a009c4950145002e007900700da02aa004c09f00fe003c009800b009206cc00480790b7a14d42dc8025012e25841018021213a059a012c55700920de2009c0490366002403c85bd0a6a16e441180a302ce12ec01c400f811601240d9800f0026025c0068adf091e028a009c00900f206cc04f85b90c72028c009909d05ea0082009c0a302ce13d4422400f816a027c2dc808b0bea170402f807900fe004c0b3909d104600840078ade802702d429a808b0b82080c01f80970e9e04743a6400f8a6a18d40aa83ef08ba1d0439e8fd71281002600480490365002605285f5004a02ac063800f012e022c03f80090bea02d404e8576801316cc13585f5014a0094055800f0116002406380970c720204010853f00260fb403287790cbe13dc05140658bea0294032808b001e009405540658e4a02040108f75014500260048064804f002401340b58012109a059c00907f502b60048488815700246db40a780122082052c0090fe1028e0048aae8143002450e409f80122a4204dc00912e90266004890c812f0024539409580122972048c00914c1023600487d48117002456d4089801227da042c0091361020e004892480ff00244d0407b8012259200bc33b002d01e600482ab1fee002403c82ab054a2c9203cc009170607f401584a116b501760048a5d14b216fc530401988c20082004c00900320c82004c01903ca305c02e85b30092002203ac07514a20b4c502407585920b34595401981be0062029c0450b1900fe07090af152d00e65988020805f135c010401b8b720bec115826907723d64159400d9e0e0bec0888f8480070224001807b00060434320800d0a921af2006c085005e0df470f8ad11bc6000c027810d00a613a400685251aee07bc08b8e1f103a15b4041400d805e0df470f8de30006013c029801500f200fc3208531001a180c6e5801b00b6056405682270b0e152443a8683058215347e085ab1059006e0b884d107560762001cde3002a0cdc320801b000619a200dc039005e01e400a82ed1bc60cdc086801b00a601fa01ccde3002a00bc19b810d0036014c32085891e2e00e4334833d1d46112c04180748007071c2b580030349020e4b9823d200901fe6f18015066e01d40598319062a020c05a85dc805f01e400a898080371bcc0178dcd218e38a400d807f0346021603c8015122901fe01f808d01560a22017c01500f2224c017405380f219047a28e2d0aa2014c03f833d1d9e17f4109405380a601e46f180150b160bb42a8854f0b0e38b47a2803f0c821a7478c81d71046374c6ea90070cda444c0c3823b1c920634042812b0636022c2e380768117022c16482cd128d022e48388fa810b13440ac405380f215442c380531c522d3c74d833c80f301e404285210f39021600a909505ed01e603f8085171a01e2042ce7700f101fe2c38b4e80f301e404280fd0216041c08182e3019a224c14b808b169e3d0c03f408b8a62139c6f1803f0c820cf470685490132067a042c07903be005482840838c82387c2b1856d0d7a371a03cc079100e1e7203cc0790cae))) (q (q (ReplayFast.packedGroup 6 0x1bc3048019001614aa003c0091e3e0084007802b000e01cc008854d09010046010802b000e1a4c012835f1e3e153c014802d0026006c09d8075000a051c0eb843d0c122a9c06280b1002a1a0c17880768013008417d80270022132c004802b018e025405581c52245002601082fb0012009445c40098022006c0138009037a0cf2004c0170012007a018c027001e06f423c40098042004c00780ad00ba010c00c800900f1005e00884cb00420bec01380db06f60ccc015824480230084009801b001e025c0188033038635b4021801109a2008c4c180168067008417d88c30063003c23d8465012e0084009801b02ae0254268805d00460994017c3d9002d00b678380208007000c00780c9019a3144045801902f10046007847b08ca025c021809d0a55002e007800b04c900260328019114a11e4004809b07521d4c096400580560012003c011000d00a60d78006804f028400340258636001a00ec3590105004e3ad8013000e007400783190146026c160856d1ebe00e200ec00706320c7404d80a3025e389c0528d3f000602440dc84cb0ada0b0401c858f0436085c1008031005a0124040801d00da16ac2d98089017a21cc6448c9b193a31fc08a829d0d7100860228006803b09cc0234007803a001c014401d803a00ec0124007803a018c64c80b900760094003852113ea444404f8027006a121c0104027803a001c292852113ea02e4888803d007600940318c991ae2012405f4007807600740128063000e00d401083cb0092005600a8989010e0b3c03b402180760082003c03b003a00940318c99000e35c4010c0490189001e00e80631932362c042861f0172001c242803709ee33ac2938f5b004100963078088803b018c02b803b005e007401480891e52009a00ec057007600bc0128e571f9238b47a2804d003a00ca012c057010a187430f83df07ca013c6bf88db1df60092027c057009e00ba01dc03b010a18742dc80d480770124031802f00ae0304031802f00ae32641068053054a0ff42a8854d0531001e0318006806b0f7c1ed83e300ae35bc7158bec800f02a401d80a900a2001c01a82bf0172078a01ac03501520144003c007046602e453a835300fd00d605c82488053015402780550052113402b83df07ca38a46bf8d6f1bde01ac3dd80350bee2ce424a8b3c8053015473a805700be009e1ef83e5010a026c0548d7f004e02dc014405f809e0156024806300a71134017805680772b3c1a9807a806f13bc27b805f0a5500d61f28d86805f00bc1ef8fe1012500be1f283eb17ed00a61ef8d7f087210dc6c28d7d0a320392012c52909d214bc01286f3067a017c01480b300c100a6012852909d214bc02f833d002e383404e8029005e02341f184b71b4d00a61ef83eb0075009629484e9005602ea00ecaed0019006e00782ea801b00342d880c3001e1962006c049006200a400e801b0186003c338802b001a033406480cb0bda028c0128037069601740344025803a00a400d802b019a032c2f680a30062014c061800f00aa003406480af00ba01f200dc049018600ac01280a7003600d2012c0cd0192026400180251f6225e201ac01d005200b43b880490186003c02a80cd001a03241be80350032022c62880af83fa113405740c380920334018802b07ae0034855833d01fe113406189211e69030e855853d008d0156066803100560f5c08580fd067a01242a8854d139e0222006c031019a0f3c0848101067a42ac015810901a20334064800d064e07bc067400d80920424080833d01a20334065876700aa005c061800d13f609bc4354017802e0fac1ef8c108187034c27980c281a713c427b80e481a300ac00181090202033401883d7067a15340488f1f2155033e045807d8996025a03ac00f20c1001603e800f0096418419e40038006001200ac01500e900460088004818f005478e40c5802a26a2061c015163102c600a80b0818300540a840bf802a056205ec01503b500960128004817700544eb40b9916e001205bc015164502d600a90ac8167005436e401380260012056c015091502ae00a817e8153378c00240a7802a3f8a052cad10009028e70f80048143194c002409b8c8a001204cc6410009000600a8000812b00540fa4091802a07e2047c01510a5022600a82ec810f00544d540858caa0012041c01510dd01fe00a8ae080f700545974073802a151a038c0150002019e254805a807f00fc48b405780ce015c6c4406780c6019c4cb8bfa80cf018c1f48fe11b05018e339800480af0f8c1ed8bfb009e360a02ac01501ca12540fd40538ce2043a028c0151175012e0078066808f005448a4045802a0cda01fc01506ae000201dcc11181a12dc5e24015802a001201ac949000900be04a8bc68057161c002402380462d7446f402389ee008a013c0050b120f52011c4f3118d003e00284eb09ce195c00a81f90b16161c00f800f0ca600ac23984771fc2013c2a48551004618a40788c5309a2009a015c95107a60cf403e8b3501a9003e00284e7003e161c2c5801509d607e432b86550c3e187432280d50056003c23e833d05da440c05b803d00a900ae00286570caa187406a84e7003e161c7f08b5e804f001400a82ed032a001400a81f901dd008e0028657001e00546818337067e15240318628801f051c007801f808e) (ReplayFast.packedGroup 2 0x1c006800302120cf400283c51035000e00d8009000e000c005801f0679002e0108009000e002c00d800d005a0bec013847500b20eb409c80308017006c0048007019a03240108013001e009c04b847b00ba022c31186bd09a2008c01740098056012a003c0210026006c00780091e3e001c2a6833d08f2)) (q (ReplayFast.packedGroup 1 0x12003c00506a6001c00284a90039001e00180b4800b0014001805b09f212a4152803e800b000c002806713b100161aa80710007003c00d802d0012) (ReplayFast.packedGroup 0 0x38041000a0d6c0018009000212a4047400986a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25985 : (runProg 6 (evenMask 217) (s25985,get4 s25985 0) p25985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4429,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5239,Z811,Z811⟩,⟨(R Z1922 u102 102),Z6848,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4783 u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R Z5347 u90 90),Z1106,Z1106⟩,⟨(R (R Z2188 u108 108) u122 122),Z7040,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3351⟩,⟨⟨(R u71 Z365 71),(R Z4928 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5504,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2430,Z7299,Z2430,Z2430⟩,Z3611⟩,⟨⟨(R u93 Z635 93),(R Z5060 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1595 93),Z5846,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2659,(R Z7742 u28 28),Z2659,Z2659⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4594 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5268 u107 107),Z859,Z859⟩,⟨(R u7 Z1993 7),Z6889,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z285,(R Z4806 u76 76),Z285,Z285⟩,⟨(R u7 Z1137 7),(R Z5380 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7074,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3390⟩,⟨⟨(R u65 Z427 65),(R Z4948 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z5628,Z1381,Z1381⟩,⟨Z2482,Z7404,Z2482,Z2482⟩,Z3713⟩,⟨⟨Z693,(R (R Z5086 u84 84) u90 90),Z693,Z693⟩,⟨(R u1 Z1663 1),(R Z6738 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z7809,Z2758,Z2758⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4699,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5290,Z958,Z958⟩,⟨(R u36 Z2042 36),Z6925,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z316 7),(R Z4866 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5399 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7136 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4984,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R Z5747 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),(R Z7524 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),(R (R Z5161 u84 84) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),Z6761,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2830,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),Z5312,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2115 121),Z6976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4894 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1217,Z5442,Z1217,Z1217⟩,⟨(R u126 Z2377 126),Z7208,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨Z548,(R Z5022 u107 107),Z548,Z548⟩,⟨Z1560,(R Z5794 u107 107),Z1560,Z1560⟩,⟨(R Z2638 u52 52),Z7605,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3854⟩,⟨⟨Z779,(R Z5203 u90 90),Z779,Z779⟩,⟨(R u36 Z1825 36),Z6801,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2865,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4455,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6858,Z1931,Z1931⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4789 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5363 u90 90) u102 102),Z1114,Z1114⟩,⟨Z2207,Z7053,Z2207,Z2207⟩,Z3357⟩,⟨⟨(R u71 Z369 71),Z4933,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5609,Z1341,Z1341⟩,⟨Z2443,Z7314,Z2443,Z2443⟩,Z3647⟩,⟨⟨Z652,(R Z5068 u84 84),Z652,Z652⟩,⟨Z1606,Z5864,Z1606,Z1606⟩,⟨(R u116 Z2697 116),(R Z7749 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4615 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u50 50),Z5274,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u71 Z2007 71),Z6893,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z295 u102 102),(R (R Z4829 u76 76) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7084,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3424⟩,⟨⟨Z436,Z4956,Z436,Z436⟩,⟨Z1388,Z5637,Z1388,Z1388⟩,⟨(R (R Z2501 u108 108) u128 128),Z7427,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3738⟩,⟨⟨(R Z703 u94 94),(R (R Z5118 u84 84) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z6742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2769 u125 125),Z7824,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z5295,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2064,Z6932,Z2064,Z2064⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4871 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R Z5408 u90 90),Z1193,Z1193⟩,⟨Z2326,Z7153,Z2326,Z2326⟩,Z3491⟩,⟨⟨Z503,Z4989,Z503,Z503⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5754 u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7547,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3824⟩,⟨⟨(R u71 Z740 71),(R Z5183 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z6779,Z1765,Z1765⟩,Z2842,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4761 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),(R (R Z5318 u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2128 121),Z6986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4904 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,Z5466,Z1228,Z1228⟩,⟨(R u126 Z2390 126),Z7241,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3528⟩,⟨⟨(R u44 Z555 44),Z5032,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1579 u29 29),(R Z5801 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u116 Z2644 116),Z7624,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3861⟩,⟨⟨Z788,(R Z5211 u102 102),Z788,Z788⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6811,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2872,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4523 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z5259 u102 102) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6866,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4794 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5371 u90 90) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2245 44),Z7060,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R Z4937 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),Z5614,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2451,Z7338,Z2451,Z2451⟩,Z3665⟩,⟨⟨Z663,(R Z5072 u84 84),Z663,Z663⟩,⟨Z1637,Z6716,Z1637,Z1637⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4639,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5278 u107 107),Z917,Z917⟩,⟨(R u71 Z2016 71),Z6898,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4852 u76 76) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z5389 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2261 44),Z7099,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3430⟩,⟨⟨Z456,Z4961,Z456,Z456⟩,⟨Z1392,Z5648,Z1392,Z1392⟩,⟨(R (R Z2506 u108 108) u128 128),Z7461,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R (R Z5146 u84 84) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6749,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7847,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5304,Z976,Z976⟩,⟨(R (R Z2079 u100 100) u102 102),Z6938,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4875 u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R Z5412 u90 90),Z1198,Z1198⟩,⟨Z2334,Z7179,Z2334,Z2334⟩,Z3503⟩,⟨⟨Z519,(R Z5005 u102 102),Z519,Z519⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5760 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7581,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3828⟩,⟨⟨(R u71 Z748 71),(R Z5189 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1814 u100 100),Z6786,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2851,Z4243⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4773 u76 76) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1072,(R Z5324 u90 90),Z1072,Z1072⟩,⟨(R (R Z2161 u46 46) u58 58),Z7003,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4912 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,(R Z5474 u107 107),Z1232,Z1232⟩,⟨Z2402,Z7267,Z2402,Z2402⟩,Z3550⟩,⟨⟨(R u44 Z564 44),Z5038,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u93 Z1583 93),(R Z5810 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 Z2648 116),(R Z7690 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3868⟩,⟨⟨Z800,Z5215,Z800,Z800⟩,⟨Z1893,Z6832,Z1893,Z1893⟩,Z2876,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4551 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5264 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z6885,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z268,(R (R Z4798 u76 76) u90 90),Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z5375 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u44 Z2249 44),Z7069,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z4943 u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5618 u107 107),Z1372,Z1372⟩,⟨(R u44 Z2459 44),Z7378,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3675⟩,⟨⟨Z685,(R (R Z5078 u84 84) u90 90),Z685,Z685⟩,⟨(R (R Z1654 u94 94) u128 128),Z6733,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7777,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R Z5284 u107 107),Z942,Z942⟩,⟨(R u71 Z2022 71),Z6919,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4859 u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R Z5394 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,Z7121,Z2313,Z2313⟩,Z3446⟩,⟨⟨Z473,Z4965,Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5722 u102 102) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7494,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3787⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z6754 u28 28),Z1706,Z1706⟩,(R u126 (R u114 Z2816 114) 126),(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4744 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5308,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4884 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,(R Z5416 u90 90),Z1205,Z1205⟩,⟨(R Z2344 u125 125),Z7195,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3510⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5017,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5781,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2630,(R Z7591 u28 28),Z2630,Z2630⟩,Z3835⟩,⟨⟨Z770,(R Z5198 u90 90),Z770,Z770⟩,⟨(R u36 Z1819 36),(R Z6796 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2856,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4779 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,(R Z5342 u90 90),Z1088,Z1088⟩,⟨(R (R Z2183 u108 108) u122 122),Z7024,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3326⟩,⟨⟨(R u71 Z361 71),(R Z4921 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5486,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,Z7294,Z2418,Z2418⟩,Z3575⟩,⟨⟨(R Z625 u29 29),Z5052,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1590 93),Z5831,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,Z7713,Z2655,Z2655⟩,Z3882⟩,⟨⟨(R Z807 u76 76),Z5221,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1914,(R Z6841 u28 28),Z1914,Z1914⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z6849,Z1923,Z1923⟩,(R u116 Z2910 116)⟩,⟨⟨Z194,(R (R Z4784 u76 76) u90 90),Z194,Z194⟩,⟨Z1108,(R Z5348 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2194 44),(R Z7043 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),Z4929,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5507,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2435,Z7300,Z2435,Z2435⟩,Z3613⟩,⟨⟨(R u93 Z641 93),(R (R Z5062 u84 84) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1597,Z5848,Z1597,Z1597⟩,⟨Z2665,(R Z7743 u28 28),Z2665,Z2665⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4603 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5269,Z864,Z864⟩,⟨(R u7 Z1995 7),Z6890,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z287,(R Z4810 u76 76),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5381 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2254 44),Z7075,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R Z4949 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5630,Z1384,Z1384⟩,⟨Z2484,Z7412,Z2484,Z2484⟩,Z3733⟩,⟨⟨(R Z699 u94 94),(R (R Z5087 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),Z6739,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z7811,Z2761,Z2761⟩,Z4115⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z5291,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,Z6926,Z2044,Z2044⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z317 7),(R Z4867 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5400 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2321 u61 61),Z7145,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3471⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4986,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5748 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),(R Z7526 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨(R u71 Z733 71),(R (R Z5162 u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1746 114),Z6764,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2836,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4755 u76 76) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5314 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6977,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z334,(R Z4895 u76 76),Z334,Z334⟩,⟨Z1222,(R (R Z5455 u102 102) u107 107),Z1222,Z1222⟩,⟨(R u126 Z2380 126),Z7216,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨(R u44 Z550 44),(R Z5024 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1574 u29 29),(R Z5795 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2640 116),Z7607,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3858⟩,⟨⟨Z780,(R Z5205 u90 90),Z780,Z780⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6807,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2866,(R Z4285 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4459,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1937,Z6860,Z1937,Z1937⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z5365 u90 90) u102 102),Z1115,Z1115⟩,⟨Z2209,Z7054,Z2209,Z2209⟩,Z3372⟩,⟨⟨(R u71 Z370 71),Z4934,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨(R Z2448 u107 107),(R Z7322 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3649⟩,⟨⟨Z653,(R Z5069 u84 84),Z653,Z653⟩,⟨(R u30 Z1609 30),Z5868,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 (R u114 Z2703 114) 116),(R Z7751 u28 28),(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4619 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z897 114),Z5275,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2010 71),Z6894,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3018⟩,⟨⟨(R Z296 u102 102),(R Z4830 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2258 44),(R Z7085 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3425⟩,⟨⟨Z440,(R Z4957 u107 107),Z440,Z440⟩,⟨Z1389,Z5644,Z1389,Z1389⟩,⟨(R (R Z2503 u108 108) u128 128),Z7437,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3739⟩,⟨⟨(R Z704 u94 94),(R Z5122 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),Z6743,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2770 u125 125),Z7826,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4733 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5296,Z969,Z969⟩,⟨Z2076,Z6933,Z2076,Z2076⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4872 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R Z5409 u90 90),Z1194,Z1194⟩,⟨Z2328,Z7155,Z2328,Z2328⟩,Z3498⟩,⟨⟨Z514,Z4990,Z514,Z514⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5756 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2590 114) 116),Z7558,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3825⟩,⟨⟨(R u71 Z742 71),(R Z5184 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1773 36),Z6780,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2847,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4765 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5319 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R Z6993 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z4905 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),Z5470,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),(R Z7250 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨Z557,Z5033,Z557,Z557⟩,⟨(R u93 Z1580 93),(R Z5807 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2645 116),Z7636,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3862⟩,⟨⟨Z794,Z5212,Z794,Z794⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6813,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2873,(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4535 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5260 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6869,Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4795 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5372 u90 90) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u44 Z2246 44),Z7061,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R Z4939 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5615,Z1368,Z1368⟩,⟨(R Z2452 u107 107),Z7340,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3670⟩,⟨⟨Z679,(R (R Z5073 u84 84) u90 90),Z679,Z679⟩,⟨Z1638,Z6726,Z1638,Z1638⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7762 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5280 u107 107),Z926,Z926⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4854 u76 76) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5390 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7100,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3441⟩,⟨⟨Z459,Z4962,Z459,Z459⟩,⟨Z1393,Z5649,Z1393,Z1393⟩,⟨Z2507,Z7469,Z2507,Z2507⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R (R Z5148 u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2807 126),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4738 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z5305,Z982,Z982⟩,⟨(R Z2080 u102 102),Z6939,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z326 71),(R Z4876 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1200,(R Z5413 u90 90),Z1200,Z1200⟩,⟨Z2336,Z7189,Z2336,Z2336⟩,Z3505⟩,⟨⟨Z531,(R Z5010 u102 102),Z531,Z531⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5761,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u114 Z2605 114),(R Z7588 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3829⟩,⟨⟨(R u71 Z749 71),(R Z5191 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6788,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2853,Z4247⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4774 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1076,(R Z5325 u90 90),Z1076,Z1076⟩,⟨Z2167,Z7017,Z2167,Z2167⟩,Z3317⟩,⟨⟨(R u7 Z342 7),(R Z4914 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),(R Z5478 u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2404,Z7273,Z2404,Z2404⟩,Z3568⟩,⟨⟨Z599,Z5039,Z599,Z599⟩,⟨Z1586,Z5818,Z1586,Z1586⟩,⟨(R u116 Z2649 116),(R Z7692 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3875⟩,⟨⟨Z804,Z5218,Z804,Z804⟩,⟨Z1894,Z6833,Z1894,Z1894⟩,Z2877,(R Z4311 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4554 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z5265 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z6886,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z269,(R (R Z4802 u76 76) u102 102),Z269,Z269⟩,⟨Z1129,(R Z5377 u90 90),Z1129,Z1129⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7070,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3385⟩,⟨⟨(R u65 Z421 65),(R Z4944 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5622 u107 107),Z1373,Z1373⟩,⟨(R u44 Z2461 44),Z7383,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3677⟩,⟨⟨Z687,(R (R (R Z5079 u84 84) u90 90) u107 107),Z687,Z687⟩,⟨(R (R Z1655 u94 94) u128 128),Z6734,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2748,Z7798,Z2748,Z2748⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4667,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5285,Z943,Z943⟩,⟨(R u71 Z2023 71),Z6920,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z312 7),(R Z4861 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R Z5395 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7123,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z484,Z4981,Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5730 u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7512 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3789⟩,⟨⟨(R u7 Z720 7),(R (R Z5157 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z6756,Z1712,Z1712⟩,Z2825,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4746 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5309,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z6964,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3211⟩,⟨⟨(R u71 Z330 71),(R Z4886 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1207,(R Z5417 u90 90),Z1207,Z1207⟩,⟨(R Z2345 u125 125),Z7197,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3512⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5018,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5784,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2632,(R Z7592 u28 28),Z2632,Z2632⟩,Z3837⟩,⟨⟨Z771,(R (R Z5199 u90 90) u107 107),Z771,Z771⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6798,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2859,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4780 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1099 u54 54),(R (R Z5343 u90 90) u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7026,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3328⟩,⟨⟨(R u71 Z362 71),Z4922,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5490,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2423,Z7295,Z2423,Z2423⟩,Z3579⟩,⟨⟨(R u93 Z628 93),Z5054,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1591 93),Z5835,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,Z7715,Z2656,Z2656⟩,Z3883⟩,⟨⟨Z808,(R Z5236 u102 102),Z808,Z808⟩,⟨(R Z1919 u102 102),(R Z6843 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5242,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,(R u116 Z2911 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4786 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R Z5350 u90 90),Z1109,Z1109⟩,⟨(R u44 Z2196 44),Z7046,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),Z4930,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1305 30),(R Z5598 u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2437,Z7301,Z2437,Z2437⟩,Z3644⟩,⟨⟨(R u93 Z644 93),(R (R Z5064 u84 84) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1598,Z5850,Z1598,Z1598⟩,⟨(R u116 (R u114 Z2693 114) 116),(R Z7745 u28 28),(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4607 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5270,Z869,Z869⟩,⟨(R u7 Z1996 7),(R Z6891 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z290,(R Z4811 u76 76),Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2255 44),Z7077,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R Z4950 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5634,Z1386,Z1386⟩,⟨Z2489,(R Z7413 u28 28),Z2489,Z2489⟩,Z3735⟩,⟨⟨(R Z701 u94 94),(R (R Z5093 u84 84) u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),Z6740,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u125 125),Z7816,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z5293,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2047 36),Z6927,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4868 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5401 u90 90),Z1182,Z1182⟩,⟨Z2323,Z7146,Z2323,Z2323⟩,Z3472⟩,⟨⟨(R Z491 u90 90),Z4987,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1487 93),(R Z5749 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),Z7532,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩,⟨⟨(R u71 Z736 71),(R Z5170 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1758 114),Z6772,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2838,Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5316 u90 90) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2119 121),Z6979,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3255⟩,⟨⟨(R u7 Z335 7),(R Z4897 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,(R Z5460 u102 102),Z1223,Z1223⟩,⟨(R u126 Z2384 126),(R Z7217 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨Z551,(R Z5027 u107 107),Z551,Z551⟩,⟨(R Z1577 u29 29),(R Z5797 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u116 Z2642 116),Z7613,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3859⟩,⟨⟨Z783,(R Z5206 u90 90),Z783,Z783⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6808 u28 28),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,Z2868,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4463,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z5246,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6863,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2920⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4791 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z5366 u90 90) u102 102),Z1118,Z1118⟩,⟨(R u44 Z2243 44),Z7055,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3373⟩,⟨⟨Z386,Z4935,Z386,Z386⟩,⟨Z1358,Z5612,Z1358,Z1358⟩,⟨(R Z2449 u107 107),Z7326,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3651⟩,⟨⟨Z654,(R Z5070 u84 84),Z654,Z654⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7754 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),Z5276,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2012 71),Z6895,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z297 u102 102),(R Z4835 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5387 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z7096,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3427⟩,⟨⟨Z452,Z4958,Z452,Z452⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨(R Z2504 u128 128),(R Z7446 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3752⟩,⟨⟨Z705,(R Z5126 u84 84),Z705,Z705⟩,⟨(R u65 Z1695 65),Z6745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z7831,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4734 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5297,Z971,Z971⟩,⟨(R (R Z2077 u100 100) u102 102),Z6934,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z322 71),(R (R Z4873 u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z5410 u90 90),Z1195,Z1195⟩,⟨Z2330,Z7158,Z2330,Z2330⟩,Z3500⟩,⟨⟨Z515,(R Z5002 u102 102),Z515,Z515⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5757 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2598 114) 116),(R Z7568 u28 28),(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,Z3826⟩,⟨⟨(R u71 Z745 71),(R Z5187 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z6782,Z1791,Z1791⟩,Z2848,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5320 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,(R Z6995 u28 28),Z2136,Z2136⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4908 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1230 u84 84),Z5471,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2396 u102 102),(R Z7256 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3546⟩,⟨⟨(R u44 Z559 44),Z5034,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u93 Z1581 93),(R Z5808 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2646 116),Z7668,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3863⟩,⟨⟨Z798,(R Z5213 u107 107),Z798,Z798⟩,⟨Z1871,(R Z6829 u28 28),Z1871,Z1871⟩,Z2874,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4539 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5261 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z6875,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z247,(R (R Z4796 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z5373 u90 90) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7063,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R (R Z4941 u90 90) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5616,Z1369,Z1369⟩,⟨(R Z2453 u107 107),Z7347,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3671⟩,⟨⟨Z680,(R (R Z5075 u84 84) u90 90),Z680,Z680⟩,⟨Z1640,Z6731,Z1640,Z1640⟩,⟨(R (R Z2741 u54 54) u61 61),Z7769,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨Z35,Z4655,Z35,Z35⟩,⟨Z938,(R Z5282 u107 107),Z938,Z938⟩,⟨(R u71 Z2019 71),Z6910,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4856 u76 76) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5392 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z7102,Z2295,Z2295⟩,Z3443⟩,⟨⟨Z461,Z4963,Z461,Z461⟩,⟨Z1427,Z5651,Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z7490,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u7 Z714 7),(R Z5150 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6751,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u114 Z2809 114) 126),(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4741 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5306,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2081 u100 100),Z6940,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z4878 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R Z5414 u90 90),Z1201,Z1201⟩,⟨Z2339,(R Z7192 u28 28),Z2339,Z2339⟩,Z3506⟩,⟨⟨(R Z540 u76 76),(R Z5012 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5766,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7589 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3830⟩,⟨⟨(R u71 Z751 71),(R Z5193 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6793,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2854,Z4248⟩⟩,⟨⟨⟨Z162,(R (R Z4775 u76 76) u107 107),Z162,Z162⟩,⟨Z1077,(R Z5326 u90 90),Z1077,Z1077⟩,⟨Z2171,Z7019,Z2171,Z2171⟩,Z3319⟩,⟨⟨(R u7 Z343 7),(R Z4918 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1234 u84 84),(R Z5479 u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2407,Z7278,Z2407,Z2407⟩,Z3572⟩,⟨⟨(R Z620 u29 29),Z5040,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1588,Z5821,Z1588,Z1588⟩,⟨Z2651,Z7698,Z2651,Z2651⟩,Z3880⟩,⟨⟨(R Z805 u76 76),Z5219,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1895,Z6834,Z1895,Z1895⟩,Z2878,(R Z4327 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4571,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5266 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6887,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R Z4803 u76 76),Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5378 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7071,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R Z4945 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5623 u107 107),Z1375,Z1375⟩,⟨Z2463,Z7398,Z2463,Z2463⟩,Z3696⟩,⟨⟨Z689,(R (R Z5081 u84 84) u90 90),Z689,Z689⟩,⟨(R (R Z1656 u94 94) u128 128),Z6735,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2749,Z7800,Z2749,Z2749⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z5288,Z954,Z954⟩,⟨Z2030,(R Z6922 u28 28),Z2030,Z2030⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z314 7),(R Z4863 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R Z5396 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7130 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3449⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4982 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5735 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7515,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),(R (R Z5158 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1713 36),Z6757,(R u36 Z1713 36),(R u36 Z1713 36)⟩,Z2826,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4749 u76 76),Z88,Z88⟩,⟨Z1023,Z5310,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3231⟩,⟨⟨(R u71 Z331 71),(R Z4887 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5433,Z1210,Z1210⟩,⟨(R Z2346 u125 125),Z7202,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩,⟨⟨(R Z545 u107 107),Z5019,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5786,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2634 u52 52),(R Z7594 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩,⟨⟨Z774,(R Z5200 u90 90),Z774,Z774⟩,⟨(R u36 Z1822 36),Z6799,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2860,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4781 u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R Z5344 u90 90),Z1103,Z1103⟩,⟨(R (R Z2186 u108 108) u122 122),Z7035,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3335⟩,⟨⟨(R u71 Z363 71),Z4924,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5491,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2427,(R Z7297 u28 28),Z2427,Z2427⟩,Z3609⟩,⟨⟨(R u93 Z631 93),Z5056,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1592 93),Z5843,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2657,(R Z7733 u28 28),Z2657,Z2657⟩,Z3884⟩,⟨⟨(R Z809 u76 76),Z5237,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1920 u102 102),(R Z6845 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2902 u54 54) u64 64),Z4359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4451,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z819 1),Z5243,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1928,Z6856,Z1928,Z1928⟩,Z2914⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5351 u90 90),Z1112,Z1112⟩,⟨(R u44 Z2198 44),Z7048,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3355⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5608 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2441,Z7302,Z2441,Z2441⟩,Z3645⟩,⟨⟨Z647,(R Z5066 u84 84),Z647,Z647⟩,⟨Z1604,Z5851,Z1604,Z1604⟩,⟨(R u116 (R u114 Z2694 114) 116),(R Z7747 u28 28),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4611 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,Z5273,Z875,Z875⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,(R Z4812 u76 76),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7082,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3422⟩,⟨⟨(R u65 Z431 65),(R Z4951 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5636,Z1387,Z1387⟩,⟨Z2495,Z7416,Z2495,Z2495⟩,Z3737⟩,⟨⟨(R Z702 u94 94),(R Z5117 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),Z6741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2767 u125 125),Z7818,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z5294,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2054,Z6931,Z2054,Z2054⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4869 u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,(R Z5402 u90 90),Z1189,Z1189⟩,⟨Z2325,Z7147,Z2325,Z2325⟩,Z3489⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4988,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5753 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2551 121),Z7539,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩,⟨⟨(R u71 Z739 71),(R Z5175 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6774,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2839,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5317 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),Z6981,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨(R u7 Z336 7),(R Z4901 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,(R Z5464 u107 107),Z1224,Z1224⟩,⟨(R u126 Z2386 126),Z7220,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3525⟩,⟨⟨(R u44 Z553 44),Z5031,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1578,(R Z5800 u107 107),Z1578,Z1578⟩,⟨(R u116 Z2643 116),Z7615,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3860⟩,⟨⟨Z787,(R Z5207 u90 90),Z787,Z787⟩,⟨(R u36 Z1831 36),Z6810,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2869,(R Z4288 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5258 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6864,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4792 u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5368 u90 90) u102 102),Z1121,Z1121⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7058 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3375⟩,⟨⟨Z387,Z4936,Z387,Z387⟩,⟨(R Z1363 u28 28),Z5613,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2450 u107 107),Z7337,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3663⟩,⟨⟨Z657,(R Z5071 u84 84),Z657,Z657⟩,⟨(R u30 Z1620 30),Z6715,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2719,(R Z7756 u28 28),Z2719,Z2719⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5277 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6896,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7097 u28 28),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3428⟩,⟨⟨Z453,Z4959,Z453,Z453⟩,⟨Z1391,Z5646,Z1391,Z1391⟩,⟨(R (R Z2505 u108 108) u128 128),Z7454,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6747,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2800 126),Z7834,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4735 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5303,Z973,Z973⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6936 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3071⟩,⟨⟨(R u71 Z324 71),(R (R Z4874 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5411 u90 90),Z1197,Z1197⟩,⟨Z2332,Z7173,Z2332,Z2332⟩,Z3501⟩,⟨⟨Z518,(R Z5004 u102 102),Z518,Z518⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5759 u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u116 (R u114 Z2599 114) 116),(R Z7578 u28 28),(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R Z5188 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6783 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2850,Z4239⟩⟩,⟨⟨⟨Z141,(R Z4771 u76 76),Z141,Z141⟩,⟨(R u93 Z1067 93),(R Z5322 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u44 Z2151 44),(R Z6996 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4911 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),Z5472,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2401,Z7265,Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u44 Z561 44),Z5037,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u93 Z1582 93),(R Z5809 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2647 116),(R Z7689 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3866⟩,⟨⟨Z799,Z5214,Z799,Z799⟩,⟨Z1879,Z6831,Z1879,Z1879⟩,Z2875,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4543 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5263 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z267,(R (R Z4797 u76 76) u90 90),Z267,Z267⟩,⟨(R Z1127 u94 94),(R Z5374 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u44 Z2248 44),Z7068,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3382⟩,⟨⟨(R u65 Z415 65),(R Z4942 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5617 u107 107),Z1370,Z1370⟩,⟨Z2454,Z7365,Z2454,Z2454⟩,Z3672⟩,⟨⟨Z682,(R (R (R Z5077 u84 84) u90 90) u102 102),Z682,Z682⟩,⟨Z1649,Z6732,Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),Z7771,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4659,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z5283 u107 107),Z940,Z940⟩,⟨(R u71 Z2021 71),Z6918,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4857 u76 76) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5393 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,(R Z7118 u28 28),Z2310,Z2310⟩,Z3445⟩,⟨⟨Z462,Z4964,Z462,Z462⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5652,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7491 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3786⟩,⟨⟨(R u7 Z716 7),(R Z5154 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6753,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4742 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5307,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6941,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z328 71),(R Z4882 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5415 u90 90),Z1203,Z1203⟩,⟨(R Z2342 u125 125),Z7193,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3508⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5016,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5772,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2613,(R Z7590 u28 28),Z2613,Z2613⟩,Z3833⟩,⟨⟨Z758,(R Z5195 u90 90),Z758,Z758⟩,⟨(R Z1817 u107 107),Z6795,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2855,Z4251⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4777 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,(R (R Z5341 u90 90) u102 102),Z1079,Z1079⟩,⟨Z2180,Z7022,Z2180,Z2180⟩,Z3321⟩,⟨⟨(R u7 Z344 7),(R Z4919 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5480 u107 107),Z1235,Z1235⟩,⟨Z2413,Z7293,Z2413,Z2413⟩,Z3574⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨Z1589,Z5830,Z1589,Z1589⟩,⟨Z2652,Z7705,Z2652,Z2652⟩,Z3881⟩,⟨⟨(R Z806 u76 76),Z5220,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,(R Z6840 u28 28),Z1897,Z1897⟩,Z2888,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4587,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5267 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6888,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z272,(R (R Z4804 u76 76) u107 107),Z272,Z272⟩,⟨(R u7 Z1135 7),(R Z5379 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2252 44),(R Z7072 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3388⟩,⟨⟨(R u65 Z424 65),(R Z4947 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5624 u107 107),Z1376,Z1376⟩,⟨(R u44 Z2472 44),Z7400,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3710⟩,⟨⟨Z691,(R (R Z5085 u84 84) u90 90),Z691,Z691⟩,⟨(R (R Z1658 u94 94) u128 128),Z6737,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2757,Z7803,Z2757,Z2757⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4695,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,Z5289,Z956,Z956⟩,⟨(R u36 Z2041 36),Z6924,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),(R Z4865 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5398 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7134 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R Z488 u76 76),Z4983,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5743 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),Z7516,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3803⟩,⟨⟨(R u7 Z723 7),(R (R Z5160 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1714 36),Z6759,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2827,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4751 u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,Z5311,Z1030,Z1030⟩,⟨(R u57 Z2095 57),Z6973,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4888 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5441,Z1212,Z1212⟩,⟨(R Z2347 u125 125),Z7204,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩,⟨⟨Z547,(R Z5021 u107 107),Z547,Z547⟩,⟨Z1553,(R Z5791 u107 107),Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R Z7596 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3841⟩,⟨⟨Z777,(R Z5201 u90 90),Z777,Z777⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6800,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2862,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4782 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1105,(R Z5345 u90 90),Z1105,Z1105⟩,⟨(R Z2187 u122 122),Z7038,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3339⟩,⟨⟨(R u71 Z364 71),Z4927,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5493,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,Z7298,Z2429,Z2429⟩,Z3610⟩,⟨⟨Z632,(R (R Z5057 u84 84) u90 90),Z632,Z632⟩,⟨(R u93 Z1594 93),Z5844,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2658,(R Z7741 u28 28),Z2658,Z2658⟩,Z3885⟩,⟨⟨(R Z810 u76 76),(R Z5238 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1921 u102 102),(R Z6847 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z2903 u52 52) u64 64),(R Z4427 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25985 ok25985)
