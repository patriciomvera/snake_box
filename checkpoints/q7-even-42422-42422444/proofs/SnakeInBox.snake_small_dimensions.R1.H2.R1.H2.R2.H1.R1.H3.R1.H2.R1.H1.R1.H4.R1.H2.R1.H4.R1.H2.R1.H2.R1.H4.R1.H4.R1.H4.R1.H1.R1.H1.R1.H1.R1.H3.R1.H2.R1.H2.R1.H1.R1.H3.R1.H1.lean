import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17044 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908577555300404) (lf 90117) (lf 90117)) (node (lf 15906152589) (lf 882793494203629600) (lf 15906152589) (lf 15906152589)) (lf 123709555343520) (lf 1008911878707740736)) (node (node (lf 7526974222789667537028) (lf 105558888153142) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 13624729795) (lf 3178761) (lf 105557411676184)) (node (node (lf 117108525670547) (lf 1026926274868330560) (lf 117108525670547) (lf 117108525670547)) (lf 114912724082829) (lf 3359063) (lf 85765531271196)) (node (node (lf 2214846491) (lf 123153356243040) (lf 2214846491) (lf 2214846491)) (lf 47834326425623) (lf 9328558104) (lf 1080949679992946716))) (node (node (node (lf 1597603) (lf 112155958018100) (lf 1597603) (lf 1597603)) (node (lf 1433767) (lf 114360350015526) (lf 1433767) (lf 1433767)) (lf 129757943210180) (lf 9060565078)) (node (node (lf 1433735) (lf 7114244150) (lf 1433735) (lf 1433735)) (lf 12027736546106338197510) (lf 3195157) (lf 954868679756480536)) (node (node (lf 18143619768341) (lf 112158239801420) (lf 18143619768341) (lf 18143619768341)) (lf 5436465223) (lf 3408225) (lf 981870486713974812)) (node (node (lf 53330676293661) (lf 9127575560) (lf 53330676293661) (lf 53330676293661)) (lf 12691792317210438565912) (lf 85771235524636) (lf 131948911968296))) (node (node (node (lf 13221601413) (lf 7114244148) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 15570911306) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15906676941) (lf 918820090991050776)) (node (node (lf 9731940489) (lf 8855301948771138011194) (lf 9731940489) (lf 9731940489)) (lf 14564237449) (lf 3326241) (lf 116555078336536)) (node (node (lf 102814874558611) (lf 981901275053113428) (lf 102814874558611) (lf 102814874558611)) (lf 101553901350691461298487312) (lf 3457387) (lf 8412580074508629049372)) (node (node (lf 3422904355) (lf 91269397528596) (lf 3422904355) (lf 3422904355)) (lf 14832853205) (lf 131950455947304) (lf 1008922871206674472))) (node (node (node (lf 9740061028098481635332) (lf 7114375220) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35738356244535) (lf 1085497268139327664) (lf 123151745089560)) (node (node (lf 10403111059) (lf 981886981401952314) (lf 10403111059) (lf 10403111059)) (lf 120410416455883) (lf 3260743) (lf 123152148201496)) (node (node (lf 1946329101) (lf 8053932118) (lf 1946329101) (lf 1946329101)) (lf 48933972254741) (lf 3449251) (lf 1008892084881113116)) (node (node (lf 26940786663433) (lf 107762206408726) (lf 26940786663433) (lf 26940786663433)) (lf 12913153249393488019486) (lf 105562176487478) (lf 131949449314344)))) (node (node (node (node (lf 548883) (lf 1080966172666970164) (lf 548883) (lf 548883)) (node (lf 129754184581260) (lf 15570599972) (lf 129754184581260) (lf 129754184581260)) (lf 6778806339) (lf 954875276826345479)) (node (node (lf 385055) (lf 1080969471201902646) (lf 385055) (lf 385055)) (lf 11953940561512599404548) (lf 3326217) (lf 7113981976)) (node (node (lf 116558702747794) (lf 981890278997311552) (lf 116558702747794) (lf 116558702747794)) (lf 114912724033677) (lf 3277145) (lf 85767678754844)) (node (node (lf 2080595991) (lf 125352379498596) (lf 2080595991) (lf 2080595991)) (lf 12617969311018801217558) (lf 112159246352408) (lf 102258474123304))) (node (node (node (lf 2483101701) (lf 1080976068271767604) (lf 2483101701) (lf 2483101701)) (node (lf 11215908654132681310224) (lf 118758665027626) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 56631493189671) (lf 119856096542810)) (node (node (lf 7600842271574581133446) (lf 1080983764853276726) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15637995717) (lf 3227927) (lf 105560230330392)) (node (node (lf 48930482233367) (lf 981896877006602316) (lf 48930482233367) (lf 48930482233367)) (lf 6375989319) (lf 3514795) (lf 85769020948508)) (node (node (lf 123705863954589) (lf 91268860657676) (lf 123705863954589) (lf 123705863954589)) (lf 15034163412) (lf 954848892238331932) (lf 1008908577555300392))) (node (node (node (lf 1105927) (lf 119853613269044) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 1900638) (lf 1531963) (lf 1531963)) (lf 1974447) (lf 1026906483658555416)) (node (node (lf 10805715081) (lf 8265060181606887161914) (lf 10805715081) (lf 10805715081)) (lf 15638077577) (lf 3391797) (lf 119852807929880)) (node (node (lf 120409073868947) (lf 1026937271326900308) (lf 120409073868947) (lf 120409073868947)) (lf 16174948557) (lf 3441009) (lf 864776898415689756)) (node (node (lf 1351717) (lf 114359142055956) (lf 1351717) (lf 1351717)) (lf 15101305037) (lf 105562176487476) (lf 131948912230440))) (node (node (node (lf 221195) (lf 8053932084) (lf 221195) (lf 221195)) (lf 4362477601) (lf 203416228479026) (lf 3624304664)) (node (node (lf 46730922074131) (lf 1008908579166224442) (lf 46730922074131) (lf 46730922074131)) (lf 981896882577490058) (lf 3244363) (lf 1080989262411497496)) (node (node (lf 86322065875085) (lf 1008926171352268890) (lf 86322065875085) (lf 86322065875085)) (lf 1531270608053633044) (lf 3187075) (lf 981870487519576092)) (node (node (lf 12550791339) (lf 10067099670) (lf 12550791339) (lf 12550791339)) (lf 53332689952801) (lf 9060401206) (lf 116553870131252)))) (node (node (node (node (lf 1204357) (lf 105558888153140) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 7969930278730879074340) (lf 4228259887) (lf 4228259887)) (lf 6913024035) (lf 112159246712908)) (node (node (lf 1187975) (lf 112157300195382) (lf 1187975) (lf 1187975)) (lf 15369609413) (lf 3260685) (lf 918836583665713176)) (node (node (lf 30238650343447) (lf 1026926275002662976) (lf 30238650343447) (lf 30238650343447)) (lf 130305886822541) (lf 3440987) (lf 85768752496668)) (node (node (lf 6375596055) (lf 82472499068936) (lf 6375596055) (lf 6375596055)) (lf 48934106603545) (lf 119855827861528) (lf 5771788328))) (node (node (node (lf 4630683653) (lf 1008922871206674484) (lf 4630683653) (lf 4630683653)) (node (lf 16174817457) (lf 13288128574) (lf 16174817457) (lf 16174817457)) (lf 16108036324) (lf 123154362990688)) (node (node (lf 3288473613) (lf 125351439925302) (lf 3288473613) (lf 3288473613)) (lf 14027382921) (lf 3490073) (lf 1008918473160097816)) (node (node (lf 48929945329673) (lf 112158239965260) (lf 48929945329673) (lf 48929945329673)) (lf 1695947) (lf 3457381) (lf 8264979100320919928860)) (node (node (lf 123708011454621) (lf 118756651761676) (lf 123708011454621) (lf 123708011454621)) (lf 1558297154224275482) (lf 105562176487464) (lf 105558888153128))) (node (node (node (lf 581639) (lf 1026943867054456884) (lf 581639) (lf 581639)) (lf 1532058) (lf 24696987696) (lf 85769960259608)) (node (node (lf 14027071633) (lf 954865382429720634) (lf 14027071633) (lf 14027071633)) (lf 1044953874094915720) (lf 3350935) (lf 7114244120)) (node (node (lf 1286173) (lf 1026940568519524438) (lf 1286173) (lf 1286173)) (lf 16174948497) (lf 3359091) (lf 954848888681562140)) (node (node (lf 15369281669) (lf 936830092662407188) (lf 15369281669) (lf 15369281669)) (lf 14832738461) (lf 119855827861556) (lf 119854821228584))) (node (node (node (lf 1269899) (lf 102260353220662) (lf 1269899) (lf 1269899)) (lf 12953452704) (lf 25233924184) (lf 5771788312)) (node (node (lf 46730922074117) (lf 1080966173204283450) (lf 46730922074117) (lf 46730922074117)) (lf 44535388921869) (lf 3244369) (lf 864776894657396764)) (node (node (lf 121506840682637) (lf 1026940569861783642) (lf 121506840682637) (lf 121506840682637)) (lf 120960776315076) (lf 9060024331) (lf 1008892085283848220)) (node (node (lf 11879669901) (lf 10335535130) (lf 11879669901) (lf 11879669901)) (lf 1585320401054597152) (lf 9060532278) (lf 125351036895284)))) (node (node (node (node (lf 1597575) (lf 105559961894964) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 11140579366) (lf 11879702695) (lf 11879702695)) (lf 1603336999258325028) (lf 119855827861590)) (node (node (lf 1302667) (lf 116555346772022) (lf 1302667) (lf 1302667)) (lf 125908377247941) (lf 3244303) (lf 1026922976333217816)) (node (node (lf 86871553228934) (lf 105561170198592) (lf 86871553228934) (lf 86871553228934)) (lf 8707854107422429315212) (lf 3211615) (lf 837755296490635292)) (node (node (lf 10671579287) (lf 91268592222216) (lf 10671579287) (lf 10671579287)) (lf 66526963769429) (lf 131950455947288) (lf 7113965608))) (node (node (node (lf 11074084997) (lf 116556286296116) (lf 11074084997) (lf 11074084997)) (node (lf 3959857203) (lf 118760409858116) (lf 3959857203) (lf 3959857203)) (lf 1630361895557480490) (lf 85765396856856)) (node (node (lf 5435957257) (lf 8053899318) (lf 5435957257) (lf 5435957257)) (lf 14564335813) (lf 3178785) (lf 112158239719448)) (node (node (lf 1269787) (lf 1080980466318360660) (lf 1269787) (lf 1269787)) (lf 62128917192781) (lf 3457383) (lf 8855274910680699322396)) (node (node (lf 1008911880453079184) (lf 87970862596116) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14765744282) (lf 119855827861544) (lf 1080969471201902632))) (node (node (node (lf 1630343) (lf 123153356161076) (lf 1630343) (lf 1630343)) (lf 483357) (lf 16175145137) (lf 112155286634520)) (node (node (lf 1812111379) (lf 1008908577555529786) (lf 1812111379) (lf 1812111379)) (lf 58829979623499) (lf 3342661) (lf 119853881704472)) (node (node (lf 15944730714125) (lf 123153356161110) (lf 15944730714125) (lf 15944730714125)) (lf 5704933443) (lf 3252619) (lf 954848890023739420)) (node (node (lf 11208507526) (lf 91269531746326) (lf 11208507526) (lf 11208507526)) (lf 53332690001951) (lf 9060565044) (lf 1080989262411497512))) (node (node (node (lf 9887580933094851559428) (lf 102261426962486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 5033746499) (lf 3195139) (lf 6845530136)) (node (node (lf 46732801122309) (lf 954868681233039424) (lf 46732801122309) (lf 46732801122309)) (lf 1495239061920055308) (lf 3391829) (lf 1008892084880736284)) (node (node (lf 990879889489084556) (lf 1080983765390327898) (lf 990879889489084556) (lf 990879889489084556)) (lf 52232775721031) (lf 9060024344) (lf 1026906484061798428)) (node (node (lf 15906201741) (lf 10738188320) (lf 15906201741) (lf 15906201741)) (lf 123709622460577) (lf 918836587893719098) (lf 8053506100))))) (node (node (node (node (node (lf 548869) (lf 1026922976333217844) (lf 548869) (lf 548869)) (node (lf 129754184630436) (lf 91270471270436) (lf 129754184630436) (lf 129754184630436)) (lf 1013430876934635680) (lf 105562176798784)) (node (node (lf 253969) (lf 1026926274868150326) (lf 253969) (lf 253969)) (lf 1613893) (lf 3211529) (lf 116553870131224)) (node (node (lf 117108525670533) (lf 105559962075200) (lf 117108525670533) (lf 117108525670533)) (lf 112713566560397) (lf 3178841) (lf 864776894657495068)) (node (node (lf 2214846487) (lf 1080989262411513956) (lf 2214846487) (lf 2214846487)) (lf 52232641372183) (lf 9060139032) (lf 85769960898588))) (node (node (node (lf 7158066364012550996100) (lf 1026932871938015284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 118758396592166) (lf 1450033) (lf 1450033)) (lf 129757943210148) (lf 9060679766)) (node (node (lf 1695879) (lf 8053768246) (lf 1695879) (lf 1695879)) (lf 113263053914246) (lf 3227925) (lf 105558888153112)) (node (node (lf 13745439023113) (lf 981896875798642764) (lf 13745439023113) (lf 13745439023113)) (lf 6376005711) (lf 3440993) (lf 1008892084880850972)) (node (node (lf 53330676293657) (lf 15570370568) (lf 53330676293657) (lf 53330676293657)) (lf 12691900403601495457816) (lf 85770967105564) (lf 918836583665713192))) (node (node (node (lf 11074183301) (lf 131948912230452) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 13959413840) (lf 34638307581975) (lf 34638307581975)) (lf 1941733) (lf 954848888546885656)) (node (node (lf 10805715085) (lf 864793391090106426) (lf 10805715085) (lf 10805715085)) (lf 15637979273) (lf 3457321) (lf 116555346771992)) (node (node (lf 120409073885339) (lf 8855446078252865290324) (lf 120409073885339) (lf 120409073885339)) (lf 12396716473473078771728) (lf 3506539) (lf 864776897207730204)) (node (node (lf 11208532131) (lf 96766955749396) (lf 11208532131) (lf 11208532131)) (lf 14832853197) (lf 9060679720) (lf 1080980466318344232))) (node (node (node (lf 9740061028098951421958) (lf 131948912361524) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 34638576148527) (lf 811091) (lf 125351036780568)) (node (node (lf 84672462880915) (lf 1008908577958264890) (lf 84672462880915) (lf 84672462880915)) (lf 8043708269824413548682) (lf 3342663) (lf 123152416636952)) (node (node (lf 88521223397525) (lf 131949449314390) (lf 88521223397525) (lf 88521223397525)) (lf 1531272257522516036) (lf 3473785) (lf 85769021210652)) (node (node (lf 26940786647049) (lf 108861718052886) (lf 26940786647049) (lf 26940786647049)) (lf 1843297) (lf 105562444922934) (lf 102258474139700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102262634922036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 127554355183652) (lf 1433647) (lf 1433647)) (lf 6778806307) (lf 954875280248963148)) (node (node (lf 647199) (lf 105561169854518) (lf 647199) (lf 647199)) (lf 14295802051) (lf 3178765) (lf 131948911968280)) (node (node (lf 116558232961156) (lf 981890279936835648) (lf 116558232961156) (lf 116558232961156)) (lf 121510062301325) (lf 3342681) (lf 981870486713958428)) (node (node (lf 4228112411) (lf 8053932134) (lf 4228112411) (lf 4228112411)) (lf 1777753) (lf 116557292929048) (lf 105557411659816))) (node (node (node (lf 4630585349) (lf 112158239719476) (lf 4630585349) (lf 4630585349)) (node (lf 12953460911) (lf 11409276970) (lf 12953460911) (lf 12953460911)) (lf 196819494387750) (lf 1026943869403299936)) (node (node (lf 1187857) (lf 119854821228598) (lf 1187857) (lf 1187857)) (lf 13356277897) (lf 3277079) (lf 1080969471201902616)) (node (node (lf 48929945346057) (lf 1008918474770874444) (lf 48929945346057) (lf 48929945346057)) (lf 14027448523) (lf 3375461) (lf 1080949679992520732)) (node (node (lf 123708011454623) (lf 96766418878476) (lf 123708011454623) (lf 123708011454623)) (lf 1794139) (lf 85770967367708) (lf 1080966172666970152))) (node (node (node (lf 73735) (lf 119853881704500) (lf 73735) (lf 73735)) (node (lf 3959775259) (lf 936856480941473860) (lf 3959775259) (lf 3959775259)) (lf 16107815086) (lf 85768752300056)) (node (node (lf 11879456905) (lf 8855355991966666555450) (lf 11879456905) (lf 11879456905)) (lf 15638143113) (lf 3359031) (lf 123151745466392)) (node (node (lf 6862900449933387776138) (lf 116555346919508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14027432081) (lf 3457393) (lf 918820092736274460)) (node (node (lf 55528894275619) (lf 118757188632596) (lf 55528894275619) (lf 55528894275619)) (lf 15101304989) (lf 116557292929076) (lf 8053768232))) (node (node (node (lf 352267) (lf 131949449314356) (lf 352267) (lf 352267)) (lf 1581232) (lf 25233924184) (lf 105557411659800)) (node (node (lf 46731190509587) (lf 8855464078357723643962) (lf 46731190509587) (lf 46731190509587)) (lf 981897982089117834) (lf 3391821) (lf 8053932056)) (node (node (lf 121506572230805) (lf 1026940568653824090) (lf 121506572230805) (lf 121506572230805)) (lf 1531272257522401300) (lf 3219847) (lf 981870487788011548)) (node (node (lf 12550758563) (lf 15570485270) (lf 12550758563) (lf 12550758563)) (lf 53332287299617) (lf 119855827861558) (lf 5771804724)))) (node (node (node (node (lf 1597573) (lf 981890277923356724) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 1044949473765752868) (lf 3154468903) (lf 3154468903)) (lf 1876069) (lf 116557292945492)) (node (node (lf 1302673) (lf 112158239719478) (lf 1302673) (lf 1302673)) (lf 15369674949) (lf 3326221) (lf 954865381221548056)) (node (node (lf 47832447000599) (lf 1026926275271098432) (lf 47832447000599) (lf 47832447000599)) (lf 8707854109071898132676) (lf 3473755) (lf 85769020932124)) (node (node (lf 6375858207) (lf 87970057289736) (lf 6375858207) (lf 6375858207)) (lf 66526963769431) (lf 125353386082328) (lf 119852807651368))) (node (node (node (lf 4630814725) (lf 116555078336564) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607889) (lf 14496235582) (lf 132504104607889) (lf 132504104607889)) (lf 199018786078794) (lf 9060679782)) (node (node (lf 5435957261) (lf 1080989262411497526) (lf 5435957261) (lf 5435957261)) (lf 15638143175) (lf 3162395) (lf 1026932871938015256)) (node (node (lf 48930482233353) (lf 1080976068808933452) (lf 48930482233353) (lf 48930482233353)) (lf 1695943) (lf 3506533) (lf 8412553052910864777244)) (node (node (lf 864779649745649808) (lf 9396011020) (lf 864779649745649808) (lf 864779649745649808)) (lf 1558295504352788506) (lf 112159246352424) (lf 1008911876090232872))) (node (node (node (lf 1122439) (lf 123152148201524) (lf 1122439) (lf 1122439)) (lf 12550750362) (lf 202317723467824) (lf 3489988632)) (node (node (lf 14027202705) (lf 954865382698156090) (lf 14027202705) (lf 14027202705)) (lf 1044953874766020744) (lf 3178821) (lf 8053768216)) (node (node (lf 18143888236565) (lf 119854821228630) (lf 18143888236565) (lf 18143888236565)) (lf 8855446076609906966672) (lf 3391859) (lf 8043735265026314502172)) (node (node (lf 125355399856260) (lf 87970996813846) (lf 125355399856260) (lf 125355399856260)) (lf 8265136760400524181660) (lf 123154362794036) (lf 123152416636968))) (node (node (node (lf 1400971) (lf 981886979388424246) (lf 1400971) (lf 1400971)) (lf 1597507) (lf 1941725) (lf 119852807651352)) (node (node (lf 46732801155093) (lf 918839885153534016) (lf 46732801155093) (lf 46732801155093)) (lf 42336231399437) (lf 3260753) (lf 918820090991149084)) (node (node (lf 121506572181645) (lf 1080983764853375066) (lf 121506572181645) (lf 121506572181645)) (lf 120960776315028) (lf 9060122635) (lf 1008892085552283676)) (node (node (lf 15906250923) (lf 1044925284241145888) (lf 15906250923) (lf 15906250923)) (lf 123709890961617) (lf 9060565046) (lf 6845546548)))) (node (node (node (node (lf 1204363) (lf 105560230330420) (lf 1204363) (lf 1204363)) (node (lf 1450159) (lf 107763280150566) (lf 1450159) (lf 1450159)) (lf 195719848296484) (lf 123154362794070)) (node (node (lf 1433739) (lf 116556286296118) (lf 1433739) (lf 1433739)) (lf 8412670172895966150788) (lf 3260687) (lf 1080966172666970136)) (node (node (lf 86871553228934) (lf 1080969471739166784) (lf 86871553228934) (lf 86871553228934)) (lf 8707854109071898083468) (lf 3244383) (lf 864776894657511452)) (node (node (lf 1318945) (lf 96766150443016) (lf 1318945) (lf 1318945)) (lf 53332287332377) (lf 9060679704) (lf 131948911951912))) (node (node (node (lf 13221568645) (lf 123151745466420) (lf 13221568645) (lf 13221568645)) (node (lf 3557187619) (lf 15570862148) (lf 3557187619) (lf 3557187619)) (lf 16175177957) (lf 85765531074584)) (node (node (lf 3288604689) (lf 8053932086) (lf 3288604689) (lf 3288604689)) (lf 15638077637) (lf 3211553) (lf 116554004594712)) (node (node (lf 85231410240267290920763402) (lf 116556286312532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 62127843418129) (lf 3359083) (lf 837755300651417628)) (node (node (lf 1008911880453062800) (lf 7674566191972782178324) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 120960977551514) (lf 123154362794024) (lf 1080976068271767592))) (node (node (node (lf 1122313) (lf 125351439925300) (lf 1122313) (lf 1122313)) (lf 532533) (lf 16174948529) (lf 116553870016536)) (node (node (lf 1812127763) (lf 102262635151418) (lf 1812127763) (lf 1812127763)) (lf 58829979607107) (lf 3162439) (lf 1080983764853276696)) (node (node (lf 1946378261) (lf 1080989262411497558) (lf 1946378261) (lf 1946378261)) (lf 6107619411) (lf 3375481) (lf 8855392004271011168284)) (node (node (lf 11678310534) (lf 7305658333195195957270) (lf 11678310534) (lf 11678310534)) (lf 12913153249393756520526) (lf 9329000500) (lf 125352379449384))) (node (node (node (lf 81000833945388945089052676) (lf 102261695397942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 6644359235) (lf 3482023) (lf 7113965592)) (node (node (lf 83417800140907063963435012) (lf 8855392024062220468288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 114912724082885) (lf 3424597) (lf 85769020833820)) (node (node (lf 990878240020267148) (lf 1026943868396666976) (lf 990878240020267148) (lf 990878240020267148)) (lf 52232775720983) (lf 3489857543) (lf 85769021341724)) (node (node (lf 11879620749) (lf 15570567200) (lf 11879620749) (lf 11879620749)) (lf 123709823844560) (lf 102263641784378) (lf 864793387331960884))))) (node (node (node (node (node (lf 155655) (lf 102261426962484) (lf 155655) (lf 155655)) (node (lf 129754184630412) (lf 1044926384021225508) (lf 129754184630412) (lf 129754184630412)) (lf 6913040483) (lf 105562176831552)) (node (node (lf 385041) (lf 105559961894966) (lf 385041) (lf 385041)) (lf 55531042086981) (lf 3227913) (lf 5771804696)) (node (node (lf 85771907383428) (lf 105560230510656) (lf 85771907383428) (lf 85771907383428)) (lf 121509793849485) (lf 3211609) (lf 918820090991247388)) (node (node (lf 4228128799) (lf 125352379465828) (lf 4228128799) (lf 4228128799)) (lf 12617996333166656897094) (lf 102263641554968) (lf 1080949680529866780))) (node (node (node (lf 872488965) (lf 112157031759924) (lf 872488965) (lf 872488965)) (node (lf 62125695688745) (lf 11140841510) (lf 62125695688745) (lf 62125695688745)) (lf 129757741613220) (lf 8053768203)) (node (node (lf 1433759) (lf 1008926169741606966) (lf 1433759) (lf 1433759)) (lf 14027382981) (lf 3162391) (lf 1008911876090232856)) (node (node (lf 48929945346069) (lf 981896876067078220) (lf 48929945346069) (lf 48929945346069)) (lf 5302214727) (lf 3473761) (lf 1026906483658768412)) (node (node (lf 87046200935750735069642768) (lf 82472767504396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12691900407449987498008) (lf 864776899422322716) (lf 102260353220648))) (node (node (node (lf 13221666949) (lf 8053768244) (lf 13221666949) (lf 13221666949)) (node (lf 1396149973036711958) (lf 15570960464) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1941709) (lf 85767678558232)) (node (node (lf 11879456909) (lf 7822338323837052616762) (lf 11879456909) (lf 11879456909)) (lf 15638143185) (lf 3178801) (lf 1080980466318344216)) (node (node (lf 102815008776339) (lf 1008922872817385556) (lf 102815008776339) (lf 102815008776339)) (lf 14027448525) (lf 3285391) (lf 864776897476165660)) (node (node (lf 11476967587) (lf 107762072190996) (lf 11476967587) (lf 11476967587)) (lf 14832853149) (lf 9060139060) (lf 116556286296104))) (node (node (node (lf 79174032212100) (lf 8053899316) (lf 79174032212100) (lf 79174032212100)) (lf 11732417495893935505438) (lf 811059) (lf 131948911853592)) (node (node (lf 1220629) (lf 1008908578226700346) (lf 1220629) (lf 1220629)) (lf 927853687049044106) (lf 3162443) (lf 1080987063388209176)) (node (node (lf 88521223397517) (lf 1008926170144309338) (lf 88521223397517) (lf 88521223397517)) (lf 1531272257522515988) (lf 3506553) (lf 85769960734748)) (node (node (lf 1333091880732508196) (lf 114359276273686) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 53332690018385) (lf 112159246352438) (lf 105557411676212)))) (node (node (node (node (lf 1106053) (lf 918839882200645684) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 7969885242734605287460) (lf 3288719403) (lf 3288719403)) (lf 7181492323) (lf 954875276826345483)) (node (node (lf 81605370723245044590002182) (lf 954875276826345526) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 15369543875) (lf 3195149) (lf 8053506072)) (node (node (lf 954848892909928580) (lf 8412724209487914467392) (lf 954848892909928580) (lf 954848892909928580)) (lf 130306155323533) (lf 3359067) (lf 1008892084880834588)) (node (node (lf 6375596059) (lf 131949449314410) (lf 6375596059) (lf 6375596059)) (lf 53332287348821) (lf 116557561364504) (lf 112155286732840))) (node (node (node (lf 1409392645) (lf 116554004594740) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607919) (lf 114361021104176) (lf 132504104607919) (lf 132504104607919)) (lf 196819494158374) (lf 123154362843232)) (node (node (lf 1140957193) (lf 1080987063388209206) (lf 1140957193) (lf 1140957193)) (lf 14564335815) (lf 3326231) (lf 105561169854488)) (node (node (lf 18143619751945) (lf 8855464088253328293964) (lf 18143619751945) (lf 18143619751945)) (lf 1712335) (lf 3391845) (lf 85769960472604)) (node (node (lf 106113677893777) (lf 108861046964236) (lf 106113677893777) (lf 106113677893777)) (lf 52232909840411) (lf 9060122664) (lf 918839882200645672))) (node (node (node (lf 188423) (lf 1080983764853276724) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 972885277960503364) (lf 34638576050203) (lf 34638576050203)) (lf 1974385) (lf 85769020735512)) (node (node (lf 14026940553) (lf 918836586618650682) (lf 14026940553) (lf 14026940553)) (lf 1044953874766020804) (lf 3522871) (lf 125351037157400)) (node (node (lf 8043492070650799079562) (lf 1080980466318524500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 132506252353741) (lf 3482023) (lf 918820093004709916)) (node (node (lf 55528894308389) (lf 9932881940) (lf 55528894308389) (lf 55528894308389)) (lf 14832804045) (lf 116557561364532) (lf 1008926169741606952))) (node (node (node (lf 614411) (lf 918836583665713206) (lf 614411) (lf 614411)) (lf 1581216) (lf 3080313) (lf 112155286732824)) (node (node (lf 29139004497941) (lf 102262635282490) (lf 29139004497941) (lf 29139004497941)) (lf 1679437) (lf 3178833) (lf 85765396955164)) (node (node (lf 88521223348365) (lf 1026940568922259546) (lf 88521223348365) (lf 88521223348365)) (lf 121510599237781) (lf 3416479) (lf 8855419025868775440412)) (node (node (lf 837765199679471754) (lf 891795194289569814) (lf 837765199679471754) (lf 837765199679471754)) (lf 1585320401457315920) (lf 123154362794038) (lf 119852807667764)))) (node (node (node (node (lf 1204359) (lf 1008911876090232884) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 93469628776486) (lf 4228243499) (lf 4228243499)) (lf 195719848542276) (lf 1008922873824018516)) (node (node (lf 1433745) (lf 116554004594742) (lf 1433745) (lf 1433745)) (lf 14295801989) (lf 3162383) (lf 102260353220632)) (node (node (lf 84022336846697872777953286) (lf 8855464081656258527296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8117504253868195217548) (lf 3490139) (lf 1080949679992504348)) (node (node (lf 10805829787) (lf 90169080578056) (lf 10805829787) (lf 10805829787)) (lf 53332287348761) (lf 9060532248) (lf 123151745187880))) (node (node (node (lf 9463472261) (lf 116555346772020) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564880016) (lf 770110) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 199018786078762) (lf 9329115238)) (node (node (lf 2214731785) (lf 125352379449398) (lf 2214731785) (lf 2214731785)) (lf 14564253833) (lf 3195163) (lf 112157031759896)) (node (node (lf 10330573015638421454868) (lf 1008922871206690900) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1712209) (lf 3359079) (lf 837755299443458076)) (node (node (lf 1008894837821505680) (lf 15570403340) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 121510733373595) (lf 116557292929064) (lf 1026926274868150312))) (node (node (node (lf 1237127) (lf 123152416636980) (lf 1237127) (lf 1237127)) (lf 532539) (lf 202317723467824) (lf 102258474024984)) (node (node (lf 1204243) (lf 8855392020763685584954) (lf 1204243) (lf 1204243)) (lf 1044953874766004360) (lf 3195205) (lf 1008926169741606936)) (node (node (lf 18143888236557) (lf 1026943867054456918) (lf 18143888236557) (lf 18143888236557)) (lf 5839167571) (lf 3424627) (lf 8265096193911231774748)) (node (node (lf 56628540153895) (lf 90170020102166) (lf 56628540153895) (lf 56628540153895)) (lf 53332690034775) (lf 125353386082356) (lf 1080987063388209192))) (node (node (node (lf 1663115) (lf 1008908577555300406) (lf 1663115) (lf 1663115)) (lf 4765294659) (lf 1933532) (lf 123151745187864)) (node (node (lf 46731190509573) (lf 954868679890862144) (lf 46731190509573) (lf 46731190509573)) (lf 44535388872717) (lf 3342673) (lf 954848888546983964)) (node (node (lf 720662262378037388) (lf 119854821326938) (lf 720662262378037388) (lf 720662262378037388)) (lf 120960574849172) (lf 85770966892568) (lf 1008892086491807772)) (node (node (lf 11476967565) (lf 91270202834976) (lf 11476967565) (lf 11476967565)) (lf 123709890961569) (lf 9060679734) (lf 7113982004)))) (node (node (node (node (lf 1335443) (lf 1080969471201902644) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 108862791794726) (lf 11745452199) (lf 11745452199)) (lf 130307766132933) (lf 125353386082390)) (node (node (lf 1695883) (lf 123151745466422) (lf 1695883) (lf 1695883)) (lf 1630279) (lf 3326223) (lf 102262634922008)) (node (node (lf 10134634630) (lf 8855392030659290234956) (lf 10134634630) (lf 10134634630)) (lf 1695823) (lf 3277151) (lf 918820090991263772)) (node (node (lf 35736342732825) (lf 114358336749576) (lf 35736342732825) (lf 35736342732825)) (lf 66526426865689) (lf 85770966990876) (lf 8053489704))) (node (node (node (lf 10000375941) (lf 125351037157428) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 114362497499206) (lf 3959873587) (lf 3959873587)) (lf 16175177933) (lf 837755296490422296)) (node (node (lf 5436088337) (lf 131949449314358) (lf 5436088337) (lf 5436088337)) (lf 14027366537) (lf 3244321) (lf 1008922871206674456)) (node (node (lf 85232590831888008332066826) (lf 8412697198885266473044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12396644407632502292496) (lf 3391851) (lf 7822284264148849655836)) (node (node (lf 3422871587) (lf 720657310548230164) (lf 3422871587) (lf 3422871587)) (lf 14698496154) (lf 125353386082344) (lf 112158239719464))) (node (node (node (lf 9739988966106397196292) (lf 1080989262411497524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 532509) (lf 132507057856689) (lf 5771690008)) (node (node (lf 10134659219) (lf 8412697184591615311930) (lf 10134659219) (lf 10134659219)) (lf 99739700883462732043010058) (lf 3211591) (lf 119854821228568)) (node (node (lf 18143888187405) (lf 125352379449430) (lf 18143888187405) (lf 18143888187405)) (lf 1744981) (lf 3408249) (lf 954848890963263516)) (node (node (lf 26940786663461) (lf 96767089967126) (lf 26940786663461) (lf 26940786663461)) (lf 105784551419033653416149022) (lf 9060679732) (lf 131948912361512))) (node (node (node (lf 9887797105876965343236) (lf 102262634922038) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 13356277955) (lf 3514795) (lf 131948911951896)) (node (node (lf 83418980732527781374738436) (lf 954868682172563520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 121510062301387) (lf 3473749) (lf 1080949679992406044)) (node (node (lf 990879889489035404) (lf 1080987063388258400) (lf 990879889489035404) (lf 990879889489035404)) (lf 48934106488855) (lf 9060122648) (lf 1080949679992913948)) (node (node (lf 15906250917) (lf 7674728328156437577760) (lf 15906250917) (lf 15906250917)) (lf 123709823844512) (lf 105562176667712) (lf 918836583665713204))))) (node (node (node (node (node (lf 155659) (lf 102261695397940) (lf 155659) (lf 155659)) (node (lf 129753781928076) (lf 96768029491236) (lf 129753781928076) (lf 129753781928076)) (lf 7181475939) (lf 105562176946240)) (node (node (lf 647185) (lf 105560230330422) (lf 647185) (lf 647185)) (lf 11953868503918561476612) (lf 3260681) (lf 123151745204248)) (node (node (lf 954848892909928580) (lf 105561170034752) (lf 954848892909928580) (lf 954848892909928580)) (lf 130306155323589) (lf 3227993) (lf 954848888547082268)) (node (node (lf 6375612447) (lf 1080989262411546724) (lf 6375612447) (lf 6375612447)) (lf 12617996333166656897046) (lf 105562176487448) (lf 3624304680))) (node (node (node (lf 1409359877) (lf 112157300195380) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446953) (lf 15570616358) (lf 62126769446953) (lf 62126769446953)) (lf 1062977070777794724) (lf 119855827959898)) (node (node (lf 1695903) (lf 1026940568519524406) (lf 1695903) (lf 1695903)) (lf 14564253893) (lf 3211543) (lf 1026926274868150296)) (node (node (lf 18143619768329) (lf 8855419052257054507084) (lf 18143619768329) (lf 18143619768329)) (lf 6375989323) (lf 3490145) (lf 85768752513052)) (node (node (lf 106113677910173) (lf 1044925282898968588) (lf 106113677910173) (lf 106113677910173)) (lf 15101272277) (lf 918820094950866972) (lf 981886979388424232))) (node (node (node (lf 13221798021) (lf 1026940568519524404) (lf 13221798021) (lf 13221798021)) (node (lf 1396146124410372118) (lf 15571026008) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1974479) (lf 1008892084880637976)) (node (node (lf 14026940557) (lf 8043699252721969889338) (lf 14026940557) (lf 14026940557)) (lf 14564335753) (lf 3244337) (lf 116556286296088)) (node (node (lf 120409073901723) (lf 8855464092651374805076) (lf 120409073901723) (lf 120409073901723)) (lf 15101206733) (lf 3408241) (lf 8855301932278463594524)) (node (node (lf 11476983971) (lf 108861583835156) (lf 11476983971) (lf 11476983971)) (lf 15101305045) (lf 102263641554996) (lf 123151745466408))) (node (node (node (lf 106507) (lf 131948912394292) (lf 106507) (lf 106507)) (lf 1581121) (lf 679987) (lf 8053391384)) (node (node (lf 29138736029715) (lf 8855446063959214129210) (lf 29138736029715) (lf 29138736029715)) (lf 981897982156300426) (lf 3195211) (lf 123153356161048)) (node (node (lf 121506840682651) (lf 8855446081551400173658) (lf 121506840682651) (lf 121506840682651)) (lf 12544182333624451366932) (lf 3539321) (lf 8412697168098940895260)) (node (node (lf 1400875) (lf 118757322850326) (lf 1400875) (lf 1400875)) (lf 53332690018337) (lf 116557292929078) (lf 112155286749236)))) (node (node (node (node (lf 1138821) (lf 954868679756480564) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 1044946175230820388) (lf 3288719399) (lf 3288719399)) (lf 6913024067) (lf 112159246434380)) (node (node (lf 1187979) (lf 112155958018102) (lf 1187979) (lf 1187979)) (lf 14295867589) (lf 3244301) (lf 864793387331960856)) (node (node (lf 116558702747780) (lf 1008911877701107776) (lf 116558702747780) (lf 116558702747780)) (lf 121509793800333) (lf 3391835) (lf 1026906483658752028)) (node (node (lf 4228112407) (lf 81372987424776) (lf 4228112407) (lf 4228112407)) (lf 66526426882133) (lf 9060401176) (lf 116553870114856))) (node (node (node (lf 4630618117) (lf 981901273039798324) (lf 4630618117) (lf 4630618117)) (node (lf 12953460881) (lf 15570698288) (lf 12953460881) (lf 12953460881)) (lf 16175145189) (lf 1080987064931844192)) (node (node (lf 2214731789) (lf 123153356161078) (lf 2214731789) (lf 2214731789)) (lf 15638077639) (lf 3424537) (lf 112155958018072)) (node (node (lf 48930482233365) (lf 112158239932492) (lf 48930482233365) (lf 48930482233365)) (lf 13893198023) (lf 3424613) (lf 8043618171436002656284)) (node (node (lf 123705863938193) (lf 114358605185036) (lf 123705863938193) (lf 123705863938193)) (lf 1558297154224275530) (lf 9060139048) (lf 954868679756480552))) (node (node (node (lf 319495) (lf 119854821228596) (lf 319495) (lf 319495)) (lf 1532074) (lf 24696987728) (lf 1080949679992307736)) (node (node (lf 11879587985) (lf 8043735281518988918842) (lf 11879587985) (lf 11879587985)) (lf 972891882010476680) (lf 3277119) (lf 6845808664)) (node (node (lf 8043618172539877081226) (lf 1080980466855444564) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 16175079633) (lf 3506545) (lf 918820093944234012)) (node (node (lf 15369281699) (lf 15570468884) (lf 15369281699) (lf 15369281699)) (lf 14832803997) (lf 9060401204) (lf 1080983764853276712))) (node (node (node (lf 1155211) (lf 954865381221548086) (lf 1155211) (lf 1155211)) (lf 12953452704) (lf 25233924184) (lf 116553870114840)) (node (node (lf 46731190542357) (lf 102262635315258) (lf 46731190542357) (lf 46731190542357)) (lf 44535388921925) (lf 3211601) (lf 837755296490520604)) (node (node (lf 121506840682645) (lf 8855464095949909688410) (lf 121506840682645) (lf 121506840682645)) (lf 119311307415701) (lf 3383707) (lf 981870488727535644)) (node (node (lf 11879669925) (lf 91269800181786) (lf 11879669925) (lf 11879669925)) (lf 1585320401457315872) (lf 125353386082358) (lf 123151745204276)))) (node (node (node (node (lf 1335431) (lf 1026926274868150324) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 96768163708966) (lf 4228243495) (lf 4228243495)) (lf 195719848542244) (lf 116557293076564)) (node (node (lf 1695889) (lf 1008922871206674486) (lf 1695889) (lf 1695889)) (lf 15369543813) (lf 3211535) (lf 1008908577555300376)) (node (node (lf 84023517438318590189256710) (lf 105561170165824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8707800064226900869260) (lf 3162463) (lf 85769960456220)) (node (node (lf 10805829783) (lf 7969732104954111623176) (lf 10805829783) (lf 10805829783)) (lf 66526426882073) (lf 9060565016) (lf 125351036878888))) (node (node (node (lf 10000343173) (lf 1080980466318344244) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 1900606) (lf 3691421747) (lf 3691421747)) (lf 199018785882154) (lf 85764591550488)) (node (node (lf 3288473609) (lf 7114375222) (lf 3288473609) (lf 3288473609)) (lf 15637995657) (lf 3244315) (lf 112157300195352)) (node (node (lf 10330573015638421454856) (lf 1026937269984608340) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 62127843434573) (lf 3408231) (lf 837755299711893532)) (node (node (lf 1008911880453079196) (lf 82473304375316) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14765744330) (lf 9060401192) (lf 105560230330408))) (node (node (node (lf 1368199) (lf 1080987063388209204) (lf 1368199) (lf 1368199)) (lf 483381) (lf 16175177905) (lf 105557411561496)) (node (node (lf 1543675923) (lf 954865383637680186) (lf 1543675923) (lf 1543675923)) (lf 1663051) (lf 3227973) (lf 1026940568519524376)) (node (node (lf 2214830107) (lf 123152148201558) (lf 2214830107) (lf 2214830107)) (lf 6107603027) (lf 3506547) (lf 954848889755303964)) (node (node (lf 95668720124038) (lf 1044925283570057238) (lf 95668720124038) (lf 95668720124038)) (lf 53332690001999) (lf 9060532276) (lf 123153356161064))) (node (node (node (lf 1155085) (lf 1026922976333217846) (lf 1155085) (lf 1155085)) (lf 5033730115) (lf 3162371) (lf 125351036878872)) (node (node (lf 46732801187861) (lf 8412670166292385923136) (lf 46732801187861) (lf 46732801187861)) (lf 1495237412451287052) (lf 3375445) (lf 981870486713860124)) (node (node (lf 990879889489084564) (lf 119854821359706) (lf 990879889489084564) (lf 990879889489084564)) (lf 990910679573102740) (lf 85771235328024) (lf 1026906483793362972)) (node (node (lf 15906201765) (lf 118757993938976) (lf 15906201765) (lf 15906201765)) (lf 123709890896033) (lf 864793392096739386) (lf 131948911968308)))) (node (node (node (node (lf 1597587) (lf 105561169854516) (lf 1597587) (lf 1597587)) (node (lf 1433771) (lf 111061815083046) (lf 1433771) (lf 1433771)) (lf 128108474179749) (lf 9060532310)) (node (node (lf 1302663) (lf 125351037157430) (lf 1302663) (lf 1302663)) (lf 12027664488512300269574) (lf 3178773) (lf 918839882200645656)) (node (node (lf 10604437638) (lf 981896874993303628) (lf 10604437638) (lf 10604437638)) (lf 5436465227) (lf 3342687) (lf 954848888547098652)) (node (node (lf 53328528777241) (lf 118756383326216) (lf 53328528777241) (lf 53328528777241)) (lf 66526963769369) (lf 85770967089180) (lf 105557411676200))) (node (node (node (lf 11074117765) (lf 6845808692) (lf 11074117765) (lf 11074117765)) (node (lf 3557072917) (lf 13288325190) (lf 3557072917) (lf 3557072917)) (lf 1974509) (lf 864776894657298456)) (node (node (lf 5436219409) (lf 8265006138411358617658) (lf 5436219409) (lf 5436219409)) (lf 15638143173) (lf 3277089) (lf 1026937269984591896)) (node (node (lf 120407194837147) (lf 8855419056655101018196) (lf 120407194837147) (lf 120407194837147)) (lf 12396716465226540220432) (lf 3441003) (lf 864776896133988380)) (node (node (lf 6644097059) (lf 1044925283435839508) (lf 6644097059) (lf 6644097059)) (lf 15101305051) (lf 9060565032) (lf 116554004594728))) (node (node (node (lf 9740061023700435124228) (lf 125352379449396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 434205) (lf 132507057660081) (lf 119852807553048)) (node (node (lf 10403094675) (lf 981886980462428218) (lf 10403094675) (lf 10403094675)) (lf 99740291179273090748661770) (lf 3227975) (lf 1026943867054456856)) (node (node (lf 2214830101) (lf 8053899350) (lf 2214830101) (lf 2214830101)) (lf 46734814781461) (lf 3424633) (lf 981870486714236956)) (node (node (lf 22542605918217) (lf 10066837526) (lf 22542605918217) (lf 22542605918217)) (lf 12913153249393756454942) (lf 102263641554998) (lf 131948912394280))) (node (node (node (lf 13758603405) (lf 954868679756480566) (lf 13758603405) (lf 13758603405)) (lf 13624713411) (lf 3547567) (lf 8053489688)) (node (node (lf 83418980840614172431630340) (lf 981890277923536960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 130306155323595) (lf 3490133) (lf 85769960357916)) (node (node (lf 1302559) (lf 123153356210272) (lf 1302559) (lf 1302559)) (lf 52232641470535) (lf 3489857547) (lf 85769960865820)) (node (node (lf 15906250893) (lf 7969876233336327274528) (lf 15906250893) (lf 15906250893)) (lf 123709823778976) (lf 981890280943468608) (lf 981886979388424244))))))
set_option maxRecDepth 524288 in
private def p17044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c0eb4b5387aa2936287852107dd28060368327092927fe4ff83e507d628024ffca4d07d227fa5a8c9b5005a273a5a7c40714b50ec61ab83b0969b106c5a5ca5908d92d2658d8434968f11445a2c47b0ac52d0e202840d11612c16582829e9683010c085413b8312036c09d4abf80622afa59fc361074112861b0805d094203f2186c30d087e0d4a005c00b09052cf60cc80e102352cee136816f08e913ee1c684fa9673101420b4b3786aa0e341b24b358a3e14aa54ac4051529043e1e383708213043c008810896671054294853e966313e4296841508c60d8a597c42f08412cb61498376965714ec21c429985321092594c52107d92c9e0a183b8964b13542774b238aba11ba0d7c449015106a60d781a901512c8621f8474963f0e9c1fd4b1d846209ba58dc55f0a7d2c660cd826e962f050c1284b1595762c4e2888b118abe11ba587c35707652c3603780c301510106020808096170b9c175827f03752c26252848a960f02c4179802f00f92c16569805c897700d4040445b8436116c196844a8633111418c407980f212ec0d24b03816600bc17a807c87e70fcc23a4b01803e0a8a57fc0cf02da00f40ff8081021e2bf61e6847495f70f3c23a4af9953a05d2550c06b042a2a82185c30b02e2020257bc32309292bd601282f515e7017455e807a95670154559445f88be11d2578c43d08e92bbe13a829e8977123425d4aed95520692575c2f500f52b361f581a482e7031c0b9830b01012a7e24a8a9e957f0d8407e44b7822e12dc09e4aa5840211d22b7c48500bd15b613a82a08ad7101452d4569869e11822b0c17108e915660c684948aaf00dc533455582160f3c0bc455180ce2a922a6c0b9067915160338abe822b060c08a454180ce2b3202fc04b00bd01860258060827701a409d407d80ce01f209ec06902790a8602882a080f3019c03c42df80da0b7a14fc051053d045e026811685bb01b416e407b80ce01ea032c05500c914be2b08554895f158425745298ac214ba275c56d09d5141e2ac85068947156425144958ad2125223bc56908ed13962b484e48a4f14a429345158a52145227fc52909fd14ee2a685408a73153429c45318a9a14c223cc56f08f114d62b7853a8a3f15bc29a44d189a2147a285c4d10a1513d626884f489b3134426c451d8a8a1472284c5450a1112fe2a284be801715ac00544d58ad61352234c55708d111e62a88468801711e4005447788ee002a551c0db009a2a8a171c07505c50b9603a82e485d301d417441d980ae07620ebc05703ad076e02b81da83db01cc0f6411f80aa047a040c06f0101047602a811c8237015408d414d80e205320a5c07102952a4e02a803515252ba609981a495cf065c08cc05502312b962228312854701641514ae386da043a570c34906252b7e24584b38ad212ca08ac0d70242045256ec15f03492b6e0e68a5a9567065c054408d87be0234559851c8937126c0464a9d806a014c54e4ad9807229a253ac03914e92a96552807c95af0d3c2014ad580aa046c0088a9295a7136c2404ad189ba139e2b584e685cf01d41734acf819e06d2175c07505d52b36012807c893b12740464acb890a13c224ac49501192b2604684950ad2120402f45538ada154c2344ac789da0cf2562c0b500c7012c03144c7890a131a02ec04b00b92b0e025802b00b9133e2a284ce896f12a425b44d78ab2135a560c1c50409138e26884e294e305b45384aa5954a023224bc49701192a86126808d154204ea55fc04b015a01e402e8abd890a123a55dc35b07aa0ec255cc35706c52ade029803715252ad627a84d109251cde12b87368d871b0c33d883501de1c4a361c6c301da03cc3ac46c38d8603dc32644c38a9a130a559c54509352ac61ab8aaf873a2a3223ec47d09fd143e2b6850e955b0fbc53cca7908dd157e2b0855e89f315b427c44a1894215ac2414aab865a02a2554c4bd090b15642424aa781a20fe40dc448d8ad6123254ac41708d22a542954271836209c2552c4950ad2122a24cc4990119137e2ac84de80cb00dc03244a98ab212a2252c5690949152e046854b09012a8e0c48114896b15ac25a44db8ad2136a550c4b50ad6125a54fc4b903492a7606080648233037408c4a9b894a15a42404a9989762a5e2b584a0952b15bc2a8453d8ada14f2262c229011a13142a5c569092911ee23d854a952703240324a91866a0c4a0a7c071029d2a3e14784cd879a0dc223fc47f09992a361b28a8b89fe11bc23ec47d0ac92a262ae84c98ada1322543c22708a113ee1f783550a4613ec1b244cb8ade132a542c35706c92a0e1e184749503044c12245558aaa11a227dc56109f512c623e84b08a1b15bc28645018ade14021c3c39502260e1a53fc3cd08820a641894a7d850e002c269856908ed29ee23583ed14f3157c2b0852294ef0d541b14a7580a6032c0324a6185022982539c075065e0a041754a7181ba0412537c097014e06d2536c4e1095715142554a6b8192065c0da4a698192299e02980648a2f15a428b4a6581ba041a0ddc3c9063506de0dd8093036d298e222847494c301d419782e287ef0fdc23a4a5f80ea09fc17d832b05c529761e88474886f0b6421b4a5b88da105c52cc55d0a5b15b42964a57888a29561e4847494a70b641d94a51872e11ba527c3d506b60eba0f2c1d503c9) (ReplayFast.packedGroup 6 0x30b61cf83930ce1094e038807304a5003e04780990372003a615c02302820942357c6d105b21aba614c17702f6030c0dc4c278672309616c8c20984709fc1724c2187aa2ca452741ad835a09ba60fc43b08e930762208a5c983709fc1744bf79766093a5e2c31b0e8d1dfe12f877e85d72fdc5e282eb183310f457e4c1794b211aa58fc34f163d2d2e21f8b9a8b9b2d2c5b1453396c617342994c1586aa254a175cc15087a0baa60acbf71789304e0798364982310bc1664b9f846e2e7a607c2851661303612d890e869b0f241a64bf7887e2fda5ffcbff0a65147e28f855a981708dc23c4c0984361182603c0a50365301612d870e98070cc40544c01885e108a01fc03f01012ffe27f836a97fb20e45fdc25f0eb92fe61df847497ef11d41da825097eb07343784bf3850a29da5e8c281065e0b92175c2eb049d2c4e5e88b129183095c4604b298a1e2ca25f8c25711ad230e12b88c297df095c46f4bed8a7e157e2af846c97d708dc1204be985220c6a558c31b04460cd45da42eb94ba0baa1a6c34d07f52a0e0798ab08a27007c009810a85d72a0c28982ea972f10345cb4be789fe14ca175c331043e07b401082ea976f2edc5ae4be188ce0d92289c51317652f4612f825b0e912c4e38b825d103d1c6e38d8bda961f097c3ad4b0b84be1e0a4dec53d0a8e113a4ddc40717751d1e4de8bd08e37097c12d87468a270cc4289470b84be1d02289c51304a11c1e12f871a8a272a0c175801f04fe2f840f38139029a06545f381f103de2c2c2128513084a26f412d825f0e921d04378840715b5144e00f8013021a09fc16b8349161e144c12e870b0e0e1c344dd8716961f20d4425885510d226ee58789bb16252f9e5418b2b05d60d2410481eb08c210bc5f14be581de2ac25f1c01303a5144e289880e96170d345854b2b860a11d2289c813102e2c3c2038b2b0a252f86118833105d6007c128814d032a09ba5efc39906d529e653c83f093a314bc29f84388e6f1cdc4e84bdd852210925edc71504ba20725ecc78501ee253a5ebc19501512f5612f876497a7205c12e870e8e7b2f4c12f825b0e792f4e383825d101d2f4638985a584ba206a2cfc5a50b3d2f3e0d186389497095c46d49ff9012096438a46bb87261aea4fec2570c791cc64fe825f04ae1cc24fec80104b21c3239bc25f0e6d169612f825b0b4926f612d825f0e8926ee1c589bb07ca0fac4ff8361137926ee4dd8a4b07ce27f25e6c80304b21c3a4e8c80704b21c4a4ddc36113a20f9c4dd4bcb832a06d22cfc59f04ba17222b7c0b90add01e605780789543062c55040ff806203fa574c0b515d12c061998b00861b031c1864aeb81662baa57ac0b315e9151601285448b530f1c2d44bc9878a0eea593c3c1164d2e8e0168ba286370f4418d4bc7832e046a185c0c30615045602681148a8302b42a04173807a05ca1ddc14307752f1619882e6963f11cc58f43ed86720fb25e1c38d06c5075e0eb826e97832ef423e8a50977f06c45b04bbd81e615525ddc1cd082d2ee65898a4e843308640ed40ff86c203fa00ec01d0022074a0e1c1c303b12ede58d846e976b11545a2847097670cc45d8c21f0895010e021810c975f0f1c1b94bad81a6033c20044bb818212ea01bc03714c92eae06781b3037208d45b3c3cb16412c9617a802f01660c8413a8b2515de137426f84d509e20a1c1cd833c964b0bd401780b307220e541438b25067925161c88395072e251230dc40516ce11b230ac61b0c2a0e4c309461b87320e3c30d4b97972e11b25d4c0a3014210f42254a55888229525d3c4f90a420fc25d2c1910706045a5d1c15d015e01ea56fc03115bd2e861e48af086232d14227430f861e0c420dfc25f0b5506f60df81bd08f12e7e2358b9788f2156a188c31108e90c6e222807f063500660518019172d2e7613c82dc97370f0423a4b99813e02440dc8b80972f10f41724b9587a22bc25c0c05500a62e025c5cb8b0b692e4e1e28b91888611d25c7c0f306d52e3611b8a948b97096c2e54b8b8c2e07542f34b8989aa0a1a5bcc57916f2160a5c3c5fd04b6173a5c2c61f0bd207542db4129933e04a44c84b8196fe2e044c7805500a62e0e0908990970301545bf805313252dfe5bf8127025a26da5bfc9b90246274a5bec12713f12dee1e2814302ed2de60ea859496ef0f1423a4b7584b615f2503c1e103be281a00bc00d002e074a5b9c44515052dbe0798b3695bf02cc0c68159075a2bac56f8b6e8adf0cf42b784f089d3135c2744b7184fe0b8a5b7c0d902b204f25b6c25b10112dae0d48b6096d314ec2894b678aba14b420a4b6588ca09025b1c40708292d861e583fe95132d7c298841708ca11b4544824096bf158c2364b33880e2ccc2194b5d881a10ca5adc44500fe08125acc28d052e008a2a4c26b013b088c228409b813611fc04e844a8a5314a42a44b5783aa289a5aac0ef0aa9084e1098494957b0a1423485cd89fe0d8a2c6c3bf0b1916a61d3837088ff01bc039823108fd168620384168b1b01d403883ba8b030b641d7457787362a122b3c5670aee160407b858c8aef03bc07685cc8acf15dc2d080f30b5115561aa839106c905d616c8438801f01bc00d800f00e215540ba447f887e0812229c45308d90916122846f08a711fc2b3421d804a017455e854083af088c22941c7843a)) (q (ReplayFast.packedGroup 6 0x186651389eb048628da30bc40d169118560ca8ace8bff065412844a189422d722fec22308f117ee5988b228937012c05b820d093517de1ea8a7a8be70efc1e5814c8be30f3c1b844e984ee0b7c27482888b030d6c2c045eb879e0dd22f4c0ad00bd07b610f81ec86ef0f341bb45df8c0211522ebc02900b904a60948133024e279a2e9c0db022d17461e384748b93036c09e44c7878e2242114c4c70451171e012805c8b730cac61144c580d60834262459f943a090c518459589b2124a2c8c0c9032e06e22c3c0bd159905de614819702ed16161978281054515f621f82028aeb0efc1dc411d81ba04720edc22103b514c61ea83ee8a532a2c53b451987ba04f425a8518899f113c294841489430bbc2274479880e14c429d85d3082d119e4de843288cb111452e4453832a052a216c169029910a60258ac887af009c06c8153016a04f45bf805c871306441bd8994870f0ca45774381864a09e414f437f85e62bca13dc3e7030e2ba2132c08100260b92123c0270941091613a823986c20a1a08acba316120452050ca23048628ca00cc549014218b41cf80190b0e1524050862d073e2dd2050c019014206fe303825b0bb9028600c81bf0bfa00640df80a10a920f542ff85c90b3e095c58b85f6837f096c05085490032173c1ea85d10b3e2c5c12a85c6814727a45be89a0814300645c380190122027c0dc80550142171423389e88143016402b805500a627a451f8a25134227e41c081270b2a10a42c140198c5a15241c380a300320282051c5490726028c30f40a188de15942938c5307dd00661c385490c5a028400c40a38146024402c80530716185454781bf059e0d4c59785b70c3a07342b541bf85060a4c30d861c814302841c9839f0b1d028605081bf06fe044c12f85748143028411c85e907aa17aa11cc46f0aba028429e82390b1e186412b8a830bf6184c12783cf08ea079c5d48621086e183a11cc3d502261642050cb170142095c2c281130bbd028612b85fa80330e1c31680190bd208dc5c28453048d00661c385490c5a0e4c1ec83d507ae02842f88627046e11bc122855b0996091c11c83550032185a11cc267042e14041c4847904f60a8427084cf04ae0992050c54907aa18b41c98387014211bc2ad84cb0a020e2411c8237048e10a62148b9e84730e4c237855b0bd608e423c840d0be508e611c85df162e0dfe12f85a2814315241ea805900ae01541aa837f13b6028400c8b8a8143016402a805713b617ac0ea85b88033028c05083c1076e11d400c844a870f173c2a483870c5a0e4c23785630ab614e4265842d0c6617142eb824708ca10aa216c5d70b8a0e0c318839308de158c29c842c870f17142e7805900ae0154319838713b6119e089857c870f152431686330b8a173c1c9846f0ab6132c1c384670702091a1c3c5cf0c5a15241c985c508de156c28083870af918ce2e285d70c6307542d6462f95520172316c05700aa188c31689d90bea044c2cd462d8b8617d40ea86328c570e645564601968a11b22f6c05900ae28742ddc383144904de05c80bd026d002e005805e8a9316ec2a486308ba7180462045498a9217b421785d30c5518060e481e7040517b602b85ec8ba718b420285d28a9318c4317846d0ac611ec2a48a870c011526317846d0ac611ec2a445d395b6174a18cc07f06312b861e68ae08533110414c48b788862d0218bc3c106e10c5618b8473062922c6117822b015122861df83fe86230c4423548998a5a106a448c3a707f9221e62d88868d1322ec45b868908ea11b42ae852d088611144588b431122105414182850b5222620d7c447035d1a261e383cb11321ca434480ef114222ec2aac38f151615525c1c9cb133e048c4f34b7f896a120a5a0c1cf0845053e0ca814e82f305f40bc80df16812bae5bf89931706263a503c43b1801266e0178aea932b035c08b49418462082247fc8ff0f5d23d662b8c15128107760ee8995140e280a0eec99b03c607744cc46a18d4223d2517c9a3145e31be0f08a2698db0f3c011810106e531ae1cc886e9337285c503899a91870114085481f903e096c12a880a903f230c40f431987a20c62634c3c5076d17b62dd85ed16ae18b24bfc7d703aa25fa633c25711e1319612d87b892e707543f141e583ca25ca47ec3cb08e923d663288fc8d431a841c786a1073a1a8a350c8f5072e1a82632c90707221ab2631c2ff08e931860f382d70871317e203843298bb044c4f34c5b84b61fd247fc35706aa23fa55ec355157931660d8826c98af0d5c1ad893a92ab1b7c1cb895498ab0e4c1cf86cc95c310f41478ae098a7066c1364c51982e105a58ac3931629313e12d87f0989b2ad419e450d8a1a0ec2625cc0f0ab929662358a590b4131261ce838f0d95311e280855a988b126c28e83dc988708dc2974a4d872a2934527441985061062620c407086930fe20681d5085530f65b4843286d30da45f38b6287770f3c1dd4533850a14ca5f6cbed16b9157e2af85109877089c5da4a9185ae2a4261cc32b05cd137654b84dc8a9f149c2a74c3786b60f541c34c358336075a597c43b165d15de0798576986711dc2698288884f10ec21343b3985e0eca529cc2f14a530c61ab8a5296932d2423642e185c20c4a594cabb07aa2ca2617c13904a130b62068434907730b433a83971075) (ReplayFast.packedGroup 6 0xce422a4013803e004c08646c78fc61c6407b886e8c3b1b1c30e80ef01da20e2363c6c70ca203dc33f4217918a0e644644215842e085450a4835922a096c42e473993fe095c12f8738870b0d6c1ea846b188e0e12413c2571199206e12d81a082ab06040aa43d783020f5a35dc39f0d7509ee015827a893701ac24d4807874e2a3a3a3c32517390b7e17782de8bd30c8457745c7815a171a2bec2310af90e2601285e8824b04941c4438786f20e1a389c43f128119ee1e083b68bf705b45d4414d82c60532184c0c70611174e061804082ab02bc0aa45a58312174a170c285073217ea0d0c55510aa0b8440d886910820e4c2d2846b0aca149c298884b0342219c3a38255100e0bac5e445a585c2206c2aa867b10a909a61348a788343294414188690aaa2154170881b0b4a20d41cc846b0ac611ec50981a10e2625144138269134e0c6a4a2c46b0ac611ec19c894494a321a42aa88550b4a20d41cc846b0aba13e453b88409427155442a82e110d2169441a839908d615942938ac3104e0fc419a8bc48b4b2104434855510aa0b8440d839308d6158c2b2847b0a4e1694413833907e2251613484548b4b21a42aa885507261694389886908d61594293855510aa0b8440d8945066a189a2d2c2e10b49269e19a8454928b0fc433dc1a30cf50c4621f8afa847b098411e42e190d20b84420855510aa0e4c4c9831110cd216e23d844e8c5711ac274c56308f62e2a208c405082230ca170c99310ce155442a8339104e0b843fa83a8863b044c4a242e19082155442a83931326219c31589a7063a0ccc196846b0aba158c27c850f08f62e2c4138a8f106a0d545468a7700620a0c16682e1082610c2170c8271082264c2aa885510b613a41708a4f109518ae420855510aa0e4c4c98867043611ac2b1847b1716209c54788350aaa2154420862b07aa2dcc425462b8aaa215458c862a934f264c22547f5879a298a1a8c233087610bc1a84345887e08c44d3894085c30f0c220829108960d1417047999576055c2984627851e0c6a11ec23d150118065a3846c8bb30f2c31345558bb20e2c2aa83c707960efc41a8713109619ec0778a8509f215744348a511081155643488410c020cd41ff867b0bb20e9c41a855510ce0e2c52885630aca11ec25884510f32066c0d887f50e26044c07781348f331e6440d45d98bb20fec19a86018aaa1802430c39718b91806433860110d1176e22d826e8bb319ec1e38835077e212c1ab83cb0e2603bc55788688aab0d3c2aa886108e610ec21e8b1f07f6216c413883510820e2c2028415850a2fcc5f384148aab21a450988410cf60e9c41a838b069e21842aa842f057e216c202846b0aba14b427c8b87104e0c6c5aa87128aab284c420867b074e20d4434834f0bb2176c604844716d61c4c0778554942721a41a783fb078e0f2c1df88350e26212c5f2867a8f33089c3cc41b9819e06e2507c3cb0805049e4fa89d9024e26621f7c50f0a42057c1f749f3847a154a300c601089d165601782870b2a01ea4ebc39314b126fe1c9846e934f074c21f8ac0822b26fc4f989a713ae283c50982f10229301e12b87aa9807319c4354ad38306069222bc45708e91b060978abe87af04b41eb4507812a301a045cad3011603bc07b867881171b040768832810f0e84281850709b612f414f808b010e06925bec32907ce0de414f86cd074109ee5be827a953304bc2c38a99157d300606c824686d30a141b4414d81be06540a64ba981862e7e01e808097170ce422745f38be611d25b2c52d09922d9420b4461887e08c42304b87850a10524a2c471026a12c42b2493b888a08223adc75b01de03cc38a475b8eb603b441b4935928a24ec1ce839f1269088603a80570442300a526c3d5149924ee4a2893b12b127261a381ba927725141cd893a933b27944e4812313391af635e86e70d8e0e343694b8397062e1c4db813113212e1e0958125131d1af635d8c490d791aee1cc86ba932708c413544cf880a133a094c129132512de221842481b7036c25b4b85871e2fca5bfc32303261252216c0df08592bde05e8af68adb0c842b64a01830e2802555c0d315552df625e848516912aae10d8aaa969302d4099c13300b92d1610d844a87c30fa41f042a386660a8a2dcc0cf15650b7e18f827705bd0ed60c28211092900a601480b900bd0b9e1988bb305ce0ed459042fb85f616e25a0c6430c8e0e64328499393ee264c09589d29663096c3cb4047808e0a6a10ec0ad04392cb601e810c9613194c32d80f70c6d2bce1808bd095d3002414f4ad79412289c0ef89a295a7192c3ab80f30e212b365698acc9417275c502824314152b4e56981a3033e1bc2569c7b3033a1be2566c6610cae068431b4ac9808a03740854ac386720fc2554c355071e0d9253dc3a715ad297614985a8946f0f1c1d38b2c946310ec47e43af85b230f41d7415582aa069220cc463083217aa4edc35b05b2310c29f8432937b1c0c5dd86f09343305c5b14023804626560f5824e8047008c0a482509123224441c463b8cd21a0c07b863a91230a14415475d84ba1c22366c4db0a050be619c82f88c672b4c1c04631847e15aa313c1b107f90d4e1f1835289a7136c269430986120102310c18f1329187e05c8ac28c3b1d7407987168c370e74366435186a21182122c0310489))) (q (q (ReplayFast.packedGroup 6 0x2c9c42645718ae2230440e457184aa2db22aac6a704b619da2a7cc5512a9152608e8bae89f7152427d88968a930e641c9889483bf0f040ef453584be1caa295c7f104be1c92286c857073220da173c2e7180a1d0227dc38f11390516127825103d2051405442d197a20bec16843ff83560ffa258c8d9072e1a5a0d6c231035900fe01f8202840b030c102447d8f16097c378445581461da221ec82903420b64426442988de157427c84c917c2090220ecc650f350fbe603879a87631e6c12f86fc868325141a043738f66096c3ca403f807e08121b3c99f139604b44fb42f985f2186c49b428b873e0e4c367414f8516053a1a2c34f08c10d063df83930f810c7618e866f072e20b218ec38f073a19c217cc397071e1afa080c10106e90b9e12e825f102d0a1e12f81a084d30e4c08542338a5614d462041ed83da0812107c197023d029e04b80a7036505ee1e78372802f005c0bd41e184d211520bbcb3d02ed056e119815a835b094c13781ad034e056a0efcbf7076d075e5b7847d137d002e0058340835f002c42541a980162aaa011c00b004505f600588b082b7002c0d74157801630aa0a7c00b18d905260058b58828f002c5864129801606a2054c00b0151044629e853682170f54556410783462b0a082c1e704462d6a05fc1cd171901fe1ea807f150a13ec27b81570a1901fe0ad83ef07610166222807f040d015e23d85fd08a1015616c8b3280a7303c5914033849e09440a48147077e0edc2f98bf7087a0b9a00cc54f1715005e0a7817c801b09d4143400b8032002c07280170af2170c006819b0b5e16dc00ac3970639003600b800d0b6a0e9c1e385790b8600cc1118a0b0806170419a8bb5072e16da006c00b002a00341ae810a8017005c2bc800b00322e040d88058806700cc19a8017001601540298015001a18b42bc8057170604a408281b10031015e2bc800b002a00341c58a130216015c5c08271033629e42a44059802e015e08385ac8067005c2d68033002e16ba019c62d002e0164029846d0aba13ac0838033059e0b4c14180570522107420f842f0b66170423a8209079601dc17c854880af014c02c82cf050611b42ae852d0b7a2d8c2df40339426005c316846d0aba13e4264805900ae01540298015001a15c42da81d70af2042c079899d138e26dc4e289c3131e27045f58321022200cc05f820f0851075e1c5828306d603cc2bc410784be1672048c2d90341005e00b801880930e4c2fb4017802e10fc23a834f001611842178091001a0f2c1e480810689005e00b85f50092168c05185ef001606c402a80530b0604a41c583a708ca11c42f38c4b0bc9028e1e58b908093005c12f85c4802f015c02a8053002e01240518623022627644c881e103be27744ea89eb03f60b1415f89c9134a27944f082f50c21028e1c5846f0aba13e41d3800b00ae015402980a3022627644c889eb03c2077c16282bf13ba27545df89e513c207ec4e489a505ea1552051c5650962157427c83e300b201543098367020e075c05189e3048617820ebc11113d2061c09a41078016015402980e501de2bac0d885aa81470f8c005805500a6005400681d7139a041c051436780b2015c02a805313b228744cc8a250222048c0ebc32906cd012602b80550b1e2de402440178b3615cc2cc846d0ac611ec02a858f002e075c2c585b083af002c1e38403066a075a00bc58f0016015c02981b10b96162c1e385a70b26162400b81dc8b13166402a822308ea177c22281ff0c0a165c2c489a505ea17322e5c0550b6318144f345a7802a00340828a368b37166c2b9c00b001a01540298b83002a15cc094458b8c0e163c1c7858a820f06c40834573836204122aac60b0c1e26bc2d3452987820dd228dc321053d0d9e54283dd0a36137c577829f06b20d9a0dfc44315f506f61c98aac826f01fc49d40f195361692074c38f0a51002e2d8800b16e9027e1d489f6809317b44ec400b8b62027c02c805500a6005400681bf06ba042c5c18aeb17322a9c00585dd0c4603cc4db89c707062732005c9ed00aa014c006801506ba042c4ce8b8315d60fd41c5805900ae0124237855d0ab6159427c84b104b615cc2e783550226278c4c889d9136e04dc0de80f101d211d453b82750886002c2ea855503be29620dfc5b10b9606fc2d88055142627b430188610b9d284e1d38018814302844f349ed84b61712303c39d072e184a302c60500b2015c2cf824306fa288a302c0550bc2277c1be8a328c07096c2d845e180b2015c02a859f13d916c630386030b6211b42b185390bc230fc3024411878e0fea207c40f0821282e1e38a7a918b231422749af81de2aa24d5c2f10a810d060388bd6816302c44d780bf135502c605880b3145901f603e834091930fa44644947930e25bc4a38c31125924d618f82f1067a01f655a807c8d7b24d435e49ff86c22df24e4c4451391269e49a8b4091f723ec12d8836928b0e3c1cc87c68e2f096412b871692830cc4172455980d2156248ac37b0b49232618f80bd14022b1a462c2ef086521a62358b1b18591a16175867a822b282c08a46838eb6193c07b867c87231a0c1c8868d071e1a121c8c391073a228a341c683112a0e5c44d486794da169242ac06b041a12623a3c74715a20e02425c443085e108445b8b5890830a145ff8b868e33) (ReplayFast.packedGroup 6 0x274518800f04b609543f181cf140d016604e800f0202027c085813700b215ca09bc4710aba14b412d83730fe1042e23885650a4e1574296825b0fde1fc43fb81a3080e31445b18ac303920a0c09b4101813a003c04f8311189e0166238855d0a7a14b4203805918a22d8c3f481c90506303c1bf409f84b61e1a04ec00f0fca040404f8883088606fc43f80f30852072404e4101801e178c04f888302021f9443f80f308520724503409f8f3e1f9402cc407039a314200ac177013d003e02c800f002a11ac2b1847b150e074202cc01508d6158c29c847d187e166a007c00f0e36005600a80590216075c23585630a72110c0f08c3f187623f419a8be90dc20ce435a41e1888611ac2b1847b11fa19840f0833506722fa432c41d7802a110c47e805902160054235856308f61a94227833506722fa434f410b80b2003c2bc4059821601640eb823d001e005412e846b0aca149c2b1847b150e1e540d183f115860cd45f4878c84bb0ea41b38842847b075c02c83a906ce20420ebc25b00b211ac2b1853903ae30fc1d483671205075e3d987af03ae1ec2085c0a3002901660df8015802a0164085825d1809042e23585630a720b9a00ac059001e0054235825b17b6158c23d825d150e1bb200ac01508d6157429685a100b213e42da85b71021005602c801502ee11ac2ae852d0215005600a8059047a096c12e85490e1108f62a483fe80b308f402c84cb1662089c235856308f61144265c23d001e20d211ec46b00b2003c2b1847b047a096c2658a8708d6157429e8501106d132e23580150aba14b41b9cb6305d30a0c2d4423d80b2005411e82e906e6096c2c842e984b615243c8405988d6158c29c805905cf1ed461f891080b311ac2ae852d00b2042e265865680b30054235855d0a5a2d8c14185a10392101c29e8059021607344068c0f101e1524408410b88d615742968b63050616a42d94015801e042c2aa846b0aba14b400a84cb02ef096c2d14015801e042c2aa81b708d61574296801505ce096c2c9817685cf04240db85ad05d2101c4de89bb033e203c07789b8802b042c00a82e708d615742968b6304b60a0c2cb4555836e2b340bbc43113f500560db846b0aba14b42d6847d080e26f45b189bb05d20a0c0cf8259002a0ffa085c00f02ee042c235855d0a7a08f412d85790aaa19d42d58c3b067219b211ec25b0ca5042e11e8177001e11ac2b1847b04b6042c543846b0aba14f447d88350a03014c2d58828821711ac2b1847b150e042c2b8423d82ee003c23585650a4e157429e823c86e711ac2ae853d04b616ac3cb423d84b60dcc3cd8797034616ac561878c82ef003c235855d0a5a08f40bb84cb8d4e26ec3354177801e05dc007823d08d61574296859d1376160a0bbc46b0aba14b411e843102ed0ba648689bb102905de1e7817713d6044c48089bb102108f6235855d0a5a158c23d853d0f721ed42038b630b5623143d641d184b60974376409f8c7e097c335400f801e027c21781d114ba04244e78567085e0d3c522843b0ad20f8c50381fb035e2e8460f8b51136a007c1df80b3126a0ba452041d1801e027c21781b713f62b3450381d104b6164a0e8c1c316ae166a007c09f087623f404f800f0202027c21783a9148d04061e781af052604020e7c00f03a2073c0d7801f02ad080e20689f2813f080c04f823d04b62f4a11ec09f040616f4235855b0a02132c41e843f0cee08f41758bc9108e30dc47e88508b7b096c10145918f1e014c3c6409f840616442de825b013e097439e805317421c1204fc1b70b26027a2dec46b0aba14b45b1828304b6165c1e38b208b2f06dc12a85970b47097431c45978b261d7400ac113002a274c0728b3d0a5209444fc87ff07aa20022c8c2030622096c5b3858388d615742c1853d07520d9c33780530b5619b22c1c5a310590d9e4308367167a04742c88af88407080c2d6846b0aba080c1ff84f90a5a16842cb85830b6f1c0c33589af101d165e21f85d104060ffc235855d0a5a16842da87030b2e205412c82690ff61a1440945b584be2fd22d9c7af00a61eb2101c2030b661a9c188859c8b6710fc235855d0a7a13e429685a10b5617442c18811101a2e144074583839a08fc3d78aa90f61080e2c186a30cd61a9c35282030cad160e188846b0aba1674203843f09f2156c2328475078a160a2cec59d1201160e28085b31022160c5f9880c8b67302c56d88fe840707344eb409d910a222423588690ac6079c23d809d040516c612e825b0e0116be341875b0d8916b638588168a0f141c0a345ab94b2101c4d085a783920a0c02c45a38a7a296420389a1181e072414180591041167647b8bc1102d0d9e430811f023a065c1b3459b9032097c3a143ff9022097c39f437f80b21f9a11ec677047a200a082c617020a18020a2c0ad06fd006e00d814487c30efc1ff438587260e121b6c32307c105be0b7836d02110dfe017837e8a33063428c43b58262300205dc0bb076916660c38af687c3061c1f042478262091a011c253004505de08e817680b301646308318826f1fdc3f38ab1026d165e2c987030cd6067c40a459384ba2f3c386458f969e06822c5c75915521d8a2c4c6bd148d160e3378831105a30dc41745798d56096c33e4549874e15244304573989e220a085c25b10ae19f442181a30216)) (q (ReplayFast.packedGroup 6 0x5a03bc09d037e01dc04e842701d22e4c07c845104ae0a1c43c40f984a6093c25b81eb013f0a5c146815680ef03e41f6809d001e109c04f81ad096e11b42b1847b0aba13ac2268283066e01dc1bf844f04ae080c3c6433788860bdc10441ad888611d41f7871302e22c7207cc09d08862bec04e800f088606b423a80f905ef088c30040f981f20822101c33905ee1f4c16c87cc835b027404f800f07da11b42ae850f035a1f0c3ef87bb0f9e0d5c52940f982e209ba04fc09f037e027204fc4b7013a080c04f809d088623f407c8399073a14ca07cc4b7013a080c07c809f84ae0a5c14684b104a6027a07cc28307da11ac2ae84f914ee2ae448f8203050611ac2ae84f907da027422188fd06d60d8c1b3823f01f20d6453b8b8f066e22dc0ec8538866f0b0c15d82bf055228444cb8a0d06760cdc582453988d6158c29c855d09f20dac55c8561124630fc492456188d6158c23d823f140a07545c5896486cf0274221820307da23f4074859d08d6157428784f906ce15844a68943127e0b6452789388ac32e3c55c86da86cf0d9c49343ed97260272101c09d037e0684074809d01462e4c2b3846b0aba159429385910ac216241f68837109a202443183570405164621488248acf16241cc859a8ac302745c980e901460684235855d0aca143c29385890a6a0fb621483ed10920f5441f4535906e11f621e884d06ae0eca213c00f18b20272074c43b013a003c38985611639027604e800f06a2109c0208712813b027429a8591013a03a4587883681d3027423e81a101d2110c5fc843d109a218c1ab840d0b2e11ac2ae850f0acd165e1ce867c88fb0274074825f0f021c5411b844317f21db41ab8b970ef903a604e80e904be06843cd8857073211bc2b18539187e218a074c09d0f021bf423685630a7230fc3be409d81d2027423e825f0fce068412f844317f21fb416c8bed0fe511f6394871d08862fe439082d917da1c9a04ec0e90b2202742cb87e8813b11f4074825f0fde06843f3839908e2158c23d855d0a7a027425087f288fb03a438e872307fb0e6431540e981d2097c2c8847d01d211b412f85630a72169c074846d0aba097c2d1850f0b2216ac37d82570dde110c5fc86f707fa294a2d5c0e904be168c2d5844317f21dac541864c8b5703a4236855d04be168c2b185390a1e164461f82570e6a00cc1fe8a5308a911f623685630a7211f43ac45a381d211b412f85630a72168c2d3c6f30e9a30fc3a545a388da158c23d85a3171615ca2d1c0e908da097c2b1847b0a72168c5c587728b4730fc5c587708b3b0a0c25b409d8aca149c2ae84f9073202745ef40e9896e16740d082830b4610a414180e9107d168e07487908b3b16440d0878f0b3710a441945358a6a1fda2cbc25f0e3d164e37682590f1111463f787f70fce1fcc0d084510fd9164614984b68b1310a442945838f1a2e2c3cd45738f2a097c37c4567876627cc404407d816601f2213c42f084d156e46682d911c1155621d842f0ad1152636e82d90d710dce1b986670f960e543eb45338dc61b8421486868a3f199419c86588a031f3c3e48b150fa908ce11985a0886f23cc48c82d912150ffe1ff88e28497143c29e824b18610ffe21488e48497092c21b428790e621b414383ff10f512c625888d088a3103422844cb85b2119a258c8d3085221ba23ec6f50eae30fc38f446391ce232c47582e111a9114616c833908cd10ae16c811087fb0ff43a8835b0ea50fce1f984b082232d740888c3e885311b428f8c3e86ff1eac3d48b8b0f45016602c839f06fd0ffe16c8bb687fb0d5c1aa875e87e70e7c1c9869486ff0e5c3b0437386e60e7c1c9865c86e71f1c1cb866086830d043eb87cb071a1f1200cc01915850d9e55c891c86270ea42c442ff889e2a445db42e7880a10aa080c10106250a1e6358874833b067414381a30ee90a1e356819d0e9109761f982ff076d095659a8416833b067c0ce890e84870d54299412b944604ac4ec423d948a28ec17a89b4840f28d44f48243144907863de82d90fa1075e3698959033e1d920e8c4051081073e3f487ef05c21f9a0a4c3bf07f901be039806f040d04de20385cd0b4e1682085c443173504062c282ce813b057c5614015829212da007c0150202003c1cb80151036241200ac10b002a0272085c00f002a0e5c440839704b61faa083c28500a90416321838f0c89016632383930c890056082805900290416007839700b2041412d875c80b3003c083805902160c7412d81068217042c12d8137014619da09bc38b0b9a0a0c0874059801e041c02c825b06390166007810700b229740854059801e0e5c083810b04b6016441e410b84b620ea083c00f0d4204140078107037e016435341078d4a0e4c3514105820a003c1cb846d0ac614e461f8902820b003c1cb87b080b30ba42e6400f801e221c00780590203206c354409f932a055a02cc09f00b2003c1438744813f003c40d4059801e068412d800f00b2244c0d08443037e23e45418b771211016600781a1001e1edc235855d09f213242968bbb039a22642318beb0506304c07285eb11f1003e0078059013b1a0412d866880b3027402c800f0b61027602c800f0e0e1f9202cc05908860274007809f11fa040412d87f70fce04143f9410188e21594293825b0fde041c3fb409f80b2) (ReplayFast.packedGroup 6 0x19c02f89d9009a064424a849d09da134419e82ed05ea0bc450d8a1f14c20eac1ee837b011f0a9c511405f80ce02ec5108a25064602ac04b8095011e031c4fa80c90b72266450b804b01a2017a0e3c2a9144d04ce09889c080bf009405d8a2101561204276805f067a31bc17a82a9143503465bf8a18818f019c05d8a21144a0c8c063859900962664066c2b7144d031e05d8a2101561204276833d05ea286c1538a23055626640128132817702ac06380cd1352266401281c700ba074c511848109b6071c0668999018e26a405d80d1143a087417682d10576286c069c38714490346140834b128102ee241848d018e26a40698a17143e02ec50e82a5160e286a05dc481019a266402580c71352019c06889f501a6285c19280ba83a70ab40e94185830a28620e9c0cd1332012c06889f5018e26a40698a17040a120403380ba838f03344cc80d113ea024c0bcc127025a04644e04115944603de1628a26817702ec50c40e78f3a038e12f86fe8117187404586170d85027e007891911760984477409981ce21943bf88b910ca08dc04c88ed0c6a262c58b824f08ca25d44af81e703d624bc1ad82d913a2101c4c2809f096e029e0f7826a8133095c432407d872a05e2037c9b5148a268c524823d004a0c8c03e40478e5a03dc44d403f84be1dba010c401069a10441fd83cb00420264053810902ae11cc071806f008e15a4104803f056e030c10f81c715662e0c19b40e388e60b3c16684bb08b20822053c0970666029c08a871281330d341fd84010796174c01084730412011e1a683fb07961044084802102ae116401cc61d139d00861fd83cb08220d34200802108b22eb401c810914ea0b4c13e804704360ccc005845903a602640cb80e3035d074e1a28baa838b29145a88a4101f226d201cc02108b229d416a402187f60f2c2398411069a10042aa8021008e00fc0e281d300720a8c16741fd86b607f219bc1dd0ccd0c6632a82570ca50bfe4a0827f165d0bf6028806d064a1262170c975115607543e8429587262ee2142c25f0e5909662208bdc846b21f412b87f884270c7c177854c80d701ac109422f894a136c1c1832915d22e9210bc2fd18c506e60dc80a5019e08d2102ca1d06522892101c293084100fe102803e83fb0f541d741f188d6158c23d82fe83d31174218417996a62aea081c28f06360c6419a817880af015c08182950bd505ee38b880b04be1cea0bcc2d71841053e606885881cf245c12d886480af053c2f84053801e005e02b846500ae104c04881c9003a05e40e78053079e2a9400b838b02f60394544883a802f0f3c2388a590aba06842968b65083603941418529002d014e04881c902f2014c2c781cf04ae039c10b41cf84d607bc12740e794b62d34203828511a5014e04881c908e229642ae852d039e2d9420b841b0812102c07384710aba02440e4852d16722964029894a82f3024402b817915f607f4138402180422f8a073c6b70062039c079860d0c1229f20e7c0910392073a0bcc057012206c41e5817903f609c20efc2ef0871015e007805703be11b42ae853d080e10d40d6c1e7049d015e0b5844503be11b42b181ad00ae1ce20efc16b088a2bf40d0846d0aba13e412f877b0c62162a0d6c445046211e20b5c1ad04be05aa0e7ca59034106b60ab81c90ad6073c52d416b82ae07242c741578122003a09cc67704be192208ac4bb00820b3a04ec2e11799024603b8091132609ac117822b035a045462c82230862076c30083ef013a055a08ac0770122264c135822b035a3164111843103b6112c22d833104a2093c3008139167a07c40f9850115f611d40b3816b0abe045429a81cd128d06b6225833118d1027657d81ff013a299c56b41578c02118c12b820310b902460f4809102ae06b423685630ae611ec12f86fd17161bca0d6c79508da158c23d858282af07a40488337035a07340ab83ec835b07a4048815708da06b42b1847b0e722e2c398415783d2024419b8157039a15ac12f8adb039f101c3bd415783d2024419b81a102ae073c0ef87ef04b21f9a0efc4290b9a2094236856308f6157429e84071189073e42b871508da15742b2850f0a4e210c1c9879903be21320abc1cf0852055c2e64203840620a219bc077066e097c3bc872508521dda19bc85d10a2208c12cc4e908d902460f4807701220cdc12c835904b209ac01982230c021f3c3d087bb0f921f7c20389da84b31bb412c878904d600cc1118366866f0cdc3cb409181220dac1bf81cd07db11b42ae852d0b421cda1bfc1e901220dac0d0846d0b9a15742b187390a7a11ec62f844f05de06b21b5c09103d201dc135803304460d9c0e6843114110d9e0d08601080e210c426843d06b610cc5b483b2812301dc0f48091066f0b8413580330446180449688b312b625bc4c389db081a260a048c8230e1e11b42ae850f04b2200c019883d108e0d6c04883b283d315f438981e9066e0d642c943378afa1c4c0f481e706ce0cdc0e682330e6d0cde1b3857d0e2607a419b436780ee15f4389823106ce10fc0d0847916bd0d9e0f48bcc86b3097c12b86ee83d307a458e85ff088e051a19dc25f13f90cde03b82e184ae097c399428784b21c42101c85705c220da0d6c70504b21ff20abc825050a20ca07cc0b3126903a621282c3084502761e780110206)))) (q (q (q (ReplayFast.packedGroup 6 0x4c44cc802b0246187a098c0010aad04be1b78a1b00020bd44d485fb007a2e7c4fa815102d227bc0978a67133104be0c080bd003a187c24384bf034a0fa4512412d97a2287a093c61f05de09dc091cb89090501ce0918127143e03dc18b8a23143601cc00e812d025e26a417986b107261ae2097c12301ee05cc1b8412d8d5e1b22095c2b11331049e08a807302460e2c18b8c3882470aec513411d8d9a0e8a047c5a513dd01ce03984cd060e2bf2044c6330b8d01ce176835d003a0b1c1b78999143600ac03982ad143a003426c84890b8e01744d480b715fe285a039ca1b058e26644fa80b500560074156805d143a120c26a800c80b7230c50d401d80b627d40398999003a04ac511813115ce270200ec01d01ee2882041cab713e901ce00e8a2100530b24513401d803a00a454e8998805300a4047801d00b627d40008073036a0fd41e48a23173e04ca039c08f003a016c4fa8197025a27640db812304d62bfc4e040298002023c02d89f5023a04b40d9807301060224133801d024e11d455281ff142e07741148028825b007454e805b13ea065c4ec808f133204ac09189c101970e9c0844073803a023c09389990172099c0398a1d06420144065412794c612ea08ec01d153a016c4fa8001011e06d40cb89d9003a266409189c114c617ea08dc18b1431032e23a820103fe07e450b81dd098a2852047c05b13ea00740b88475011e266405c816d138205944f780d902a201cc50e832100a207e450a8aa11431023e54e801c80e7007454e801d066a016c4fa899900e6023c4e085fb088a032c01e8a70819704ac595803d02da17ec5718ae4811f26640988025144501ce00e805b13ea01cc4e08131011d01ce18785fa803b007450d807301962664001812a819700740624073819601cc4cc40cb80b627d40cb811b00220462039c05b13ea2b9c4e0801d143604c40018a22803b26a417a8283066a047400e807300b627d4065899900960bd4059806714322c0c249848d09ea153419f83e3089a06e40938acf02fe065c24b89d90256085409181f3138205bc23a412780b627d4581848b1432069c0be8127042a07cc23a8b3b0662059c4e08a25143e2b7c4f74127943202cc0338b7f144901ce50c807100e601d412989ef142a0c5412685f8803b04744cc89a9024e135c08e899913520074093c2f5091e150200eca1713320bd4017805b13ea137c242838903d607740f1801d1382049c50e8ae7056604aa093c27506420a84144840504aa0b9a00ec05b13ea04c40918a2313b200741598a1c803b09d41448413003a2f1a08ec9a9023a289a090cbc713b1047616582b714462c9450e40cb8646289202dc00100b6266406589d90242155c4e041198002299a07cc2f50b29032e02d89990002289c1658a23025e01944e040c98582286c4f789c102a6289416382b51442081405e83e90176030654e89a880b7016c0cd812d1382047409340bb85ea31344cd40ab856a287204bc1c71439024e18f8a1e80070afc513400181762884512800107ca288c001805f943a00961598a268007024c04a80970176288451283e913ea051c4d48003143e03040498095012e02ec51083e913ea051c4d480c91332009402580cf142e0f94511832301561504247849309be121427a81eb07120cfc112855107b217a415f8a1a800702ec51083e913ea024c04a8097028e26a40648999064609e417889ab091e122c26f84e507020f5416e400181762884512805f143a00044d4800313ea03244cc8025019603e450f40cb8192266405d8a21064602ac065833d09de12342a040cb8176288404b80c185da0bd46118a1a8007019c02880bb14420c8c05581870182166424c84ed00060cf44cc82f5018b286c061c2c3144d0306060899901960462060c0bb14420c8c055800309e20cf417682f105ea287c50d827f1281000e02d819b012612140bc85c68003017c50e8a250002287c13c80c313ea031450b80c11332014405d8a21144a08340018a1a841b0c8c015821305de15bc27884ef1192078c26b84e7041a0a2411982de8007287c13c80c313ea061c0628a1700a202ec51083230156000c50a885509be0a7c51383790479000e06280c10176288400181f5005326640ee80291405000e05d8a21064602ac04b8095091213d41a1844d0895000605d8a21064602ac00084810912136c27a8211067a09cc17689408003030c4fa8187018a285c02880bb14420c8c0558001068611345138bb3142a215400184df0421000e06189f50182266400182751692286c11ec2bf1445084605d8a21018a285c19180ab067a0bb41a1844d018627d40c380c11332025c049829f070627645d98a15093614741ef83ab05c6007c08d4001818627d4060899900a202ec5108323015613b400080c50233084450b405f944a017c08c821f8b0a287a0e9caed0b8d046605d8a210646024c0e984f109de12142468211142e031406780cb135227d44cc82f11746171c4e08119024d08461088a1884130aac4cc41eb98de0e220e9c0bb144202ac19e82ef01a3071c50d405f81762884512805f13520304061899901a216145138a1f0552084c50d40d19332012c4fa80bb14420c8c05584ed000300042ac8127018f2cf44f74001809613c427684850b32000402e405f8176288451283230156) (ReplayFast.packedGroup 6 0x10c50e8013143600bc00683e3003a27d420082b1133200ac243850907420d74084402b80562d22021c013007a003408780430002003401e8013053a0d1c2ab82ce808700040178b9f13520a7402289d9040a010a022c03d1446004c50d802f003a00dc4cc85c70902136c0694043805e00f45118013143600341f1801d06fa2bbc27084ab0a1216941d289ef02ae037c0214013807a004c51082bd133200bc18489a900c628740228a23003a171c2408487094a1424032835d021a037406f89d913de0df42d24065807a288c00683e3003a04b41d0401380c62874017801d0002004c27884850112287c03289a90b8e04ba032c303173d004e0318a1d0106004c01e8a2306420cd4022800d07c6007409889990172019419e89a905da171c14d848705a6142420f8157025a0e92009c02f0025022601e8a2309be04b41c0408386ba2874017801d0002030c4cc808309e212142e389a9051e2e7a041c03d144601940b789a880c7082403182a51441018e03189a900e60bb40914073803a0872031c02f003a0c2451082ab133202e403284f1090a175c0318a0303f60aa45174065805e0c245108001173e00341f180b900b500f600680cb005f00341f1801d02a200bc4d4803d02da05a44fa89ef0302019450d8073144202f40d284bd090a187c08c899880e7019450d802f135205b44fa816913de0604006815107c600740148999005602d431781a480cb00bc4d4816d13ea05a44f7818102a2003403282a500e601ee15e899880e70f8c00e80b5034a12f425f848500e6175c501407383f607d450b8a15040a126a032c02f135205b44fa816913de06040348151001a0f8c00e8a21017a069425e84c1090a13d40398a1d00a20c8454f806513322b142eb8343044a051a032ca2100e62874190802f135205b44fa800d07c600740a880bd00020b040328a2280e7082401789a902da27d40b489ef030200341f1801d02a2288405e81a5097a12142eb8a03040223f202dc2ed0606024c19e402f805e27d402d8999001a02b40a883e3003a171c24384bf030a0692017c05b005e286c0a8800d02c627bc0398ae713b101ce00e818900e60fe45128a23122a129c25a85c907560eb452f8a1e80e72664056804b00ce2884513807b00e60c841548a1c80f7266400e84810b8d01ce0c4801d094a12cc24a8aa30276098c50c405b810601ec510800d005e286c02d80010582288c0a883e3003a0aac50e832100cb01cc03289d880e7060c569837d00e612e203dc02f057a286a02dc0b3057a2882017c02f015a02bc0418998805f054400683e3005e288c03d89d900b60b1c15a8a21143a0c8405d405b82a20f8c00e899915ea28841fc89f500b62b4a03dc02f144600340a883e3003a0004512806513322bd451083f913ea061c0e9405b897a12142e3402f800200bc4ec807b00b627bc00683e3003a171c24384bf02aa2b9c4fa407b805e27640a8800102c627d4032808880b701944cc402f805e0dec512402f805e054400e805b09c21244069899b00f6287451082ed05e6287c53083ab011e27bc0c480da811f05440b18a2513ea09ec095405b82a200341f1801d095612fc2d28ad313de058c4fa400d80b600344d4813302a2007408b8a23058e15144cc408982f22662006c05b001a0cac044400d80b6003408a4089861a05cc23a400d944e000407880651332287c02d801d055e287400689a9025a0222006c08f143600040788065133200340a8816d13ea05e613d8a24828b082c054400d807a003453280f1943e023c50d805b003a00044ec8a27058a0abc1648a23143a26641be802b01e202241c089a909c2138c5cf84ab09120bb42d28b490e8e27bc4fa83ab032a10b208bc00d0d7901864cc801d00c2171c0bc40f1811e286c015801d02a205144d4816d02d227d44f780f11691023e02d801d05720af41528a231332287408b89d906fa0bec50f8089070226a42708309095605a40474117801a2b2202dc05b144901ce26d84a5053e002408b405b801a062c4ec80dd00e6016a0c5c18b14460dec51083e5003a1b2a0a3ca0303f6285a039c18b1446288400e8001144a0f94191807313ea051c4ec80651332187c13d848902a213d40db854c828f0c8c1f2837b06da02f400e851d09a213cc260833d03ba2b4a039c001028e28940c58a23144201cc4ec837b06460f9400e818d122a06e42568a1d09a20f741d583ad14e6287a039c001032e01944cc8073036907760a881b682ff266400e848502fd06e643385e8836f000417682f5173e26a20c5c00d075105fe2e3806302f326a451781fb15ad01ce00e815102da01ca0a3c9ef02c62f2a099c00d021101ce57a89a8801b003451180731442289c0bc8a1b0266287409681468267007415b89990c3e122427a813302cf084c10f4147801a05e450d8a27144601cc510835d003a051c50e82b71332059c30f414782f2286c0068a2300e628841ae801d0bd2051c2704179944e0034511807314420d7400e828f05860aa44cc8a1d02de26a42fd89f507d604b4365416f825a00742e38167890e051e28483a102670f94512412d86f22892091c2f1025900360398a2106ba00041b78a1b02460bb4006812f8aae2662006c01d0056187c24184d5001a017a091c36f143601cc510835d003a009450e8275025e)) (q (ReplayFast.packedGroup 6 0x28841f480bd0006287c193800d138200740008a1d000a286c018827705de00bc19e899909e20ad426b82391445001604b8001800e00144d48a2514420fa405e81870006287c00e800104f200a450d801314460de428d84e109be12fc27880090b0d00a60018a1f04f228940038a2107d202f4193801d05de00bc19e899909e200ac26f851a8027001c00289a9144a28841f480bd030e007400082c1057e05fc25e84f100120692003ca25030e000c50f800d138200740098a1b006200a400382c7055a266450e80b500ba121417e40079446000c50f806d0026286c5128327030e00a40038999001a27041b08277003a0ac45be8a1c805728940068379007a03245114029805228940328a1d06f20452014c0850052266400689c10026286c0188003143e2894193801d00ba120424384db0a122bbc50e82ad14460f9c59f40298006287c0098a1b04ee289400689c1003a0ac41638a1d13fe288a009c01313de01c4014819900f6000c50f8a25001a270400e80010096009c05a805d09022804105832d015100a6512800d138200744ec82bd1332009c05a805d090208bc0164013944a000c50f800d13820eb41eb807a8013054402d8040800f012c05a854b0055001600689c102ba0022001c00713ea004c51080bd001a270400e8a25030e0fa456e80031436001400e84bd090a187c4cc80ab003a000c50d84bd090a187c4cc84df144a001c4fa8005001a17a401e80c8802703dc0024007800a03dc0028a2100be00740018a1b0026266430f84850172012c01489d9000e065c4f7806902360c8403a80010932082c19880a8805300a400e80031436004c4cc861f090212945d28a24805300344e080d501ae0482009c0c1001a001400189c1002627bc0ac8009058e018a009c003143600344e0801d000e276406b8a25005200d450e8205002500d615680048053001400389d9144a064400689c101ae01340338003143600c400e8001144202cc0148323143a0cbc00582b50566082c2a5806080530c84009cba5070612b42718aee8007000c002400781c22f1a002c03b008600141558a1a800b004c0a8804305020cbc01d800513de28940c6800d1382036401489a91446007455f849f094a12cc092813d13b20eac171830114422a640034013808600a44d4803b006a289400289ef144600344e0801d00020204180830306ee288450d83e506c201141d0837b002627644d38a6b02a627d2022c00d1382036400e85050a062a5c2528abf024a054c0284043805226a401d8035144a288c00689c1000228741bc804301020bb418083031442286c2f484d30489010e5128a23143a00ec00689c1000a27bc06c801d02a2010c062403b944a00144f780291352288c16b8001133200ec04380b7016a288450b89f506560c0457981fb143a01e40a88171008a117c1a9407986f200344e0801d0612055c50d8361023a0e1a028c9d9000f2a4c4fa4005944a01e451080291352288c16b800d138200741f28089011e05944fa818700a202f40d284bd095204944ec8199000a286c181808305c9001605e83e5003a061c0d284bd094612e403a82d7001a270400086c1000a001c04181450b31023e044802913520b5c03c8a21010e288c1f2800d138212ec181830514360ddc1b083fb0ea9022603c8a21005226a40a882d7010e12ec1828a62810f266405c803a80f300a44d4800106560c0403c815104c901e6000802913520c041958265005226a451283010656288c0b289f505ca01461f3800d13820074139827f0502286c50e836106f2021a014c2d7005201445124029805200344e08161001101464cc80ad0077288c50f800d13822664013801d00a228841f2832300ba120424484db09ea0cf4176808300f200ea041c331143d01e6511805114420f944cc8323003a00344e0802700ba122427a833d05da2dc41d589991446288400689c1003a009c02e84810a2e0f9419181c7143a0de41ed4051801a27044cc8027003a085c02e848109b60bec511803b94360e1c5e88a1c805b0a9450e4009944200344e0802d0012014401d801d14d20b044fa8a2307d6061403c4051933200742a240099442286c4cd848f0946007457a8999001a27040168083144600241af808901f602ac4cd848f09ae137c24582f500ce014413a856d051211dc0e5823b1529022600689c101ae036406389d88013266c24784a3016600b407c800901f9020e4cd848f094602cc1b08abf001203e2039c6211431018e00689c113de05644cc80ad003a286c57a83b5022a2882022c00d13820364194801d06f214641d58a5f1436010e1c384dd157d00f61c18b3d13b1004e0e38025002500de5178666805f187c5658212802700344e0801313b2035c50d8a211446007406689990c3e02e42418247152e097c07f40138026065c56a8a1b14420f8c00e89990c3e122427a81668027283c4fa8a1b144600344e08361001a270400e8b3d0c86054c4f7400d801a00bc01e8013143601144ec80dd008628840db8083006e2664039806281070f1c57384028087010c50e8065855e289a022c04500862c0450e4045944a01144f7803d144600341f1801d00020dec48a84ad0956142c24383a106ba04bc017801d0b8e018e59689a8808b004c01e802f008a053418b8108808b289401e8a2306f6) (ReplayFast.packedGroup 6 0x1e6c11b87df172e1f72021c04f00d50036006886a808300f401d401b92fe22ba008c011065a08c458e801b061607b201ec257006100ee0d0879510b216243f74037844e1802019c1db0001009e01388e880631ea443a83ff11d1009e400801704b622fa00fc21904d5000e0ed801f11420524162801f11420cb400180a5069e112a001c01f114216340d48031004e007c4508149077e003c00182c715d600da013c01f029222841df83b70656097417284c70a25007e013858d077e111c22483b70aea04a41758453003e2bc41724027804e00c41df83b70aea0b5c59e8195008208840198335001e026401d84310c3100ee0078689117a2d0c2334033877e0edc2c2803d077e0edc1988033041600c42ba8195001e088459e82d707c60eac0d9803b02a2050c05880431366290c51f8a35040e0c8404f88b501762cca021c001009e02c41f1804313ca26944ef832300ce064c04640438002013c05883e3008628f42cf89ad064602ec3448b331169010e0c88329070618946224041877e0edc1988095089500f606783bf04360edc1988032807705942834033801615d2018c3bf076e0cc4018803b006500c62c68bbf0aea04fc018403b877e298a019c3bf006615d41db82e5003e052c22985db07c100c6138832d02f9006600c83a712d200d401881a318a6242a018c03b003225e401a83a707161fd44b4892915861484291852d095e213c4a9825f0ede22ac0df811312e204d44bb80e5047e101c20c8c4280330e9c3fa801912b22164495835b04ae097c4748775037e25ec4c088af080e0b6411b824f03ce274200cc03100761fd401a838b007a1fd402089210032258a020cc2f00f900f601a817b0082095c01e886a8083236c0148a4c807b21141d388590716040c4158c27034100c60cd803b006a0e9c1c5803d034600c4136891b120e040c4798339086e3082018c19f0f0a075c3fa874f067200c4610403d874e066c136814e80770c4401d803f109d00ee1d38035007a0e2c0208859108a0f54526853105ae1484570850f007620aa020c3a7006a00f412f8c190eea1d940188a4c807b066c58e819c8073097c328403580721bac01a83a700721b9c369838b007a0b5c33d86dd020600ba01ec03500721b4c1d386e70082150c28a8a4f0079010601c8b5d013100f636e8005164e095c34e4035806a00e601c803d0d1600e401e838b00821ba4235855d09920a4c002823704be193c1e7804303920904072837480870a6403b4041807200f400b8578807b0c44020803d027101060208ae100860014175833a808701041a4862680830e2c020831108e21594293855d0a1e14b40ab81c90b421b44326879916961b62020c3a700721b9402986df007b10ec217820280730e9c1c5803908de158c23d86e30dc22edc2278005066a00f402986de807b0b5c1d38a7f04ae1ac434b82d904be1b541dd864680730e2c315803d00720e2c235856308f60014227825f066a010434f8641037e005c359404187160f341478445063607c4325403d84b6001201cc7f50d6d001e12b8005800a001c1768038800b001433b80530cfd0016002867d085e19e445b81d900790016002867e807b194c0048668800b19b401e86790cde19c418e8004807319fc02980390ced00f614985a90cda19d441d862a807716040d040398cda11041488679007200ec0f881a0807719b433c803908d6157429e84f9082615fc2bd83c3079a0f44339866f0c720d5c5428ab901ea03ac20785530342022c5ae82db038230ca01cc38b0522110441d83c9068e06ec54e8100804310ec5fc8020806b194412f867e80631e0c3b782d90e9d00be2a486ea805b097c3b54021804200b4505834f16c20f8c2aa842f089a0424017807703f629d40e28c1b00dd00be084842f007100b61488b2e8057011c3fc40298ab623ba010c43b0052008423a402988760fda010c3f5004100960078b12803b03bc07687e8801b06840148809003a20dc012884d001a1ce460e8443105223f4286847104961572014c02b0052215c012884d003a20dc286800d183a1c5403f884280570074014850d08e215742878837004a11f2014c025001a295421e801d106e009442683570766210c288838f16210096006802510ae009e1df8b90804b2dcc0d0801d106e20a40068399088611c42ae856509f214f429380251012210c5548a7710c610345bb871502be093c1f881e703bd0096006844304922ddc39c400d801a210c00e8837071e11bc2ae84f9004a215c2d78b36801b007441b8843071e2174237855d09f22fcc0068828804b210c00e8837071e2174237855d09f22fcc52b8828803b1fd400e802502d62172012c7f510c611b42ae853d03421034085843d0865007600e81bf10b900763fa801d10ae009442180910392275c0d040259086207400e88570cfa068c134884d162e15c200ec3c700a62e4442e401380920a5419a82d714fd003629e852d026e0682003c67d000e09ac007867e801307540004007846219ac5ca8176800b11ac2ae856309f214f423d8a7709420682001cb3d0771000600080d1001a27040038a2306c2007400289990006287c0008027024e01945104007804a0002002c0cd000300044fa820f143a27642dd89d90006287c50e8381001a270400e84e1095601ca000ca25000e))) (q (q (ReplayFast.packedGroup 6 0x4e5bb8008801f0edc004400b801e241a000c0130002000c00c80110132005c00588f5000a006c079896112ba0da452b8920803700440028bbd04ae13f427b853b18161a2443e81ad1859006600881a1002e217c0008003109e295c44880551055005e00b8a550001005e00080170342028c58540178002000c47a8099002e1fe4427882b08561e7200bc40d00060074051828480270044000801301462ff2009c0010006004404c88f51072226c4a480bf0f8900060008011800e003a005c405081a2622000c0010132004c0194001800222bc00587d68003005c008801900021af400d8b93104e292c00483391842095c014401b8032000404c86bd162e23d400d8961126225dc19c8c2f1651006e206801b003b08dc29785530a7e14dc5ae8c3f03c1006e45188ab03fa224a00cc011183a005e142800b01c5000600880170002253a00bc01101321af400b88bd12c608dc1aa8c03131a103429784690a7e13fc1b28bd9049e2c5c60e81e712f205d449940178002004600880158fb6002c45a4011802a005c3e287cb046e1af40088099080a2af200bc099017e23d400b8b1717f60d545ea4017813202fc525835517e1005604c84050d7a226c45184151126119414240118f7a097c23286fe80030054008800f085e110c2118021000100565c980110049004e3fc81d50f3900060e1800100262922004c015002e076c04c87d1001222aa00bc019001e005c008c43b085e0d445c8847f08c222dc00881ae802f005c00d8017108e1b5c4a88bc1062224f200dc01f108d0066007884d002e25bc00d80a30031006e00b896f003601dc0e488a9109a259c12f876d037e24fc1cc846f0ac6130c3e7826b0446079200dc84d183a006612f876c802b0064007801b002a008c00e825711ba009c3d38035039a0e7c52c88de803b008c00a801b003a00c412f872f037e307446783fd118d008e00a801b17de008c5c883cb04ae013a011c25711ba101c56d87a6802b006c00a8c59005a005c00f825f0dee1c842148454802b113400a802305ee29bc13740239762093a00fc25f0ecd00561298017132a093c128804903ce050400a896d10d225aa00ac0a70029006600d862912ee0074470803f132a22ac11b824f0132079c2068c2d0a7e14bc47a801900ad007612b801b909e1e4c00380371025002e04c81db0011001e136826b019e001c00e801b045a115c1e182ff077a111c005401b803a001c00f800104da09ac5c880030446066c1e183c1078a008c00d809109f6073c237855d0ac613e423d873900561b1c12b803b0e321f9a015c0410e32223c59b888c8037006c4518893117a00ac44d8339166e0e345d3402384460f141e1802303aa026404881cf00960f14143804c80470f141e083c3000601141a08023039e05ec238856308f60d6401d87190f19008e1e283c3096e024414b828d0f3a008c1ac401d800e000c00e8b9b132610c4189401d803a007c135826d03d2083c30c401d800e00bc58b8235002e1fc412b8876800f007c135826d0136001c0d881ab041e056c00e84310c3200be01780170a5500be14287f8803b001c13681b1003e00bc04c801d0012039a017c00704da083c00f8047003a0124050401d8362011c5c883c70722042400e89ca800f007c000826b0446001c0098993005e00e430088ac807300e4300897c807300243008044805f007c003826d04d6264c0008013002e066c1078039132611b42b28527007a00bc0f781fb083e010c02983a88087083c4c9819b00a61aec4f383f1147226c45198a29031e0c8c58180b30086122a029c1bf14de2d1201ec44308420a4c1894039886218644538269113d004e04c82e100360f540094007803e09b4003826a8027228c00487ca800f264c0098039000e066c01e895705162ab201ec001005e073c01e87eb03aa1e4201ec25710e200243d240398026066c01c81bd114a1f3400489648073264c003819b002609a401d802f039e00f2017c25900ed004e4c980071722110c00983cf034e2cec1d48005023e2e0c56c80e88027264c003822b019e026c009802f03de29bc0058ab3040e28d451589f1049a21f2017cb9108861094149825907a5004e30a8250800f10c45244005800a00e4232801305ae00bc0038bc90069004e37580130d1a044404c4051801e207a027c25f0e5d01364b98804803b18ec00e871f01e61c02025c25f04ae1cd2024c05300920e2c0258a5d100e003c0ab85d10bb202740fb824e8097153c41d825f037e0162024c04900a60be2024c049063a1af412f80a3020901261ce8397063a1af412f80a30ea1011e1fa8b90806b001401a8699008e028c19d40478d3a0fcc01880350d321a5400289bf0aba13e4023869306aa097c1b182830c7a3074221869109d21084217869a808f00d434c8005037e0cea01ac69d000a005c12d868e8027004c33180530ccd004e002801304be028c31b40138cba199c33083730026196c01a846b0aba13e45548c1d161100d6330866700260dcc01a82831516011a01ac6670cb21984009865b06e611ac2ae856509f2149c55480e5165e011428f8ac30092066c32f8b0916f60c62009c03505260c5c32f8049070a004c19a851f053a3042023c6610cb60d545e140458fc2107402283b1002e06fc3ec40458f421f843e187c906aa) (ReplayFast.packedGroup 4 0x151c00d80050006095c003839500160f8c00a800d001230d4561400f8a7a005c00c8041001d006e292847b000e000c00a82571716003200bc50f000e0f542c080188017002c00140078006001c005c24900a1001e00380170075001e12b8003800601440018045000600a40108015003e00640188339007200f442d840d09fa0014003801d0066119c16b800e800f03cc1cd857703a200dc5c880108007001c0018024801300ec021800c8007001c232801b00220064203800304a2002412d80230056276c005404598b200e200bcc590089003e00b800e808b000c01c40098286002201bc3c50011005e1e08008800700043fa8015001a00b4001803b0672006400b8011080e00f426784cb08ce00dc00482d70776001c0124003802e004401680190006002416c810716660ba40134017807a00b40008019081a110c2e8802f007607f400b4043867200b2020c2d716ba00f200ac01506220002019c031006607f4010403f84ae00b200ac993004900460088014800b0044002403d8022026201cc01102f500de0088890806b004438b40338022236a017c011108900b6008882a8057004447940298022202a013c0111071008e008888a80430044466401f802223c200ec01111ad006e0df8000803300440d0825b000e246200bc10b0011)) (q (ReplayFast.packedGroup 1 0x2c00283e30006005435e8257005a0024013800d0026309400c400d8886004412180188017002c001400580060014005c257005d0016001803f001e) (ReplayFast.packedGroup 0 0x21fd40018035000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17044 : (runProg 6 (evenMask 217) (s17044,get4 s17044 0) p17044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h86 h90 h95 h100 h111 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u55 := (R u119 Z2825 119)
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u92 := (R (R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91) u124 124)
  have good : Claims4 f s17044 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5333 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1121 86),(R Z7465 u111 111),(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R (R Z2505 u111 111) u128 128),Z4442⟩,⟨⟨Z295,(R (R Z5434 u91 91) u107 107),Z295,Z295⟩,(R u65 Z1698 65),Z3351,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨Z473,(R Z5619 u107 107),Z473,Z473⟩,Z1954,Z3716,(R (R Z4937 u90 90) u91 91)⟩,⟨⟨(R u7 Z707 7),(R (R Z5848 u117 117) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2204,(R (R Z3988 u76 76) u90 90),(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5364 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z7592 u28 28) u92 92),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R (R Z2607 u113 113) u122 122),(R (R Z4606 u107 107) u117 117)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1788 u36 36),Z3413,(R Z4828 u76 76)⟩,⟨⟨Z547,(R (R Z5723 u107 107) u124 124),Z547,Z547⟩,(R u7 Z1984 7),Z3759,(R Z4958 u91 91)⟩,⟨⟨Z774,(R (R (R Z6845 u28 28) u92 92) u111 111),Z774,Z774⟩,(R Z2264 u36 36),(R Z4060 u90 90),(R (R Z5099 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z7757 u28 28) u52 52) u92 92),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2815 126),(R Z4740 u76 76)⟩,⟨⟨(R u71 Z361 71),Z5518,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u100 Z1859 100),Z3475,(R (R Z4863 u76 76) u115 115)⟩,⟨⟨Z631,(R Z5766 u124 124),Z631,Z631⟩,Z2054,Z3806,Z4985⟩,⟨⟨(R u1 Z828 1),(R (R Z7097 u28 28) u92 92),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u126 Z2380 126),(R Z4178 u84 84),(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5408 u90 90) u115 115) u117 117),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1554,(R Z2930 u128 128),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5564 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1899,Z3647,(R (R Z4884 u76 76) u115 115)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,Z2151,Z3861,(R Z5022 u107 107)⟩,⟨⟨Z976,(R (R Z7249 u28 28) u92 92),Z976,Z976⟩,(R Z2426 u63 63),(R Z4318 u91 91),(R (R Z5190 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5337 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R (R Z7529 u28 28) u52 52) u92 92),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,(R u57 Z2515 57),Z4513⟩,⟨⟨(R u7 Z314 7),(R Z5440 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1735 u36 36),Z3359,(R (R (R Z4809 u76 76) u91 91) u117 117)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5628 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1963,Z3729,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5858 u117 117) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2213 u59 59),(R Z4006 u76 76),(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5370 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1203 u22 22),(R (R Z7648 u28 28) u92 92),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2629,(R Z4644 u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z5485 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u100 Z1847 100),Z3425,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z553,(R Z5730 u124 124),Z553,Z553⟩,(R u7 Z1995 7),Z3763,(R (R Z4962 u91 91) u117 117)⟩,⟨⟨Z788,(R (R Z6961 u28 28) u92 92),Z788,Z788⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z4084,(R Z5108 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5392 u90 90) u115 115),Z88,Z88⟩,⟨Z1447,(R (R (R (R Z7766 u28 28) u52 52) u92 92) u111 111),Z1447,Z1447⟩,(R u127 (R u119 Z2860 119) 127),(R Z4745 u76 76)⟩,⟨⟨(R u71 Z365 71),Z5535,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u100 Z1863 100),Z3564,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z644,(R Z5777 u124 124),Z644,Z644⟩,(R u100 Z2068 100),Z3828,(R Z4989 u124 124)⟩,⟨⟨Z864,(R (R Z7132 u28 28) u92 92),Z864,Z864⟩,(R u126 Z2388 126),(R Z4262 u90 90),(R (R Z5162 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u30 Z1620 30),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R Z4784 u76 76) u90 90) u91 91)⟩,⟨⟨Z444,(R Z5570 u124 124),Z444,Z444⟩,(R Z1922 u117 117),Z3665,(R Z4891 u76 76)⟩,⟨⟨Z683,(R Z5821 u124 124),Z683,Z683⟩,(R (R Z2161 u46 46) u58 58),Z3866,(R Z5031 u115 115)⟩,⟨⟨(R u86 Z1051 86),(R (R (R Z7254 u28 28) u92 92) u111 111),(R u86 Z1051 86),(R u86 Z1051 86)⟩,Z2463,(R (R Z4334 u91 91) u107 107),(R (R Z5317 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5343 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z7557,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2522 57),(R Z4546 u124 124)⟩,⟨⟨(R u71 Z319 71),(R (R Z5460 u91 91) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u100 Z1750 100),Z3376,(R Z4815 u76 76)⟩,⟨⟨Z499,(R Z5638 u115 115),Z499,Z499⟩,Z1969,Z3737,(R (R Z4947 u90 90) u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R Z6754 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2246,(R Z4018 u76 76),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5375 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1223 86),(R (R (R Z7734 u28 28) u92 92) u95 95),(R u86 Z1223 86),(R u86 Z1223 86)⟩,(R (R (R Z2714 u84 84) u115 115) u124 124),(R Z4666 u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z5495 u91 91) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u100 Z1851 100),Z3437,(R Z4852 u76 76)⟩,⟨⟨Z561,(R (R Z5748 u117 117) u124 124),Z561,Z561⟩,(R u119 (R u71 Z2019 71) 119),Z3780,Z4972⟩,⟨⟨Z800,(R (R Z6997 u28 28) u92 92),Z800,Z800⟩,(R (R Z2318 u46 46) u61 61),(R Z4138 u84 84),(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5397 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z5546 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u100 Z1868 100),Z3613,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z652,(R Z5790 u107 107),Z652,Z652⟩,(R u100 Z2075 100),Z3833,(R Z5012 u107 107)⟩,⟨⟨(R u86 Z909 86),(R Z7164 u111 111),(R u86 Z909 86),(R u86 Z909 86)⟩,(R u126 Z2394 126),(R Z4282 u90 90),(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5422 u91 91) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z455,(R Z5584 u124 124),Z455,Z455⟩,Z1928,Z3691,(R Z4908 u84 84)⟩,⟨⟨Z693,(R Z5826 u124 124),Z693,Z693⟩,(R (R Z2183 u105 105) u122 122),(R Z3903 u84 84),(R Z5037 u115 115)⟩,⟨⟨(R u86 Z1105 86),(R (R (R Z7359 u28 28) u92 92) u111 111),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4350 u91 91) u115 115),(R (R Z5321 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5347 u90 90) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z7588 u28 28) u92 92) u95 95),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2585 u54 54) u58 58),(R Z4590 u107 107)⟩,⟨⟨(R u71 Z324 71),(R (R Z5469 u91 91) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1755,Z3385,(R Z4820 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5648 u117 117) u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1975,Z3752,(R Z4952 u91 91)⟩,⟨⟨(R u71 Z742 71),(R (R Z6808 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2254,(R Z4038 u76 76),(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5380 u90 90) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1242 57),(R (R Z7744 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u100 Z1855 100),Z3469,(R (R Z4857 u76 76) u124 124)⟩,⟨⟨Z599,(R Z5758 u107 107),Z599,Z599⟩,Z2044,Z3789,Z4976⟩,⟨⟨(R Z809 u76 76),(R (R Z7072 u28 28) u92 92),(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z4158 u84 84),(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5401 u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u62 (R u30 Z1510 30) 62),(R u119 Z2911 119),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z5552 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1879,Z3641,(R (R Z4879 u76 76) u117 117)⟩,⟨⟨Z657,(R (R Z5800 u107 107) u124 124),Z657,Z657⟩,(R u57 Z2091 57),Z3854,(R Z5017 u117 117)⟩,⟨⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z7217 u28 28) u92 92),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,Z2408,(R (R Z4298 u90 90) u117 117),(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5426 u91 91) u115 115),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u1 Z1672 1),Z3319,(R (R (R Z4794 u76 76) u90 90) u115 115)⟩,⟨⟨Z460,(R Z5613 u117 117),Z460,Z460⟩,(R (R Z1950 u46 46) u54 54),Z3708,(R Z4914 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z5835 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,Z2194,(R (R Z3978 u76 76) u84 84),(R Z5043 u117 117)⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z7450 u28 28) u92 92) u111 111),(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2498,Z4380,(R (R (R Z5325 u90 90) u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5334 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z7491 u28 28) u92 92),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,(R Z2506 u128 128),(R Z4450 u115 115)⟩,⟨⟨(R u7 Z304 7),(R Z5437 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1712,Z3352,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨Z484,(R (R Z5620 u107 107) u115 115),Z484,Z484⟩,Z1957,Z3725,(R Z4939 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5854 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2207,(R (R Z3990 u76 76) u91 91),(R (R Z5052 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5367 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R (R Z7593 u28 28) u92 92),Z1182,Z1182⟩,(R (R Z2608 u113 113) u122 122),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1817 u107 107) u115 115),Z3415,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z548,(R Z5727 u115 115),Z548,Z548⟩,(R u7 Z1986 7),Z3760,(R Z4959 u91 91)⟩,⟨⟨Z777,(R (R (R Z6846 u28 28) u52 52) u92 92),Z777,Z777⟩,(R Z2266 u36 36),(R Z4062 u91 91),(R Z5104 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5387 u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,(R (R (R Z7760 u28 28) u92 92) u111 111),Z1358,Z1358⟩,(R u126 (R u86 Z2816 86) 126),(R Z4741 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z5519 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u100 Z1860 100),Z3512,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z635,Z5771,Z635,Z635⟩,(R Z2055 u36 36),Z3808,(R Z4986 u115 115)⟩,⟨⟨(R u65 Z840 65),(R (R Z7118 u28 28) u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u126 Z2382 126),(R (R Z4182 u84 84) u124 124),(R Z5154 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5409 u90 90) u115 115),(R Z166 u36 36),(R Z166 u36 36)⟩,Z1564,(R u57 Z2945 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5567 u115 115),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1919,Z3651,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z679,(R (R Z5814 u107 107) u124 124),Z679,Z679⟩,(R (R Z2157 u46 46) u58 58),Z3862,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z982,(R (R Z7250 u28 28) u92 92),Z982,Z982⟩,Z2454,(R Z4320 u91 91),(R (R Z5313 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5338 u90 90) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,(R (R Z7537 u52 52) u95 95),Z1129,Z1129⟩,(R u57 Z2516 57),Z4514⟩,⟨⟨(R u7 Z315 7),(R (R Z5441 u91 91) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u100 Z1740 100),Z3372,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5630 u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1965,Z3732,(R Z4944 u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2242,(R Z4010 u76 76),(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5371 u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1210 86),(R (R (R Z7649 u28 28) u92 92) u111 111),(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R (R (R Z2635 u52 52) u55 55) u59 59),Z4650⟩,⟨⟨Z334,(R (R Z5486 u91 91) u124 124),Z334,Z334⟩,(R u100 Z1848 100),Z3427,(R Z4835 u76 76)⟩,⟨⟨Z555,(R Z5736 u124 124),Z555,Z555⟩,(R u71 Z2007 71),Z3775,(R Z4963 u91 91)⟩,⟨⟨Z794,(R (R Z6982 u28 28) u92 92),Z794,Z794⟩,Z2295,(R Z4086 u107 107),(R Z5112 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5393 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1455 30),(R Z7809 u111 111),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u119 (R (R Z2874 u115 115) u117 117) 119),(R (R Z4746 u76 76) u115 115)⟩,⟨⟨(R u71 Z366 71),Z5539,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u100 Z1864 100),Z3572,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z646,(R (R Z5779 u115 115) u117 117),Z646,Z646⟩,(R u100 Z2069 100),Z3829,(R Z5007 u115 115)⟩,⟨⟨Z873,(R (R Z7133 u28 28) u92 92),Z873,Z873⟩,(R u126 Z2390 126),(R Z4274 u90 90),(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5415 u90 90) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨Z447,Z5574,Z447,Z447⟩,(R Z1923 u117 117),Z3672,(R (R (R Z4899 u76 76) u117 117) u124 124)⟩,⟨⟨Z685,(R Z5823 u115 115),Z685,Z685⟩,(R (R Z2162 u46 46) u58 58),Z3868,(R Z5032 u117 117)⟩,⟨⟨(R u86 Z1054 86),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u86 Z1054 86),(R u86 Z1054 86)⟩,Z2472,(R Z4338 u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5344 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z7559 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2560,(R Z4554 u107 107)⟩,⟨⟨(R u71 Z320 71),(R (R Z5462 u91 91) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u100 Z1752 100),Z3380,(R Z4816 u76 76)⟩,⟨⟨Z503,(R Z5639 u117 117),Z503,Z503⟩,Z1971,Z3738,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z6783 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2248,(R Z4026 u76 76),(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5377 u90 90) u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1228,(R (R (R Z7737 u28 28) u92 92) u95 95),Z1228,Z1228⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u7 Z338 7),(R Z5496 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u100 Z1852 100),Z3441,(R Z4853 u76 76)⟩,⟨⟨Z564,(R Z5750 u124 124),Z564,Z564⟩,(R u119 (R u71 Z2022 71) 119),Z3782,Z4973⟩,⟨⟨(R Z805 u76 76),(R (R (R Z6998 u28 28) u92 92) u111 111),(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R Z2320 u46 46) u61 61),(R Z4146 u84 84),(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5398 u90 90) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u71 Z370 71),(R Z5547 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u100 Z1869 100),Z3632,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨Z653,(R (R Z5794 u107 107) u124 124),Z653,Z653⟩,Z2080,Z3835,Z5013⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7192 u28 28) u92 92),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2396,(R Z4286 u90 90),(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5423 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1659,(R u126 Z3207 126),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨Z456,(R Z5606 u124 124),Z456,Z456⟩,Z1931,Z3692,(R Z4910 u84 84)⟩,⟨⟨Z696,(R Z5829 u115 115),Z696,Z696⟩,(R (R Z2185 u105 105) u122 122),(R Z3911 u90 90),(R Z5038 u117 117)⟩,⟨⟨(R u86 Z1106 86),(R Z7409 u52 52),(R u86 Z1106 86),(R u86 Z1106 86)⟩,Z2491,(R (R Z4354 u91 91) u117 117),(R (R (R Z5322 u90 90) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5348 u90 90) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z7589 u28 28) u92 92),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4594 u107 107)⟩,⟨⟨(R u71 Z325 71),(R (R Z5471 u91 91) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1763,Z3386,(R Z4823 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5650 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1976,Z3753,(R Z4953 u91 91)⟩,⟨⟨Z758,(R (R Z6829 u28 28) u92 92),Z758,Z758⟩,Z2255,(R (R Z4042 u76 76) u124 124),(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5383 u90 90) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2809 126),(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u100 Z1856 100),Z3470,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z620,(R (R Z5759 u107 107) u124 124),Z620,Z620⟩,Z2046,Z3801,(R Z4977 u124 124)⟩,⟨⟨(R Z810 u76 76),Z7077,(R Z810 u76 76),(R Z810 u76 76)⟩,(R (R Z2345 u111 111) u125 125),(R Z4162 u84 84),(R Z5145 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5404 u90 90) u117 117),Z141,Z141⟩,(R u62 (R u30 Z1513 30) 62),(R u119 Z2914 119),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u1 Z398 1),(R (R Z5557 u107 107) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1888,Z3642,(R Z4880 u76 76)⟩,⟨⟨(R u30 Z658 30),(R Z5804 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u57 Z2095 57),Z3858,Z5018⟩,⟨⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z7220,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,(R Z2422 u63 63),(R (R Z4300 u90 90) u117 117),(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨Z269,(R (R Z5427 u91 91) u117 117),Z269,Z269⟩,(R u1 Z1675 1),Z3335,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z461,Z5614,Z461,Z461⟩,Z1951,Z3710,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z5841 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2196,(R (R Z3985 u76 76) u90 90),(R (R Z5047 u115 115) u117 117)⟩,⟨⟨(R u86 Z1114 86),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R (R Z2501 u111 111) u128 128),(R Z4386 u107 107),(R Z5327 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5335 u90 90) u115 115),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z7499 u52 52),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,(R u57 Z2509 57),(R Z4454 u117 117)⟩,⟨⟨(R u7 Z305 7),(R (R Z5438 u91 91) u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1729,Z3353,(R (R (R Z4804 u76 76) u91 91) u107 107)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1959,Z3726,(R Z4941 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5855 u115 115) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2210 u59 59),(R Z3994 u76 76),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5368 u90 90) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1189,(R (R (R Z7594 u28 28) u92 92) u111 111),Z1189,Z1189⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z5481 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u100 Z1845 100),Z3422,(R Z4831 u76 76)⟩,⟨⟨Z550,(R Z5728 u117 117),Z550,Z550⟩,(R u7 Z1990 7),Z3761,(R Z4960 u91 91)⟩,⟨⟨Z780,(R (R Z6907 u28 28) u92 92),Z780,Z780⟩,(R Z2267 u36 36),Z4070,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R (R Z7761 u28 28) u52 52) u92 92),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,(R u126 (R u86 Z2818 86) 126),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u71 Z363 71),Z5532,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u100 Z1861 100),Z3545,(R Z4865 u76 76)⟩,⟨⟨Z637,(R Z5772 u124 124),Z637,Z637⟩,(R u100 Z2057 100),Z3823,(R Z4987 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z7129 u28 28) u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u126 Z2384 126),(R (R Z4254 u90 90) u91 91),(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5410 u90 90) u115 115) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R Z1577 u63 63),(R u57 Z2946 57),(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z440,(R Z5568 u117 117),Z440,Z440⟩,(R Z1920 u117 117),Z3661,(R Z4886 u76 76)⟩,⟨⟨Z680,(R Z5818 u115 115),Z680,Z680⟩,(R (R Z2159 u46 46) u58 58),Z3863,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z7252 u28 28) u92 92),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2459,(R Z4326 u91 91),(R (R Z5314 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5341 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z7548,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2518 57),Z4515⟩,⟨⟨(R u7 Z317 7),(R Z5454 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u100 Z1741 100),Z3373,(R (R (R Z4811 u76 76) u91 91) u124 124)⟩,⟨⟨(R Z491 u90 90),Z5632,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1966,Z3733,(R Z4945 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5869 u117 117) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2243,(R Z4012 u76 76),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5373 u90 90) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1217,(R (R Z7692 u28 28) u92 92),Z1217,Z1217⟩,(R (R (R Z2638 u52 52) u55 55) u59 59),(R Z4654 u115 115)⟩,⟨⟨(R u7 Z335 7),(R Z5491 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1849 100),Z3430,(R (R Z4836 u76 76) u124 124)⟩,⟨⟨Z557,Z5740,Z557,Z557⟩,(R u119 (R u71 Z2013 71) 119),Z3776,(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z798,(R (R Z6994 u28 28) u92 92),Z798,Z798⟩,Z2310,(R (R Z4126 u84 84) u90 90),(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5394 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,(R Z7812 u111 111),Z1461,Z1461⟩,Z2878,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u71 Z367 71),(R Z5540 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u100 Z1865 100),Z3579,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z647,(R Z5783 u117 117),Z647,Z647⟩,Z2070,Z3830,(R Z5008 u117 117)⟩,⟨⟨Z879,(R (R (R Z7134 u28 28) u92 92) u111 111),Z879,Z879⟩,(R u126 Z2391 126),(R Z4276 u90 90),(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5420 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z452,(R (R Z5579 u115 115) u124 124),Z452,Z452⟩,Z1924,Z3689,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z689,(R Z5824 u117 117),Z689,Z689⟩,Z2175,Z3875,Z5033⟩,⟨⟨(R Z1075 u117 117),(R Z7258 u95 95),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R (R Z2475 u46 46) u64 64),(R Z4342 u91 91),(R (R Z5319 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5345 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R (R Z7568 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4562⟩,⟨⟨(R u71 Z321 71),(R (R Z5464 u91 91) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u100 Z1753 100),Z3382,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨Z514,Z5640,Z514,Z514⟩,Z1972,Z3739,(R Z4949 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z6796 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2249,(R (R Z4030 u76 76) u115 115),(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5378 u90 90) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1233 u84 84),(R (R (R (R Z7738 u28 28) u92 92) u95 95) u111 111),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z5497 u91 91) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u100 Z1853 100),Z3443,(R (R Z4854 u76 76) u115 115)⟩,⟨⟨(R Z569 u28 28),(R Z5754 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,Z2030,Z3784,(R Z4974 u115 115)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z6999 u28 28) u52 52) u92 92),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2330,(R Z4150 u84 84),(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5399 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u62 (R u30 Z1504 30) 62),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4754 u76 76) u84 84)⟩,⟨⟨Z387,Z5548,Z387,Z387⟩,(R u100 Z1870 100),Z3633,(R Z4876 u76 76)⟩,⟨⟨Z654,(R Z5796 u107 107),Z654,Z654⟩,(R u57 Z2086 57),Z3837,Z5014⟩,⟨⟨Z926,(R (R Z7205 u28 28) u92 92),Z926,Z926⟩,Z2402,(R Z4290 u90 90),(R Z5175 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5424 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1663 1),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z458,(R Z5608 u107 107),Z458,Z458⟩,Z1937,Z3696,(R Z4911 u84 84)⟩,⟨⟨(R Z699 u94 94),(R (R Z5830 u115 115) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z2187 u105 105) u122 122),(R Z3974 u76 76),(R Z5040 u124 124)⟩,⟨⟨(R u86 Z1108 86),(R (R Z7413 u28 28) u92 92),(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2493,(R (R Z4362 u91 91) u124 124),(R (R (R Z5323 u90 90) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5349 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R (R Z7590 u28 28) u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2598,(R Z4598 u107 107)⟩,⟨⟨(R u71 Z326 71),(R (R Z5474 u91 91) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1765,Z3390,(R (R Z4824 u76 76) u124 124)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5714,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1977,Z3754,(R Z4955 u91 91)⟩,⟨⟨Z770,(R (R Z6843 u28 28) u92 92),Z770,Z770⟩,Z2258,(R Z4050 u84 84),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5384 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R (R Z7749 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2812 126),(R Z4737 u76 76)⟩,⟨⟨(R u7 Z343 7),(R (R Z5506 u91 91) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u100 Z1857 100),Z3471,(R Z4861 u76 76)⟩,⟨⟨Z621,Z5762,Z621,Z621⟩,(R Z2052 u36 36),Z3803,Z4981⟩,⟨⟨(R u1 Z825 1),(R Z7079 u111 111),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z4166 u84 84),(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5405 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u62 (R u30 Z1516 30) 62),Z2917,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨(R u65 Z415 65),Z5560,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1893,Z3644,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨Z663,(R (R Z5805 u107 107) u124 124),Z663,Z663⟩,Z2136,Z3859,(R Z5019 u124 124)⟩,⟨⟨Z971,(R (R Z7238 u28 28) u92 92),Z971,Z971⟩,Z2423,(R (R Z4306 u90 90) u124 124),(R (R Z5184 u84 84) u115 115)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5429 u91 91) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u65 Z1689 65),Z3337,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z462,(R Z5615 u124 124),Z462,Z462⟩,Z1952,Z3712,(R Z4918 u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z5844 u115 115),(R Z704 u94 94),(R Z704 u94 94)⟩,Z2198,(R (R Z3986 u76 76) u90 90),(R Z5048 u115 115)⟩,⟨⟨(R u86 Z1115 86),Z7463,(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R (R Z2503 u111 111) u128 128),(R Z4434 u107 107),(R Z5329 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5336 u90 90) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z7512 u28 28) u92 92),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,(R u57 Z2512 57),(R Z4462 u124 124)⟩,⟨⟨(R u7 Z306 7),(R (R Z5439 u91 91) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1734 u36 36),Z3355,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R Z488 u76 76),(R (R Z5623 u107 107) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1962,Z3727,(R Z4942 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5857 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2212 u59 59),(R Z3998 u76 76),(R (R (R Z5073 u84 84) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5369 u90 90) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,(R (R (R Z7595 u28 28) u52 52) u92 92),Z1200,Z1200⟩,(R Z2612 u122 122),(R Z4630 u115 115)⟩,⟨⟨(R u71 Z331 71),(R Z5482 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u100 Z1846 100),Z3424,(R Z4832 u76 76)⟩,⟨⟨Z551,Z5729,Z551,Z551⟩,(R u7 Z1992 7),Z3762,(R (R Z4961 u91 91) u115 115)⟩,⟨⟨Z787,(R Z6957 u52 52),Z787,Z787⟩,(R u100 Z2279 100),Z4078,(R Z5107 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5391 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R (R Z7764 u28 28) u52 52) u92 92),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,(R u127 (R u119 Z2859 119) 127),(R Z4744 u76 76)⟩,⟨⟨(R u71 Z364 71),Z5534,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u100 Z1862 100),Z3547,(R (R Z4866 u76 76) u124 124)⟩,⟨⟨Z641,Z5776,Z641,Z641⟩,(R u100 Z2067 100),Z3827,Z4988⟩,⟨⟨(R u65 Z849 65),(R (R Z7130 u28 28) u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u126 Z2386 126),(R Z4258 u90 90),(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5412 u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1606,(R u57 Z2947 57),(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨Z443,Z5569,Z443,Z443⟩,(R Z1921 u117 117),Z3663,(R (R Z4887 u76 76) u124 124)⟩,⟨⟨Z682,Z5820,Z682,Z682⟩,(R Z2160 u58 58),Z3864,Z5030⟩,⟨⟨Z1023,(R (R Z7253 u28 28) u92 92),Z1023,Z1023⟩,Z2461,(R Z4330 u91 91),(R (R Z5316 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5342 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z7555 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2521 57),(R Z4518 u107 107)⟩,⟨⟨(R u71 Z318 71),(R (R Z5455 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u100 Z1749 100),Z3375,(R Z4813 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5636 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1968,Z3735,(R Z4946 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z6738 u28 28) u92 92),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2245,(R (R Z4014 u76 76) u107 107),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5374 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1222 86),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R u100 Z2704 100),Z4662⟩,⟨⟨(R u7 Z336 7),(R (R Z5492 u91 91) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u100 Z1850 100),Z3434,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z559,(R (R Z5745 u115 115) u124 124),Z559,Z559⟩,(R u71 Z2016 71),Z3778,Z4971⟩,⟨⟨Z799,(R (R Z6996 u28 28) u92 92),Z799,Z799⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4130 u84 84) u91 91),(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5395 u90 90) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4748 u76 76)⟩,⟨⟨(R u71 Z368 71),Z5543,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u100 Z1866 100),Z3610,(R (R (R Z4871 u76 76) u107 107) u115 115)⟩,⟨⟨Z651,(R Z5786 u124 124),Z651,Z651⟩,(R u100 Z2073 100),Z3831,(R Z5010 u124 124)⟩,⟨⟨(R u86 Z897 86),(R (R (R Z7135 u28 28) u52 52) u92 92),(R u86 Z897 86),(R u86 Z897 86)⟩,(R u126 Z2393 126),(R (R Z4278 u90 90) u107 107),(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5421 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z453,(R (R Z5582 u117 117) u124 124),Z453,Z453⟩,Z1925,Z3690,(R Z4907 u84 84)⟩,⟨⟨Z691,Z5825,Z691,Z691⟩,Z2177,Z3881,(R Z5034 u124 124)⟩,⟨⟨(R u86 Z1103 86),(R (R Z7322 u28 28) u92 92),(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R (R Z2477 u46 46) u64 64),(R Z4346 u91 91),(R (R Z5320 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5346 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),(R (R Z7578 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4570 u115 115)⟩,⟨⟨(R u71 Z322 71),(R Z5466 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u100 Z1754 100),Z3384,(R Z4819 u76 76)⟩,⟨⟨Z515,(R (R Z5645 u115 115) u124 124),Z515,Z515⟩,Z1973,Z3750,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u71 Z736 71),Z6802,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2252,(R (R Z4034 u76 76) u117 117),(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5379 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5499 u91 91) u115 115) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u100 Z1854 100),Z3445,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨(R Z571 u28 28),(R Z5755 u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,Z2033,Z3786,(R Z4975 u117 117)⟩,⟨⟨(R Z807 u76 76),(R (R Z7043 u28 28) u92 92),(R Z807 u76 76),(R Z807 u76 76)⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R Z4154 u84 84) u107 107),(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5400 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u62 (R u30 Z1507 30) 62),(R u119 Z2908 119),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z5549 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1871,Z3635,(R Z4877 u76 76)⟩,⟨⟨(R u30 Z655 30),(R (R Z5797 u107 107) u115 115),(R u30 Z655 30),(R u30 Z655 30)⟩,(R u57 Z2089 57),Z3840,(R Z5016 u115 115)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z7213 u52 52),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2406,(R (R Z4294 u90 90) u115 115),(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5425 u91 91),Z247,Z247⟩,(R u1 Z1666 1),Z3317,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z459,Z5611,Z459,Z459⟩,(R (R Z1949 u46 46) u54 54),Z3707,(R Z4913 u84 84)⟩,⟨⟨(R Z701 u94 94),(R (R Z5833 u117 117) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z2188 u122 122),(R Z3976 u76 76),(R Z5042 u115 115)⟩,⟨⟨(R u86 Z1109 86),(R (R Z7449 u28 28) u92 92),(R u86 Z1109 86),(R u86 Z1109 86)⟩,Z2495,Z4370,(R (R Z5324 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5350 u90 90) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z7591 u28 28) u92 92),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,Z2602,(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u71 Z327 71),(R (R Z5475 u91 91) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1787 u36 36),Z3412,(R Z4827 u76 76)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5717 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R u7 Z1981 7),Z3757,(R Z4956 u91 91)⟩,⟨⟨Z771,(R (R Z6844 u28 28) u92 92),Z771,Z771⟩,Z2261,(R Z4058 u90 90),(R (R Z5089 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1305 30),(R (R (R Z7751 u28 28) u92 92) u111 111),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u126 (R u86 Z2813 86) 126),(R Z4738 u76 76)⟩,⟨⟨(R u7 Z344 7),Z5514,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u100 Z1858 100),Z3472,(R Z4862 u76 76)⟩,⟨⟨Z629,Z5765,Z629,Z629⟩,(R Z2053 u36 36),Z3805,(R Z4982 u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z7093 u52 52),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u126 Z2377 126),(R (R Z4174 u84 84) u117 117),(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5406 u90 90) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u62 (R u30 Z1519 30) 62),Z2920,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z5562 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1894,Z3645,(R Z4883 u76 76)⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,Z2145,Z3860,(R Z5021 u107 107)⟩,⟨⟨Z973,(R (R (R Z7248 u28 28) u92 92) u95 95),Z973,Z973⟩,(R Z2425 u63 63),(R Z4314 u91 91),(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z5433 u91 91),(R u86 Z293 86),(R u86 Z293 86)⟩,(R u65 Z1692 65),Z3339,(R (R (R Z4797 u76 76) u90 90) u124 124)⟩,⟨⟨Z464,(R Z5617 u107 107),Z464,Z464⟩,Z1953,Z3713,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z705,(R (R Z5845 u115 115) u124 124),Z705,Z705⟩,Z2200,(R (R Z3987 u76 76) u90 90),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u86 Z1118 86),Z7464,(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R (R Z2504 u111 111) u128 128),Z4438,(R Z5332 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17044 ok17044)
