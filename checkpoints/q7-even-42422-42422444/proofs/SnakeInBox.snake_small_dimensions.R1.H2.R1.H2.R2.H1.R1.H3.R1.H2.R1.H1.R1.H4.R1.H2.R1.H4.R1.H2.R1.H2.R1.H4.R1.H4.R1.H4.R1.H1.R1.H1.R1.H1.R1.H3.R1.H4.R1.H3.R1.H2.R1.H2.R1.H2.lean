import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s24469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043735273822407524396) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 9150593986731289870426) (lf 1466531) (lf 1466531)) (node (lf 9003074083391570215076) (lf 8191246171619522560036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3449251)) (node (node (lf 5436219409) (lf 981901273039798324) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 1103475377529241626) (lf 55531042086981) (lf 55531042086981)) (lf 1144046262788374758) (lf 128649974611979)) (node (node (lf 1946378253) (lf 9150548930943806783542) (lf 1946378253) (lf 1946378253)) (node (lf 6107619411) (lf 7305658325498614562824) (lf 6107619411) (lf 6107619411)) (lf 16376496348) (lf 1053928081825824796)) (node (node (lf 126456052375714) (lf 1144046255204073536) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101305051) (lf 8781397857995132813332) (lf 15101305051) (lf 15101305051)) (lf 3359031) (lf 1026937269984591912))) (node (node (node (lf 1409392645) (lf 8412724198492798189612) (lf 1409392645) (lf 1409392645)) (node (lf 101717107859607) (lf 9150666047623862812768) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711999717) (lf 891813893100847152) (lf 16711999717) (lf 16711999717)) (lf 5100601355)) (node (node (lf 10182836931262867980292) (lf 1008926169741606964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5436399685) (lf 134702523793446) (lf 5436399685) (lf 5436399685)) (lf 974947) (lf 1144039658134208523)) (node (node (lf 4228128799) (lf 126450682921024) (lf 4228128799) (lf 4228128799)) (node (lf 1531270608053633044) (lf 7453367386077380771848) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3482023) (lf 9150638988642703196188)) (node (node (lf 128654404575394) (lf 1117015860944044108) (lf 128654404575394) (lf 128654404575394)) (node (lf 140202833862871) (lf 891813891356016662) (lf 140202833862871) (lf 140202833862871)) (lf 3391829) (lf 1053965465221333032))) (node (node (node (lf 73735) (lf 954863182198259764) (lf 73735) (lf 73735)) (node (lf 434221) (lf 1103503963624030216) (lf 434221) (lf 434221)) (node (lf 130307900137643) (lf 999907981276201030) (lf 130307900137643) (lf 130307900137643)) (lf 116553870114827)) (node (node (lf 14429905047) (lf 1117018059967332404) (lf 14429905047) (lf 14429905047)) (node (lf 129207314768067) (lf 1103512763743715396) (lf 129207314768067) (lf 129207314768067)) (lf 1108019663920054450) (lf 8633850931400998748188)) (node (node (lf 11208532131) (lf 1026938369496236096) (lf 11208532131) (lf 11208532131)) (node (lf 1108007568553951382) (lf 7305604284502109274124) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162391) (lf 116553870114856)) (node (node (lf 1062944631225090188) (lf 9371909876321398472788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709958095056) (lf 7305649331493499338784) (lf 123709958095056) (lf 123709958095056)) (lf 3457381) (lf 1053936877918650412))) (node (node (node (lf 95118293049477) (lf 126450682822708) (lf 95118293049477) (lf 95118293049477)) (node (lf 5033746499) (lf 1103475377126588436) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 8191291226307494019142) (lf 69826572574827) (lf 69826572574827)) (lf 116553870213127)) (node (node (lf 101165137297544) (lf 1008906378532094006) (lf 101165137297544) (lf 101165137297544)) (node (lf 1827019) (lf 828744803935240200) (lf 1827019) (lf 1827019)) (lf 16712130791) (lf 819740898383806492)) (node (node (lf 88255274378863047984037892) (lf 1080987063388209216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232909840411) (lf 7453367388276404027404) (lf 52232909840411) (lf 52232909840411)) (lf 3424553) (lf 117653516058664)) (node (node (lf 62126769446957) (lf 9150566962934502342742) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772442819) (lf 7305658340891777351716) (lf 15772442819) (lf 15772442819)) (lf 3375473) (lf 1008900880973955116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539918246993887276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557072917) (lf 8634112174264247173210) (lf 3557072917) (lf 3557072917)) (node (lf 13208400242012121219110) (lf 7231916401692590342182) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479)) (node (node (lf 10134659219) (lf 1053958868151468084) (lf 10134659219) (lf 10134659219)) (node (lf 116561454579844) (lf 1103475377931894816) (lf 116561454579844) (lf 116561454579844)) (lf 202317723713584) (lf 1144030862041055243)) (node (node (lf 86322065875085) (lf 8412724203990356328502) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295916739) (lf 7305703361494888349704) (lf 14295916739) (lf 14295916739)) (lf 1720444884563640382) (lf 8043744272225569259548)) (node (node (lf 26940786647049) (lf 1080980466318344268) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101304989) (lf 7674728321559367811092) (lf 15101304989) (lf 15101304989)) (lf 3277119) (lf 981902372551442472))) (node (node (node (lf 4630683653) (lf 8486529189186280128556) (lf 4630683653) (lf 4630683653)) (node (lf 16644513974) (lf 9371999958209550696550) (lf 16644513974) (lf 16644513974)) (node (lf 136355549855972) (lf 7674728336952530599984) (lf 136355549855972) (lf 136355549855972)) (lf 94563100622859)) (node (node (lf 14295408787) (lf 1080983764853276724) (lf 14295408787) (lf 14295408787)) (node (lf 5436399625) (lf 134702523826218) (lf 5436399625) (lf 5436399625)) (lf 679987) (lf 774704900767809564)) (node (node (lf 6375858207) (lf 139646433067072) (lf 6375858207) (lf 6375858207)) (node (lf 1098999269653364932) (lf 7674737322161552801800) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765) (lf 94562295316520)) (node (node (lf 26941055082509) (lf 1117018059967332428) (lf 26941055082509) (lf 26941055082509)) (node (lf 17114587355) (lf 7231844337501482516506) (lf 17114587355) (lf 17114587355)) (lf 3359067) (lf 1117018059967332392))) (node (node (node (lf 1122313) (lf 1026920777309929524) (lf 1122313) (lf 1122313)) (node (lf 69823350956087) (lf 1103466580496564236) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071986469458493610) (lf 7674737351848366751806) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 126450682724363)) (node (node (lf 10134659209) (lf 1117019159478976564) (lf 10134659209) (lf 10134659209)) (node (lf 42336231399437) (lf 1103512764549021776) (lf 42336231399437) (lf 42336231399437)) (lf 2023543) (lf 85766202359836)) (node (node (lf 11476983971) (lf 1117010363385823296) (lf 11476983971) (lf 11476983971)) (node (lf 6510272597) (lf 7305631306099873546252) (lf 6510272597) (lf 6510272597)) (lf 3244315) (lf 125351036878888)) (node (node (lf 4228259887) (lf 9150593983432754987092) (lf 4228259887) (lf 4228259887)) (node (lf 123709823778976) (lf 7674593220167616217120) (lf 123709823778976) (lf 123709823778976)) (lf 3408231) (lf 819749694476828716))) (node (node (node (lf 253963) (lf 139646432968756) (lf 253963) (lf 253963)) (node (lf 15235326147) (lf 1103496267847827476) (lf 15235326147) (lf 15235326147)) (lf 69826438291503) (lf 119852807749643)) (node (node (lf 10404098780955983101962) (lf 1080963973643763766) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1958111) (lf 7231817306008113594376) (lf 1958111) (lf 1958111)) (lf 17114783959) (lf 85767007764508)) (node (node (lf 125355869642914) (lf 1053967664244621376) (lf 125355869642914) (lf 125355869642914)) (node (lf 1558295504352788506) (lf 7674521155976508391444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179) (lf 126450682822696)) (node (node (lf 91880723694654925561987088) (lf 9150593984532266614870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 195719848542276) (lf 7231916400593078714404) (lf 195719848542276) (lf 195719848542276)) (lf 3482023) (lf 1080958476085624876)))) (node (node (node (node (lf 1335443) (lf 8855401020266358947884) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 8486529217773582450784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577847527) (lf 936849888703545382) (lf 16577847527) (lf 16577847527)) (lf 3441023)) (node (node (lf 10403111059) (lf 981902372551442484) (lf 10403111059) (lf 10403111059)) (node (lf 125358554259588) (lf 1103489671583268896) (lf 125358554259588) (lf 125358554259588)) (lf 16175194349) (lf 1053962166686400523)) (node (node (lf 121506572181645) (lf 9150639002936354357302) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430134419) (lf 882806691161735176) (lf 14430134419) (lf 14430134419)) (lf 140204310257855) (lf 8486511165991677591580)) (node (node (lf 1333091880732491784) (lf 1026938369496236108) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 53332690034775) (lf 8781587009179482718228) (lf 53332690034775) (lf 53332690034775)) (lf 3162439) (lf 1080981565829988392))) (node (node (node (lf 11074084997) (lf 8634112148975479734316) (lf 11074084997) (lf 11074084997)) (node (lf 12013887643) (lf 1103469878763061256) (lf 12013887643) (lf 12013887643)) (node (lf 16644964580) (lf 909831590682116158) (lf 16644964580) (lf 16644964580)) (lf 1053936877918584843)) (node (node (lf 14295408773) (lf 1035951066443415604) (lf 14295408773) (lf 14295408773)) (node (lf 565257) (lf 134703329247300) (lf 565257) (lf 565257)) (lf 2007251) (lf 1008892084880736284)) (node (node (lf 10625756950164884652048) (lf 1026937269984591936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1098999269653250196) (lf 8191291192222633558024) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293453) (lf 1008900880973791272)) (node (node (lf 97318390292621) (lf 1144042956669141068) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510338129) (lf 7453223280784909303834) (lf 6510338129) (lf 6510338129)) (lf 3490139) (lf 94562295382060))) (node (node (node (lf 106507) (lf 1116992771199516724) (lf 106507) (lf 106507)) (node (lf 17114325175) (lf 134702523580428) (lf 17114325175) (lf 17114325175)) (node (lf 15906726117) (lf 7674737355146901635140) (lf 15906726117) (lf 15906726117)) (lf 139646432870411)) (node (node (lf 12416376969) (lf 1144042956669141044) (lf 12416376969) (lf 12416376969)) (node (lf 1495239061920104460) (lf 7674476113383164837896) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147447) (lf 981870486713958428)) (node (node (lf 15235113123) (lf 1035947767908483136) (lf 15235113123) (lf 15235113123)) (node (lf 8120967255) (lf 7231871351402665394188) (lf 8120967255) (lf 8120967255)) (lf 3277089) (lf 136347495333928)) (node (node (lf 7449468971) (lf 9150611997831264501844) (lf 7449468971) (lf 7449468971)) (node (lf 7181492323) (lf 882806692772347936) (lf 7181492323) (lf 7181492323)) (lf 3359083) (lf 8264961094718503436332))) (node (node (node (lf 2214731789) (lf 123151745384500) (lf 2214731789) (lf 2214731789)) (node (lf 14161633475) (lf 1103473178237517846) (lf 14161633475) (lf 14161633475)) (lf 140203907735787) (lf 126450682822667)) (node (node (lf 14698127515) (lf 1116992771199696950) (lf 14698127515) (lf 14698127515)) (node (lf 7583965261) (lf 6125057697579801018376) (lf 7583965261) (lf 7583965261)) (lf 16577650871) (lf 1008892084880932892)) (node (node (lf 56628540153895) (lf 1053968763756265536) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510733373595) (lf 7231844334202947633172) (lf 121510733373595) (lf 121510733373595)) (lf 3522861) (lf 139646432968744)) (node (node (lf 1966257) (lf 9371972927815693402198) (lf 1966257) (lf 1966257)) (node (lf 195719848296484) (lf 882806693040783396) (lf 195719848296484) (lf 195719848296484)) (lf 3424627) (lf 981879282807177260)))) (node (node (node (node (lf 1089541) (lf 8486484153190006341676) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 9371972933313251541088) (lf 101717107957927) (lf 101717107957927)) (node (lf 127008828350631) (lf 7674728331454972461094) (lf 127008828350631) (lf 127008828350631)) (lf 85766202163211)) (node (node (lf 7748434236364146507923) (lf 1053959967663112244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14430036163) (lf 1103489671851704356) (lf 14430036163) (lf 14430036163)) (lf 16175177937) (lf 1053965465221333003)) (node (node (lf 990878240020267148) (lf 117653516156992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1744981) (lf 7231979435594699227144) (lf 1744981) (lf 1744981)) (lf 140203706269886) (lf 8634103132980131954716)) (node (node (lf 11611234467) (lf 1053962166686400588) (lf 11611234467) (lf 11611234467)) (node (lf 123710025195735) (lf 7305649325995941199894) (lf 123710025195735) (lf 123710025195735)) (lf 3391821) (lf 1035947767908483112))) (node (node (node (lf 13221601413) (lf 9371999926323713490988) (lf 13221601413) (lf 13221601413)) (node (lf 11946770586) (lf 134702523547656) (lf 11946770586) (lf 11946770586)) (node (lf 1630363545429098538) (lf 936856486981271620) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 4295393287)) (node (node (lf 10256632915856606773254) (lf 1144037459110920244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 58829979623499) (lf 1103496270666399806) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 774704901304713244)) (node (node (lf 2617548835) (lf 1117009263874179136) (lf 2617548835) (lf 2617548835)) (node (lf 5839052823) (lf 7453151215494289850380) (lf 5839052823) (lf 5839052823)) (lf 3293455) (lf 1144008871808172072)) (node (node (lf 130304007577765) (lf 8265105231896812109908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1585320401457250336) (lf 7453277323980437848090) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795) (lf 981879282806980652))) (node (node (node (lf 1155085) (lf 117653516058676) (lf 1155085) (lf 1155085)) (node (lf 35738356162593) (lf 1103466581033435156) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 8191291225207982391364) (lf 15906676909) (lf 15906676909)) (lf 1008906378532012043)) (node (node (lf 12416458889) (lf 100060658925622) (lf 12416458889) (lf 12416458889)) (node (lf 1712327) (lf 7674512142180183867400) (lf 1712327) (lf 1712327)) (lf 7986798679) (lf 1053928081825628188)) (node (node (lf 55528357437477) (lf 1144034160575987776) (lf 55528357437477) (lf 55528357437477)) (node (lf 991317) (lf 909828289194442764) (lf 991317) (lf 991317)) (lf 3211559) (lf 1026920777309929512)) (node (node (lf 35737416622125) (lf 9150666041026793046100) (lf 35737416622125) (lf 35737416622125)) (node (lf 15369789603) (lf 7674701306558673305632) (lf 15369789603) (lf 15369789603)) (lf 3506539) (lf 94563100786732))) (node (node (node (lf 3288473609) (lf 131948912148532) (lf 3288473609) (lf 3288473609)) (node (lf 55530505150531) (lf 1103486372377247766) (lf 55530505150531) (lf 55530505150531)) (lf 140203773485287) (lf 139646432968715)) (node (node (lf 18143888236565) (lf 8412670160794827784246) (lf 18143888236565) (lf 18143888236565)) (node (lf 16107962577) (lf 7674584199774221926408) (lf 16107962577) (lf 16107962577)) (lf 136905708437688) (lf 1080949679992602652)) (node (node (lf 12215181474) (lf 1080992560946430016) (lf 12215181474) (lf 12215181474)) (node (lf 999920078253867210) (lf 7305649324896429572116) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797) (lf 125351037075496)) (node (node (lf 3691405331) (lf 9372062999808240975958) (lf 3691405331) (lf 3691405331)) (node (lf 15906676933) (lf 7674701308757696561188) (lf 15906676933) (lf 15906676933)) (lf 3252619) (lf 1080958476085723180))))) (node (node (node (node (node (lf 286725) (lf 8412670155297269645356) (lf 286725) (lf 286725)) (node (lf 1466515) (lf 8486529214475047567450) (lf 1466515) (lf 1466515)) (node (lf 1892455) (lf 8781541981979301953572) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 1543675923) (lf 1008922871206674484) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182403) (lf 1103486372645683226) (lf 125908377182403) (lf 125908377182403)) (lf 1974385) (lf 131948912148491)) (node (node (lf 18143888187405) (lf 9371909859828724056118) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107586579) (lf 7674593206973476683784) (lf 6107586579) (lf 6107586579)) (lf 2089087) (lf 8265096193911231774748)) (node (node (lf 26940786663461) (lf 1144050653250650176) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832853205) (lf 7674638249566820237332) (lf 14832853205) (lf 14832853205)) (lf 3408183) (lf 1035944469373550632))) (node (node (node (lf 2483134469) (lf 8634085127377715462188) (lf 2483134469) (lf 2483134469)) (node (lf 9076626847213796245654) (lf 9372026976508780085344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16712081639) (lf 909828291610361904) (lf 16712081639) (lf 16712081639)) (lf 94561490010123)) (node (node (lf 10182981046450943836164) (lf 1026940568519524404) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 581701) (lf 1103489671985922086) (lf 581701) (lf 581701)) (lf 974931) (lf 1080992560946429963)) (node (node (lf 2080595991) (lf 128649974612032) (lf 2080595991) (lf 2080595991)) (node (lf 121510330785989) (lf 7674728314962298044424) (lf 121510330785989) (lf 121510330785989)) (lf 3547567) (lf 9150666010240467468316)) (node (node (lf 1417261) (lf 1035953265466703948) (lf 1417261) (lf 1417261)) (node (lf 17114603743) (lf 999900282413105174) (lf 17114603743) (lf 17114603743)) (lf 3424597) (lf 1117015860944044072))) (node (node (node (lf 188423) (lf 963870381587218484) (lf 188423) (lf 188423)) (node (lf 434205) (lf 1103512759717183496) (lf 434205) (lf 434205)) (node (lf 131407411962059) (lf 936859785516154954) (lf 131407411962059) (lf 131407411962059)) (lf 117653515960331)) (node (node (lf 118209782145171) (lf 1144039658134208564) (lf 118209782145171) (lf 118209782145171)) (node (lf 128657491845314) (lf 1103496271203270726) (lf 128657491845314) (lf 128657491845314)) (lf 2040053) (lf 9150359765465805717532)) (node (node (lf 11476967587) (lf 1035945568885194816) (lf 11476967587) (lf 11476967587)) (node (lf 1108003719927611542) (lf 7453178237092054122508) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211543) (lf 117653515960360)) (node (node (lf 1062946280693858444) (lf 8634058127770183745620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709958095008) (lf 7674584212968361459744) (lf 123709958095008) (lf 123709958095008)) (lf 3506533) (lf 1080958476085526572))) (node (node (node (lf 10470137988) (lf 128649974513716) (lf 10470137988) (lf 10470137988)) (node (lf 13356277955) (lf 134702523645972) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574823) (lf 8781650087062056714310) (lf 69826572574823) (lf 69826572574823)) (lf 116553870213131)) (node (node (lf 101165808402568) (lf 1026920777310011446) (lf 101165808402568) (lf 101165808402568)) (node (lf 1958091) (lf 7231799291609604079624) (lf 1958091) (lf 1958091)) (lf 16712130775) (lf 7896026204447548293148)) (node (node (lf 125905692565667) (lf 1117015860944044096) (lf 125905692565667) (lf 125905692565667)) (node (lf 1558297154224275530) (lf 7674755338759085572108) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457321) (lf 119852807749672)) (node (node (lf 35737416572945) (lf 8412724221582542372950) (lf 35737416572945) (lf 35737416572945)) (node (lf 15772442787) (lf 7674593222366639472676) (lf 15772442787) (lf 15772442787)) (lf 3408241) (lf 1026915279751872556)))) (node (node (node (node (lf 1204357) (lf 8043744281021662281772) (lf 1204357) (lf 1204357)) (node (lf 1387137825643986964) (lf 9150621008329054142554) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13208400238163494748198) (lf 7305703377987562766374) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359103)) (node (node (lf 10403094675) (lf 1080980466318344244) (lf 10403094675) (lf 10403094675)) (node (lf 125357547602052) (lf 1103478676466827296) (lf 125357547602052) (lf 125357547602052)) (lf 1657386792661942320) (lf 1053959967663112203)) (node (node (lf 121506572230805) (lf 9150593966940080570422) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295916691) (lf 7674638242969750470664) (lf 14295916691) (lf 14295916691)) (lf 1720444884563509310) (lf 8412679153700431380508)) (node (node (lf 1333091880732508196) (lf 1117009263874179148) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832803997) (lf 7674737328758622568468) (lf 14832803997) (lf 14832803997)) (lf 3309887) (lf 1008923970718318632))) (node (node (node (lf 4630814725) (lf 8634103141776224976940) (lf 4630814725) (lf 4630814725)) (node (lf 12819259563) (lf 1103458883646619656) (lf 12819259563) (lf 12819259563)) (node (lf 16108011748) (lf 8191291214212866113584) (lf 16108011748) (lf 16108011748)) (lf 954857684640038923)) (node (node (lf 117108525670547) (lf 1117012562409111604) (lf 117108525670547) (lf 117108525670547)) (node (lf 581641) (lf 1103489672254357546) (lf 581641) (lf 581641)) (lf 1666396739890462770) (lf 85765396955164)) (node (node (lf 1318945) (lf 963886874261880896) (lf 1318945) (lf 1318945)) (node (lf 1098999269653364884) (lf 8191246156226359771144) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149) (lf 954857684640038952)) (node (node (lf 3020201997) (lf 1144039658134208588) (lf 3020201997) (lf 3020201997)) (node (lf 17114587351) (lf 7305631313796454940698) (lf 17114587351) (lf 17114587351)) (lf 3391835) (lf 1144039658134208552))) (node (node (node (lf 2751602697) (lf 1035927976698888244) (lf 2751602697) (lf 2751602697)) (node (lf 69823216672815) (lf 1103469879031496716) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062978719843958954) (lf 7674755366246876266558) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 128649974415371)) (node (node (lf 12416376981) (lf 1144040757645852724) (lf 12416376981) (lf 12416376981)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079) (lf 85767007666204)) (node (node (lf 12013854883) (lf 1144031961552699456) (lf 12013854883) (lf 12013854883)) (node (lf 712789) (lf 7453205258689818394636) (lf 712789) (lf 712789)) (lf 3178785) (lf 126450682724392)) (node (node (lf 7449485359) (lf 8486529211176512684116) (lf 7449485359) (lf 7449485359)) (node (lf 1859683) (lf 8781397864592202580000) (lf 1859683) (lf 1859683)) (lf 3424615) (lf 7822239236948668891180))) (node (node (node (lf 385035) (lf 116553870311476) (lf 385035) (lf 385035)) (node (lf 13624729795) (lf 1103512760522489876) (lf 13624729795) (lf 13624729795)) (lf 13503521126143666995246) (lf 123151745286155)) (node (node (lf 85232590831888008332066826) (lf 1116992771199598646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1071978771065159878) (lf 7674539163777948139528) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 17114783927) (lf 954848888547180572)) (node (node (lf 125355399856260) (lf 1080989262411497536) (lf 125355399856260) (lf 125355399856260)) (node (lf 12765570287405265141786) (lf 7231817312605183361044) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244331) (lf 128649974513704)) (node (node (lf 1450156) (lf 9371954913417183887446) (lf 1450156) (lf 1450156)) (node (lf 195719848542244) (lf 7305703376888051138596) (lf 195719848542244) (lf 195719848542244)) (lf 3506545) (lf 1116987273641459756)))) (node (node (node (node (lf 1597587) (lf 9371909854331165917228) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 8634103170363527299168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040911047) (lf 999900283486847014) (lf 16040911047) (lf 16040911047)) (lf 3473791)) (node (node (lf 14161207443) (lf 1008923970718318644) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1103496268653133856) (lf 1630279) (lf 1630279)) (lf 132507192107185) (lf 1080983764853276683)) (node (node (lf 720662262378037388) (lf 9150666024534118629430) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698569923) (lf 891813890416492552) (lf 14698569923) (lf 14698569923)) (lf 140204243271902) (lf 9150593952646429409308)) (node (node (lf 1400875) (lf 1080981565829988428) (lf 1400875) (lf 1400875)) (node (lf 69825498701915) (lf 6125057705276382412822) (lf 69825498701915) (lf 69825498701915)) (lf 3490121) (lf 1117010363385823272))) (node (node (node (lf 13221568645) (lf 8855473077860397006892) (lf 13221568645) (lf 13221568645)) (node (lf 12752142506) (lf 1103472077786349576) (lf 12752142506) (lf 12752142506)) (node (lf 1925227) (lf 999903583229689918) (lf 1925227) (lf 1925227)) (lf 1080958476085461003)) (node (node (lf 117108525670533) (lf 1053965465221333044) (lf 117108525670533) (lf 117108525670533)) (node (lf 663561) (lf 134703463465030) (lf 663561) (lf 663561)) (lf 2007219) (lf 1026906483658653724)) (node (node (lf 10625756967207516225552) (lf 1035944469373550656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1761367) (lf 8781587002582412951560) (lf 1761367) (lf 1761367)) (lf 3162383) (lf 1026915279751708712)) (node (node (lf 95119232770189) (lf 1117024657037197388) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510338081) (lf 7453232287984164061210) (lf 6510338081) (lf 6510338081)) (lf 3318163) (lf 94563100688428))) (node (node (node (lf 221195) (lf 1144014369366392884) (lf 221195) (lf 221195)) (node (lf 17047216310) (lf 1103489670241091596) (lf 17047216310) (lf 17047216310)) (node (lf 15906726061) (lf 8191246189211708604484) (lf 15906726061) (lf 15906726061)) (lf 100059853537291)) (node (node (lf 10805747849) (lf 1117024657037197364) (lf 10805747849) (lf 10805747849)) (node (lf 1495237412451287052) (lf 5682263782215928414216) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800679) (lf 1008892084880834588)) (node (node (lf 8338730055520019054755) (lf 1053962166686400576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 991319) (lf 828755799320117260) (lf 991319) (lf 991319)) (lf 3195173) (lf 139646432870440)) (node (node (lf 7449468967) (lf 9371972926716181774420) (lf 7449468967) (lf 7449468967)) (node (lf 15504023779) (lf 891813892027105312) (lf 15504023779) (lf 15504023779)) (lf 3391851) (lf 8412535047308448284716))) (node (node (node (lf 3288473613) (lf 125351037075508) (lf 3288473613) (lf 3288473613)) (node (lf 15235375299) (lf 1103475377260806166) (lf 15235375299) (lf 15235375299)) (lf 16175194347) (lf 128649974513675)) (node (node (lf 14698111123) (lf 7896161326730020814902) (lf 14698111123) (lf 14698111123)) (node (lf 62128917192781) (lf 828752500516749320) (lf 62128917192781) (lf 62128917192781)) (lf 2039929) (lf 1026906483658850332)) (node (node (lf 88858040197222780681601030) (lf 1080990361923141696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (lf 3178801) (lf 116553870311464)) (node (node (lf 16107577516) (lf 9150639020528540401750) (lf 16107577516) (lf 16107577516)) (node (lf 15369789637) (lf 891813892295540772) (lf 15369789637) (lf 15369789637)) (lf 3473779) (lf 1008900880974053420)))) (node (node (node (node (lf 872488965) (lf 8634058105779951190060) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 9150621011627589025888) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805189808295) (lf 7674737338654227218470) (lf 135805189808295) (lf 135805189808295)) (lf 85767007469579)) (node (node (lf 1220629) (lf 1080981565829988404) (lf 1220629) (lf 1220629)) (node (lf 127008023044291) (lf 1103490771363348516) (lf 127008023044291) (lf 127008023044291)) (lf 16175177905) (lf 1080987063388209163)) (node (node (lf 990879889489035404) (lf 119852807848000) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704933445) (lf 7305766411889671651336) (lf 5704933445) (lf 5704933445)) (lf 1148553160883421374) (lf 9150611967044938924060)) (node (node (lf 129204227498147) (lf 1117012562409111628) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101321435) (lf 6494001593950499291158) (lf 15101321435) (lf 15101321435)) (lf 3440973) (lf 1080983764853276712))) (node (node (node (lf 11074183301) (lf 9150666019036560490540) (lf 11074183301) (lf 11074183301)) (node (lf 532533) (lf 1103489669972656136) (lf 532533) (lf 532533)) (node (lf 1630363545428901930) (lf 999906881764573252) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 4295393291)) (node (node (lf 10256777031044682629126) (lf 1035953265466703924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12175328511995280900106) (lf 1103490773510832196) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1859795) (lf 774704902110019612)) (node (node (lf 2885984291) (lf 1144030862041055296) (lf 2885984291) (lf 2885984291)) (node (lf 122609976533143) (lf 7674512144379207122956) (lf 122609976533143) (lf 122609976533143)) (lf 3178773) (lf 100059182432296)) (node (node (lf 792728653582860428) (lf 8412679184486756958292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123710025212065) (lf 7674701303260138422298) (lf 123710025212065) (lf 123710025212065)) (lf 3375461) (lf 1008900880973856812))) (node (node (node (lf 42334217805837) (lf 119852807749684) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477601) (lf 1103469879568367636) (lf 4362477601) (lf 4362477601)) (node (lf 1080994218402152620) (lf 8781587035567761784900) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 1080963973643681803)) (node (node (lf 828750302433935496) (lf 954863182198341686) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1827025) (lf 6051207670890045292552) (lf 1827025) (lf 1827025)) (lf 7986798647) (lf 1080949679992504348)) (node (node (lf 55528894308389) (lf 1026943867054456896) (lf 55528894308389) (lf 55528894308389)) (node (lf 991329) (lf 936849886958714892) (lf 991329) (lf 991329)) (lf 3227943) (lf 1053942375476805672)) (node (node (lf 62125695688745) (lf 9372062998708729348180) (lf 62125695688745) (lf 62125695688745)) (node (lf 15772475619) (lf 7674728328156437577760) (lf 15772475619) (lf 15772475619)) (lf 3539307) (lf 954857684640202796))) (node (node (node (lf 5435957257) (lf 136347495530548) (lf 5435957257) (lf 5435957257)) (node (lf 5704884293) (lf 1103496267982045206) (lf 5704884293) (lf 5704884293)) (lf 16040943847) (lf 119852807847947)) (node (node (lf 18143888236557) (lf 9150539923744552026166) (lf 18143888236557) (lf 18143888236557)) (node (lf 1728595) (lf 8191093033839028895752) (lf 1728595) (lf 1728595)) (lf 2007277) (lf 1116978477548437532)) (node (node (lf 15436406946) (lf 1117021358502264896) (lf 15436406946) (lf 15436406946)) (node (lf 999920078253867162) (lf 7674584206371291693076) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473717) (lf 136347495530536)) (node (node (lf 1499315) (lf 8412724223781565628506) (lf 1499315) (lf 1499315)) (node (lf 15906676901) (lf 7305793448880598712356) (lf 15906676901) (lf 15906676901)) (lf 3375481) (lf 1116987273641558060))))) (node (node (node (node (node (lf 155659) (lf 8486457131592242069548) (lf 155659) (lf 155659)) (node (lf 3557187621) (lf 8634103167064992415834) (lf 3557187621) (lf 3557187621)) (node (lf 61029808136231) (lf 8191291207615796346916) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 1812111379) (lf 1026937269984591924) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182341) (lf 1103472079396962336) (lf 125908377182341) (lf 125908377182341)) (lf 62129856716849) (lf 139646433067019)) (node (node (lf 88521223397517) (lf 8486484158687564480566) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430150867) (lf 828759097586614280) (lf 14430150867) (lf 14430150867)) (lf 69826438225983) (lf 8412670146501176623132)) (node (node (lf 22542605918217) (lf 1026937269984591948) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832853149) (lf 7674701299961603538964) (lf 14832853149) (lf 14832853149)) (lf 3424567) (lf 1117009263874179112))) (node (node (node (lf 4630618117) (lf 8855446056262632734764) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 9372063005305799114848) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16712081637) (lf 936849889374634032) (lf 16712081637) (lf 16712081637)) (lf 819749693805658123)) (node (node (lf 10182981059645553156114) (lf 1035947767908483124) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4765294601) (lf 1103496269055787046) (lf 4765294601) (lf 4765294601)) (lf 811091) (lf 1144042956669141003)) (node (node (lf 4228112407) (lf 131948912148544) (lf 4228112407) (lf 4228112407)) (node (lf 117112149942421) (lf 8191237149027105013768) (lf 117112149942421) (lf 117112149942421)) (lf 3178761) (lf 94561490010152)) (node (node (lf 3020251173) (lf 1053967664244621388) (lf 3020251173) (lf 3020251173)) (node (lf 14967070935) (lf 7674701301061115166742) (lf 14967070935) (lf 14967070935)) (lf 3490133) (lf 1053967664244621352))) (node (node (node (lf 319495) (lf 981884780365135924) (lf 319495) (lf 319495)) (node (lf 368669) (lf 1103463281961631756) (lf 368669) (lf 368669)) (node (lf 1071986469458690250) (lf 7305793463174249873470) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 119852807651339)) (node (node (lf 117659959222418) (lf 1053968763756265524) (lf 117659959222418) (lf 117659959222418)) (node (lf 44535388921925) (lf 1103496271471706186) (lf 44535388921925) (lf 44535388921925)) (lf 2007269) (lf 9371720694350722990108)) (node (node (lf 12013838499) (lf 1053959967663112256) (lf 12013838499) (lf 12013838499)) (node (lf 1108007568553853078) (lf 7674539165976971395084) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227927) (lf 119852807651368)) (node (node (lf 3288719403) (lf 9150566961834990714964) (lf 3288719403) (lf 3288719403)) (node (lf 1013431976714698912) (lf 8191093047033168429088) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539301) (lf 1116987273641361452))) (node (node (node (lf 11543879812) (lf 131948912050228) (lf 11543879812) (lf 11543879812)) (node (lf 13624713411) (lf 1103486372243030036) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574767) (lf 8191291228506517274698) (lf 69826572574767) (lf 69826572574767)) (lf 117653516058635)) (node (node (lf 101165808386184) (lf 1035927976698970166) (lf 101165808386184) (lf 101165808386184)) (node (lf 1827015) (lf 7674521149379438624776) (lf 1827015) (lf 1827015)) (lf 16712130743) (lf 8264961085922410414108)) (node (node (lf 125905692565637) (lf 1144037459110920256) (lf 125905692565637) (lf 125905692565637)) (node (lf 1558297154224275482) (lf 8191264172823892541452) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522857) (lf 123151745286184)) (node (node (lf 62126769446953) (lf 8634085150467459645526) (lf 62126769446953) (lf 62126769446953)) (node (lf 8634112179769926238370) (lf 6494019616045590200356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441009) (lf 1035922479140831276)))) (node (node (node (node (lf 1335429) (lf 8265105209906579554348) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 9372026973210245202010) (lf 1499191) (lf 1499191)) (node (lf 13208400242012120989734) (lf 882806693175001126) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3383707)) (node (node (lf 12013707411) (lf 1117009263874179124) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276495052932) (lf 134702523744288) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1657386792661942320) (lf 1144031961552699403)) (node (node (lf 121506572230797) (lf 8634103147273783115830) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698602707) (lf 8191147077034557440008) (lf 14698602707) (lf 14698602707)) (lf 1720444884026638398) (lf 8265123215508996046876)) (node (node (lf 1333088032240467976) (lf 1144030862041055308) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1008927827197329564) (lf 7674755343157132083220) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3408193) (lf 1026938369496236072))) (node (node (node (lf 9463472261) (lf 9150611975841031946284) (lf 9463472261) (lf 9463472261)) (node (lf 12819259547) (lf 1103463281693196296) (lf 12819259547) (lf 12819259547)) (node (lf 16644882660) (lf 882809992917844030) (lf 16644882660) (lf 16644882660)) (lf 963864884028997643)) (node (node (lf 10537312389) (lf 1144034160575987764) (lf 10537312389) (lf 10537312389)) (node (lf 663621) (lf 1103496269324222506) (lf 663621) (lf 663621)) (lf 2023669) (lf 85766202261532)) (node (node (lf 53330676293661) (lf 981901273039798336) (lf 53330676293661) (lf 53330676293661)) (node (lf 1098995421161226388) (lf 8781541966586139164680) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301) (lf 963864884028997672)) (node (node (lf 11068262641749675245580) (lf 1117019159478976588) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1144037465621479638) (lf 7453205266386399789082) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440987) (lf 1117021358502264872))) (node (node (node (lf 9740061023700435124228) (lf 1053942375476805684) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 69823216672799) (lf 1103472078054785036) (lf 69823216672799) (lf 69823216672799)) (node (lf 1071985919098699946) (lf 8191291221909447508030) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 131948911951883)) (node (node (lf 10805764233) (lf 1080992560946430004) (lf 10805764233) (lf 10805764233)) (node (lf 1495239061920104516) (lf 5682227753418909384712) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147495) (lf 954848888547082268)) (node (node (lf 15235080355) (lf 1008926169741606976) (lf 15235080355) (lf 15235080355)) (node (lf 8120885333) (lf 7674566187574735667212) (lf 8120885333) (lf 8120885333)) (lf 3211553) (lf 128649974415400)) (node (node (lf 3154468903) (lf 8634103163766457532500) (lf 3154468903) (lf 3154468903)) (node (lf 6913040483) (lf 828759099197227040) (lf 6913040483) (lf 6913040483)) (lf 3457383) (lf 7896026213243641315372))) (node (node (node (lf 9961448981879765155846) (lf 117653516156980) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 14161600707) (lf 1103469879702585366) (lf 14161600707) (lf 14161600707)) (lf 13503584177088541540398) (lf 125351036977159)) (node (node (lf 10537361555) (lf 1144014369366474806) (lf 10537361555) (lf 10537361555)) (node (lf 1712209) (lf 828750301493461000) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 963856087936139292)) (node (node (lf 125355869642884) (lf 1117018059967332416) (lf 125355869642884) (lf 125355869642884)) (node (lf 122610379350171) (lf 7305604288900155785236) (lf 122610379350171) (lf 122610379350171)) (lf 3260715) (lf 131948912050216)) (node (node (lf 16107577516) (lf 8634103164865969160278) (lf 16107577516) (lf 16107577516)) (node (lf 1603336999258325028) (lf 7453277329477995986980) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091) (lf 1144008871808335916)))) (node (node (node (node (lf 1597603) (lf 8265123224305089069100) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 8855464099248444571744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16040911015) (lf 7231979452087373643814) (lf 16040911015) (lf 16040911015)) (lf 3506559)) (node (node (lf 12013756563) (lf 1026938369496236084) (lf 12013756563) (lf 12013756563)) (node (lf 6912925767) (lf 1103478676735262756) (lf 6912925767) (lf 6912925767)) (lf 16175194321) (lf 1144034160575987723)) (node (node (lf 990879889489084564) (lf 9372062982216054931510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14698569875) (lf 936849886690279432) (lf 14698569875) (lf 14698569875)) (lf 140204243271870) (lf 9371954881531346681884)) (node (node (lf 10994466657705893576714) (lf 1117010363385823308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 69825498701911) (lf 6493992586751244533782) (lf 69825498701911) (lf 69825498701911)) (lf 3293515) (lf 1144031961552699432))) (node (node (node (lf 10000375941) (lf 9371981911925203976236) (lf 10000375941) (lf 10000375941)) (node (lf 12752142490) (lf 1103473177297993736) (lf 12752142490) (lf 12752142490)) (node (lf 61030076604459) (lf 891820490707484740) (lf 61030076604459) (lf 61030076604459)) (lf 1144008871808172043)) (node (node (lf 954848892909928580) (lf 1080987063388209204) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1477224662940811272) (lf 134704134553680) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 2023651) (lf 1116978477548240924)) (node (node (lf 15100813469) (lf 1053958868151468096) (lf 15100813469) (lf 15100813469)) (node (lf 6376054855) (lf 7231790286609372577804) (lf 6376054855) (lf 6376054855)) (lf 3244303) (lf 1035922479140667432)) (node (node (lf 130303739125901) (lf 1144046255204073548) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332689952801) (lf 7674593216869081333786) (lf 53332689952801) (lf 53332689952801)) (lf 3408225) (lf 954857684640104492))) (node (node (node (lf 352267) (lf 5100798004) (lf 352267) (lf 352267)) (node (lf 4362592305) (lf 1103496267310956556) (lf 4362592305) (lf 4362592305)) (node (lf 16175177957) (lf 8781541999571487998020) (lf 16175177957) (lf 16175177957)) (lf 100060658843659)) (node (node (lf 12416458901) (lf 1144046255204073524) (lf 12416458901) (lf 12416458901)) (node (lf 1495239061920055308) (lf 5903624711100845686792) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8523800663) (lf 1026906483658752028)) (node (node (lf 1351717) (lf 1080983764853276736) (lf 1351717) (lf 1351717)) (node (lf 794709) (lf 7453250294686092181516) (lf 794709) (lf 794709)) (lf 3227941) (lf 100059853537320)) (node (node (lf 7449600047) (lf 9371981933915436531796) (lf 7449600047) (lf 7449600047)) (node (lf 15772459235) (lf 909828290536620064) (lf 15772459235) (lf 15772459235)) (lf 3441003) (lf 8855256905078282829868))) (node (node (node (lf 5435957261) (lf 126450682921012) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 1103478675795738646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203907735783) (lf 131948912050187)) (node (node (lf 119857237680274) (lf 8043735279319965663286) (lf 119857237680274) (lf 119857237680274)) (node (lf 7584096337) (lf 7231862342004387381256) (lf 7584096337) (lf 7584096337)) (lf 25233924214) (lf 1035913683047809052)) (node (node (lf 88859811084653856798556166) (lf 1117019159478976576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 122610245001371) (lf 7674566191972782178324) (lf 122610245001371) (lf 122610245001371)) (lf 3211569) (lf 117653516156968)) (node (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 15369789605) (lf 1071957877390688292) (lf 15369789605) (lf 15369789605)) (lf 3506547) (lf 1026915279751970860)))) (node (node (node (node (lf 1409359877) (lf 8855419034664868462636) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091735) (lf 8855491120846208843872) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076870067985174806694) (lf 8191291208715307974694) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954848888546885643)) (node (node (lf 46732801187861) (lf 1117010363385823284) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503909063) (lf 1103496268921569316) (lf 15503909063) (lf 15503909063)) (lf 16174948529) (lf 1144037459110920203)) (node (node (lf 2214846491) (lf 123151745384512) (lf 2214846491) (lf 2214846491)) (node (lf 5704933397) (lf 7674701293364533772296) (lf 5704933397) (lf 5704933397)) (lf 3227907) (lf 9371972895929856196636)) (node (node (lf 15772000427) (lf 1026943867054456908) (lf 15772000427) (lf 15772000427)) (node (lf 140202833862875) (lf 7231871356900223533078) (lf 140202833862875) (lf 140202833862875)) (lf 3457357) (lf 1117012562409111592))) (node (node (node (lf 13221666949) (lf 100059853537332) (lf 13221666949) (lf 13221666949)) (node (lf 532525) (lf 1103490769484300296) (lf 532525) (lf 532525)) (node (lf 1630361895557480490) (lf 1071964475802632260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 5100699659)) (node (node (lf 10256777044239291965446) (lf 1053967664244621364) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14698504387) (lf 1103492972534120516) (lf 14698504387) (lf 14698504387)) (lf 1859763) (lf 7822194192156302082076)) (node (node (lf 2886000675) (lf 981902372551442496) (lf 2886000675) (lf 2886000675)) (node (lf 1108007568553951430) (lf 6272586616372495335436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195157) (lf 4295393320)) (node (node (lf 1062946280693907620) (lf 8855401042256591503444) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123710025113761) (lf 7674728324857902694426) (lf 123710025113761) (lf 123710025113761)) (lf 3391845) (lf 1026915279751774252))) (node (node (node (lf 80999653353768227677749252) (lf 123151745286196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1441187619047604256) (lf 1103472078591655956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 8781650085962545086532) (lf 1957999) (lf 1957999)) (lf 1144014369366392843)) (node (node (lf 87970997764232) (lf 963870381587300406) (lf 87970997764232) (lf 87970997764232)) (node (lf 1958097) (lf 6124994647185017716744) (lf 1958097) (lf 1958097)) (lf 7986667575) (lf 1116978477548339228)) (node (node (lf 55528894341157) (lf 1035951066443415616) (lf 55528894341157) (lf 55528894341157)) (node (lf 1549304248956272724) (lf 7453340366678639755276) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3260711) (lf 5100797992)) (node (node (lf 35737416605737) (lf 8412697199984778100822) (lf 35737416605737) (lf 35737416605737)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3285391) (lf 963864884029161516))) (node (node (node (lf 3288604689) (lf 139646433067060) (lf 3288604689) (lf 3288604689)) (node (lf 6778626117) (lf 1103469879971020826) (lf 6778626117) (lf 6778626117)) (lf 17114718443) (lf 123151745384459)) (node (node (lf 15944730714125) (lf 9371900852629469298742) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839167571) (lf 828753600028393480) (lf 5839167571) (lf 5839167571)) (lf 2007261) (lf 1144000075715313692)) (node (node (lf 126456052375714) (lf 1144042956669141056) (lf 126456052375714) (lf 126456052375714)) (node (lf 999920078253801626) (lf 7231871355800711905300) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506485) (lf 963886874261880872)) (node (node (lf 12282388643) (lf 8634085152666482901082) (lf 12282388643) (lf 12282388643)) (node (lf 15369543845) (lf 7674728330355460833316) (lf 15369543845) (lf 15369543845)) (lf 3408249) (lf 1144008871808434220))))) (node (node (node (node (node (lf 286731) (lf 8855392013067104190508) (lf 286731) (lf 286731)) (node (lf 3557187605) (lf 9371972930014716657754) (lf 3557187605) (lf 3557187605)) (node (lf 13208400242012121219142) (lf 828759099599880230) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3219847)) (node (node (lf 1812127763) (lf 1035944469373550644) (lf 1812127763) (lf 1812127763)) (node (lf 125358554259650) (lf 1103473178908606496) (lf 125358554259650) (lf 125358554259650)) (lf 202317723713616) (lf 1053958868151468043)) (node (node (lf 121506840682651) (lf 9150566945342316298294) (lf 121506840682651) (lf 121506840682651)) (node (lf 14698586323) (lf 7231916385199915925512) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640414) (lf 9150539909450900865052)) (node (node (lf 26940786663433) (lf 1035944469373550668) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101305045) (lf 7453367392674450538516) (lf 15101305045) (lf 15101305045)) (lf 3522871) (lf 1144030862041055272))) (node (node (node (lf 2483200005) (lf 9371954890327439704108) (lf 2483200005) (lf 2483200005)) (node (lf 16711622839) (lf 9371999957110039068772) (lf 16711622839) (lf 16711622839)) (node (lf 136355549855972) (lf 7305793455477668479024) (lf 136355549855972) (lf 136355549855972)) (lf 94562295316491)) (node (node (lf 10537312403) (lf 1053962166686400564) (lf 10537312403) (lf 10537312403)) (node (lf 663623) (lf 1103512761730449446) (lf 663623) (lf 663623)) (lf 811059) (lf 1144046255204073483)) (node (node (lf 6375596055) (lf 136347495530560) (lf 6375596055) (lf 6375596055)) (node (lf 121510330671253) (lf 8781532959386884407304) (lf 121510330671253) (lf 121510330671253)) (lf 3260681) (lf 819749693805658152)) (node (node (lf 3020251149) (lf 1080989262411497548) (lf 3020251149) (lf 3020251149)) (node (lf 140202699612375) (lf 7674728322658879438870) (lf 140202699612375) (lf 140202699612375)) (lf 3227993) (lf 1080989262411497512))) (node (node (node (lf 581639) (lf 1008906378532012084) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 1103464381473275916) (lf 1564735) (lf 1564735)) (node (lf 1071986469458690218) (lf 7674728344649111994430) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125351036878859)) (node (node (lf 10805764245) (lf 1080990361923141684) (lf 10805764245) (lf 10805764245)) (node (lf 44535388921869) (lf 1103503968455868496) (lf 44535388921869) (lf 44535388921869)) (lf 2007253) (lf 819740897712701468)) (node (node (lf 15235063971) (lf 1080981565829988416) (lf 15235063971) (lf 15235063971)) (node (lf 9076798001593970114710) (lf 7231844329804901122060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079) (lf 123151745187880)) (node (node (lf 3288719399) (lf 8412724220483030745172) (lf 3288719399) (lf 3288719399)) (node (lf 123709957996704) (lf 7231871362397781671968) (lf 123709957996704) (lf 123709957996704)) (lf 3359079) (lf 1144008871808237612))) (node (node (node (lf 139275) (lf 136347495432244) (lf 139275) (lf 139275)) (node (lf 14161584323) (lf 1103489670777962516) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 8781650092559614853200) (lf 69826438324327) (lf 69826438324327)) (lf 119852807749639)) (node (node (lf 1269787) (lf 1053942375476887606) (lf 1269787) (lf 1269787)) (node (lf 1958087) (lf 5903651732698609958920) (lf 1958087) (lf 1958087)) (lf 17114783975) (lf 9150404801462079504412)) (node (node (lf 94569074278532) (lf 1035953265466703936) (lf 94569074278532) (lf 94569074278532)) (node (lf 1558297154224209946) (lf 8781559983183671934988) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162411) (lf 125351036977192)) (node (node (lf 62125695639569) (lf 8855446079352376918102) (lf 62125695639569) (lf 62125695639569)) (node (lf 1876069) (lf 828759099465662500) (lf 1876069) (lf 1876069)) (lf 3457393) (lf 1053936877918748716)))) (node (node (node (node (lf 1597573) (lf 8412679162496524402732) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 9372063002007264231514) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007367) (lf 891813892429758502) (lf 15504007367) (lf 15504007367)) (lf 3408255)) (node (node (lf 14161191059) (lf 1144030862041055284) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276495052932) (lf 1103486373048336416) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 202317723467824) (lf 1008926169741606923)) (node (node (lf 121506840682637) (lf 8855491097756464660534) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430134467) (lf 855785093397463048) (lf 14430134467) (lf 14430134467)) (lf 140204310388927) (lf 8412724189696705167388)) (node (node (lf 1333091880732508168) (lf 1008923970718318668) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3547567) (lf 1053959967663112232))) (node (node (node (lf 10000343173) (lf 9371972904725949218860) (lf 10000343173) (lf 10000343173)) (node (lf 12819194011) (lf 1103464381204840456) (lf 12819194011) (lf 12819194011)) (node (lf 16644964582) (lf 891817192172601406) (lf 16644964582) (lf 16644964582)) (lf 1008900880973791243)) (node (node (lf 14295474325) (lf 1026943867054456884) (lf 14295474325) (lf 14295474325)) (node (lf 5436383241) (lf 1103512761998884906) (lf 5436383241) (lf 5436383241)) (lf 2007267) (lf 963856087935942684)) (node (node (lf 10625612834976808796176) (lf 1008922871206674496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9003002017000365523092) (lf 7674755336560062316552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685) (lf 981879282806915112)) (node (node (lf 97318390292645) (lf 1144040757645852748) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843297) (lf 7674566195271317061658) (lf 1843297) (lf 1843297)) (lf 3473755) (lf 819749693805723692))) (node (node (node (lf 1122436) (lf 1080963973643681844) (lf 1122436) (lf 1122436)) (node (lf 11732417495893667069982) (lf 1103473177566429196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16175177963) (lf 8781587032269226901566) (lf 16175177963) (lf 16175177963)) (lf 136347495333899)) (node (node (lf 12416458903) (lf 1117021358502264884) (lf 12416458903) (lf 12416458903)) (node (lf 12248998395249496195084) (lf 5903588682303826657288) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8121147479) (lf 963856087936040988)) (node (node (lf 12013887651) (lf 1026940568519524416) (lf 12013887651) (lf 12013887651)) (node (lf 794711) (lf 7305649320498383061004) (lf 794711) (lf 794711)) (lf 3244321) (lf 131948911951912)) (node (node (lf 4228243499) (lf 8855464092651374805076) (lf 4228243499) (lf 4228243499)) (node (lf 7181475939) (lf 7674638256163890004000) (lf 7181475939) (lf 7181475939)) (lf 3539303) (lf 8043600165833586163756))) (node (node (node (lf 1140957193) (lf 119852807847988) (lf 1140957193) (lf 1140957193)) (node (lf 15235342531) (lf 1103472078725873686) (lf 15235342531) (lf 15235342531)) (lf 132507192090855) (lf 125351036977163)) (node (node (lf 120407060603027) (lf 1053942375476985910) (lf 120407060603027) (lf 120407060603027)) (node (lf 6510223437) (lf 7674566185375712411656) (lf 6510223437) (lf 6510223437)) (lf 16577781943) (lf 981870486714056732)) (node (node (lf 1368103) (lf 1144039658134208576) (lf 1368103) (lf 1368103)) (node (lf 121510733439179) (lf 7674539170375017906196) (lf 121510733439179) (lf 121510733439179)) (lf 3309867) (lf 136347495432232)) (node (node (lf 16107577516) (lf 9150611998930776129622) (lf 16107577516) (lf 16107577516)) (node (lf 1603336999258325028) (lf 7674638258362913259556) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859) (lf 954857684640301100)))) (node (node (node (node (lf 106663500726404) (lf 8412697176895033917484) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015777091763) (lf 9150612004428334268512) (lf 105015777091763) (lf 105015777091763)) (node (lf 15503777959) (lf 7305793449980110340134) (lf 15503777959) (lf 15503777959)) (lf 85765396856843)) (node (node (lf 14161240211) (lf 1035945568885194804) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504384708614) (lf 134702523777060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194289) (lf 1026943867054456843)) (node (node (lf 990879889489084556) (lf 116553870311488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8043744303020015894674) (lf 1071957875511640072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204243140798) (lf 8486529180390187106332)) (node (node (lf 90068884478223274941366282) (lf 1026940568519524428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69825364451415) (lf 7231862349700968775702) (lf 69825364451415) (lf 69825364451415)) (lf 3375437) (lf 1026940568519524392))) (node (node (node (lf 11074117765) (lf 9150638997438796218412) (lf 11074117765) (lf 11074117765)) (node (lf 12752076954) (lf 1103475376321282056) (lf 12752076954) (lf 12752076954)) (node (lf 1630363545429098570) (lf 909834889216999492) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100059182432267)) (node (node (lf 1237015) (lf 1117015860944044084) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 134705074077790) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 1144000075715117084)) (node (node (lf 15033704604) (lf 1080980466318344256) (lf 15033704604) (lf 15033704604)) (node (lf 6376054807) (lf 7305577262904345001996) (lf 6376054807) (lf 6376054807)) (lf 3260687) (lf 1116987273641295912)) (node (node (lf 97318390243469) (lf 1144050653250650188) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223393) (lf 7453250302382673575962) (lf 6510223393) (lf 6510223393)) (lf 3490145) (lf 963864884029063212))) (node (node (node (lf 614411) (lf 116553870213172) (lf 614411) (lf 614411)) (node (lf 4362592289) (lf 1103464382010146836) (lf 4362592289) (lf 4362592289)) (node (lf 16175177901) (lf 7674755369545411149892) (lf 16175177901) (lf 16175177901)) (lf 954863182198259723)) (node (node (lf 12416360585) (lf 1144050653250650164) (lf 12416360585) (lf 12416360585)) (node (lf 1712331) (lf 7231790284410349322248) (lf 1712331) (lf 1712331)) (lf 8523800631) (lf 1035913683047710748)) (node (node (lf 29140078370853) (lf 1117012562409111616) (lf 29140078370853) (lf 29140078370853)) (node (lf 8120967253) (lf 882806691430170636) (lf 8120967253) (lf 8120967253)) (lf 3162407) (lf 981884780365135912)) (node (node (lf 1450033) (lf 9150639019429028773972) (lf 1450033) (lf 1450033)) (node (lf 15369789635) (lf 936849888300892192) (lf 15369789635) (lf 15369789635)) (lf 3457387) (lf 9150404810258172526636))) (node (node (node (lf 2214731785) (lf 128649974612020) (lf 2214731785) (lf 2214731785)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (lf 17114734831) (lf 136347495432203)) (node (node (lf 1286173) (lf 8265096208204882935862) (lf 1286173) (lf 1286173)) (node (lf 16175079633) (lf 7305649318299359805448) (lf 16175079633) (lf 16175079633)) (lf 16712130745) (lf 1053928081825726492)) (node (node (lf 127005875298467) (lf 1144040757645852736) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410684874907) (lf 7231862348601457147924) (lf 120410684874907) (lf 120410684874907)) (lf 3244337) (lf 123151745384488)) (node (node (lf 3691421747) (lf 9372026971011221946454) (lf 3691421747) (lf 3691421747)) (node (lf 125909316706469) (lf 7305766427282834440228) (lf 125909316706469) (lf 125909316706469)) (lf 3539315) (lf 1053936877918847020)))) (node (node (node (node (lf 2483101701) (lf 9371927868729675431980) (lf 2483101701) (lf 2483101701)) (node (lf 135802505339063) (lf 9371999954911015813216) (lf 135802505339063) (lf 135802505339063)) (node (lf 16175128805) (lf 882806693846089776) (lf 16175128805) (lf 16175128805)) (lf 3489988619)) (node (node (lf 46732801122309) (lf 1144031961552699444) (lf 46732801122309) (lf 46732801122309)) (node (lf 126458200121538) (lf 1103475378334548006) (lf 126458200121538) (lf 126458200121538)) (lf 1085498367919390896) (lf 1080989262411497483)) (node (node (lf 2214846487) (lf 125351037075520) (lf 2214846487) (lf 2214846487)) (node (lf 5704818709) (lf 7305793433487435923464) (lf 5704818709) (lf 5704818709)) (lf 3285391) (lf 8634112140179386712092)) (node (node (lf 15771984035) (lf 1080987063388209228) (lf 15771984035) (lf 15771984035)) (node (lf 15101321431) (lf 8781397859094644441110) (lf 15101321431) (lf 15101321431)) (lf 3490125) (lf 1026943867054456872))) (node (node (node (lf 13221798021) (lf 100060658843700) (lf 13221798021) (lf 13221798021)) (node (lf 532509) (lf 1103496267042521096) (lf 532509) (lf 532509)) (node (lf 13355938164155175485482) (lf 936857586492899398) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 116553870114823)) (node (node (lf 14429642899) (lf 1080989262411497524) (lf 14429642899) (lf 14429642899)) (node (lf 15772377291) (lf 1103496271069052996) (lf 15772377291) (lf 15772377291)) (lf 1728691) (lf 8412490002516081475612)) (node (node (lf 3422904355) (lf 1008923970718318656) (lf 3422904355) (lf 3422904355)) (node (lf 999917328870719638) (lf 7231817308207136849932) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227925) (lf 5100699688)) (node (node (lf 1062946280693907596) (lf 9150548947436481200212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709890896033) (lf 7231862355198526914592) (lf 123709890896033) (lf 123709890896033)) (lf 3424613) (lf 1035922479140732972))) (node (node (node (lf 81000834017446539126980612) (lf 125351036977204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033730115) (lf 1103473178103300116) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 7674755370644922777670) (lf 62129856929895) (lf 62129856929895)) (lf 5100797963)) (node (node (lf 101165808402580) (lf 981884780365217846) (lf 101165808402580) (lf 101165808402580)) (node (lf 1663175) (lf 6493929528659879837704) (lf 1663175) (lf 1663175)) (lf 17114800375) (lf 1144000075715215388)) (node (node (lf 88253503491431971867082756) (lf 1053965465221333056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794139) (lf 7305793435686459179020) (lf 1794139) (lf 1794139)) (lf 3408169) (lf 116553870213160)) (node (node (lf 62125695672361) (lf 8855419057754612645974) (lf 62125695672361) (lf 62125695672361)) (node (lf 15504007331) (lf 7231871364596804927524) (lf 15504007331) (lf 15504007331)) (lf 3309935) (lf 981879282807078956))) (node (node (node (lf 5436088337) (lf 963886874261880884) (lf 5436088337) (lf 5436088337)) (node (lf 6778691653) (lf 1103473178505953306) (lf 6778691653) (lf 6778691653)) (lf 17114718439) (lf 125351037075467)) (node (node (lf 1946378261) (lf 8265105215404137693238) (lf 1946378261) (lf 1946378261)) (node (lf 6107603027) (lf 7231871349203642138632) (lf 6107603027) (lf 6107603027)) (lf 1941725) (lf 1026906483658948636)) (node (node (lf 15436529831) (lf 1117024657037197376) (lf 15436529831) (lf 15436529831)) (node (lf 990912328639266970) (lf 7674593213570546450452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869) (lf 1008922871206674472)) (node (node (lf 12282388627) (lf 8855446081551400173658) (lf 12282388627) (lf 12282388627)) (node (lf 130307497435301) (lf 7674737337554715590692) (lf 130307497435301) (lf 130307497435301)) (lf 3424633) (lf 7896161321232462676012))))))
set_option maxRecDepth 524288 in
private def p24469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144a2fbc34105ca0d0a014c0290bed32fe0218cbe81d3048c0748cd70175361601f83fd02d5360e01f80169b030f746bfc4ef09813316662817a9afb02440624cc1823e330405e4d7b887235e61238193046535de2d886150b5e175c23084370942141a116c22d19d135d60fd82329ae7118c2444d7188c6324a6b7c3cd07d535b62e385ba9ad70f342de83ea8b6f16dc30a4d6987120f0a6b3c3870a0135961c383289ac711842844d61871218026afc3070651357622785009ab7115c2154d5988b214026abc3e91aab169c2ea429188a61402143c287001e0a426a9c521091d35462ce82d29a9f0e0c183832a9a9b0a041694d4b860e0cba6a4c4c50a01351e07881189a6b34d421d4d45860a0cb26a1c38f0a0d35062eb843c9a7f0c141954d3d871e32aa69dc19d047110ee230843a9a730f542224d378966140269ac5d10b2d34ce1c983669a630e14697c0f106f534b61ec83d7002d34ae18383789a5312dc1bc4d27896a1002692c4ad0a01348e057832a85a317642cf82f105a134860ce84468ce3067411946498c9208ec3384d1f8b3a16ba68ec05700a2345a68dc05700aa344a68cc5ff0ba9345e17982d09a2b144411a4d13879e10f2688c2ff06d114ce02b853299b7336c2044d0f8072018a686c03b02d5342e010804300e2342405c85410a513426081805c9a0f0f6c2224d058b16093a681c3890235340615582b1184d00b60168062874b0e94186837886e70dcc04b4cff861a0e041cc83788a63073409e853099fb0f8c1f04cfb898e140267cc38b0a0109be137826d098133de133828899eb0c141944cf38b7e16b41b14cf188ee144a677c2ff06c533b609c801f0a4a05ca65dc541197533ae2278471089133a612981fb0471022604480c499cf113c2254c6d890610aa306c3b70261182624c85008c0f098c1444605802a0a2a300c4c30a0117e6016804e8bef0c7c05145f589d2144a2f8c5a906c517a6131828c8a630174298819684d309a400b410f821e1402133c26904ce13022c4c4e90742144a2b6c56d0b12093a2bac0510ae9017e028805e8bbf31bc63640b9823e02e200dc0510035177601d8166809b010402640e980a603a20b9c04502e5065e02a819681d7014c075405d80a2017215dc05705750a5e023829682eb01140ba40bb808602ea05ec0430179172e17982cc8b7f18042f845b98c02172a2c2c6010b09158630085608b4f18042df45998c121662004c5f90011163e2fc85a68aab17e42aa453f8bf214fa299c6050a6515fe2c7857e8ae3163c2b845658b1e15922dbc5b90b6d16c62dc85b08b4b16e42d2459f8b72167a2c9c5b90b25175e2f485d68b9b17a42e6459d8bd216722e0c5e90b811476306851c8ba318342e845c78c1a171a2d9c5b30bbd15462ee85508aa7181c2a944ab8bee12aa2f9c5f5095517b62f984aa8a3b17b425540098a3a002265bc045196d32f60438043197932be2718cae8657131c1954401898a1002198c4c706610cb6263832c8653131c194432f898e0cba27cc4c309f133961eb827487c30f8400b4ce387fa0a2a670c30d06fd337e22981be8b1716cc2c5480b872a202a05cc083017133760ad8c7e851f0054147453785ca1072036c53700d93316006804e80bf331402f4cdb8bde172265bc1cd196d32fe0368cbf0175057e0af823b03d1006e00d805e8a6714cc03645ef8c1217bc2554cd9893a07c200fc041030a007c02645898bba16220f6c49d03d9335e2a285488adf16cc2b74cd5892e07c2662ccc500d9334e0a1816699a30c041c88364999f0e4450c419580aa0652298c56f0b6614c2666c1b703d5158e2f485629997183c2d5c6090b5517fe30085fe8a7314e403645a18c121682305c60d0c1632aa2b3c6050acd33263e3823b0fd9156e2fc855a8a57181c2954cc798ee16ea65cc4ab197216ea2b4c6070ad1331629986050a5114d629a806c998700c4027457580ba07a429586070ae9330665f806c8a3f147c03645458bf2151265fc5450bf214d228fc51f0a6d321e23387be8a8318142a04557843605e22a3cc8703d1147e28f8547017114962928556997b048c05c45918c0a164265dc54b0261149630285248a9b153429ec6070a7932e630685ec8ba7183c0b6c6090ba505a60b4800d02d932de09e81728ae707a403685730c0a14ca65ac14102f1179e30984890a4314842f34cb38066013a63cc4cb18f132c626584f48b0f11d428a45238a46161a657c4c709f132b60a5814d098132ae265850a8af318242bc4ca983ca1222653c4d70a1516063068580994b131c182838b015e0caa651c23b0f7932860fb8171042117c62f884aa8b4718042d14c9f89be14522d4c60d0b5132762d4860d0bf5326e25585ad0c0217c264cc235046e08040d04c97992a1302248c4910a013256008801307c9324e28384871923182c30685e0991f135c1248210991b002c0098288991708e4644c1430341321e2ab86050ae5051e2ee8546828b05140a384c0990b12d425d8340868b130c26f84f8867f0d1425b833e99070efc2804c81857210ea63fc4f507d631f62fe85bd8c1216f263dc2b906d131e627a85090bf631de306860a812f025c07a4c7586120c2c00b4c7382920602638c39106020d8a637c35306b624fa636c949069e258a635c171031531a617882f51341) (q (ReplayFast.packedGroup 6 0x3a7e4458d6911053a761e785ea9d37056c6b74e999ade12240c184089ca308fc42d4e4d9c9a394274ac2431d293a5e121823b0df1318e14a8c629d2b08ec3774e93848608ec37e4e9188c2119c4634e8f879e10f412185d51cc61bea746c2ff1b9d327617f8dcf09963272745c3550696224a744c01704063a1e18884c09d0b137c6784e6d879e39b46ef4e8391660d5c4674e81879e39b41f44e7f9a4a33c273ec2430de539ee12186e09cf325b41a889409cef0e4c3054e75847e1b4a739c00f02d5327664e84f49ce316a46884d41879e35042d74e6f85c6127a718ce3101c539b66aa843c887f0f44233843e9cd70dec25885009cd31b6c11f88649ccf1b7c11f88689ccb05942004e638bfe32c2730c4631b25396e72d8e5f8486397611d86f09cb71b4c11f885c9983010c6604e59899631fa72bc85f047e1b5272ace53048608ec3754e538d9a08fc42b4e518db208fc4314e4f89be145a726c23b04861bda710c35706922272671c03f19c515d60398574824701dc0914e1789a6385a6ebc27d1bad379e03b81309bb3114c7104d6988c2376269cc4c71bcd03a609a8d68810f021c0744d0980423422325c1cf032908661c1864a8297052c10c4d2f8492329a319c3851a5d02e602180b8803701bc00d45db88a234e2168ce4b00c906b60d682d10bb6113c22986329c9700340d04e4989fe144c28c84b7045e0dea318c3d10879176e0d682d10c62176c7224e4789fe187e078837b097e08e22edc61f00ae014422c84570bb61a7a318c2410d46115c31842d1835a0b442298e458476090431342d185a208ec3394e4380ae1a2c63886909c8312e411942d18476090416884590c4d389e2ea86218bfe13d2168c23b0c3e015c02880550c420b4421e464b81e2389a310c3cf0cdd187e30f84590c41187e30f867e8c6709043194621848218a230fc2410c52114c3408d1b079e17542d386210bd7056c1f541ad8c9619340d6861f00ae014422c84530bd538f625b84f88c3f188c0ef861e8c97015c028844f08aa17ae325863d0c8e176e68d85718bb2167c1b5c27d05a506b6028805506d6193422b844f08aa188c32586471a36176c2b881ad02b2187a220c59f0bd50dae30f836b0882192a5f2c27d07e10dae5f285db0ae238f41b586489c7f11842444e3d97ca05b42f1845f09110dae5f285d50b4e0dac31184590c8e18f45f6c3cf1bb50dae1b5864f0c3e014402a81ad02b22fb25f2c36b1c7a193a1b5c05300ae18ec5f2864b1c7e17542ec816d0bfe16c42f184f51962122425184c9099e194422e86430a260e9c1c7836b0c8938fe68d864708b208f43114e3d80ae372c68d864917db10843234be58c3e110602b8055089e114c22881f30c46191c0b4815917ca11045f64e3b82b235ba71cc159031a35bc71bc5bd0abd38d6008800b02d5086610c817c9c6705040be4e3181120392717c03b016938b61408d8e9c570e1c1954c8b847206bc6454e2987e2371c2444e27860e0dea03ac07500bd389626082671c370f7c00b4be18292068235fcbe1030e386a091c123197632f2359c6b31c4a1ae40ad86be9c4b055c0ac86d48d671aa4359815d0d55388e1c48e0e9c4306740de4e1f88c6142430885850b72084425384089bdb13341e68ded09e936561508b3086eb0dd407a407d823e01f465f416782ce10022b7c1950ade365270ec3170981386e0c28bea9c3313c41124173827205ca70bc463080d385623182491b25384e7098b13056230d2709c2ab05462c42676c18519d9182e3058cb09c232c1c1518b089c1f115c2804e0d81e237da5d5c4bb096a0d0a5a4c2b316252b9e5738bab01fa2d22573c10301f22d0256ac3f90a012b4e2658506959f0e0c2804acd959a2b5456580fb15a52b365668acf01fa2b9a566c10301f22b32705ce07162538261e683e89c0f0aa41578c349c0b139411384f89c0307dc7004b9386722e4a5f0cbe10312302a701cb030556306a700c3cd1ade136c65c4dff870a03c408a4dfd848e327a6fdc3850a012f9e0c3818517cd37e61528c389bef07ec11a4df58272074c0ba45b387160ca22cac4eb0a2911ae656817885770aec23585b30b2937ce13984c09be323a411d884e9b7f36cc6d380c71b7d37be2eb85ae9bdb17f42de83e89bd711d46f4c4e70a25379e1828de589e213026f1c30905153786253820a9bbf09fc6eec3cf07d1376e13e83e89bb30e4c6ec84a5094610dc2e985069bb30e4c6bb8dce9baf0f341f482cd1bab167c2e14dd389e20cf26e8c3cf1aaf355c21b4dcf87260d8a6e6c3cf0b76174421b4dcb88be0f4421b4dc982aa0faa6e3c5a70bc9161e27385869b8b05641f84dc385e2121a6e0c2ef04f631626dfc305074213a41a04dbd98ee14226ddc45d0a1136e62e0857a9b6f13fc0df4db589a213d26d9c3871a7d11b623685b30a7136c61e783ea9b5f0ae421b4dad85720d8a6d5c2b9087936a6183837e9b4f0e841e14da587260d926d1c3891b4304d408b4d9f820603e45a24d9d8b7e18426cdc471093d366627184f89b2f05240bd4781807201923b9c78104fa1dca0a8c14f02a213026cac055038a14e26c9c4d30a11182e30585fa9b230bfc1b24c7d98fa13d2697c30d1a5d363e1e783ee9b1b0b1c1628b349a33346421c4d8b8912362629086029b0f332c1b24cd785ce) (ReplayFast.packedGroup 6 0xd6445588b710f63cf41c9827b18b93cce11d89289e6309044174f2b84821faa791c23b1e3309043ef4f0f847a1f12781c23d0f753bde42d8ef5847a1ee2761ce411d6f08ec12087ec9c831f1c11e88688e43053c38c8e410e41392612381f50465390615b83591c82391e11d89629c8325b476b8e8d0b5a169c11d89271e3238b26a0c23b12b51c860a782df056e0b0c1388359115622dc6a081931c82388238cc7191db60d5c38fc23b12c91c6646b83571171040608080f71c991c0625c8eb48b37064c2cd410184860402366c1fb1de91b0627184c08203053c1ac80f70586004c00780b501ee0b0c007806304ca004c15b81011cae109475b459b81ce0dbe0fa8238820304040c981a4820303dc68985d91d8608fc2d88d1110aa03fc08082811669069607a81a483573c844528e8d1161069677b8236829f0dbc0d2814f1c8e39520a7c1ab06de115c0a781a50b36115c798459b848606ae1b78457029e06943da82450d9906961b7845508ae0adc0d28deb1d0a391c0d5859b04861c6438087211e061c7a2cdc59b0db106ae1b781a51d0a1b040d582411e1d391e72382e31c913c3e22b8f0f04761faa787cdeb08ae3c3c11d87d91e061f92787c45508ae08ec3f141ab9d0a37ac22a8457056e355c0d5823d10cd06ae7878f23047a06ac3648d130326391a791c6cb1e6e391c2fe81931e913c3e11e885e9aaf3ccc3e24c878326344a360c36f0486115c16841a586de115c0a781a50d82115c79141a5834a09040d2836f08ae053c643836f08ae3caa643c2430349069e0ad8738834b0dbc22b814f08aa0adc6438d571eb20a040d58d13034e069478741ab850206aa7acc2450d953d5e11e8854990f321c1b74f55872a141a0a7c4ff029e391a6abc2450da9321e22a8457056e1ef43d98281190e108c1ac87c4990f115c22a87bd079e321c6ab4f538b8e17ea7a8c3cd1e9f133463f4f4d83ee136c28e4f4b82e20a546054f4982da344a7a3c30d1ba50dde1bb84c09e8b09044334f4384761b527a0c2410fc53cfe11e88629e7b235c23388c89e3f3c7c4344c87990e1f1a79dc4df0a251aee12086ba8d731ae411e86c88b3721dc3e088bd118a0a0402d83cd0b360b4a79ccdd51bb93cde43a8f35899a13d2799c7bd0f663c0c3df4f2b84761aea30fc3850c3d3c8e1218f2a9be709c46f94167802a003c0b34f2187a2119c21b4e4b88461efa2cdc59b1933169c1f442d1847e3c8a0a7cf211c960b445f080f1022e0af400b837b023232640a784b7018e035411182529e63090435e4f2f84763cb612087da835717542ec85a70b3e38b40d582d28d831b6412086c09e5709143e04f2984821f9a793c1eb1cdd3c9611f82431e4709143d84f21802206820b3c27304ca059a75cc28908010dbe1b78eb90c020dc411b823903f63a141294eb99d7239ac72a4f1982b61dba75cce6b1e323c8c7908eb90df60d5c3784eb986de39ac78c8f231e4237ac75c84c50a020dc411c84b919e13ae611d8eb90db93c8e1c08e7e9e4308fc1218eff9dfe219a78ec2d707813c6678c8e6b06de3c8416f8f231e3a1bec3788f11095a0d3419e86ec9e3b3c7478884ad04761b741a6833d0d9d39066e98e409e470dbc79082df047e3c8c78884b30466094c1218867069a374c42c4f23847e3c6478d4e41867a094c7204f21897e0ddc11c4f1f88ce218278ec6f10da708ec3694f1b8486217278cce6b06ae3bba78ac4cf12953c3e7168dd505a53ae636a86cb1e061b5a1b7c36f1cd6109475c8e548e0f223412187069d730dbc2628f111cd63c3c1218f151d713c5e11d86f49e2b0d5c72f4f138d9608fc42a4f1187021402787ce6b06b23ada737c2d71cdd3c361778dd69e1737b44b84f099caa393472b8d130baa3a042d3823f1bba3c1e14088549e0b21dc4628f03850237b277ec2511d1713ac28b436f9cd639541b781931cd60adc726823b04861bcc3748d130baa169c716815b0d590dbe16f8e6b1caa3bf4300838106de3b347454efd9cd6395416f8eb71dfa0e0428084b1095a0cf4780823f069a2162780c34d0d9d3a0636586d505023a0277ece6b1d6e395477e8eff86ae217277eceb7047e0d5c3694efb83f6360275fcebf11a13be625f82349d1f3a3c3794e6b870a03c47354ef781ea33a277ac0f504713bce63a832906560994055801698c7119c6314ef1872e0d8a777cebb1d6d27761ca89dc9ddb17542d38ddc9937255c4ba8963129223ac17f8c9a9dd708ec4a74ee984762552773c0e7022d25b611d896c9dcb07dc1054ee38476257a770c23b12f93b7e11d897a9dbb08ec4984edb8476260a76cc23b12593b5e11d89569dab08ec4a94ed389ae09242844d419182235c6a088b68a37094428d4ed18b6218542834ecf89da0cf2766c4e30679146e275851a9d9716942e14ec99bde0da2763c4e708393a7e4408e9f11113b1636b823f10c13b0e72886d09cc7398c3084ec1897612d419e4091812203d275fc2491099326e63881f707a2326a75ec0b7067d3aee1218eb984761bea75bc6dd047e219a74bce971cd13ad612982348e47090c3914eb384861c8274fce9f111d3ac621d84cb1c4d35066a08e8c9d5f3a4c7334ead848e039c11a4eab847624d2754c0e7048e16fc753c1f504693a960b68ea38bc6121a631c39718c53a8626984630a0d))) (q (ReplayFast.packedGroup 6 0xe2c11d8e0f029d32ae60881871629053e0a78f40993b0adc11d86f10de61bf4377841f072606ac37a4c9b84821f92645c15d0e5d1bee1e7823b0df61bf263ec1fb1a71319e1c38f1c98bb0e5c4f14c5b9c6a0692563c4bd046528a626a83cf08ce3c8414a85d50b72101a50fc1590ea5282613e871893fb0e0c18383291a9e09944d2c03d051520c627684c08beb055c3cf42198bea040410c83c50bea040410c82d08df7132c66e86ac8beb04042638457159d17ce1c183070b3700fc01d832e84270e4c2d686111a66059e7568caa829f11540b341018202053c7558888829f084c212814e8957119c79085d31b25053e0a782131d0a0b0c13882730a32094c16f8423002a040415b84ab034208cc25c843f1e5e2204447888710fe0e5c0d544ab88463a1426182b708ae1404255859b071239522cdc23b122e24cc4988f0d125d146626181fb09ca1302255c88f110a21ac4438f2104fa3bb2109c1010bea166c418893902023bf446d81f71bd624cc1e8814f09a224b415b82e319e21464274824712560c042f984ab0b62148c1b183370425166e080814f0df6166c418892d127624bc1c982b7083e06ac49946fb820217d437d8831127624e426583cf19ba1d7a418c23b0be9208e2658e271e411c6663e8ddc8df7040476e85f48b3711542cd45f5820217d416b8e811ca917d6080888d029e220415b88830df637ac44383d11e6a17f42d5816d18e210dc43f845d0be91bee0808883029e22044478393056e06ac443814f020222044478393058621ac16b82710df607ec6c082ef158d1bee44788571082094c1248229186506ae79085d31e91040638c81011d0a06ac0808deb0df625ec4b4892305023c2a37dc1011bd606ac11d88bd1e0a233a0d5c101029e06ac74286fb098a115428082c3071233c4737801304e6099425c80f51916100237dc1ab05ae040437d882290570bf44f04823905620c441183c4905720ac418c4ff078120ae1688823871239fa37dc101029e0b8c1618cf1095a12e40d5858900260adc22b8501071203d411c81931e1208ec12186fb069a1bb20d5c1ab0e33109422a81011dfa053c1618f2719e239bc009800f04e609942748401018a08a466181af0e32038235dc3c505a11ae60ae815b0e5110fe138833c85a30b4435c43c58476090c35d41ab82023bf46f5814f056e33c474284b9095a132427481ab078a115c21f8357069a0904406443f8476326a1e2c14f020237ac7428cf1097212b40d582c3002a003c15b8e6f087e0f123fec10d038110fe77e8cf109d2132425684b91d0a37ac0f58501071a05ac21f81c10326344c11d85d50c42326a1e2ccf109d23a141e247199dfa33c427480c5097202d40718e7f020e08e221fc10d036208e21e2c23b1cf2256a0d5c2c3001e005477f81ab047a355a0d5c2b708ae14041c6816b03560f3c1e285d51a26064c0e0810d04710f162ff85a707d20a0479b887a835722bc1ab88c08203053c08084ff08ae06ac16b83c5058600540d08013026a06920d5c10108ae115415b8719084606ac504843f0ffa09044118f0d10611ff612087f6887f090441541ab829e040416182e30e32108c22b80150342115416b82b70ffa06ac791843f048208ec3f2499790de228478688a49073218411e87be8ffb108c22b8455056e3c0c21182b71e6209043fe4719829e040422b82b70e3220e440d89971d0520d60bc841c8203269441a84c3020214041c48e4c934b20d4212814f020220d416f82b705860b5c007827104ca108c0278a1f13fa269413f8a29072e0e4c76689e49453316462982a91649269650989a507263702513c2ef18b1282645e88b310ee3c3446249fd940a27f44cc8f0d1411287e5138a1f13623c345144a039e7e1f0241ac101106a0b5c7408e4c932f265c12088229037206c12088a6907323441208838932f32741208836906b053c08082b7106a265c76a8ee3106a265c64e8ede932f229c4678c9d116520d677088d08ffb209c41a8f0d0ff910fe17f83d108ce134c790843f0baa183c2df8e490a11040662e84c30202053c15b85010586004c2128997071235d40d281931cda08ec3794997856e0b0c16b82e304ca108c0d58c67132e0f3c501828104760fa42dd85c30ba2167c79082cd05de2572501cf3d14063a3411d891c940716b42d38dde932f265c5018d411d1a16bc2eb823b1e42259a501c9fb18b6280a4cbc997133a268c1c984d3087e183c7a44c67847624a44b2896f1e1a25da0d5cf0310e606ac2dd8dde835716a42e881aa90e722bc43988a311760e4c177846718cd3c0e45c88c310fa3c344654c5d829e1c6462e859b8b3613142808389058639bc009827304ca06940d784009db708ec7954e8f847a1bea414c23d1051317638c8101029e317476d82b705860b5c00983c1071206940c9823b1d1d3b6e38c8101029e0adc16182d7002635d4740c389078135d60d281931d0115262a4853f0141317638c8c5d06b23b6a62ec1010dbe0e2478e459b82ce0b0a21fc3d105fe16ac0b685ef1a22166c21f499b848e35d2390cf0310b91c66390871918ba0d64723814f056e0b0c16b82e304ca107c4cd8e8d072616c430a8f49047625d27a4c46709a6141a4cdca0b1336316e233827b05de316a79ec23b1235317638c8721029e0b0c1718265083e) (q (ReplayFast.packedGroup 6 0x36f61d585129b1f090442b456f9dda3d5a0e2c1c50add33260c9845d0871322e7c28d8e98e317142b28c6a8be317c42dd4a1f9b7a1782501c4d506020e5c6c3850a931f0e5c4c7472198e21c823e0c2e51e7515ae26f81191ed2045a032c06518e20194390430382b6322a0fcc30303f217ba286ccc71b61069e0d38241143d069e0d387c688b73d5c2e9850c80cb116c2b580650f82280a4c6c27f13191f063e08f889407116c2b580651f5e280c1aa8f2e94073e1c1c98ecd10c60ae40d5842310711f066648393047608f45018ecd057206ac725471781ce3a9a032c0651f2115ae22d80650f823ed411e8717047615aa7dac45b00ca3e343e04f19871633d23e0cfaf1e321f047da82410ad51f063ec8e6d0fcd1c5e38b87c09f6b09044314fb384763b327d1cfa310c93ec6120885a999308f46644faf9d6e21a27d6c393072a277a7d5c96f1f5308ec461480b8726202a7abc3cf08712f8674880c788be232a032c45b070a03c47d484b7097e068411c800d17c23d5c75a822700ca088c06381169f530e140788d311f4f0b841bf4fa5847625aa7d1c2410fd13e8671b81909f3f371c2474f9d87a2136c22f8f9b82e210227cccc9f05d2393a7cbcd111f2b37bc21b4f41802a0c5a56ac3211d96377222dc45b15aa328a22dcf8f06aa2b5422d8f4104763bdc319834f1dc53d067a08f949b530e2c0788da89e8309043ef86331e813e5642d8633069e216222dc45b1f120bbc13e8f3985723ce4166445b88b63cbe7978241194a3d061a787dc9baf0ae4166445b8986215c42a838b05de0ae42808dd708b6108c4304ca399463d0442f4f9384761ee278ccf1910b53e467918ef69f1f1c5c5014f8d84763bda7c5cf2d10ad328e11e8ca29f1308ec7784f878fb2090442a4f858b5216ea7b6c817047a253a782c2f1059935466a885ae95ab2b547b6872106aa3c127c1c45d071e3cea6fec45d1bf93e060f081df0ebd36266c4848e9eff07840ef87629efb207411e89549ee712242f18f730bc13dee0ef84889ef30c3c2604f7788c2362a7bac2b71a213dce0b68c771af53a7e435888111120ae474f4f71872e16a41b24f6d98e22b547b6472f83ca1cba7b7cf57007204627b6c3551e5d3dae2308ed29ed3035427c4f678572372a7b2c1e109113d8e27284f89ec3171c2f04f5f9eba1f840f287309ebb07840ef87649c83118426b85068ad739047368ef0801304ec004856b03290dbe0c9836e9eb7347c1664f5985723a327abc065023138660608e189e7f0bfc63d4f3d85e6392279bc00d002a0a22798c0c1137135fe26283d31afd369617f8da48c670e9c3194d199a3213d264ecedb19393cae7978f049e53077c6c54f21840208ca70fc4d71c3d3c3e1aa890a9e170d6c4974f09899a232a782c7b5047a215a77fceff116e0d544464eff86b60d6444148f786b223da4dcc9b906aa0d6c77f4f039d5608ca4dcc9b906b23c0a4dcc9b906a62722781c34b13d13bfe1a789be95ab0e2c56a8e669df70b841718f3a9de708f43d74ef19eae1eca771c7b7047a2162770cee1115a0e4444f4ee1872a0e4c4484d578572355a76fc73d047a1c92766c7c3047a219256ac4c515a93ab611a8eab8402080c00b4e8389a2133c46e4131814615340984e7f88c22b4a41dc241107539e6262820107b21302736c2b91ad1399e1c5870098cb0ae46324d7b87a2119c6bd8d929c9311842434c6585de3192713c2fb0651188631085e49c4b0e5c5694d8b9b1632c26e0c463090d36061c58d7588aa35226abc301072e35dc1b14d41872e141a638c24104761f82633c3011de1318e0738a2983f6094411a4a27832627f60fd82510465265e00b82011c4909c614a8e1684330994161414f860a3b32080c21905860994138814f020216cc726487398b231841528b308e2f08ec7944701815e0cc20a7c10118ce053c08089fd05be0b0c138826508463b344cb838b05ae0b8c2128e85056e1c5c4398701056e08ec12186f514521bb2439ce931e051c5e513887318c627740d582430e2d289e4f8834f1431265e4fe8101058609c413283288e031c044cb8393035621d413e8a2698c7278c5088c6313f527761c989dc93fb04040a7842513f91c064588a29112509ce0ae815b0e61053e0808c67029e086408082b7058609cc6f58cf1097213a438088ab10f622dc464889d07a231c42d785d7087a064c6a08f0d1181350600984c708aa08e4280838b01e909ce10c82c304e609c400a82e3029e0b7c08084c7056e1c0445588b711ae0e4c0d588c9083e3bec41a88c110a212e4276889d18e216bc2d885d70c2a344c6bc8ca68e030864161826504e204042d98700993b3c3c433482389de0f7c2604701829e3aea37dc15d02b61cda168c397072627a20a7c2190202053c37d8deb19e212e4161800f002600541688c9d056e03d411c81931a263b142ea85ff1e690b4613282710b660994139801301ea0b4422b82391cde06bc2008e568df7053c10c82c304ca09c408084c70b660b0c13982710026005417182df056e03d473388231d8a3bec38088348d9b07ec366808b047106860d08238829f0864080824305860054007814f18ce33c42748c9d04761bc41a886ec829f040463382190586003c00a82430202053c37d8c9d87163bca0a7c2190586090c08084c7193a) (ReplayFast.packedGroup 6 0x1acc524810314a603d43b98fbf0732056c4dd49c782aa32cc26284c3098e13ec54884310bf212745258a8b03861dcc7df81a902b6200a3bfc4c5098e271c3bf815b110541ce22e8d20997332e41f4471b85620acc55f4175838e05d2382c4c509861c1438d5071879a3d32837c893047624fa7dfc4c5098e3efc442506d875633c2835c0330bd11c3e26284c70bd11c1626284c70e0a0d5c3875069850e28ea7dac3cd099a3372764c4c71256216404e86ec99033ed415c8c81094a3b227dac2b91f6914362868d62a0cf114c832c3db088d3e6e26d8f9a9a330f4422f8d18a0c70f6c23c844699f3131c67c5061833208e282fcaf905562ffa302c00d0c094176178848e9f3f3e7c1f8505b85d20b846835059860a13c40608342959f131c56741318106047c098505787020e2407a45f185fe0f3c14083e9057217c282acdb3070e414e01e83289abf0c046d6455988c210e21bbc37704710dd6229819d046e08cc25e809506ea112a2a9c3db1abd057e2ac855b0aa615dc0af505187160cba5d4c46309a6324a5b9c46f1a0d2dc624082e90a2d29265b88a7d020629225b8c0fd01f2292a5a3cb7101fa03e45a34b71967e040c5d44b6d96da2cda5b5cb6b01f62dc25b6cb7301f62db2827cb3505462cda826c7a90ea2057439b504b82ae05644605049a09221240ab87d2a093056c0ac87aea08f0aac5f54d0d828a343267dc38719f541161af80f4a08713cc21840938126031281fc00b207d410602a8053167940fe009828a8e23114c6b0460d80fe1832372ce3501891ac637286b102e21c420a4c14902f140f62318e61207707942f3503388a240ca78ec39b1e3a0de27d3c4bb1f4e0dea6cecd9d0a1540e61c28600a06f0bc413e8573890e371c1f4456d9cde11cc222424b8b9a184a0e2c129049615ca0cace61198e35ba023c46109960f446588c7915a63ca42fe8603025205b42e68521080e011c0e2413f827e15b40ca4573810215ca752cea5086d40d601f82648b4316f42d083f104120c8205dc127066e02ea075c085023a03aa819c3d5088d40c62388446a05f0f6c6904ef981e23be268ac4b9096e03c468a8d30a05b0adc222502b9c1e0192814c3931e89323e0aa8d6e868f0c341d383468c431884244408f9da6023c647501995fa10145894fcf9ada102a74cc1fb0ce137061e6860f0c22184c2de85b90a423a626dfcd21033a2b1a0e2c463099a0f4421c8dc11b16102409e81c49a43114c69041c5810207126afc44f2031348e1c28fce9a130e2c691455d80e23422077c38501dd149e1c18d5e8a3f0e1c6df40438086147a026c11f0175000e2ae8527009a000c0ba50279fb60192812c5bd07e136266c484f49f8f3f1c473502382aa064c0dd4289807a0a22787c393194d27167558017014e03b418889c494030bfc19048f791ee3c3a4f0c2d113c22802810c0cf067d10d611d888c87b30f6421a501f802e03b4756501d847621027bcc4f11ef13f461ac8fd0a037013c06e501988de111a743c4ed1d0d10d622a84349feb30b461d8505187903be0778ff49bcb0c346f24ef384763bca80bc1dd0321405624b85da9d7316a4699426584ca005a1ebc2c307ae09942004435801a005475c40bb810602ea0cbc435032d40366c0900c91ef0d6c47b500d88aa13147ed90009e673ccc43e4fcd897e12f47e64827904e13c4260830f002d271605f8098937f0e1418a80ef1f4e0e141bd80ef002d20ae4df882b1389301e277881f09810aee21a82ba97cf301c5798be717b9209e2788e86903f07f480a480b903e202c390481f904e207c1c88812980f4034603501583fe005a809c23b113d1c7e38f88b893c30e544f0501191ce119c4724f1f9e3e218a807c2ef123540360c4818315f9402e24b81bca01313c418881ff0981401e1aa834f10fd40161c58c75002e02ac195500384761dba800cffb1fff08ec77f4ffd847621f27fdcf0b12720d544b14f0b86b23c2a7fcc39507261e22603cc0717ce2c124abc9570726258a787cf0f11f5023e2c28610811b023404784c09f7b132c7de4a1b8f4605c450d4ff7898a3f6a7fac31506f53c2627a8cb11e113fce11d876c9fe30f547f7c453033a3fb62238feb85c6112a7f4c35511153f9e11d89249fcb0bbc43c4fe386aa22027f0c2491d99398e43388d303ca1d42569ce6315a5256648d823b10dd22b64ac823b11593f7e2628dfa9fbb114c7edc3890a013f662308c929faf0d4c44d4d799af2358a7eaccc70a0d3e4e7c987de9fa70d641a987fe9fa30d4c4954fcf81e20dfa645cc8b18f53f3613a8eaa9f97098c14f4fc9879e10da7e3c23b109935e66bc8f569f67134438c4fa39f663e8a7e2c3a101d13f0e49d823b111d3f0623081930add3a8e2de8ea29f7f09f44354fbd89aa135c4804f719ee225126c3c4d5072e0c046c385069f7704d41e449bf85fe0c044df4fb987160caa7dbcdef18f501b60e8806c9f6b10dc6f783669c3713b426083dd1c353ec61cb81669c4f09dc7134faf86a6224a032c72106b601927c4c23b04821ca27b4c23b0fb93d1617f81678bfa17ec2d58c7702ce0d9276bced711553cbe02c82d29ddb07dc26b85be9db70c3c1ee88309d9b0e4c6d28ccb194d174e2308e410ba610e2753c23b1091392e11e8fb080cb0194725823d00ca3d12725cedb0f89)))) (q (q (ReplayFast.packedGroup 6 0x8627e84c3098e0f244dc401f8036068c00f8a351542035c0688a5f14e2342c2fc8a4e803f007c0108075803641d4060812b0986131c03a89b88043007c06480d114c604ac00f80c900ea034400d802080eb13f417b83c8804304ac27e81d7034628ec54b8ccd035e046c5288aa900e2040c2ae80210a621c14296855b196e3e846d8401f803e04ac00d84fd0986131c03a8a2f14560144038849d0792125c52181d3198201fe19989b880eb007c03f80d7093a068c09584fd0236130c26383c901720edc03a8a4714ae040c29e8703069a1c4a03ac12b09fa0f2402281a3023e02f452284971966013c5358a670032074c1658074817b068c51d8d0b1986293205cca5514d2342c53d407f803612b425981a3044641d45288a771a16298c03dc02f009d007e0db801b003e17e4519406d8bf241d200fc1b1092e02e424e801b0bf204ac27e8a2f146e28fc02a807f0bea330200dc28d0986006c00f81b1032e08a410680bd0436087403d8077092e01b467680b9839a074c557406d80ee010454f8a7101722a9c02a811f028e01b205cc4c714e202e465e8a5f14fe042409e407b832e130c11480bd04360414106801f0362006c5448a87039a33b403d8a92817b041426181970452083400f81b10036012414684c704be159c06e813d01ee042405e8a8114e62a2409183b7093a2ab205ec01f0092130c0cb8105003606c4114825f0ace0374263828d027a042410681a3027602f45478a6d024229f205ec01f0092130c0cb8105003606c4114825f0ace0374263828d027a042407b820d017a29e45418123076e127455c41218a4a32f205eca750242007c02484c3032e041406e84c7051a04f407b8229041a006c27e85691bce153c2a280bd093a17d61e4871c8ad3048400d813b0986065c114820d03460ebc38e85250179159e10680cb0442296c5308a6514be01dc0e78cec84bf041426181970452006c02484fd013603740608a3b20ee0f22082c01f03620a342598105026a097c11c4529874633c212fc4fd09623c7407a4105832e033c06a801f0036097c52b871d026e03dc082808714b114962a185690c95097e51d801a832f007c24e8ab5055e0aa4558870f156501be3b3823b0e91007e00d84c50986131c24e8497085a100c1598a551592007c552841715860a941438abe803f01bc0c2801f0a4a37d209ec0350169006e26284c3093a097c24b842d003606dc54c8a9d0e1e17d200dc4c5098e006c1438a988037068c0d7877d157e2aac56082a903a22aec00d841705be14a45518abd0ace04f40cb42bb807a02d212fc49d04be06dc1578a9c84bf127412f82af14a9097e26284c309060abc152842d092e2a745648ac3080606bc55681d105be2b1412f82c905750a36009800b098a131c146871b0efd2a4e24e8a9294eb075c1598a748e37127438d50778986131c17b89b894a72a5c5318a3b8e3a14f23bfc00b009e28ea38ec4c3098e1c743bf8a1786920d44446477f8e3a130c529877e8e3b1314261871d0efe0d3450b815b0f451c7626284c3098e0d241a8871c947728ec24e8a3e9477002c00984c5098e0a341568a3aa0eb130c1148a3894a70d3445b470f80721c3a00dca5315760b7c00d82c715793efe0aa8dd89f2b1cf435c8766851f00341474831860a20c25b6c2b91f2a0d8a573cae716d93ca62308f289d93115c3004ead9d5a06647814ead802e03cc7564e6588b20a147324dd5833a018e03181c09ab313146ac4a9b85023772545c88d050221ea29ec4c30a7a131c8004a7594f6127453a40278a7a009c26184c7019e03344dc8a39098a130c155842d053a2aca525c4c5098610c229ec0270a7a033c0668a390562292a29ec027026a14f42638e548e3b27440ad87848a7b14f425684b106820e641c783a11516009c09a831d013a2a6a35bc71d02b61ada54dc4b3098608ec7778eaf1baa1bba29eca8b004e04d429e4a8b95162a6c25684b10bed37560b38cb09537009c09a8859152308fc3674a8b804e033c09a84c714960c7c72a4a4b8efa2ac2524c747115e05643dd49c785562aea3bec4c5098e0a1a2fac2a9153509ce13985f5104114f611d8ec881470b546ea83f0804f14f404d802701ba039426180a30986131c4dc453d89fa0f2416c809b004e039406e84fd0792131425784ad098610c42168495083a088411440a3818208a2013c027063e14f418f809b09fa131426184fb0bf2330c218811b0efa0f24659849d1532028c529477d8986131c77f809d06aa0d64389453d99662a42013c4c5095a130c2588a490a7a009c54680d1068617e4218842d082e2a1c3be8cb3093a2a441568a928efb292c0aa84c709f62a2c0e181a903061caa29ec4c5098e1df44dd815b10fd009e4e38a490efe0edc0aa809b09fa131426184fb0bf210c408d802701a22ad429e8a508147040c0514027813613f42fc811b098a130c218877f076e055427d8027148e29ec29ec103093a028e0e186b2804f1dfc01384c3098e020c02685430a7a028c0968ffa94933efc6618a9701a229bc041804d0a8614f42fc8a4d0042040c05149c7875e271c5248fbf99862a12524ccc30bf2013c54b8a4d003203440388103026229ba4e3c4fd079232cc1e184c50986271c524849d086129260aa809b09fa131426384fb0bf2013c08d81c30016) (q (ReplayFast.packedGroup 6 0x34621b8c6bb033a0dc422183db14ee39a467584711df61b52221c3710d76067469088cf08f2110a1b8c6bb06e23fba221ca771cd10dc61b886bb033a12f41bbc25304650dc635d819d08a60dc47f783db14ee39a42398a7d08910dc635d819d03f608cc1238eaf06e234841bb845d14e90dc635d819d08a60f6c53b8e6906e211cc2244037806e05aa1b8c3db07aa1aec0ce81fb1a76114c22186d50c020dc462d46d58dae3bbc53b8e690d76067422984492066348436a84bd096a08cc53c86c713fa1dcc53ec19d08a60afc6ea800b034929e610682e119e2094a53bc6d70d7606742298a77097a0f5469d86d514f23bbc53e845d08923d440aa82bf1baa002c07a4a7d9dde1aec26686211ea2075c7df4a798d921aec0ce86d714ee12f4119824707961aac0f28a79091217942f085b918ee3e6c6c986c713fa3aba53cc6bb033a114c22e846308923bec7574a779fde1aea53acc791ddd146604b84c086ef130c084819d0a3213940fd8377012e34ea522cf1304762912539c27d1e0929c622983e30336111a4d1c19d19bd261e4c3827f13450fb61e6815b07d929b645c83971125286662e8a18886f0b1421b48cd8202233252aca551909107616f841c94d713fc7dd4a67833a40ca532c3cd1bb5298e26983930a152986212886389c6218a521c4e91485297e179848e94b70c1469f90591466098c1944a5987a6073252bc3d11f35030e3a0888b207a221a05ac013001e02d204cc0c3013129561728baa94a7033c1e145e9807e0ff42f44a51991a0aea527c3051ac9291e49984671269291612186e894870eac66b490389a2132c48144dd9f7a137448a4a3b8476057a507c9e1141d28ce05480b1002d26fe2698a3291a313547aa4831898e20c22b6c44f0ad9229e00888a681d703e407548cf889e40c2466c3831a5522f6274906c9167113c5b9443f80a24102135c26b087d229e00589be904707f4411412382d205ac0a18db68117022c085812288db04a4282846c9133226415582a705462c8a44cc89905620ab4594489998a20acc58f48899c1630fa43bc3870781218e38e8cae909b115c67c439f8b0a08420b3c4dd052a0f340b8840a82bf057c459839f11320d540b3474d875233c236cc46309e10e7e0af834f11650d960fd82331b2e38620b3c889194a39320a9c17702a5057e7268f8f02ce233c26183890db214043a6815f119a218c0f2839f074222641ce88a7060204d41c78459117a21dc178827d091e178c2cc85ab05aa0d9402c8ee68db31d340af88cd073e0e3c46888c505da1b644268863146f34bc0f28d530c25231609a88f68127134c2318dc11d4102261c38e050126022419546d982ce38144674269812208d20b3c39f02ce0e8c4684167873e0e3c30582471962140c4318ebf0db207ec1cf838f071208d411980f101da229c0db816711320bfc134448b8a123244245439f873e218c1c486d889b30f347cd439f89b20f0a0afc15f01d239320afc39f119e0d64444815f19f5136609a8e4c873f0e7c26c84251179136644c84d910ed1b6611f86d889b3108c4628295079a13646ed85bb0b8e102c3a681711c0a2132134c2691111057e22b8f8e8047060c09c81a900e6008c0af4a3589da0d0a519c3d108ce1022518c93b013a1bf2515c22f089928362308ea31bb913c650f84868443118c1104269898e13c41828c7d20aa0ca40a882689313067c0a948f787120f223d7c3f908551dfe15c8fb7086d1df61e684188ee705547a8471d860a34fc194803d0516098c06583428e371ebc124903c827b114409e47138abe0632387c5e50e0b16e47cd470385260d0a372cc0b05463022325c3cb094236ec223460d844e36622faccfd19cd15e613f827d1311124e24985008ae710540bf45698ad21de413d87728ad309fc3b94567998e37722a6c4611ead00a6306854d005115761408ad48ab7022c07a426f84de0a7a2a8c9e1144914c6229819d038114be17984868a5b16f42bc8de107d5149645187450f7238ec452446f88e2145220dc46f205d106614083e8876f0e8477e4367872227da146c9ff1f5a283212fc2950819088e15c8d7706cd08861e68572843b0ae47ad8d5e8437117c24341cd88b210020dbc3011f6105062308dc28213114c0ce844a820b3fac24040bd828202f205cc0b902122cea05cc0b90209048e1b680f48173048c05c4109824604220cbccad02f5048e6598b35024632cc16c904e827b0f54200413b8832106c2604123855a2cea090c41702f504261598aca820b0b6459b40c9882e331205ec2671b0502e61558aca80eb0edc1d88bc480db24ec4b283571305009e1808b6c804336345c4401f803e2e341648b3a803f0b2c1628b388037006c00f80211462009c06a80cf145a28bc29e8339066e28f41728a40804f006c51c80218042007c01380d90172296a013c02114c6007c546853d019a29dc19c833715660b9455b4021803e035c0698a8c803f006c00f820d20ea01ec24e84c3003e08341148a6303460084528812b09fa131455a806d14ee0f240138a5306661b92036c55d0a5e1544081811f0c19008600f820d003601b200fc49d025613f41e4801f0986131c79888f6803f04ac00f802100f6037a010c12b00ea038a00fc49d003e130c1148221025612b425885f7004102e629e8333093a) (ReplayFast.packedGroup 6 0xaa13ccbc504f2353e1ac8e54978b00ac1c482790dd613445e28d7509ea0e2409a8da71a9e35241ac893a9a9f0d6449b4d498bf631dc301852108c2390469bcd37090d346616f8ece978b09e45e28359122d2f1613c84d114123462378c461158d09e601586eb149e09dc6528fb31a9239f2015c02b04f218fe1ad86d284f300ac0fcc35b0de100ae3758ca503f213cc7ff40098476134427a85fd02da18fc70083cf0e3231fc0158279178a00244404bc58c662f1444741f98dd632947854009857207e40044ce788b22b3a0e8c4591fbd002668d8fc91a260744004487f86b221fa375cebf1a9e1bac6f18f5b19ce08fc7808e5499cf378c262887f069a339c7714f5b9eb608fc734c3530d9d378e1ad8fae9b7711647fb487f86a621fa441cdbb10fe0d444414d4f9d7e353c6f18895069622126f1cd4f09a21bac27a85fd047616f47344a33815e378a2adc55b1465353e6a790429d7f08ec3754d4f9a9e3afc7c1ccb70d753afe73c8d4f909a13447c184f48dd7353c75f86eb0486215c1a588588dd71bb41a586ea9d7f3afc6378d4f0d76352622c83871a913e2615c82d29d7f353c75f4e27879e0fa4713851c9d7f134427a85fd0b7a3afc73e4f838bfa16f475f8d8c9ef3090c375455b840206642ad82389bc704d41c4811b00c234246f18a489a9f31bc6a78fd11eb70e2409a80af022a29246be82852035353e26884f50bfa16ac2de8c6f1fa20e2409a8d09015e353c17d81151492039c13b8ddd129e31ec48f4f57947625127aac85904821f727a3c281158d3c6e52782771bba395a548c23b15211b4e11f86d28de33c6c3784f438476220a7a0c24102bd1f2677987c910793cc673d883c9e3b08ec39d4f1784761aaa418c3d310613c4e0ee88109a5b077c3ee40b3847e1aaa055c0b3015634b277cc17110c1395e11d8e568d731ae47ca81590f613b9e11f823b0d8d3b8617a87f29dbf245c15c892c9dbb0bd410d4ec59af625ca75fcbed148939f673e885e9d47380411d8e688d7b08fc11e86bc9d132164740c2430dd909b614f826d065139e603286ba89bb133c26e4dd594863f2a6a3c3851a8d229e00988a694fb014c53e4023838e008a0e7c4531ba904fe0e7813e84d7138c1354e6997da0d6443547c984821f223f6c7db048a1baa362c6c50dfa09143f64e1f88ae33ea4e0c35306b22702656cf891dbd20e66568c9b1071386e75388e29c17225411d89409c033b744424df592b608ec4574de788c2234234fc6a31a361a7a6f0c4e704d136ee1ab834d112527764ee89469b6f22d41ab888a9b5b3b141218f169b1b30dc7a186f293bb08ec44d40e393ba038a6c1c2490e7535de01d81129aa73c8401b437d82020df2414c82912cd352e17f8dac8d53352c35482410d55352e12182450e491b1611f823d0d89340e5198d3e8f0304d43c08d029a6f0e3c1768e809a57027405c4d2589e64002691c2430d5934661ac89309a170a0c8024d0785ce0b942894cf188fa40ca676c0171a5a3de2675c0c1067d335e1418cd699cf11647ed4cdf83f635ea55cccff05be2ae23a7cff30e9d335e1e98285180d33360328136999331d45198e2a998b1d9411d874698e331c449e4cc185c2040265ec2851a5932de1c384c7015e04d45248e0f0f02046a656c23b107128663b4823b0e95038e50c89fa81bf037c03d80e2992312ec1bc4c8586061d1263ec0390235301e2638c75180d31c611d889098bb1d4c11d877087bb0f7c25d83dd14660caa62dc23b14d900de0de8037037d3146829832a95730e647a3426987022ae2112c2690449310e11d8766986f08fc121885e97eb0c3c70d4bdd813641425e2c5fb18ee03c4697838f1a6212fc75a441d883a341a5d5c1fb08ae21341198235159e365c0488224954b2134263838b15492e6e6ec815e96b72dc428a4b578b7617447ab4601860241c2165cc7506550b2627f81c2858f13ac30042c585920b2c16382c516ad0b2e61b82cb16b10b265ad8c43059230e25c6c2511f312dce057838b026a046c3c08a48969b056471d81dd18e12ce62388d21033a12d459c4b4389d6094423b8514967705b42e44b399596144a562c3a115892cde0788a28966b33f46904b2989d633c220cc4a508312c7e10285ee95ab056c7004acb85c233aa564c44f20b52b1e15c8dd088f30a0415c85f11f063742008c0111e8111361ed847908992b1636a858895870674563810895833be46914abf897e348a55ec38108e2113c6928aae957733f42604ab9873a1b545574ab788f240ba557c39d0a252ab617084448c3f187c698819914e92aae23c8de895532bfc2028b1e954f05c470f4aa59aba0192551c3831a952a860c28b9a953f116467c4a9d899a117c3104a9989c213e254bcbf317ba10145fa4a9388a634dc69d4a8f860e025a546cf9d1ec21222524c38b066111be6598330886f10dc2434273898a39e474440fd84a211ba07dc273149103e607c80fd01f62dd207cc0b901f22d32536cee114da2282544c381070e0c5a543c3530e592a0e0e186ba9503114c68347bb8f6a0d543dd4a7f9fa225241a5893894fb014402b8b429207133c48149f7870e0cc23cac9f7129607943ca4a7994660cb253bc4c114eb0c5418980168ee7294c1a046d585ba0f0215dce2f05761002300c25113fa332428a4443899a))) (q (q (ReplayFast.packedGroup 6 0x73c69d800b01ea415c7f7839b057e324201aca4500121aec2298dd9033a00d40eb8e55050237b46d6906320ce106c757845d1b163a5a551c44f0aa6052478046c1848e36fa26ec8b906ae223a20ec45d083909c61e6827088df0f346de43df89861b020a9c3df02a511b619984dc83ab075423640d381a611ba1d0c3a1155500d60e78f5b006a002c5518fef097a03d469d44198b7a10627c3c15b20493b1626888fc99af131c66b4d67898e0e2c1484cf7848e11746df443788c210da66bc4531acd333e2318dc2980f17f413e902488330a0420c486b84fe21aa5e2c28107e1111e65980d7066105360a68446903f0afc08042678e6a09043a541779f42207c0bb826707a607341418e65180e3eca133c81f07a605dc0e684591f4213bc20f84c503f633dc01c81f1038505de13381770d7629ae5b98e7883fb329435d417784ce3e8440f83d3027a335c0fe817684cf207c1338fa10d7613bc1e984c503f601941c48135199e10045e28a6a999f31f467b42678d763e8440f84ef09e604f47628267137204d46674267827a323426281fb04cd3b1640f8ec51f4133ae1d08589082633aa762c4511bf337e482d8cea9a9f25e4762898081fb13ac07e4c7d815a31f240fc81f19e313cc806842e999f333c1448dfe9757370c782845d2059207e7c38fa1103e2eac2758b5b84a22d6a40fcfa11f0e13ac6a784c5027a0f541428283103e130463a819f19e12eae7d08d4f1f0e13ac35d825117553e1e7578fa11f0e3eea7e3c30514f12a465488e889f7f08ec3674fbb9f7632c21b2c25106c93eee2fe85fb02da31dc7268eaf19be36b2518ca3110d13ede35f8b0115ed02ae25d80ab20a127ae1ad89ea9f67054c66b42bb811a0aea603c199180d054e0fe81529f630b6c174849e9313030452a417782ee26224f5c35313d53ebe6528de29f5b114467c4fa180123fc47d04d0b9cca342a7d0cfa119593aae75590609f4300247d08ff109e608a4741813d03e632cc5f34fa189e640347d049d582e227527d3c4c508a2359a7d0c0091f0f04f435d8f5b839e00e42984f53818a0382798c2df0bb5099e22883d504cd3c6e24a8898889b2aac170844c9e17044c11785148e6f1ad43bd805b0e6d2c0635f8b0103062c22780c47109ce10761ed841c96af2d5c6d845118a2214a221ec3cf0b5a16bc2d385d71b62408c21e4e8f87a2387622f82b91d49366e2278d9a9b7b136c0b88fcf1c752f4e22f82b905e63a925b5c2b91677372c59d8f9c919f05f40a4814d119d27264e482811341099e1338400968f2d1c5b580b88beb0a046454035839e00d4298426784ce3872160c017058217d2122c2450fd609145e94c4585be0b9c2224bd197a231141558b1897a30ac41518b1a96532bb45948bd0999f03c41c2831305820dfa360c30f0d8109d625b84b504e90e7e26b8509073e18425e9c23f0d8526a64ec846113b51fb63f689d104f609fc4d447ed84fa09fc4c546bd8d7a1fb2122c2451d1d2ca61528bd2941f2ca45764a0789d211f46de49e1999e281a2aec2ff0ab91b6626986d8874b0afc1d2455193c21544507839113f11fbe13e827f0fdd3a1e74382b11de70acc6144e8796160ab45834bf5978a0f223d6ccff0f592e1e7438bf5002d008616f82e70bb5007e00f8021170d1dde17887769d7f0ca427f84009d470e2c1434e83829215cc819448b88c2122a70dcb0105462bfa703c00f053d041608284469bf30b7c20985da9b2b2c946ca8b2a87c337341f081049b9b33f42234da7850e22625ebc3fd11312ca65948bd698670ac41558c349827304c58182a71601304e15582b318352e8e6198ba3041e304a644c1af191135266e68db0978b0b6c1e1488988c213c21b3c889178a37e458a428d86ce0a3269bc2e51a330b9c79d4cff8ef60ae43ce4a2385de26ca146c9e714460e5c14643679f5a0d9c1464bc59c0e0a845884b29855e2f42387c70f0a5d2b161d08b288b433d4c27a4009801216847e34a4988c234dc73f4a09873233fc1868d188b4329242d08009141236ec3e44a49801229241ac901d11b5292600485a1141232940578a3314923bcc70d82771d061c62504cee71e61168600485a11dce16840048a09047621041ab8846941316840048ca50476210c1a888468b43002441e8e7b11c20d5c46d8ca506a22372004c5a100123e3a4d5c5f903851bbe25283208b4316840048e4c8dd70e140788fa68b4316840048a3a8b43002437586ee883310642d046ef801225141a8895f1b7600244a2835112be28cc1a689348dd732941ac89348057090c377400980121aec375802b001226ac09a83891b4e13447618fa31a9213d24d5c0090d7600ac00486eb09a204d41c48da707860e3c4d584f50bf631dc6978ec2935713cc80684d11f0e2824651427987a2119c7cd4009801211640158ff719f6353a004c4d104f213d42fe802b0dd62f1475186eb005609e426884f50bfa2f144d581a307122b14004823b09a213d42fd8c771d7e21f47b588789d7f134427a85fb18ee17f42de8a9b1d7e3dac45f4009847600244354bc58b7a329478d49ab84f200ac3758bc513563a8e72a8a4509a213d42fe85bd1536395a4d5c4d109ea17ec63b85fd0b7a04d41c48ac507860e3c6978ea31d7e377c4d54ebf89a213d42fe85bd15363ea25e2c45719f6) (ReplayFast.packedGroup 6 0xe2406c82e70ef6335444c8d0f0e6d1dee43b8da68ef321dc1e083c705ce0e241a280d909fe226466a8d0f050e1cde1fe8a828d87136c2698914892f1de458d405b87820e2402d803510ee0f641e0838900b600d40d0ccc30341016e43b805b198606841ecc3fd050d06861738f1a80b70f041c4805b1dde0f1c1e082e7092e21dc1438381071213fc44c802d009e070c06c800d001611cc27c84b90341016e212887707b2107c0bd83c1071213fc24b87891a1e29441738cb3038611343bd86c30ea21b743e28b0100b60a9c1558ad08d871b0c3c286b50e6e34aa361c44d1602055c60982a70d86060c5c1477b8ef621ec0ab87fa8f1321dc1e084ff07120e041ec8497027a100425e82e7113200b402781c3001606823bcc2b30eeb0aac624476d86660d7e1af83ac8df726b44d98ea1136d1bc682686f120961bec3e246f18f52412c416453789e63ebc77f443d898a33b2191c4f909c210aa0ddc301072e33ca0a4c4252019038e0048a27088502f670280bd06160c1c25f814903760c8c75a80e701ea0e2c733842303e2108c2108307096e131c25f8e4704ee02f418282fb01a6038c17c83ad087a14dc62d87a0887b14dc378843d03ca331221eca1d13fe10f44cf46f18a6e0be41d6834f0f2a1bc40f2899313be1db444d46f18f1e1dd43c48ff918c914de29b834f123224f437888588a6f24744af843d1299038e17c83ad01c61e8470587790a6e0d3c4ad47798f561de43d287a70f3e39b43cb453783ca0d3c50a4323837602f466641bb837602f40a484bb1a42202c19180bd0846108406985369017399c09b453785f20c14183880b02d207cc1d687a10a6e32b23d0cc2b05662c3229bcae70a6e1fe45988189180914de0ef81dd069e25820ddce3d01b20c1417380bd0846108417c889919aa09dc56d844d0f420d3c23d845d026e01940dd81930a6e382a3d0ce3d08420c141738423017a0be406c889915b6335422e8149060e12fc40e89651d6a06ec07381930f42038c4ce89fb1902284a3d0c421017a0c14173842305f238f440e80d919aa226456d81bb0326052425f896504ee11743d0856f13c9207606c816901f611323d0c0bd060a0c24173845d08420c2c06281371cce01941458033007e335420a81bb03262a843d04149884612ec3e081f108fe05223d0c56f0f4114de2b7815f02b61e3a226d05f05660a9c57b41499d8e052465a81bb089a333205ec421070e0cc440e84b7026a0c2c7028423097e12ec263853703e202f40a481bb0d75207625b8e05097621dc16c86050ee30b7441a476d84761bc221ec2b9087a31ea378c81d02b61dc43b586f10ed920761f88c8b0b763dc44be479b903a07743cd4c9982ca3ab21ebc2df07ae0ff416b8c9799862262637c1eb093d0f5e212900d08aa0f5c09e8f5b14db1154793417582ca058c00b41739e2e1ab209cc1c7030605ca011c1390046060c0ba4a0b8d723e5442f81570fc52786263838b13c232dc81549f18476056c3b549e1898e0e2c6ae4907847631ba3ceca0b120e05c43ce40e393c2038c4f8480b94da09044054b9584861b9a5c9cd3b097a0422134cd2904d12dbe1e78c7b193216b256fc27d1b86371c1f844b381e237ec259823895bb0a045064273860a0a0c142827295b718146c2433b994a343a0a2c33b1af90046008814493c3038c4f04aa195422b7c56d818316020ce456e4adb95ee0ce456d4adf8d7e06240c38b92900f201c0f281df0fb5201e40381dd126d2a865b78339172a2a8456f4c53837207ca3e0c4130f812c6e58d82a716391e46573872d0ec207843c84ae795ce34b44a341a181ea06825d7c2a716152dbe5808bea95cf07947894873847a1cb23fcc7f905de0bc441247f99dc21fe20ffc1ff192d14de174853682a706640a940e194a20382157cb4715ce0a8407cc0f9175e03e46cf8b6e855321cc6ca82a9055e314a63ac4bb1cca31d2031c14500c533261c38cc918ea0a0c1944ce1870e0f2204cc1ff01312db61e88b6c997b0f540824c07997a02aa404c38501e208e46038ce08d87202404e86c2990b0e3c19f4a5b83ca07743e14823860a208c52d4303990a0c0c0ac87b89c8f37cc16145678ace358a50fca1f1ec92d6e7dd8b5a998f331c70449759c8e22da464c9750476232221ac435127138864bf823b11a531a645b8e211119288e4db828113b5263613e898c930f0f9c13e898682a331a45118a2080c705440314fbb83f60944338407580ea30127d9cddd02bd3c562658f148d730f9c35c4dcd9d22057a188cfeb1b990266188809881c332cc0704fa183323c82792c27f04fa245a780c0ed047139f605680169ce70f9c2184e6982b6057a72bc0151ce5321e643901e812302440704dbd8d761174231902f1b59324641e823f0d8d321e0cf8f02980f0adc6434aab87ce410a4b2c19d06ed1c564b2823f0e2918fe00980f486432914190823b064200241b8c23f06e10c8631f824300120c8431f803502aa21a47a88f25156e218237fc45d205d18fe190803502aa002437e8f510dea2adc35d4321806a05546038cb083f308fc37f41cf82e222ea01ac03502ee395c0bb8e7d006b29140e7823b047e39a40e780350c7d073e0e783531d11073e0fc80358d7600d40e783b71c9a3abc265871904ee0a045278e54857f0a0419041cf83f6)) (q (ReplayFast.packedGroup 6 0x340470848b19c76371c7bd48af83ca3dda450cd011611224e121873c90e30c1c6d482e11a61217668c814e903f0b8440f484787fe234a06fcd991c0a38c402780df001603123a3c2b91e1e332c74646d39436242a2cac3d11b5d14de201842a8797114c290859d0b82376c13e83cb17550b3e1e78461206d071641a81c482cf1d1c0b388af0da6057c16788b50b2a22e4230885d03ca14dc24488470bc231dc7b5416790ba165436982cf116a057c45c816711621d1c0f28f77084222da2cac74711260b3c45a887110ba079417885949127059c45886d302be0b3c45a887110ba1c8445b80090a6e22bc49787470c060794290905c8da72174369887111261e2445088af0502059c45883db0e420b3c45a885d1a42042422e82b70e8e07942448e290bc605542cc8f2f0a6122867f887209127359c39045e79ed63b4c37f815e86ef179c76942cf859e27ec77f42cf82ce108c4584167880621740b388b9059e22dc78485fb18ee0ddc4238ed308ba1c84004860d84a636fa1bbc7210c1a22d422b8403059e059c45b8f090bfa05b445c885d1126057c1bb8c7908ba1c840fd819d14ce348469d88af097612bc25a8f5102aa070436980ed00c22aea449c3d108ce10e463c81931335183620182cf02ce22dc78485fb18ee17f40b688b91cc20ddc0fd8d7b02bd0b3e0b388b90806217416788b50c1a3854730884706ee07ec0af8d7b02da178c12a839c8c1b184c29082cf116a059c45c8ccf10e10b3e167885d134618321bbc721048e3a62167c85d0da62174423816711721d1c125815f13f61e2421288af04fe0f34390845709a640e445082ff197206740fa837682cf0b3c45a872116722754423815f07a221c446789ff115e376c2dd85c70e8e295c0b3845d11260eac79d49ff859e22d421288ce8c1b1e241a5860c93ab3814467c2cf116a217445b84cd13fe1e2427a85fd0b7a21c43be88af119e1b4c6ba838514260bfc45048cf916e100c00488cf13a9284e3908d59070a22844388a131fe2057a509c5ab18c631ea4ffc2cf116a27ee42e89a38e42213436942cf8e4227ec4578871079a0bc413e8a65206e170c2de845d08be167c2f1815f091e114c0ce81d70892268c15b8059059d27ee390885d10e20bc47f8872102be0f4422f8ea5057222840e88e7493cb137c5ad49df89b6118c4ef460d8c1a224a4efc249143d2756423874704521e5a497c3d3098a13cc27a84cf112640240bb81750536416477f453790e224bc22e8461117214dc4cec251193d14de45b85370da524be1e790368b2b2174369872110e2267477e8a291f76094459b89fd0b2a0e3c073815f1142064c497499d8e421d1c2418847091e178c2f285bd0ac216e44ce88b118d63e744d6c15502be07c46ec499d90e21c8455b815f17da10846fa492f88ba320248ac15b07e236e410546d583ca41720e2ce090b7a178c2dd8c7708c639841108ea11c2a0714244442782b635aa1cecbe1091109a66f08269073a11dc134439d957a0e741c08aaf096e04041bc4269873a0e0436a8269073a3cec2134269873a0e04134805b073a0b8c79d842e8e6f22ac39b889c91fb11f459a47378e6e21ea441c64b18fd09c623182711ec2121a431c38710c520d626c8d6d1c1120b67b08f9c8e6f357c0af4091868a3cec16e873680b7024402d82f7078d092e233827904963b4a048c45501223ec2112c1fb0449024604884250d9b4034777451985ca2262048c17705ca330c24e8bd680b7115441a8d75077e0eec02d849f105a32241c4838107ea109404882290d9a131410b821f0a3208e2048cd75071210940488eee8d9b08cc11b820320ad02464168835198635d41c48381077e11541dd805b093e322400486cd03f6024411c4835884a05dc09a8eee905f0efc1dd805b093d20b6416901507aa3fbc536482d87aa15b2411c1eb0ad920761dd805a901703e41568b468f573d2412589be8eb3412439d872702ba1d620d3c1a70f5620bc0ab88c28d671acc07d812d14151f1668a874c8f5303c4230854d1f92064c15b87a7957e08e2380c05901451b6e817815e88f711ec81743ff87fe36dc43290431f46116482184c51fb61b6a1ffce9707fe329444d43ff87fe0d4445a43ff9fae0ffc45f8701070e131c652882306410ffe7eb8177070e131c52783ff0a011c061c3870102ee3f5c52782831a06058c7d14701918e0e1c45f8ded04ee1c0474b46db847e1b6a3d2c16319911e861238df68f2f05c4160432f89760fdc19745a1899a1684204479580c206fa3c7d019162d1e267a1892e83df0e140f7478788be0794546477b85660b645f7477996e61aea377c74302b21eda361c4cd0d851aa63c389d511f9100611d874485831aa4160840086470c8c21846a998221aa41568c0c8d53304415986a885830b6416086a999662bf22d2c88318d1104621282f88803303416c82a3181d0f660818cbb00990b061558c0e83df03c454940f381e60b02082c3ef0b4a1bba070c4d508c23502066c3c7020a033402d8737020a0f0443b84f90822330c25a838909fe10ac0708400820b1cdc27c84110ef2016c1e08f630972120427f84b5020a0f644b281ee820b1204639810487b31cdc27c8411096a0f041c484ff00b60f645f3842b0802343c0e186a887b30b9c43b83d911311cde1e383c109fe) (ReplayFast.packedGroup 6 0x15c02a8eb080cf043c08386750002015c02a81ad0bfa17ec0b68c7703d219e421d86731d32091c63c8e6100cd07a60d685fd02da16ac08781070cea0004029805703f63eec4fe8b370ce6038c0cc86691a361924688866f0cc631d46bf41ad8002043c65884f50cf2133c3328fc5131219ac1ab8662821f18ec72280010012043c7f8866e821f000432984d10012014c02b832109ea17f42d581ef0cd234441b486630602329433241078c76043c0838619071206b41208627052212bc00d856c835b18ec087805b0cde0ebc08386190002014c02b86730482346c31385d50bb221342ff85b10cc632c468887d0821f19ac0838619021e00041ab8527194a198a0b0cdb11aaa346a087c66b020e1864000810f0cde1cc4460862703f603f40f786710cf219a41238e76821f18ec7f88e4480d328a41b68efc80030004034810d8c32041e121863a80d3000411d861680cf1bfc32440018002193c000823b0ced000650a8000805318941208636800b30c45ea8259184500060008005000f08f47228622800b0004722863a8003000402b8051021a00141138b58800b00040288057021a01545aa819d14fa08bc5ae800700ce0e3c0028f99075a289c16d8ca5035a2d8c52482f30cea092432d400580a2015c53e80f71d922a94085810701722d2c002806900ae014416d842516c60a1c0148b6080cf043402b805100022d9402a8b550332067453e822f1c9e2d7411880671d92043c0b089c5015a287408d850516ce0b9c8108b5882c30f7c14c8ec080cf043402b805100022d9402a8b5514fa08bc7278b5d020e28740338b4a821f001c14685970d3619ac1248658821b001c000805300a20b7c086819d05c20b5c10c82c3020209ac0878b41167e0a845a2410f800e3bec0b0410d800e000421f810d021e01ac77d82e10586040413581618d06286c0d6410f9df6094a086c05100aa089c5a9406b85c636fa033c05700a214145b382dd16c60ed412b866a800f0004029805100aa03c46a38a7d167a066445380ad057a005a000c2d3021a068c2618067000e0004035805300ae01545148efb176e06d40d981b10622043c5d8842117720f9c5d68c731766060c0b085550aee096c0f44311821a0b4c1d483110d250ea603083a90c3d0c4603086550986014c02b80551df62edc0da8cf9021e0c4232acd3b040623f2188c05300ae015477d8bb7175a06c45dc825b0cbe19a433184790ce50b4e086805300ae0c4422b884d2072287421282d30cfe19f432f867b1a660e4c2d785b10bae185468d8d2f0d0219540fd8d3a85a71a4c029805700a20b4c34787891a220a046a842d385a619a411d864485a7014c02b80511a660e4c2d785b10b3a175c30a82d31a360a0433186871a5e34ec0fd86568d2719bc346c23b0c8d0c460868a570d260c442cbc05300ae1a7434a86850d1a347465285971ce21a22188c10d14ae1a4c03083110cd608ec0b343118d3634ec229819d097a080c188469b80ae1fe433d8d690d011a4e02980570d3619d435386931a660e4c2d785b10bae1854697865b03f637dc69d82470d3e298c4124a57870a04340308a5705c2187a52bc37f062a0c4c4ea47f980a6015c0288d170ff2165c75c86909493014c02b80510d4e1a543448d171a3e3642513c0530cfa1a6434d869d04461a3a50fccfd0211286e3468a1b0c9b19d411d864c8d1b014c02b80510d4e1a543468d171a3e334250ec6510cf1286e02b80511a2e1fe42cb85a91c85194611d865087c30184076819d08f6066c1f046838986015c02a866b0d321a6c34e843b0bae184c7b5865901e213940fd8e46835b015c34186850d0235a4078867a821b043426181ad0a0128560d68d60904b108432447f980ae014402a8d351a2d1f46334867904d219aa398c32100123494263838b052223041908d2506b61f843e884d109ea180c29089e1104a1fe424781e50e61284e25d8fee941f0d643c4486d847621b2503c9e1086127fe1ab816691830d6c4604617847e185a4d2c3871ab22222131c263134922264c48ca513b9217626b8888852f281c4fd83ab10b909861308296889b11346098183030a2ebc7db49fb93f6262400449fb994a3bba19dc33b1a8918fe781863f046d277677783e3864236320cdc45307c6066c7f649d59d56005a2cdc59b02d526260fd89891a7125b650782d916511ad63b786b5025a1e8a497c18517f9241e7d0806480670cc401982ca88db3ef423689f891a72cc460e8187185501d61d9807487b3047c1ec457d861a025a2bdc3050bed082e1fd8d5b02d104160ad8281041615ec2be85c1020922561ed841305be1112377c8d30dde2252469c15b125d1c0e0fb84db0b02171c7a6821508160bec05b87028247070c01881228e33090c357455b9c360ac41558c168a4f241c004852707463bf2293c35312da241c1c389a3099632c42fe85fb0b7a3d5c4698e0b0e32389c6d88277040a149c6b28e6713ee3b8c184855a91a73d5c65886030a42241c02d89dd11a611846e18a449347404c4a5499b847622124b6c87f04763f42497c157101d05d6185830902ea05da483c9071bc5242e27582511dfa0ba428a48d39962180c2fd852118ee2922467c1e503ba2092398cf5d0e61230612081668ffb13fc3fe47a781e21e9a45ccdb102bd22de4b688c0916b))))) (q (q (q (ReplayFast.packedGroup 6 0x39ac496443b87f624cc1e68e051e9e24e220ec41d0ebd109e0ad8856883b107449c805b12620fec4998fb510ad1076795845709863f6c72a43df87be36c21fdc42310ae24e41fd805b12621d7c0ad8d8f0fb6107449d8cb10bfa106c2de8db1126910762c385111bd50fee1fd858704a2107c4988731084624e21fdc85707f624d420d8f2c87f724ec42b841f12620f3c21183df1cb224e21efc15b0ebd0ed61e684db084e160c2e48ca11bfa3e6a1d4c789122e215c21289311e1a3b7c49a824116721f6a060c22901810e9e77c883c8743125416d851286a70c24672415398ea058c0a9417587a6149c1d081751fde3f4a0bac3a1098a0f4c27781fb098205d454383a10a4e13141e984ef03f613040ba841f074e05dc0aa845106ca180c29085630a4e0d4c3c8819103160acc0b7841d09190e9e1a98810874309041d0823d06a621621d0c3a106a61eda1d0c87f1bc60f4c0bb8e650f490db60bb84c506d70fec280436983ca21a21b2c36d09ea133c1b2852706d60da21b6c36906ca149c27a84cf048208ec7dd87dc86d73eec771436999620d944e08365196213d4267889f0482204c2938cd713d50d964c48d2506ca33ac1b4436586ca0da665883591f850d1e0b28176865b03f429342bb85ea123a0eac4c50575000600081d480fb000403e40438002010a188c001197d0c3e00085348607000429c42e3885a016c21742d385ea3f92082c28102b6041425384a907de3b2c15f40c181822322161d06511910abe271830f06850a862338834851b09f44354279905a3b7212cc393072e23fa12bc25904ae07aa12cc25707ce096413c885b0f7205a418185250e8a17140ee856503221dec823427984ae3c8a12cc503084600aa12bc503005609645c6850304f200ac69b825709be0f9c2618477068a383c146884d026e0a8416182af0bf2343c44c42c381ae0c9c44c42af855e40fc15eccb301b90abe157809706590a86384834f0e190a3622b8da7071a17e406b80d919863c2c0e041238bf2048a13cc503117a00aa12cc4df0a51037606280dc84af140c015823185b63a120a6c14d0056086677588a2829b05844568e05084234dc0bf81f118e205340978219195a3d2c40c8241114908660b0814d025e3814456842109be13e44228757120a1f3c14a815717d60d2c1fe88f513ee035c450414d9c0a36ec10c8e05115a10840bf84df09f2095c0a687450462229212bc76312a205c414a834b125a0e1c223855b07fa3eda118c29502e2079460542199dce237a09dc23b114900ae09d88a9047600aa09dc13b04323b644404219805608ec0158219115a00ac7c683e708562adc0af8ddf0b7a178c82e886e805704ec456885b1db20d2c015893d1f8a0d544a6413b87ce04ec118825714663a5212bc13b047622b414b893d069e2532118cf230277058477b885b07ce08c40b38a33027508c642d874503ca130c17a823f091e1b442f1838b1cce0a442de82771f6508660f2874483b31e6c4aa41c59daa057a0b0cee91151053622c84c51fb63a5209dc23f0da104be7bf872f0fbd043e0b8842702b61c4a02ec001023e020c0268cbf0a861514295854f00ba0764097410d89be1c8a083c4df048903ce508879f02e22422060c9010f2e1e4a04cc9311276024c499406781da026202bc19d01e634ea02ac2811aa23cfa029c001038901466cb814d02f900a66f78daa800f09e42e485cd02da184c6bd400180ce08f400080070bfa13d42668649099e32c402880290c6a18b41d0835b0c5d00a601480511f76000400385fd00a6019a014c0290002001c2fe8db519621972014c001000e17f479a864900a22adc6da802880a732c43284007800e04ec0298067000201540b38617194a0d44321405599ae0142029c0550182041c02b80530b563444028867b0c7a090c0f7861a820f019c11e8628818303040038067047601447f886468183166410c85ab021e0144033823d047e18ac0f7861c80ab019c11d864080a3015402885fc80ab041c08680c1000101462cc8055021a1a0402b805106d5041e08681070d31043602a80011a3605842ea81550b4e00d46ee852704ee08c478c810c8463000402a8d1b0baa169c6ee8277001217fc2938cb10bb216c4029805704ae293c55c8230821b0004033823b13fe1902083c0010012149c1ab89890d0d030665882570d49015602a8a3b00cd0156060800100a6015c02880550baa17642ff859f0b6232c427a86a10946133429386490d0a107c63d86a70d2a345c504869c80ab03040338055020e194202ac06700aa1924326841f0d19015602b80550c610306060864904b217f40b6800100aa0a34221810c851b0a3402b80550c621a8a146c00116860022135c19918e9030600080c10a4d04ee11d8066800f001c03340c184b217f4000800909d603040fd82511c3204ec13583a7068e0b9c28d426b8b56043e033823b021d04ee2639059060a04ea12cc00100ce002427984f5099a149c324825703f609644188ffe84b300041ad869684af000400483b70a4d08c634a8d110d11086602b80511a99043e0298057021d04362d5859900ae014410c869104d2043210cc05300ae34441b483010d0e0a5c345410d821a1a620f4c481035b067465e410f8c823444322410d9a2e1a02033c63b1c8a019c08641078002) (q (ReplayFast.packedGroup 6 0x3cac10f84eb0876052410f8dbb09be1c1a10fc14904d2137c27584e709d2087c464882b111a23ec4e88ad50f09087e10f814909d600241908389095a0a44795421f89d6266c1fd41af8476247a0d2c4b5097219c42878d20834307dc2df85ef0baa17246e58f9d19fd052627484df1371049e6558c2480fb020c03e4101824e0c42060c4251fe2001448581a1083e38cc11480090582016c369834f117a0302002c1a107fa0fd40b1816508b21314002810103f629dc40f8149043e3ab41198275035e0b64173849e82930684002810103f60fd40b284c502c6209c66183fd02920b9416d836682933fc4212805b119a26e2080c1a1198606847f8841f07fa058c0a4817b00b604dc2128009083e08a4160805b068e25b2002c1a10292330c20f816302f63fc4212816500b604dc00282290012094c160863f07ae0d1c0d78aed179a061c1544005834205240028ff107ea058c0b2841f00b613140fd8827075a04041a981af093a06941758013053d0d4e0d08ff100b60fd40b284c502c607ec41383ad020205241fe83cb05b218241c68c7506a629e21e5c459093e00160a48ff100b61314248800507190ea62ef89891ff50e961d3873c868f0d1c35a43a38bf631dc2fe816d1b5a3abc6bd8e4c868f2324369817111d604b437341a1884a05dc3664005884a052466a841f08b2016c09b81a1001208a42b988c905822b3c737879d04a60aa40b888eb11e2244415c800485531dbc3d6800483431164567845913120b9c66a805b1f62052424a8425034200d42a889ab0552343c0e141a187fa0682181c9430476225a12fc23b042b085404c89331f16038c49c8139049f13141e9817502ee0d1c0b181fb170d04e61d28937122e0854071893906ca180c29085fd02da3e2c04c89331262395412787890a5e117409c902f127624d44fe8b3703263b7c689424f92620854071893906ca17f42de824f1256215c12f83df1269097e10a8f8b04be3eec49d425f9f16097c0f7892c84bf0854071893906ca17ec63b81391c49093e1d28937042a038c49c83650c0614841068661076e24ec09c8d8b090e31e456981c904370204094825e82733e2c04c8933074a24dc22e84610751038e702821481333cac1d2893701c6117c49a80991fe224c2071cf2b01c624ec04c89310272364c30886130b7214847f8893501c624ec26983a5126e0f4420382a7043504e610a81fb048e19c449a824f039204e2127c3a5126e08540fd80e31ee624ea09cc215041a0e9449b80e3127607ec1238671126a0f4411981930872175c3098ea10252093c2c5816d0bc6198424380810605038e09c8939099a04e407189388273100c10a83a51b1e0e8a071c3a5126e18842218215074a24dc7dd80e31269026610a820d074a24dc1e68857079624e41b284cd1ea2337412086030a4202642d08489090e020409c81c70a8d026604c893b10ae0e9449b821504821f6c22f8fbb12690f2e04c893b042a0f2c22e899c8797026449d8215074a24dc201875f11620e8e4f287da81330e9449b83e70806140c1e583a301321d7a1e5c3a5126e134c2318d931b821d7a1d1c3a5126e118c1d183cb090d0e8e1d2893708c60e8c24483cb8bc616f442b8e9b0ebd0e8e0948215041a19840e482798102097e6828302842b0e9449b83cb1266085449883cd04be24ec231842684bf0f2c499821512620fec49c843f11b508561e5893311b608540b8875e842b245c1e58933074a24dc13c893b199e17942dc858511b6136c1788d71071e118c12f8409081a24ac25382931d7a085213cc3fb127209e4048c3a3012109e61d28937079624cc42b88db0ebe09043ed878904f23fc449a43fb891a0fec498448d879624cc46d84db09ea17f42de8f251c1110ee7f880088797236c1d28937087624e4268891705e236241e584439f021f6a1e5c3a5126e110c498843b1272236c268891709ea180c1e58008888710ec1fd893888771d7c7c58421126210ec3c484431276123449a84c308a6128c6fd8e5489471084498843b0f12110c49d848d126a236c26b83a5126e0bd449683930dfe324a246c3a5126e0bd47928a0c88870e9449b843b0f120bd4210893111b6395442b81f702b6245c17c82871e4a2b7c051891508ba3cac02c809b205e3bec6a389351dbe315a21dcf2b084210ec49d875f04d224c455b893510ae0e9449b8e9d0b86167c48b8f251dbe3c1221dc4211262130c21d89351f16114c3888f110a0625940ce8203034910ee1d28937079e1184213d037122d0fee1f58008875340bc49a43a58ebe109c4988425074a236c3af842712620fec4998939045200247418796874b242c7c5841d12761e24221838f072624b41d28155075224c40b288570c3e3de21d2c41d0f1224ec221839512560e4c496843b12720e942468177126112361fd893b126a10ec49c841d12661cc479a85fd0bf6111e0b68c7719bd0e9601a83850749110e21d893912760fec569860b08ba1b04523443b8ebe10944988427884e0ea21f5cff11e550ea621d88db07f624cc1e683a9126a0fac2dd85810b8e215c795875f09b6328467b8f9a887f215c1da875e875310cc20e83a900ca1af21d4c457083a10ec398893909860fec4998e0f087e24ec72a8385075110fe20e8db10b7631dc3c483fb12663d241c783931caa) (ReplayFast.packedGroup 6 0x1fc0048fdd194505366518d8d1d4e04ec6528903001205341248fa8829b13d42fd8c770476382c0f788c300560e5c653413b86b2380209cc1ef005504be078802a8207006c711402b827604e4015842512aa072446f810304f2253407488c5029a10841c782ed09ae35c44a8402b8276040c01582ed118a403c4a6402b8276253c015895502761d8c09c81c911be0884071827f025e138c211895110b60f340b883ed0e0616ea110c1c90276237c09c81031a12216c21182fb15aa2542097c13b069624f2015c13b129e088413b885b027600ac4a8813904ae22b4506895307b6120c3b1815b12363e7c56f9073025d088609d81390206399c0718355129a03a416d88c48057120c09c8257115a04ec08182710056088449e82771e32038a015c139005609fc1104279827609e41a7893c84f304e409d810306aa3294071413b84f208ec452813b052222b209dc23b027204ec4518425115207244228249207a1d12148c23b0522224409c813b11461094281814d069e059a13cc23b04f10a4611d8103052222b47e28167194a3f8a148c23b027204ec45184251152072442282490e8a40f421088a484f304ec451842102710866229819d069904ee11d813b108a07267028138827708ec09d8ef4838b11840af413b838a08ec45484010272095c4568249047640f40e4845d08c21b6c09d41c9a0763b4a0e2c4010272095c45681c5049628ec7c6820d02060714201817f02e204e412b88ad049208ec129801b08ae33e414883e71d460a3460a41c58276108c09c414d915a04e40a6810282c30d1c298414d9f8a053209cc10302c204e44568ed713c2068209cc1c90206058409c81a3201a3db209cc1c902723bac0e28218827308640e48ed7027200247f888a2843307240b08103201a205a0e4c01b1dae04e4004816102061cc41c48d5c8273392c0b08279018208640e48ed706ca17f42de81610206278409c8a9b12b104e609c823b110109e600d81c908663b5c1b285fd0b7a0584081902708aa1fc440b8a9b13c220020e4c1c91036006c08181c91dae05842278fdb11823e4a0e4c01b02c2040c0e28279071607246ae8a048393040c13c8ca50392149c76b427980363b5c0b081031c4609e410a8357129909e60e28ed706ca17f41f181c913320b0c0af41c982c2040c22b8ed706ca17ec63b84cb033a0d1c74c81c1048e055444141c5818205861ef81c504f207240b0427987ea3b5c1ef8009062222b20e4c01b076e0fd476b810302ee05940b183df00120d942fd8c770c0614842fe816d041a132c7bb8e7f1ac6392412381c9115e07ec6bd901f065a1e620e4c1c90252199c13c43f587ea3b5c1ef800906ca17f42de815f11462fb443743f59dae0f7c00483650bfa16f411d894f12a62fb448d43b788623bdc7be83df07ea22b40978ed70012206c54e835b0482206440a83b702e90fd61ef8f7d1dae206c0978f7687bf39cc1ef821887c708ec45143df9fe23e42161c419138509ae00d8fda83b3117423182c28263056480b412f825e0762081c10304863942081ce950da102de5a183e280ff08341f14073803607ec27589fd04d6130200dc0b700fe035c1fd801b009e03442fc801901b2102454a8a4d07ea29bc52e8a8500e60ebc1ef81030261102605b807f01ae006c27d85f909fa036408d83fb0386131426180350de102de03f80b715660a8c6598ab0816f02dc16c8ab4816f0a9c1568ab3016e2ac21fdccc300fd02de03f84c5098e41aa03fc07f05ca02dc1fd82db00fd0fee525801b09f6127c51f82a705ce28f205bc4c5098e0fea03fc4c5098e01fc05b83fb850e0ac44e340b785b202da1fac3fb14b90406041810087bf0d2c29e407f89fa12b426184c70962290403f8a2f06820cdc29e8a2d13720f7c1e1407f947213f426184c7019e032c1e1807f145902de27e84ad0986131c25883c107ea02dc1a089b887eb0fd427e83c10986131c53d840900fe29a2204c0cb15690fee26184c700ff01fc29e43f5898a131c15982ad20d10f7e06a8a3887af26a44eb401b9496006c0f54029805236921a9c39306a50f2e0f2848a875b17541b3c2ff1dd90d4e17f8d9c869b3a641a382470a62192c6e4434780c207ec69d8fef01da33f2169c2d302cd0cb676d817485d71184175431183420a5c0ba842e85d717543088d7885c708fc44942a9801213cc7f88ab70851087e030865501da23f20d0c1a11a4906967d283fe8343068410f81a509e60e246ac8430843f06847e28f2b069a3b8c1208f68834b087c27981a50011087e562832c8343068435d41a595460b8a0d0c1a11f7606940d08269021a094428a8b71082a08920d2c10d0a5106861f18009156e3a0c0d08009156e3a0c279822905820dc41d241a1847613cc1148e7b048636b43cb86ac821b04340d281a1020e087c274834d1dc5068626f810d034a3272083c10706b2087a083c149021a068422884ad1fb63fc408341a183420d2c10f41a189be13a40a482691056139c46484eb120227bc56a8792821b13ac004810d09ce137c216410d8342137c0a4805b108e20ec26f805b108e36ec08641a18552052426f81a102be20dc6dd8eb28343137c0a48269055213a441584e7119213ac26481a110a222ac43d8b6b0ea106861e8826903421f5c6dd8b948553137c0d18c9c843f))) (q (q (ReplayFast.packedGroup 6 0x2dc1908989124a387c48c8351123902de02b89250432213410f405780ae08641ab821f07ce213405b40579ffa08641f384f31112149c10c83e709e6087c44483191d32091c3058c7908ba29c466b837900ae00ac73b898e80af07ec43880570be600d21bcc99306a2267a18cc21f0e62387c18c421984320d761908009043e10bc39842eb89960baa1abcfe707fd0cd651d892284332aac10f82190206395410c83650bfa16f41ab8155043e2f140818a4484330d942fe85bd06ae05541ae8bc506ca17f42de8db10bf631dc10f8a45066a086445c823b12450d761b285fd0b7a0d5c0aa8db1043e17ec63b82151caa0cd411d821902bd0d5e1ac835706b61e221abc21f020600d219ac1a106ae08ec10a833512510d5e0d084dc866b0d942fe841913fd0c6e1bc802a843f0f9c27986bb06ae0e2418d821f00110c6e19a81a11d86132c79583650bfa16f41ae8f8f079e377454d8db11de20c6c58f435d86ae1aec1c483e709e6087a1abc3351e560d5c39043358d760f9c2798a06863308ec1ff42b5917608ec4b342458d6e1b7a112c913122239b447841bf837e08bc089421f87f610c20cbcdff00550636076819d143e07c43ca416f8b0e145c28a88c9071e11745b6415388ae1022055c21f0a6101f603983f709d601cc12880ab0449012e0fd81531afd00060ad827d07e217142b28001032206340e385c30b260bb415a81970b3e0f9c025842d0862126403e8cb3050e2b3c0b7833505b62bea0b7c2ed00560b5c6eb88b30a4e27ca03ecbf115ea035c0688b7701b22e5c5df833900f9012e0ad827d07e2170c2c982ed00020ad40cb804b17e22bd40688b970672072a025c15b04fa0fc400085c50aca06440c6816f03ae065c16c83e7196640fc02581cb847600da025caf31542089c0624001855601240ad827d032e0b641f38bfb17e6181466c8beb1f6e0004216822702f90006201860517e6012c020804903ae3edc20a855718062fdc0e584310906000412241cb83960a1c18c84f308460be404483af17320494187858f06ba0cdc122c2db1801065e16c815b04fa0fc42e2856507ce0ed42218245032e2bd40c88af3050e075c21684f7194a1c7468782c8888732cc2258bf0876b056c13e83b517e2110c225c0d105b60cfa221c15b04fa0bb41f38245089610c424c849d0e02070a1dac15b04fa0f9c659828708962222122c15b04fa0f9c0b483b507ce056c0b4827d0886112c14383e702d24164652813b0489112e225842305f1112e43182870769110e0ad827d07ce05a416c819715ea0a1c216843f85b6053a0cbc42d0556138c5fd82870856127418281971f6d0ed61da8af488770e1c43b8ce101a6146221bc7c70ea6214c4348b4d119510ce399823d0ecd0ed61558bfa83532fec0d48b5e865f0cbc5fe82a317fd0cbe15382ad17f50b3e574836116410a461488c190546306a148c2a7055a305a0a6c04f113100de01b8f5508ae216412186ed04d6213449f806386aa085201bce89006e25140a6806311ba0a445c6894a85230a444a08919059e251a031c8590522250401b8945079e251c48c876102b6018c74e85e30b7617142e8857f1dca026c197894b08c21ea421b8ac700550cbe01b8945052225044a38e9d0b86167c03185e30b6a24640a6832f127e0bcc297845d1e760e3c1dc812b1bfe00ac13e8dd6865f0a444a089471d3a170c2cf891904d200ac15c8a72806f3d540a684530e2224fc0ce819b10b20a444a089471eaa24643b0803700c6075c2f18a5e85233d547f88e891232251c148893f05e625140a6842106060f4476e845f1c3a178c752802b02da0adc21c81930f4d0a467aa84591ac205320e4c423076a0c0a0a6c8591d020a4430185210bfa252448c81c9071602bc010814d129610cc4a08177065e36044a382f1091e01cc3c8443390b2018c3b0414d92920724057843306b6053449f44339292072401082910c0614848068175128e333c18141c983922522148c94906ca0a4453f40638b7a018c74d830280c7018c49f815b0b5616f46d88241128a1f740ce83db156e114c225894b0bd60adc25282431b9e04e4376406380c625240ad85bd1b6209044a287dd0e223a02031c15b0b7a0f9c6d88241128a1f7420d819d156e114c817894712963c5422e8c790c42091c0eb8d528037006c0314011803600420ffc01b03fd065e00d8196885f006c7ee442980363c42213c01b1be509be00d826e8813006c6fd4401803629da1fdc01b1ab90fd600d849287db006c68643e5803611aa1f1c01b204d0f7e00d8de4811b006c04643b78036383a1b5c01b132d0d3600d8608865b006c641431180361302161c00d001e0f92072c01b19060392154c27b1e09008609d8cc3004101fe00a8cc8804304ec03f83fd003604ec03f8021070e0daa010c07f004213cc17c800908a2226444a842e852301fc7d6800884f3026c7724271834232c476284f484af006c280413b82ee01fa010c07f027600240bb802107fa0f5422a8fed19a600c444c849505ae176a09dc0c100ff04ec03f801b0e620c840048fdd06b23caa0e4c359042905367338a330f0104ee03f801b0e620c840048fdd16e501fe0a6807f06b6256a03fcca3027605344718a3300fd0536753823d0392053409d807f154a0aa41ad8820844311c428941c98036) (ReplayFast.packedGroup 6 0x29c22b84b302aa074406084910056044c07383ff095e06ce17f85f482270d6c05380ed0472044c0308d768363080c7804113818208040b540a7836606c40ce81d1045e03b4060849106b6045c089838b070a026c01580a704e215740ff40a78476029c10f8105042906ce1ad81b3005608bc076838504ba045a0d9c19d0182041c0cc80ed08ae0d6c5528ffb092207440c981b3038601640df822484bb0674060822b033208bc08386eb070a229c0308aa506fa2754200828705c20b9413a41bf879e0ae42b88daa836706cc0b5803b037d041e22b825c81db115c0768253076e11241a4832d1c3e20741dd81070a250d2609b8aa5117a08ec1908215069200da224c8bd06ba04dc55285a486bb14a470f810c81db115c076825d84d60d6a076c35d094607ec12881d70256091c09b80c101da1244077821302ce0744552825d03fe16341a485ab02da09c419a88091eb200aa1aec35d098204da076c1fb08ae06742398a711a763fbc0b0844901da33f401882d7206a0b7c44c44c1954a08ec7fd435d88ae09ac1ae44b1893e0b9c44c44a389460d6c5529000895f089410f44ad85662c42254c0ef094b08ec0ba44a388ae20bc1db4493954a0d6a112c23b04e1074651d81d08013002411243d780120f5a248c009116d05be004816e83b300240ec448d8012400a236c00908d9122e004873688d7002436944558012232221ec0090de110d600486fa883f00245114415801238821ffc00908690fde0048974876b002454543a3801227220a8c00902a10e76004882a86f300243f643738012398a1b6c00912ad0d960048c9c85a30024168435d80123aea1adc0091ddd0d6600489f486af00244804351801227a219ac00911390c8600489628633002449c4307801225fa175c00913150b8e00488f0858f00243fd4271801221ea127c0091329087e0048926843700244d9421980122682109c00910cd0816004885083ff002444641d1801225ea0e2c00911d506de00488fa834b00243d141a180121faa0bbc009144105d60048982828700244db4141801227e209dc009144903c600489da81df002446b40e58012244a063c0090db902de0048750814f00243b7407d80121e12039c00913b101a627582511d16161c0fd823501820edc1b9806903fe03d2037c00911ae0714423406d81de00aa033c3070055015e0fd8310808f0e4c3c44009801213cc2168047001233c2023c0b7008e1aea010c021106607943f2402183ba077c4b9400980120f6c7f7802100120f6c2798823086100860048451004237e40ba402180423494010841f001201bc1ac82710c06158c2798229027605541fe81f100ae40cc2098c330322011c403405787fa0084004845100de0d6427982290286011c66985dd100e00c40728e86808f3fc400440358a5e3cf406340098012019c02b80c11cf1002601a806700ae01bc039807d00da00241278eaf1c9a011c6d6406d953e0744015800906ca180c290806d02ce057c74f824f03f640a41b4839c80db0744004836504760854015824f03f601b481480a712bd01b6279806c814f17ec63b85fd02da40a46bd895c80fb015c039803500120d942fd8c770bfa05b41ff823b049e07ec6a740739cf2019e033838100ae356403e40678012015c015807300b600d403784f306ca17f40b6806702ea029c078884702be3d9c46540f180560d942fe816d047626044bb8f6712f9029e4d889b5135e2a740f2892880cf015c0bb807d02ca058c0398067006a3aba033c05703f610f4053806680fb01f41c4836d00ad01f603980350d8901ce039800900ae01f4658803503f6093c1d1407d80ae36ec039c0731962180c290806f00fa03c445781410fb103c665886030a4201bc3fb86d50fcd01f67948f4080e7015c02d8fa280af02dc01a80571f5601bc039807d00ae06944578a3a80fb132c039800906ca17ec63b86030a42083402b806f12d219b44b58f771c92358c73f81db043501ce0398389076e015c6514073801200d4039836503f617ec63b81a100fa00ac706838501e2091c69e837c8343015c7d5407d8bfe015c1c981b704263d1403e8ca513220ae44f6407d939a0ae44c2407380ca2134507403580ae00d40d0807300fa2134651407d806a410a039c0b7006b00240d08205052e05d4039807d0069081635d8073801206840fd8251046a03b4603807314d501f60b18ce702f601f205bc0571b1901be1ad82e302e6015c0378cc507123564656405786ba0d942fe85bd00ae2f9416380b7043e284c0af80b7097e086410f8a1306ba0d94183802b060a081411d8193006e27f40db897c858f0d741b285fd0b7a2fb402b420580ae0d741b28219016e0c1c015821f142617f40b685fb060a0bec10283cf063108166d5815f0476081401b84cf0a3902de10c821f016e002466b8730816f0b1c01a8219015e0bac05b8219058e00d41b285fd0b7a414413b8ddd063327c40af42eb843e0b1c01a8d6704310b1e1b285fd0b7a015c0aa8be4816f0d942fe85bd07e209dc10c8db1117214b45ee8e4c80af015c05b800906ca07ec2fe85ff02da0c641e782eb058e3cca18cc335016f08641f384f3111202dc4368918816f087c229821919f6087c22982190e623eec0fd8e991a76091c5678cf901ce00ac50183510e29015e10c821f00ae)) (q (ReplayFast.packedGroup 6 0xd3c19a403586aa07fa014c16704d6025a002c005108e00bc014400584e2120c0028491005e01bc02d400581de09c40028847006a0f4c01781d100de01a410281fb009607fc04c802b07be0d2c19a40998572370c22082a880d3135c01781d107a6211c138845905e2370c2788c930bc6091c1c785990132059c034839500560cd4276809d14b209cc77f409d82ca058c64c8a7505363b3a04cc42919f600ac0ff827b1bad00d622a827108b203bc2418463035a074405b803502ce10a467d802b012a07fa01ac45507a203bc231870f006a08142f184470bc102561e884d30b2a0ae417f85d51f2e3aa4255406b82122b0c1ed82471cc21152034c09700d207441ea819b06aa07fc5098d0b0b6501a6736827080530d6c109800b01de115c008826b02ce124c0ff8cc1158200ac01482370466039c0fd8fe1040900a60088cc1158200ac005821308ae09ac24981ff02ce07440608491079e03bc0c98029040a135c12483530e2e3b32014c01119822b04015800b08ae09ac24981ff02ce07440608491079e03bc6fb80e7005209c2017c02f108e004402ec06b158500be1ad848308a6017401782b7031a2e4a02ec2130906157c02e80ef156e3eec0558455040a05541b98c6b016d01762f18453033a076465480b6805f00bc01585bd0b5601a40778c6700ba0cd2034cff109222adc0558c8f08a9017665281ff1a223a34073816707122a4a02dc2f101de370c2f08c7704fa28340e8805b0426091c7698e990409016e1789037094213c2017c1ef06b500b610d8143072a23446f3843508ba40bc0e84019801632cc702804f001a003c00c8e6714f212fc5478eb4803332cc702802d08460b6424e8cc3009e00340be85f9084a012400c805b00ba10941a5802f01c50176034834b01c6077402e4069852a3d2c8248bea80bb1f2c401810f0f69016e02d829506961cac2b480a680b70d2c3c140199c0a00b421182d90032099c21285690866016c39482410e79016e70485bb18ee002c11e872d0e4e1ce46cc8d2f01a2321200cc00b084a38140168423092a127465982d91986013c006805b075e05f424c8019083a00bc04c84e31b3203441a1833f00d2017404a87ef04820a3202ec9cd13a6092c47c402f900a272c0ac81dd130e2fa200cc4251c0a00b4211849d19660b64661804f001a00bc02d817d003217e407a8829020e203c3e987f50fc636640b8827b01a203643728b7d16a22e745e387bd03c6027402e410799661f240b886e503ba282c48f827b17bd03d61d78e05005a108c16c849d009e00340be842504fe20e404ac04f005e17e46618cb30092025470485c50aca03d401b81310f9903d63ac8442812b01240b8810f058238e46048b7d16a2034406c87b103c62e741ec8bc680b70b6402d8095060600dc04c835513c623fc5a6880c813326ec3ff8b4d11e5016e02d80958896366202dc873006d00b622b849d198626aa005c0951d0a00b402d8aa5012a109407a87c50462137c59c8457050e026408383ab1f320b940a6800b001e0b0c18b83110456325c0e04107805a03d404a805b084a2a941438061009e34dc44c40f5805a016c03280f503d6366a07ac231012b0254016805b154a04341b280c102a6004459c84910056145c0e8838f07fe17c41124095812a084c07a8241034103d604a802d00b62a9418c810d043e054c0088b390056074417f816e812b025422b802d081200ac426805b042a03d459c8355123a11e44af40fd86aa059a07ac02d012a213410a842500b6036e1aa895a812b10940b484df005a016c0328aa5141608841438d370129031e42a8875107e2d343d9409585b60cba016c02d0d7501a625d8aac805b2ce4060802d09d6137c4ee402d876e016c016874d071900b602d845700d22b3c14b80db0742026469b817f076e030409b809501ea2264016804f005e0a4440580c7069e1ac207ad03f064e0af206dc0c1013210b2063c70b0d9e1abc0e486e2812f031c11f8212812b03d404b809501b503b6067857a81b7325418840998132108c0088586814f06a4613409988460d9202dc09100b609c41ae8241058d016e04880a704d200ac04881d10572036c04c839d021a03b4289838f06c616b42d3805b092217c46d880fd03fd03b604882690056074415c805b0922117423a8fc901da115207ec15b00f9026604881d100b612442c4809908ba3522076c5d50b4e299206dc09119f6115c1b240a7967211c402d80fd014e04341108acb033e2b240c08d0708aa05a421e8229152d029e2278cfa813307440aa83e704d2162428f802b08ba02641bc8ac704e2057416340998b12117428f81d107ce115c1bc856f0326402a02ace2d1f0a352a008c011020e124a008c05516720d6c02a801102c2094a02ac457014e00440e0805903a20304248809901b600ac67480e707fe12bc15c805481b70d6c40f87a68133115c05380110382041c07683b704a2052423b82290a2622f43a682e105ca0e340d887fd00c20444062823901b632cc7e64011814e041c076809904a2052406088bd06b6115c0d884b3018a00440b58229007600c406d4099814e041c1238113018212a42a9845509220f340aa84d3037e08ec10f809905020fbc1ad85bb03de31dc1b6850a837f0f341da816707de0d6c2dd81ef18ee298c015411386b6) (ReplayFast.packedGroup 6 0x32c6cc4017860a342427184ff004e0a14141857b017e005c35d4029959a0acc07c40178036005a013c4e3195e0c146a280cb0bed002607783c0800b0d940028027001610c2002c005001210bc0e8400980120014097810300522694016807305fe01f2016c005005226940138491079e002409780e7020e118425782b91f2e0ffa014c029039600b41238009025e039c11d8a0302e900b6002802d134a002409780610602030401b4061800a00b44d28009025e039c1c48103004e124403582331e4212fc0fa81fb08da01b40e8859b00c101b61e785bf00d901ae00289a5001204bc0738103004e12440c9819d03a20f3c03585d90bae16c43098c7b049e050c070821a805b002409780050206009c248802d0ce208cc0e8819300ea01f60138491079e002409780e7000a040c014823b02b21dfc10f407583a20bfc078821500e60f5c2a6816d0bc632a403e402d801204bc0a98005001207ec09780e7020600b42d6861100da0744229818d1b7e0adc22e8d1101e2085476981b680db18442d68c7b0286044c10f8ed305c500b6013802903f6124403681d1079e08ec016406d8b4e001401380090206124403081551ade11ec22a406188a60f84298402d82ea3bb40e24009800a0e2408180270922002401682371bee08d40c9819d005207d40e883cf00d617542eb85a30c2601b44d2813500c20452036c46d0b7e0c040a08359006e3dac1ab406181360ffc11d82ff057e087a016c02d1a12001409a80050712045c08a809b00c2094c02c8005004e0024081849103f60d1c11c81d103260f3c03585d50bb2168c2cf8a011f120baa035c4391b56044a030c02706f100b625f800504720e246d181b504ad002600283891b4200141c4806101de01b401580b713a90016002809d025e095c0048235097e03d4170802a80130024002809d025e049c1238011033206d411581191d6a00b407a80b7014e39f2016c1d1056e12ac22a84ef084e0b840368e7c802304bc0724009827200160028009005a067411b8011082900b60028127004e12440e8802d002200a4426806b05720522035c029046e064c6fb83cf0182344c0e283ad042900b620a8009824e0014013849100d60744230800904320ae46ab8fc906a2175465285a70b460e8c3c48e2d14020824014400983a211840138491079e0e4c736802d049e329417582ff0012064c2e9845b0f420b8a004c393090608dc11c824703ea07ec6ce84d7001100b6736848306021354016860f02da17bc1b7855880d7001469d84bd1fdd001603a81a5004e049c073813b00ea00140148177092208640358ca5021a0d4411180931b0e074437f845480d708641d187891f0e0fc40d9860f0b7607442d48f7500d501d609d80e7024e009c248814d005205440e883cf03a20e4c00484d703ee01d473684611c82361c307824f0b5632946c882ea80eb086c15c8cf300ea0bfc1ac8ca500e50546014814d024e0e4c0738151158636fc15b845d1a6616c411d86150a0e135c0e2415184a60536014823b075104ee073814d0022049c013849101820c840a881d1079e04ec2d685af0bae36ac0c98233005221340fd83ff06ce07120a8c3930022106c5618dbf1d32115415b845d0d863b44699413b857234cc6338f3f06a232943c44107828603c420f8106825706740d88453090e297c22e81d70f2a2cd2093c175018308ec01440279fe2030401480270276049c54f84a5005205240e883ff0572054413d809502560e4c0bb41278276009c0608ff1024e07420acc415047611840ba41278052052420a823b02ea355c01b82f10256269413d83fe81cb08e41168236812b09ec6778d1f1bad011e15c8095008e06aa013c13b004e3bf409380c10276009c22c826b00523fc40e881f1037a056422a8c7301c9056623f8de8824f058c060813b004e11641358ff103a200a4093845502f63bf4072c229091a03943cb82e2824f09ac093847f0a35049e0f88229091a05e417c81511986049a072c2290582115423583d10f2e2f4c0724027818211640138277071e09ac0148ff103a22a7c0a482b9082a0ffc67785af07ee16742e5415385fe0ffa013cff105c21164135802903a203040a682b905ca0b6c013845514b2330c0a88b2f18ae0a9462f414d8052052611d821e827702746ac4027871e0eac013845f04760c1a013c3d1004e072a09bcae105562e82095cdd708823922089c21b08c2050a088c09906350016248815b000a10f2087c06701320caa086c2d102760e440a0410985561afa083c2ff16dd00ae1bd802a81eb0dfc01540ef873600aa071c399005502de189802a814f0c54015409d870a00aa04cc3830055025e1c0802a80ff0c34015407589aa06ea037c3fd15b501a622881ac80b704ac03a404b884a181201ac23b06e100be007807e805300bc0e880050016211c1388029092200d40b382f3009600ac02d89fb066a0e4410e82771cce0d6a02dc27103a200ac42382f3076a3ce2025c005009618cc1ad404b866a00d40b38a1710e20d6a01ac029092209c401781d1000a002c423826900560ae401a845508be09f46e8403584e200bc0e88005005212441e7800b108e00d422e9036806b001401781d10016211c014849104e209a401582b90b1237a41c7848b0b5e1674539402988b200a4017803513f6)))) (q (q (ReplayFast.packedGroup 6 0x21c12b810b1779010600780d301ae032408888990856103c0468417082602b47178115019a0464020898d1c01046613f827b03f103360668214822b2c8c4978c18819b09fc13d891e815b003c04680ad04ae042c04e82df088a0f8c4ea829b06be006408a80cd008209fc13d81ae822b26347d54111850e022c00780d301ae032c01e8fcb1e6e05f408880410d52380a088c35501330d2c837403d807a181c0888288807700ec72b8e35037238bc4ea810b04ad006604c8c58800b0064002404b80960012048c0910009044e212800482230abc002410d8f82001206fc0df000902f605e8004820f3d8c00240ff9a6e001207cc479000903d61a2800481e33e6400240eb9df60012073c56b0009032627b80048173139400240a589c20012050c4f900090216016825680bf05fc5f14045839e2122018c1f302d22fba012c41904761d72011c2270009007e11d8d22801f003c00f8b8b055632cc56c401f800a003c6598ad9003e02242f48b7b004606240c28b8316fe07c40908425051d008e002800f003e0b945c780d31baa0b9c5c88c5d0a0a03c45c2401f800a003c6598ad90846105c5bf801f002e00b408782e50f8207c45c783c11706061c62e839707261e2a00fc00508420a1c007c00517120ac41518ad9171603245bf801f1706003c2128423011215a40c18b7b0062008a007cb8905622b64007804e80472e24158804f15b1003e00f8b8317120ac456c85f901720a8c5c580c916fe003c01882e716f62e440c180230e9e100c231829f1486317200fcb8901a60ac456c85f9017200941518b8b01922dfc02280d901a233545ba8b691722047c03881d301720b7c00f81eb0346017a020c25f005f00140698227003b00bc020801c80ef321c483404d86aa1d0200ec02f01ea03345c2801d174a020c03b833306aa394c42080f7014a14ec2a0804d01760ee42db8ca680ef401c017401d81a6033c07c80f701ea033401783af01fe0074020c35501cd007628180d3170a2f6462680d1163a010403b801d020e2eec08e808501d602841af853b0a7e0b9417482e1066616441878c49189e312c2348260820f05143ba40eb810a152407540ff8726065a07ac0f5000903e601783551ca503d628180f4819b001428180cd01eb034c078c22704a5030e061821481df04bc11b40ed9b061cf2066c00501a6089c06680e706aa00ba066c0d301ae00bc58e835505560ac47298c49188e02b4303407f97922bbc0c38bce805f00140698167044e00144628e53019a291464884d701da1b2403f8421084609ec61b8e970ace00bc27840ed800a324426b823f006a1aac0af83cb1d2e108c1258dac819b23146488005048e2314729824900fe1084211885f10ca09fc506815f0d760014462902f06ea033203fc8c51ca601fc1a5803680ff231403f83a50d92394c0bf885504f630645288c8d16fe411407f8bb481cf0854124884081cb025c1e040dd8e861e340ae872c81a7001454c800501a6037458a82b1187236647e540e19b32001206ec00501a6013c0078d99053d034e61f82ab162a0a8c6598c38817f1c7c00b834f134502de002802d002e0cac1988309061618141458033007202f406e4089805a005c7e5826c804f0014013809102ce005c05b4027804e3aba017cdbd02bd009e00b80bf01c2009c04482e905ca0e3c0178dcd1f4e10aa017c00501a6381400b842b005e0392069c38701a62fd2072c0b101ce2cb415380e519260a5446340e785620aac1598c55192607c4671874f02fe1afa044c38700df0edc35d402790ee01bc16b802680df00147028017070e0f0c069808910ee01bc1948e2b01aa0d341768503085607c407283fd04a605fc5f3839717461cea037c005002e034c16c82ed096e13e416b80d5066209dc037834d085607c416e80e50bb605fc550839702be087439f405388c6014a072c0371086226c18182490db103860028421000a03042708017005a02fc27c80e101ca181416c83dd0ee1039601689f701aa2fd2070c00509c213e401683c90876343c06a80bd1c5503067028004817f059c05bc34f047e00da03fc0051b32138c04b807f01c61dca058c4d309aa0c0a055c423000902a61f3842a814f002c215406180c22baa04ccc5706c22ef204ac2f50eed024e22980ab033a14c46df8dd9046e1ff41fa83e081171084002407d95c22c4c3c78339060501d658782ab056230bc7e58c2c80e70014208828680db15f475a406b800a358417c402d805a005c1c5834f152100b61c381670716397a014cc6105562cc2013c06702210016002835a80370ae404a4017802e32941ad4017802e006c65780270856002c4c484e30af600b469f84ff00d6127c12981d701320c147dc8d45207e411406880ed00de36cc19d8029001609dc6c6806d048a05cc0ad86c90d8e1b5c15080351c9901b603681670d961b2436386df05de09245fc406da04a157c11d86ad0dc231ac37a406b85b210fa016c2e705d2053a013c01b060a108c6a28d3f00de3ee40f8833b05921aea00dc1fd01620c1468484e3004e115c5308caf064e006c0658fc705320d0a013c305005a01ac0138a3480d700b405480b1060a138c14d8027068201ac045836b19e901ae0fe802d053602a405889d480c32cbc1b08b30805b10ac00bc30509c6005c69f85f7004f) (q (ReplayFast.packedGroup 6 0xe00481c700520364011808b050e226420180790566061c0078003019e051c5d380bb010d00a600480ab011600a401180d9055a0ac40f88b0a804702ac17c800900460b6c06a80e913ee343c019402381560be409a8022805315a406681e50af2269c13d89ce8047002404580ab05b2036466c8287116a0be41df809105b6294c011825317a2395419f834b0051013e79583550e4100e601c80bc806702f4715402b88260b7444c402984aa00da006c779001900760168bf4801b1c8435d8009002e0ebc684806700520d7c18480af1cce00b4011806504a600346438033007231f405f82f9017a0e4c044801c8053342425d80af1cce00b40328f6f08fa03c40758a2a804f009c52d8724804f0774015402185ea0bbc4924019813a0eda00ac23b05a5004e121823b0dc1002600480e100260062004c009009e07b2009c013009e00240f68029002a01cc013829505ee008439a8769005707843a74027809e03843c8804f001207b40148107022600140b4807f19590056027800903da00a407082d9020e00546108791022600140b4807f01ba2fca00ac00901c20b6462080a1096e041c0308337004e0e5c5d083bf1afa00aa009c009077a037a004c029009e32b406980150026034c0278015198601d4083806101c202c400481130eb2282c377824900da142c11e823b0c1e1ef43df80c70b7a2992004c42b01a6028425a84b7054e0ab403b8c351d7e0b94004407781a632cc00a407581c20a9c1568bf31f962fc2036c38f072e0392027c02900da013c6618cb3014212d40e6842a809f038400280d319660a9c156804e80db00a4070801501a601b424e82f7003101b60f88029002a034c07082d91c2601b42158dbb1a1e0ff43d781c2802b038400a404f809e381c61a406180520182039c2a30556307c6598b0480c303d4030807301ea31741608171020e214c11d88ec80e7041c0bf401980e632cc039807505f2034c15382ad0bf230d460f82df05ce0b1400c848513260d3c4cf407580e60014069801399660ab405080b901ea094c009407381ea01dc08980ab0142005425b80b901a6125416c8e1302fe01cc302903f0582094c0168c5105b603140b5826500ea0c6c09b807d17ce083c1558c5d04b2310203fc17f17cd01de014806d85f20054069403b807626f41aa89e680c3232c11d8976804f0e3c1cb8097078500661568c3c802b00541538fcb1691005615684ac80270a9c61a82e705ca30ec7fa83b10e3d00261e383c109fe002406c80a11966330c693400980120f0404b83890116024400a81070026226464690451d69004e0708107053e004c05a8f52802b00241e080970712006400a8899191a411411a4015819200241e3808b012209bc06080cf002a0d0200cc0910182094a004c09109720284004821704a500261e08389078e002425c80a101b212fc067834101162f5c00e814b012e0244089849703e211340118c5d01da0e5c38c400987820e2425c84bf078e028406783410116025c16f829f1f96004c00480d9004e006200ac3c1071201b2004d057208a0022006c015001a01da02dc1250106083c021403d86aa238201dc34b069e1e22014c08b01560c8a013c2ad05660b3c592401d80520acc1538b2a801f034c00780d701aa007446283c719c2294428c401d801e016c0b3801d00760fe40138286806303ec01888cf1ebe258201dc0d3001e007402d80cb010a1e2401e8098804f02bc72f401d81a6003c06b80271132007407f803a803b003c06980d71132009c00e80ab082e023403f810d00c102365918c19022a061c6298c2880ff016c3c4801d011609fc6fa405b81a6003c06b805b1132023415880d515de0ecc1728b3080b70d5402d821501a6003c065803d00fd023600780d301ae226406a8bdb0766021e1728c5880ff08ec803405b81a6003c06b805b00fe226202dc0d30192003c06a80d7064a021c0468af91786016c15582e517fd02360078325069e005c01b80af01a6032401380d50046035c1f2808d15de04b47df408d855606145e48c1b07660b9460e408787fa0fb203fc061021a0222013c02700822314662835504be1d02020c01f01661cf2013c00f015e007c013401d81a6003c011804100fe02340138741003a021c056c00b18b9009e05780270d55023602080d3001e035c0568089113202343d740ad80fe010412f8087011b115c656408788561d3c3d7845903e60d547af8c2880ff0104069800f01ae09dc44c80890ad21164656404181a6003c06b802302fe01fc13b8041056222640b38b0301120d544438171108101fe06980d70416035408a83f90f5e0a1c131849b08ae2a947db807f0d660aac57c404181a6003c06b820b004609dc44c808902fe097c13d827f05622c0c57c835502ae03cc22c87f28077034c007802300c20104089803a80c3034c06b8899002e00b4057832905be019c1af8a8f0033006415880608077034c00780230082034c01180ab02fe035c06a889905ca0b9c12984b103d600ec08a82b115de2c745998b310a0a0ecc38f404181a6003c06b81111132010404580c9019602b407b80d301ae226416f817f04ae042c0468119023a021c1588aea823b0ac4572411985ca07c446982b1066e2b92046c257013a042c5d380190eda0232056c0b503aa295414f408d81ee) (ReplayFast.packedGroup 6 0x30441e84d90b9216f4023402b8e7a044c432808b00562182023c77d10a900ae0068215005600ce04880fc8057120c20181e5005600b6060883c8057003402381e510c200140ef87b1042a079c0ed820d02e205fc028802d00d20134240815f006600ac3d58b81173e0d2c0804051801a18e410a8f0700a50136006820d10c22a9c126817f02e2001431c8215085601a4240815f17962cec1aa81330a66152a025c00d0082011c0f2883d09ae077c3d8821503ae022c016827f000600e402583f11bba05545cd404b8b7616f463b85e30a0e121c1c782ed05ea0f1c0b3404786d22352020c025008231740068091009a059a020c00d004a1d0402587490e9e0104392804704fe1cf4060873b01da135c2b3815f085e02ca025c503004a01040258724808f00940b38025001a0132020c025047a1cf2012c0c1047600940488765007f00340314025847632b40068c5d0eaa135c10a874f007e055402087670486011c012874f18ba1174230860d0ed5009628480250c1d011e00686ad042a091c049876b0eba11847a382811f8203ba020c00d011611643b4800504ae3fc43b582430d5a1d741358047013900fe02a823b00a200fc62e805504921d3c02f874901161d2c4ef872500d2057c42e82ed05ea01044628cc480bf00343a08051007e317402a82490e9e06543a5827f07e216ec63b85e71959015639e8243001a00fc62e874f00a232b40d186ad042a1d7402a8767050210645e285e30b8a15fc77282f1013e121c0518f9f08ca15d202ac74f00be36ec04a403f8e9e015403086ad001a02443b2873d0eba0bcc10a8cad00be1d9c20c805b0bc600fa02fc08b1fe235643b4805f0ed50186449805581223314020800d195a1d3c11d87410e7e0bcc02a815f00b61d240458d590e96017e747809c80b70a0405180f900b2027409780e680ab0bcc55b812b1fe21d2c2f18d6b0e91014602480c10e75012e0068c5d08b20104135806b05a600ba024c0c104761d52003c0131c9a36b40038040808740f4553883c802b003410a885511b2248c0ad8e9d09ae07dc23083cf16ae170428685ed0326091c00a403f82561daa01cc45d08c21b6a016c74903ca217a014c749117640f442f402184d63a5a00ec12f013a045a00ac2ff01dd00360068015154a00b40374015805a00341db8f82801b00b4006842b00060074016800d018210ac05b809b05f200a40078015004100a6016800d018210ac05b80af1cb500360898d590019005e010891d05e22582004c0ab000a0ad40028a1900520024002845d002e140c6d683b70c1a09ac67c809d0072092411d815f10ea059c3a38886807321844b8892112ba08540ad839300a900a60028838802f115c41c4009801200140558016801311746f884610012001400bc8e50476212a004c00902be40bc3e440098f92140c306823b11cd0016060801708c6002423380170182100c02184030856001401683fa800b005c06080051e3a1d52002c0c10a06117401c845d0806030400280290856113c0288049021212746d340398c1a05a2014c40308ba118c2338017018200a4281804308560b7c01c400588ba100c2318467002e030400280290a6e00fc021ca3b202100fe16f85030073113c22284bd12ca0192014c1131e62243a002c463005200e401480050182005c233850308ba00fc3ad4029800a030400b846708c600a4089890f109e055c7f887d480530014060801708ce00a402d403f8c1a1d62014c0050182005c28180290eb10016002840308c6119c00b80c1198638cc2818df10226010c486803f0096017a01fc90d080638cc0b5803f00bf2aa413e88ee8087044c0b4802988ba1832004c1131be10016060801708ce118c2348403000a10ac4878e83027a32cc030400580ce01ec01480090bf2001402f8b7917822e645a7808300e2047c021405f88061014153805e80cf100c0bf806080cb113c16c8c6e80c32bc42028af680b739a4486403b818223a200bc03b002e118c432846702be117402bc11310be083420185030e7a0e9402b860d0f61015e71c82ab08dd00ee11e801708ce118c22e820d0a06057c01a860d1f46113c1358cf90f75007e01c8748802f08ec01d801715aa090410684670a0611743b5860d0e51005e120803b07ce083423384630a06117417d801f042a005c0168037065209dc704805700c20edc505401f8046090401d83cd08ce117417e8037003e101438185bb00ca382200fc2fd006e008c1e681f709a6007c381840b0b76173c2918211048e016a00fc3e702e209fc70485c50afe0c741aa8ee514161dac00f842f0ec9019600b8f2480c325e430687e880b71df44918dbf0fb1015e2dd85c50c0215fc13c810e80770904233846308ba08ec20185030076044c4bc80690fd100ee106850312d218343f1403982261d3a004c0d1001100ae067800880530364004402381920022001c00901aa022c0118605000600b419580390595008e0048003005a035419840038012008c06c808b01560a1c44c8417005200ac00181f11de62c1a015cc1905662bfa001c00900520364011808b050e226420780ab005602940e3800316462c9c04084850e9e060c57a803315ae016c58c8e351cae0b94086829d04a600ec02b8a890781016e00480d901160a1c01480cf00b62b8a019c0d50011))) (q (q (ReplayFast.packedGroup 6 0x3e006800f0429002e006800b042a024400380050012005c17c835512ba2474008815b048600c472e8ab700b6257a003c00d042a001c4b7809101b5001e00480c111c6135c00682150482090c3f186f301b6024407488c5085e040c4b7838f05da25a47ec896a800b0074003801300320014201800d042a10ac08180da800f003400c8005003a085408980071b76003e1aa8960800f030400c8d59001a006c00e8019000a001c10a83890079001e006811308b20854201820d02e205fc6dd8d59002e0be404e800f063e0d5460c891d07e632cc5b58b0312be0aac6228c1a800b003401081130036008c00c8459003e05c426d800903ee083400e821508060094013800502fe01a40f48e4d000e0f4425e8cdb03aa0c745c040279d5e0096006801d042a002404883551cbd00860098d8c803f0024121801d01821b8200ec23b0011006e0098009004a044c621401980120f1400c82410011006600680190122002411d821506aa1f8200ccec3195a006406087c88033004c6518009048200340898009000a07dc0b8808f0fd21f641788ba9071e03a40274013801a002412f80c10012006c009801f0042007400d83cd0012009c11d82070f923a6c47680190b82134c17f85ec804f100c054401f801200740ad801b0122002c0608e9b0b7a178c11d80130f92007c470803b05e6016c09588e68043002400e801b020a007e06080090476236200ec0090092006e004834b04fe100c1f3842b0036008400284db03ee0f342e4860f080e3b4c14980371972008c17d8d430679006e0058c5d15aa0bfc75b80191d25004605580408013006c008802b0182010439d8483022602ac00f80090e9600746638ed2804316f4704401d801a0a3200dc011015a0102008c00d004202440b380110036007401380c10056002c215835510821e1c1f5815e803b0034045801c804f0034048804d02cd008601380110042230c060802b002221241248029117e02ac00488bb008a3b4c1cf8611094e1c12014c02b049200440f28029005600e41bb40218056044c045802111aa232c06088530f0e01a40af40218182003422c802b004221041aa816704d63b9a010c00d01161164089802b0492030c1aa8167004200ac124808b08b2010c1358dac804f0044015802d0f8e1ef4089808b0f861efc060871a8037003400d801d86aa221200dc00d02263fa2008c01b0066006c13f802b005e00740238011004e0f9c0d387c71f3e0acc025402f808e00447d1401d808e00447d18011003a0034015823d0d760e243dd401d801a00ac00d80470022009c11e86bb0f6600d441c801d00a20be401740359ae6371c3be401d8036011c13f80030056004401383e707920f0c176838f146e3e7c0609048803700347958011801a006c023803511163a5c43c82810022057c2298139085e059c1c9801d00a6231c028806b005d014e2698fd51c11007622e8005205e231a008c00d111621e41408ddd0b86167c0088e910006014416a8dd700b20072028c00305da23dc1694011801a222c43c82810a0615bc5638193002100d6006828d003600ac029815f006a10bc028816680a711846ee8dc71951014601581e5008e01442de85e3057501466ee89ad07e1006e006828d001a0f9c023842b000600ac00d8091156e059c0af8ddd0b7a178c14382d305f22f6c1aa825b091e222a00dceaf001a223c1aa834b02ce227c07488c5085e0e3c07182ed02be006c43e404781820034029805108ae002c023888f04fe02ac46583e710a605c402a85c50aca063c0eb83b702fe048c1438afe80ab0034023800b0156232c02a888e80a7003400580ab008e232c447805300ab1df443e4053801602ac02388cb0182214c26d8171079a16ec2e382ab0815014600580470156030421b40478182011a025cdc51c6e04c2023c00d008e0f9c004802b0156012c769860f0c2216f42dc84d9110e09fc6ee815f00a2059c217803480a30034026c355110d012e00684571082324413580fc808f00341f3800901560a343e48835107100b611e802b801a0854019802b0f6200b442f811310ca1cf40ef808b10c221a46b985e50ac2012c023818e809700ac3d8802d10be044c432873d011621840ef88691ae617942b0804b02aa16e400284d303e606144df840d0182057c1498e830211012e01587b10e7a00b442f811310ca077c045818b008f03041d3402d801a00b439e821504fe00ac3d886b907e216f42f185c50aca02ac43281df03220acc247402d87ce218401680a710d100b6006804680570034015809100c6059a015c73d034621a4015802d02262194045886109a60014025815f07a212242f185e50bc214840b685b918ee15647cd8e171cc2141c41e8293052a04a41c78037027e374c17d85ec809700b4089808b00d100b6006802b10d21cf442f802d009602ac4308005018220f41d284d900ae173c24a8565005e0acc0c7404b801a217c10a827f005a21a4025800d10ca114c10a835502ce09ac6de404b805a217c432802b10d212242f185e10b7a31dc1f484a10a12091c02e402d801a217c0158869042a057c13f8ddd0b7a178c0168e3f10c900b60af80ab10c23c7c006885f0e7a085413f8ddd0b76171c1e78f9b005900ae434802b009a218406080ab00962192026c00d10be011e39e8215000a) (ReplayFast.packedGroup 3 0xc0f9816917d2077c3ec82f100022ff2001c007001e002c0098011000624a40068009042a090c374835501822474217801480070034003800f042a002c13f8009002600440ad83f10b86167c17882cd056e028c02c81050136090c7c385e30006121c22e8a81002e13fc08d86f715ba28c200bc00d0026001c0078215001609fc004801102b60fc42e1859f05e20b3415b8f870bc6121c22e8a810486095c00b8add1bae027437e4017801a085437b826b06aa257a009cc6d001f0014004800f002625cc00182430df20e245fa4013800a002405580130206326a009c0050012090c37a400f801e001401f80ab12b9)) (q (ReplayFast.packedGroup 1 0x90c3f28dbb0de9000e004823b0002022c002800306aa2572000c00904760002001c00d042900060068007042a0024007848304fe0a1c009801102b6) (ReplayFast.packedGroup 0 0x808b000a000c00e80090482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24469 : (runProg 6 (evenMask 217) (s24469,get4 s24469 0) p24469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5269,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5821,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2611,Z7549,Z2611,Z2611⟩,Z3861⟩,⟨⟨(R u7 Z344 7),(R Z5374 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1729,Z6246,Z1729,Z1729⟩,(R Z2873 u87 87),(R Z4539 u102 102)⟩,⟨⟨(R u30 Z660 30),Z5479,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u57 Z2095 57),Z6811,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5008 u102 102)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5651 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u126 Z2377 126),Z7106,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572,(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5292,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1375,Z5850,Z1375,Z1375⟩,⟨(R u116 Z2694 116),(R Z7690 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4147 u84 84) u102 102)⟩,⟨⟨(R Z461 u12 12),(R Z5390 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u36 Z1819 36),(R Z6410 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u57 Z2939 57),Z4691⟩,⟨⟨(R u7 Z713 7),(R (R Z5603 u96 96) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6857,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3335,Z5052⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5736 u102 102),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2433,(R Z7250 u28 28),Z2433,Z2433⟩,Z3708,(R Z5174 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5317 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6018,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2755,(R Z7751 u28 28),Z2755,Z2755⟩,(R Z4275 u90 90)⟩,⟨⟨(R u76 Z529 76),(R Z5406 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1914,Z6626,Z1914,Z1914⟩,(R (R u121 Z2964 121) u125 125),Z4933⟩,⟨⟨(R u65 Z840 65),(R Z5619 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2238 u108 108),Z6925,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3422,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R Z1127 u94 94),Z5760,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7404,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3780,(R Z5204 u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5347 u90 90) u96 96),Z290,Z290⟩,⟨(R u1 Z1672 1),Z6122,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,Z7824,Z2827,Z2827⟩,(R Z4429 u96 96)⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5436 u96 96),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6754 u28 28),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u121 Z3046 121),(R Z4953 u96 96)⟩,⟨⟨Z887,(R Z5635 u96 96),Z887,Z887⟩,⟨Z2310,Z7010,Z2310,Z2310⟩,Z3510,(R (R Z5118 u84 84) u96 96)⟩,⟨⟨Z1197,Z5794,Z1197,Z1197⟩,⟨(R u121 Z2550 121),Z7494,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826,(R Z5240 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5275,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1305 30),Z5828,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2635 u52 52),Z7580,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩,⟨⟨(R u65 Z415 65),(R Z5378 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6302,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4587⟩,⟨⟨Z683,Z5488,Z683,Z683⟩,⟨(R u121 Z2117 121),Z6832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3233 u61 61) u64 64),Z5021⟩,⟨⟨Z982,(R Z5714 u102 102),Z982,Z982⟩,⟨(R u126 Z2390 126),Z7147,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5298,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5865,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7707,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u76 Z470 76),(R Z5394 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u36 Z1825 36),(R Z6454 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2947 57),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5607 u96 96) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2183 u108 108),Z6864,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3372,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z1088,(R Z5741 u102 102),Z1088,Z1088⟩,⟨(R u103 Z2441 103),Z7299,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3733,(R Z5181 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5321 u90 90),Z141,Z141⟩,⟨Z1560,Z6038,Z1560,Z1560⟩,⟨(R Z2769 u125 125),Z7777,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4295 u90 90)⟩,⟨⟨(R u76 Z574 76),(R Z5410 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1931,Z6686,Z1931,Z1931⟩,Z3018,(R (R Z4939 u90 90) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5623 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z2243 44),Z6939,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3445,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z5772,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7418,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3786,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5351 u90 90) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1695 65),Z6150,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2843,(R Z4439 u96 96)⟩,⟨⟨(R Z620 u29 29),(R Z5440 u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6771,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u121 Z3056 121),(R (R Z4980 u96 96) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5639 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z1203,Z5800,Z1203,Z1203⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7514,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830,(R Z5244 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),Z5838,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2644 116),(R Z7592 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3883⟩,⟨⟨(R u65 Z424 65),(R Z5382 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6318,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u116 Z2905 116),Z4635⟩,⟨⟨Z696,Z5504,Z696,Z696⟩,⟨(R u121 Z2125 121),(R Z6840 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3256,Z5037⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5719 u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2402,Z7166,Z2402,Z2402⟩,Z3642,(R Z5162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5303,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1490 93),Z5970,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7735 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4239⟩,⟨⟨(R u76 Z481 76),(R Z5398 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z6538 u28 28),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R u121 Z2952 121),(R Z4914 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5611 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z2188 u108 108),Z6875,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3378,(R Z5066 u84 84)⟩,⟨⟨Z1105,(R Z5749 u102 102),Z1105,Z1105⟩,⟨(R u44 Z2459 44),Z7314,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3739,(R (R Z5195 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5325 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1592 93),(R Z6062 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u126 Z2803 126),Z7798,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4311 u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z5414 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6726,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3022 57),(R Z4944 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5627 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z2248 44),Z6963,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3472,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u7 Z1145 7),Z5777,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2518 57),(R Z7445 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801,Z5215⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5366 u90 90) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2853,(R Z4451 u96 96)⟩,⟨⟨(R u93 Z635 93),(R Z5462 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u36 Z2042 36),Z6793,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3060 121),(R Z4984 u96 96)⟩,⟨⟨Z926,(R Z5643 u96 96),Z926,Z926⟩,⟨Z2330,Z7074,Z2330,Z2330⟩,Z3534,(R (R Z5126 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5806,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7523 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837,(R Z5260 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5287,Z35,Z35⟩,⟨Z1369,Z5842,Z1369,Z1369⟩,⟨Z2655,Z7607,Z2655,Z2655⟩,(R Z4071 u96 96)⟩,⟨⟨Z436,(R Z5386 u90 90),Z436,Z436⟩,⟨(R u103 Z1802 103),Z6370,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u116 Z2916 116),Z4659⟩,⟨⟨(R Z703 u94 94),(R (R Z5599 u96 96) u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,(R (R Z3261 u125 125) u128 128),Z5043⟩,⟨⟨(R u93 Z1054 93),(R Z5728 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2428,Z7208,Z2428,Z2428⟩,Z3672,(R Z5167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5309,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5990 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7743 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4261 u90 90) u96 96)⟩,⟨⟨(R Z514 u12 12),(R Z5402 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1879,Z6582,Z1879,Z1879⟩,(R u121 Z2957 121),(R Z4921 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5615 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z2198 44),Z6895,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3388,(R Z5072 u84 84)⟩,⟨⟨Z1115,Z5754,Z1115,Z1115⟩,⟨(R (R Z2478 u46 46) u64 64),Z7347,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3763,(R Z5200 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5343 u90 90) u96 96),Z247,Z247⟩,⟨Z1614,Z6106,Z1614,Z1614⟩,⟨(R u126 Z2816 126),Z7809,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4343⟩,⟨⟨(R u76 Z589 76),(R (R Z5432 u96 96) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6743,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z3032 57),(R Z4948 u90 90)⟩,⟨⟨Z877,(R Z5631 u96 96),Z877,Z877⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6995 u28 28),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3500,(R Z5096 u84 84)⟩,⟨⟨Z1184,Z5786,Z1184,Z1184⟩,⟨(R u121 Z2542 121),Z7456,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3808,(R (R Z5236 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5370 u90 90) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1718,Z6198,Z1718,Z1718⟩,Z2862,(R Z4467 u96 96)⟩,⟨⟨Z653,Z5467,Z653,Z653⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z6801,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,(R (R Z3120 u108 108) u128 128),(R Z4988 u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5647 u96 96),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R Z2342 u125 125),Z7088,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨(R u57 Z1251 57),Z5816,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u116 Z2598 116),Z7534,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3854,(R Z5265 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5271,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5823,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2613,Z7551,Z2613,Z2613⟩,Z3862⟩,⟨⟨(R u1 Z389 1),(R Z5375 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1746,Z6258,Z1746,Z1746⟩,Z2878,(R Z4543 u102 102)⟩,⟨⟨Z663,Z5480,Z663,Z663⟩,⟨(R u57 Z2102 57),Z6813,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3211,Z5014⟩,⟨⟨Z971,(R Z5652 u96 96),Z971,Z971⟩,⟨(R u126 Z2380 126),Z7123,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5294,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1391,Z5851,Z1391,Z1391⟩,⟨(R u116 Z2697 116),(R Z7691 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z462 u12 12),(R Z5391 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6418,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u57 Z2940 57),Z4711⟩,⟨⟨(R u7 Z716 7),(R (R Z5604 u96 96) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2167,Z6858,Z2167,Z2167⟩,Z3339,Z5054⟩,⟨⟨Z1076,(R Z5738 u102 102),Z1076,Z1076⟩,⟨(R u103 Z2435 103),(R Z7254 u28 28),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3710,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5318 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6026,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2757,(R Z7754 u28 28),Z2757,Z2757⟩,(R Z4279 u90 90)⟩,⟨⟨Z535,(R Z5407 u90 90),Z535,Z535⟩,⟨(R (R Z1922 u69 69) u102 102),Z6634,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4935⟩,⟨⟨(R u65 Z843 65),(R Z5620 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2239 u108 108),Z6926,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3424,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R Z1128 u94 94),Z5764,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7406,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3782,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5348 u90 90) u96 96),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1689 65),(R Z6130 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2830,Z7831,Z2830,Z2830⟩,(R Z4431 u96 96)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5437 u96 96),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6756,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u121 Z3047 121),Z4957⟩,⟨⟨Z897,(R Z5636 u96 96),Z897,Z897⟩,⟨(R (R Z2316 u46 46) u61 61),Z7022,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3512,(R (R Z5119 u84 84) u96 96)⟩,⟨⟨Z1199,Z5796,Z1199,Z1199⟩,⟨(R u121 Z2551 121),Z7496,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5277,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5830,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2637 u52 52),Z7581,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3880⟩,⟨⟨(R u65 Z418 65),(R Z5379 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6306,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2902 u54 54) u64 64),Z4607⟩,⟨⟨Z685,Z5492,Z685,Z685⟩,⟨(R u121 Z2119 121),Z6834,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3234 u61 61) u64 64),Z5023⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5715 u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z2393 126),Z7153,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3611,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5299,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1484 93),Z5954,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7724,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z4215⟩,⟨⟨Z473,(R Z5395 u90 90),Z473,Z473⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6462,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z758,(R Z5608 u96 96),Z758,Z758⟩,⟨(R Z2185 u108 108),Z6866,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373,(R Z5063 u84 84)⟩,⟨⟨(R u30 Z1093 30),(R Z5742 u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u103 Z2444 103),Z7300,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3735,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5322 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1571,Z6042,Z1571,Z1571⟩,⟨(R Z2770 u125 125),Z7782,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4299 u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z5411 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,(R u57 Z3019 57),(R (R Z4941 u90 90) u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z5624 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6940,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3469,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u7 Z1139 7),Z5774,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2507,Z7422,Z2507,Z2507⟩,Z3787,Z5212⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5363 u90 90) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1698 65),Z6166,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2848 u39 39),(R Z4443 u96 96)⟩,⟨⟨Z621,(R Z5441 u96 96),Z621,Z621⟩,⟨(R u103 Z2024 103),Z6774,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u121 Z3057 121),(R Z4981 u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5640 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2321 u61 61),Z7060,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3521,(R (R Z5123 u84 84) u96 96)⟩,⟨⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5801,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7515,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3831,(R Z5245 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u28 28),Z5839,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2645 116),(R Z7594 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3884⟩,⟨⟨(R u65 Z428 65),(R Z5383 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,Z2908,Z4639⟩,⟨⟨(R Z699 u94 94),Z5506,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6841 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3258 u125 125) u128 128),Z5040⟩,⟨⟨Z1023,(R Z5722 u102 102),Z1023,Z1023⟩,⟨Z2404,Z7202,Z2404,Z2404⟩,Z3658,(R Z5163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5304,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5974,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2719,(R Z7738 u28 28),Z2719,Z2719⟩,Z4243⟩,⟨⟨Z484,(R Z5399 u90 90),Z484,Z484⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6542 u28 28),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u121 Z2953 121),(R Z4915 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z5612 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2189,Z6877,Z2189,Z2189⟩,Z3382,(R Z5067 u84 84)⟩,⟨⟨Z1108,(R Z5750 u102 102),Z1108,Z1108⟩,⟨(R u44 Z2461 44),Z7326,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3756,(R (R Z5197 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5326 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6070,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u126 Z2807 126),Z7800,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4319 u96 96)⟩,⟨⟨(R u76 Z583 76),(R Z5415 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6732,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3029 57),(R Z4945 u90 90)⟩,⟨⟨Z859,(R Z5628 u96 96),Z859,Z859⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6972 u28 28),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3489,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R u7 Z1148 7),Z5778,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2535 121),(R Z7446 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803,Z5216⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5367 u90 90) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1704 65),Z6186,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u103 Z2854 103),(R Z4455 u96 96)⟩,⟨⟨(R u93 Z644 93),Z5464,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z2044,(R Z6796 u28 28),Z2044,Z2044⟩,Z3071,(R Z4985 u96 96)⟩,⟨⟨Z938,(R Z5644 u96 96),Z938,Z938⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,Z3545,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5812,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u116 Z2589 116),(R Z7524 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3839,(R Z5261 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5288,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,Z5845,Z1372,Z1372⟩,⟨Z2659,Z7613,Z2659,Z2659⟩,(R Z4079 u102 102)⟩,⟨⟨Z440,(R Z5387 u90 90),Z440,Z440⟩,⟨Z1805,Z6374,Z1805,Z1805⟩,(R u116 Z2917 116),Z4663⟩,⟨⟨(R Z704 u94 94),(R (R Z5600 u96 96) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u44 Z2138 44),Z6849,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3263 u125 125),Z5045⟩,⟨⟨Z1056,(R Z5730 u102 102),Z1056,Z1056⟩,⟨(R u103 Z2429 103),Z7216,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3674,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5998,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7745 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R Z515 u12 12),(R Z5403 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1894 u39 39),Z6602,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z2961 121),(R Z4924 u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5616 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2233,Z6896,Z2233,Z2233⟩,Z3412,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R Z1123 u94 94),Z5755,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2484,Z7365,Z2484,Z2484⟩,Z3775,(R Z5201 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5344 u90 90) u96 96),Z267,Z267⟩,⟨(R u30 Z1620 30),Z6110,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2821 u102 102),Z7811,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z4359⟩,⟨⟨(R u76 Z593 76),(R Z5433 u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6750,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u57 Z3033 57),(R Z4949 u90 90)⟩,⟨⟨Z879,(R Z5632 u96 96),Z879,Z879⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6996 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3501,(R Z5098 u84 84)⟩,⟨⟨Z1189,Z5788,Z1189,Z1189⟩,⟨(R u121 Z2544 121),Z7463,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3809,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5371 u90 90) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u36 Z1723 36),Z6214,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u103 Z2863 103),(R Z4523 u102 102)⟩,⟨⟨Z654,Z5471,Z654,Z654⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,(R u126 Z3204 126),(R Z4989 u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5648 u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z2344 u125 125),Z7090,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3568,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),Z5817,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u116 Z2599 116),Z7539,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3858,(R Z5266 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5272,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1293 30),Z5824,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2632,Z7558,Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u1 Z392 1),(R Z5376 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1758,Z6294,Z1758,Z1758⟩,Z2888,(R Z4551 u102 102)⟩,⟨⟨Z680,Z5483,Z680,Z680⟩,⟨(R u121 Z2112 121),(R Z6829 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231,Z5015⟩,⟨⟨Z973,(R Z5711 u102 102),Z973,Z973⟩,⟨(R u126 Z2384 126),Z7140,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5295,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,Z5852,Z1393,Z1393⟩,⟨(R u116 Z2703 116),(R Z7692 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4195⟩,⟨⟨(R Z463 u12 12),(R Z5392 u90 90),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u36 Z1822 36),Z6430,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2945 57),Z4719⟩,⟨⟨(R u7 Z722 7),(R (R Z5605 u96 96) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2171,Z6860,Z2171,Z2171⟩,Z3351,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u30 Z1081 30),(R Z5739 u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u103 Z2438 103),Z7260,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3713,(R Z5179 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5319 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6030,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2766 u125 125),Z7769,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5408 u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1925,Z6654,Z1925,Z1925⟩,(R u126 (R u121 Z2996 121) 126),Z4936⟩,⟨⟨(R u65 Z845 65),(R Z5621 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2240 u108 108),Z6927,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3425,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u7 Z1132 7),Z5766,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2504 u128 128),Z7408,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3783,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5349 u90 90) u96 96),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u65 Z1692 65),Z6134,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2834,Z7834,Z2834,Z2834⟩,(R Z4435 u96 96)⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5438 u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6759,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u121 Z3048 121),Z4959⟩,⟨⟨Z909,(R Z5637 u96 96),Z909,Z909⟩,⟨(R (R Z2318 u46 46) u61 61),Z7024,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3515,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨Z1200,Z5798,Z1200,Z1200⟩,⟨Z2556,Z7501,Z2556,Z2556⟩,Z3828,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,Z5836,Z1341,Z1341⟩,⟨(R Z2638 u52 52),(R Z7589 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3881⟩,⟨⟨(R u65 Z421 65),(R Z5380 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1762 u100 100),(R Z6310 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2903 u52 52) u64 64),Z4619⟩,⟨⟨Z687,Z5495,Z687,Z687⟩,⟨(R u121 Z2121 121),Z6836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3235 u61 61) u64 64),Z5029⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5716 u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2396 u102 102),Z7158,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3615,(R Z5159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5301,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1485 93),Z5958,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7733 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z4219⟩,⟨⟨(R u76 Z477 76),(R Z5396 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6474,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u121 Z2949 121),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z774,(R Z5609 u96 96),Z774,Z774⟩,⟨(R Z2186 u108 108),Z6868,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375,(R Z5064 u84 84)⟩,⟨⟨(R Z1099 u54 54),(R Z5745 u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2450 u79 79),Z7301,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3737,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5323 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1572,Z6046,Z1572,Z1572⟩,⟨(R Z2771 u125 125),Z7788,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4303 u90 90)⟩,⟨⟨(R u76 Z577 76),(R Z5412 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6715,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3020 57),(R Z4942 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5625 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z2245 44),Z6941,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3470,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R u7 Z1141 7),Z5775,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2509 57),(R Z7434 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789,Z5213⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5364 u90 90) u102 102),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2850 u39 39),(R Z4445 u96 96)⟩,⟨⟨(R u93 Z631 93),(R Z5442 u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z2030,(R Z6783 u28 28),Z2030,Z2030⟩,(R u121 Z3058 121),(R Z4982 u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5641 u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2325,Z7061,Z2325,Z2325⟩,Z3522,(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5803,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7516,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833,(R Z5246 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5285,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),Z5840,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2646 116),Z7597,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3885⟩,⟨⟨(R u65 Z430 65),(R Z5384 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u36 Z1773 36),Z6358,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u116 Z2910 116),Z4647⟩,⟨⟨(R Z701 u94 94),Z5508,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6843 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3259 u125 125) u128 128),Z5041⟩,⟨⟨(R Z1044 u29 29),(R Z5723 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2407,Z7204,Z2407,Z2407⟩,Z3668,(R Z5164 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5978,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2735,(R Z7741 u28 28),Z2735,Z2735⟩,Z4251⟩,⟨⟨(R Z491 u90 90),(R Z5400 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z6550 u28 28),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,(R u121 Z2955 121),(R Z4919 u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z5613 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u44 Z2194 44),Z6893,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3385,(R Z5068 u84 84)⟩,⟨⟨Z1112,(R Z5751 u102 102),Z1112,Z1112⟩,⟨Z2463,Z7327,Z2463,Z2463⟩,Z3759,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5341 u90 90) u96 96) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1608 30),Z6082,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2809 126),Z7802,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4327 u102 102)⟩,⟨⟨(R u76 Z584 76),(R Z5416 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6733,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3030 57),(R Z4946 u90 90)⟩,⟨⟨Z864,(R Z5629 u96 96),Z864,Z864⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6976,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3491,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R u7 Z1149 7),Z5782,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2538 121),(R Z7447 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805,Z5219⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5368 u90 90) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1706,Z6190,Z1706,Z1706⟩,Z2856,(R Z4459 u96 96)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5465,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u36 Z2047 36),Z6798,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4986 u96 96)⟩,⟨⟨Z940,(R Z5645 u96 96),Z940,Z940⟩,⟨Z2336,Z7077,Z2336,Z2336⟩,Z3546,(R (R Z5139 u84 84) u102 102)⟩,⟨⟨Z1235,Z5814,Z1235,Z1235⟩,⟨(R u116 Z2590 116),(R Z7530 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3840,(R Z5262 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5289,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1373,Z5847,Z1373,Z1373⟩,⟨Z2665,Z7624,Z2665,Z2665⟩,Z4083⟩,⟨⟨Z459,(R Z5388 u90 90),Z459,Z459⟩,⟨(R u103 Z1808 103),Z6382,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u116 Z2923 116),Z4671⟩,⟨⟨(R u7 Z707 7),(R (R Z5601 u96 96) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z2140 44),Z6851,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3321,Z5046⟩,⟨⟨(R u93 Z1058 93),(R Z5732 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2430,Z7219,Z2430,Z2430⟩,Z3675,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5314 u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6002,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7747 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨(R Z518 u12 12),(R Z5404 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u103 Z1908 103),Z6606,(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u121 Z2962 121),Z4927⟩,⟨⟨(R u1 Z823 1),(R Z5617 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2236 u108 108),Z6920,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3413,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R Z1124 u94 94),Z5758,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2489,Z7372,Z2489,Z2489⟩,Z3776,(R Z5202 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5345 u90 90) u96 96),Z268,Z268⟩,⟨(R (R Z1631 u28 28) u64 64),Z6114,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2825,Z7816,Z2825,Z2825⟩,Z4367⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5434 u96 96),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6751,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u57 Z3034 57),(R Z4950 u90 90)⟩,⟨⟨Z882,(R Z5633 u96 96),Z882,Z882⟩,⟨(R u44 (R Z2265 u12 12) 44),Z7003,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3503,(R (R (R Z5116 u84 84) u96 96) u102 102)⟩,⟨⟨Z1193,Z5790,Z1193,Z1193⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5372 u90 90) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u36 Z1724 36),Z6234,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u103 Z2865 103),(R Z4527 u102 102)⟩,⟨⟨Z657,Z5472,Z657,Z657⟩,⟨(R u57 Z2086 57),(R Z6808 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3205 126),(R Z4990 u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5649 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2345 u125 125),Z7099,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3569,(R Z5148 u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5819,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 Z2602 116),Z7541,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3859,(R Z5267 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5274,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1294 30),Z5827,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2634 u52 52),(R Z7578 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3868⟩,⟨⟨(R u1 Z398 1),(R Z5377 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6298,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4575⟩,⟨⟨Z682,Z5486,Z682,Z682⟩,⟨(R u121 Z2115 121),Z6831,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3232 u61 61) u64 64),Z5019⟩,⟨⟨Z976,(R Z5712 u102 102),Z976,Z976⟩,⟨(R u126 Z2386 126),Z7146,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5297,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z1430 76),Z5859,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7705,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u76 Z467 76),(R Z5393 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6446,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u57 Z2946 57),Z4727⟩,⟨⟨(R u7 Z723 7),(R (R Z5606 u96 96) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2180,Z6862,Z2180,Z2180⟩,Z3355,(R Z5058 u84 84)⟩,⟨⟨(R u30 Z1084 30),(R Z5740 u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2439,Z7267,Z2439,Z2439⟩,Z3727,(R Z5180 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5320 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨(R Z2767 u125 125),Z7771,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u76 Z573 76),(R Z5409 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1928,Z6678,Z1928,Z1928⟩,(R u126 (R u121 Z2997 121) 126),(R Z4937 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5622 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2241,Z6938,Z2241,Z2241⟩,Z3427,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z5768,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7415,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3784,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5350 u90 90) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1694 65),Z6138,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,Z7847,Z2836,Z2836⟩,(R Z4437 u96 96)⟩,⟨⟨Z599,(R Z5439 u96 96),Z599,Z599⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6764,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,(R u121 Z3055 121),Z4964⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5638 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7026,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3517,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z1201,Z5799,Z1201,Z1201⟩,⟨Z2560,(R Z7512 u28 28),Z2560,Z2560⟩,Z3829,(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5279,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z5837,Z1358,Z1358⟩,⟨(R u116 Z2642 116),(R Z7590 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3882⟩,⟨⟨(R u65 Z422 65),(R Z5381 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1763 u102 102),Z6314,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4623⟩,⟨⟨Z693,Z5503,Z693,Z693⟩,⟨(R u121 Z2123 121),(R Z6839 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3255,Z5036⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5718 u102 102),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,Z3620,(R Z5161 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5302,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1487 93),Z5962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7734 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z4227⟩,⟨⟨(R u76 Z479 76),(R Z5397 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u36 Z1831 36),Z6490,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z2951 121),(R Z4912 u84 84)⟩,⟨⟨(R Z779 u12 12),(R Z5610 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2187,Z6869,Z2187,Z2187⟩,Z3376,(R Z5065 u84 84)⟩,⟨⟨Z1103,(R Z5746 u102 102),Z1103,Z1103⟩,⟨Z2454,Z7302,Z2454,Z2454⟩,Z3738,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5324 u90 90),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R Z1574 u29 29),Z6050,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2800 126),Z7790,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u76 Z578 76),(R Z5413 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1947 u54 54),Z6716,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u57 Z3021 57),(R Z4943 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5626 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6952,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3471,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z5776,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2512 57),Z7439,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3792,Z5214⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5365 u90 90) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1701 65),Z6178,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2852,(R Z4447 u96 96)⟩,⟨⟨Z632,(R Z5460 u102 102),Z632,Z632⟩,⟨(R u36 Z2041 36),Z6788,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3059 121),(R Z4983 u96 96)⟩,⟨⟨Z917,(R Z5642 u96 96),Z917,Z917⟩,⟨Z2326,Z7063,Z2326,Z2326⟩,Z3524,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5805,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7517,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835,(R Z5258 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5286,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1368,Z5841,Z1368,Z1368⟩,⟨(R u116 Z2649 116),Z7605,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z5385 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1791 u39 39),(R Z6362 u28 28),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u116 Z2911 116),Z4651⟩,⟨⟨(R Z702 u94 94),(R (R Z5598 u96 96) u102 102),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2131,(R Z6847 u28 28),Z2131,Z2131⟩,(R (R Z3260 u125 125) u128 128),Z5042⟩,⟨⟨Z1046,(R Z5726 u102 102),Z1046,Z1046⟩,⟨Z2413,Z7207,Z2413,Z2413⟩,Z3671,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5982,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7742 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4255 u90 90)⟩,⟨⟨Z493,(R Z5401 u90 90),Z493,Z493⟩,⟨Z1871,(R Z6558 u28 28),Z1871,Z1871⟩,(R u121 Z2956 121),(R Z4920 u84 84)⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5614 u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u44 Z2196 44),Z6894,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3386,(R Z5071 u84 84)⟩,⟨⟨Z1114,(R Z5752 u102 102),Z1114,Z1114⟩,⟨(R u44 Z2472 44),Z7337,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3762,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5342 u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1609 30),Z6102,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2813 126),Z7803,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4331⟩,⟨⟨(R u76 Z586 76),(R Z5417 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6740,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z3031 57),(R Z4947 u90 90)⟩,⟨⟨Z875,(R Z5630 u96 96),Z875,Z875⟩,⟨(R u44 Z2254 44),(R Z6993 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3498,(R Z5094 u84 84)⟩,⟨⟨Z1182,Z5784,Z1182,Z1182⟩,⟨(R u121 Z2541 121),(R Z7448 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806,Z5220⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5369 u90 90) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,(R u103 Z2859 103),(R Z4463 u96 96)⟩,⟨⟨Z652,Z5466,Z652,Z652⟩,⟨(R u103 Z2064 103),Z6799,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u116 Z3106 116),(R Z4987 u96 96)⟩,⟨⟨Z958,(R Z5646 u96 96),Z958,Z958⟩,⟨Z2339,Z7087,Z2339,Z2339⟩,Z3547,(R (R Z5141 u84 84) u102 102)⟩,⟨⟨(R u57 Z1239 57),Z5815,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2596,Z7532,Z2596,Z2596⟩,Z3841,(R Z5264 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5291,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1374,Z5849,Z1374,Z1374⟩,⟨(R u116 Z2693 116),(R Z7689 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z460,(R Z5389 u90 90),Z460,Z460⟩,⟨(R (R Z1815 u67 67) u100 100),Z6402,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R Z2928 u128 128),Z4683⟩,⟨⟨(R u7 Z710 7),(R (R Z5602 u96 96) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 Z2151 44),Z6856,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3324,Z5047⟩,⟨⟨(R u93 Z1067 93),(R Z5735 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u103 Z2432 103),Z7226,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3677,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5316 u90 90) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6010,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2745 u61 61),(R Z7749 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4273 u90 90)⟩,⟨⟨(R u76 Z523 76),(R Z5405 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u103 Z1911 103),Z6610,(R u103 Z1911 103),(R u103 Z1911 103)⟩,(R u121 Z2963 121),Z4931⟩,⟨⟨(R u1 Z828 1),(R Z5618 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z2237 u108 108),Z6924,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3415,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨⟨(R Z1126 u94 94),Z5759,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2495,Z7403,Z2495,Z2495⟩,Z3778,(R Z5203 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z5346 u90 90) u96 96),Z270,Z270⟩,⟨(R u1 Z1666 1),Z6118,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,Z7818,Z2826,Z2826⟩,(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5435 u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6753,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u121 Z3045 121),(R Z4951 u90 90)⟩,⟨⟨Z885,(R Z5634 u96 96),Z885,Z885⟩,⟨Z2295,Z7009,Z2295,Z2295⟩,Z3509,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨Z1195,Z5793,Z1195,Z1195⟩,⟨(R u121 Z2548 121),Z7493,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5373 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u36 Z1726 36),Z6242,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u103 Z2868 103),(R Z4531 u102 102)⟩,⟨⟨(R u30 Z658 30),Z5474,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u57 Z2089 57),Z6810,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126),(R Z5006 u102 102)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5650 u96 96),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z2346 u125 125),Z7102,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570,(R Z5150 u84 84)⟩,⟨⟨(R u121 Z1277 121),Z5820,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2605,Z7547,Z2605,Z2605⟩,Z3860,Z5268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24469 ok24469)
