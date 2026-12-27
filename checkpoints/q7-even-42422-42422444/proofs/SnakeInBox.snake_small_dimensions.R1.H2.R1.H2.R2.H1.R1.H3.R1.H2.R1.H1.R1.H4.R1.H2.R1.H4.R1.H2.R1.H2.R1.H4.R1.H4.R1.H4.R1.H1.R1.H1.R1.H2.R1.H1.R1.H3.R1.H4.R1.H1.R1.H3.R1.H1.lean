import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s38917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7453178237092054122508) (lf 90117)) (node (lf 53330676293661) (lf 15301640203) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 1008900880974168108) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803301) (lf 8855464099248444571744) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155211) (lf 963856091224653852) (lf 7969714100451206758426) (lf 1155211)) (node (lf 58827831894059) (lf 10469457948) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 8855464076158700388406) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1130525561656688652) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 100064886734902) (lf 8781505954281794551846) (lf 12013756563)) (node (lf 12282388643) (lf 94565113888808) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 112163071557696) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 1130522264866586662) (lf 17249018081) (lf 17249018081))) (node (node (lf 32437539397651) (lf 112159515033676) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 125351439925288) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9150666036628746534988) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 6493920521460625080328) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457381) (lf 855785093665898508) (lf 1204359)) (node (lf 123708011454621) (lf 1117024658312331376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1908953) (lf 11543593004) (lf 1908953) (lf 1908953)) (node (lf 109412288167125515646877738) (lf 131956697071716) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046280383705464964) (lf 94567328481320) (lf 882806692369694746) (lf 7527046280383705464964)) (node (lf 11068316686594672508940) (lf 918820093004709916) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 102762974726248130400518164) (lf 1080969471201902650) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 1130494776001740822) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 1080963975456096310) (lf 909828291610361904) (lf 14295408773)) (node (lf 105015777091735) (lf 105557411708968) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584816600607743361050) (lf 105560230543424) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 138001058758704) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 116557561544788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 7822239236948668891180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604257418583777378) (lf 1008922871877861460) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3178801) (lf 6493947543058389352456) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 6494001592850987663380) (lf 4630683653)) (node (lf 15369347235) (lf 1035913683047612444) (lf 15369347235) (lf 15369347235)) (node (lf 112163810721930) (lf 7896071254737473241142) (lf 112163810721930) (lf 112163810721930)) (node (lf 15906676909) (lf 138003608412254) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 125353654517800) (lf 7969741125347505913888) (lf 1302673)) (node (lf 3288719399) (lf 963856089278496796) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 14227767354) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 1130500273828397082) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 126453166161978) (lf 1071961177267748926) (lf 14429905047)) (node (lf 1581241) (lf 1116998268757737512) (lf 1581241) (lf 1581241)) (node (lf 14832803997) (lf 136352327729216) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 138004682702958) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 1080981567373705302) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161600707) (lf 7527136367765052981292) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 117654858448982) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 7453232278088559411208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7010510428015306260502) (lf 1237127)) (node (lf 127005875298467) (lf 9150359765465805717532) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 963870381855916086) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946225) (lf 1130531058946473992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187977) (lf 864785695783780396) (lf 828759099599880230) (lf 1187977)) (node (lf 91880723694654925561987088) (lf 125354795368476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769429) (lf 1117018059967332410) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 1130511269347491872) (lf 1007725) (lf 1007725))) (node (node (lf 12416360585) (lf 1035933476740448320) (lf 7969885257028256448574) (lf 12416360585)) (node (lf 4094009373) (lf 1117009263874179112) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800609) (lf 1080976068271882316) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326231) (lf 1130525565817438282) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 1138778) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 8486421102795223040044) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 9150666042126304673878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 7305766411889671651336) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 6272640659568023879692) (lf 286727)) (node (lf 10625756967207516225564) (lf 1117019160485757030) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630405) (lf 1008900881645305900) (lf 1630405) (lf 1630405)) (node (lf 1117024664621465828) (lf 126458870415456) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 7010510430214329516058) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 864776896402423836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1080963973644107830) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1130488178797658132) (lf 811091) (lf 811091))) (node (node (lf 1243008891726479364) (lf 918834388870463542) (lf 7453277332776530870314) (lf 1243008891726479364)) (node (lf 12349489300) (lf 100059450884136) (lf 12349489300) (lf 12349489300)) (node (lf 1843417) (lf 8412670166292385923136) (lf 1843417) (lf 1843417)) (node (lf 17248821441) (lf 1130500274902138922) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 1117004867103031372) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738221944865) (lf 126450951569448) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023779) (lf 8412679184486756958292) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 5682272789415183171592) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3457383) (lf 7453340366678639755276) (lf 1335435)) (node (lf 8265006124671624773776) (lf 16644104312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 864791188308705334) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 9150666050922397696102) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 9328607272) (lf 1044936278955327514) (lf 253969)) (node (lf 11068532865973856059404) (lf 954848888949997596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972894631594852500) (lf 112156226453562) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 1130507970141470742) (lf 958565) (lf 958565))) (node (node (lf 14295474325) (lf 12214255627) (lf 1071957878195994672) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 123151745237032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 1008911876761583680) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 1130512369932877872) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1117009265149542484) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 100067101294636) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 8855464092651374805076) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 7453178234893030866952) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 6494019607249497178132) (lf 13221568645)) (node (lf 15369347205) (lf 6715389547731715719196) (lf 15369347205) (lf 15369347205)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 1130485978969063432) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 9329000488) (lf 8560081971703559094304) (lf 1187857)) (node (lf 4228243499) (lf 1026906483659063324) (lf 4228243499) (lf 4228243499)) (node (lf 122609976631447) (lf 117654858416186) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264583256) (lf 1130511268944838682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659209) (lf 131948912001035) (lf 972886383511928902) (lf 10134659209)) (node (lf 34638710399019) (lf 1008918473160097832) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690034775) (lf 954875278302806092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 1130522266477199422) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489084564) (lf 14362001419) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 8265006130714777223212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 8486511197877514797142) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473729) (lf 828755799051681800) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 7969786155846221561878) (lf 9740061023700435124228)) (node (lf 126456052375686) (lf 7527091322972686172188) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 117659958689846) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171696) (lf 1130488178260787212) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 855785095410728998) (lf 1204243)) (node (lf 132504104607917) (lf 1116978477548781596) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248956297302) (lf 131948912394298) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 893021) (lf 1130525562998865952) (lf 893021) (lf 893021))) (node (node (lf 14563942537) (lf 1116998270033264704) (lf 14563942537) (lf 14563942537)) (node (lf 34638576148527) (lf 1035945568885194792) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401323098144) (lf 8855446073854818779212) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277083) (lf 1130534362850115672) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 112161729380396) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500754985) (lf 123152416637018) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293515) (lf 7453367386077380771848) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7453232280287582666764) (lf 548883)) (node (lf 10805829789) (lf 15436177510) (lf 10805829789) (lf 10805829789)) (node (lf 1777863) (lf 8855464070661142249516) (lf 1777863) (lf 1777863)) (node (lf 59930564976683) (lf 136354475212896) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42334217805837) (lf 1080949681536499740) (lf 6494019610548032061466) (lf 42334217805837)) (node (lf 94569476931722) (lf 864776897476165660) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134467) (lf 918839882200645690) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1130500273425743892) (lf 2056439) (lf 2056439))) (node (node (lf 1220755) (lf 963870385144250422) (lf 1044936280029069354) (lf 1220755)) (node (lf 30239992635415) (lf 963870381587218472) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 8265105220901695832128) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 1130512369530224682) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 963886877550231636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11806208975238779502624) (lf 131948912394280) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007331) (lf 9150548947436481200212) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 7010438362724686807048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3441003) (lf 8781559983183671934988) (lf 1597603)) (node (lf 1368227) (lf 819740897712603164) (lf 1368227) (lf 1368227)) (node (lf 58829040083011) (lf 1008906378532044854) (lf 58829040083011) (lf 58829040083011)) (node (lf 7584194605) (lf 16107044970) (lf 7584194605) (lf 7584194605))) (node (node (lf 385035) (lf 116557292929064) (lf 8191210137324945391642) (lf 385035)) (node (lf 11611234445) (lf 954848890023739420) (lf 11611234445) (lf 11611234445)) (node (lf 52232775721031) (lf 112157300195386) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1130522263792844822) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 112159514787898) (lf 8560262124484747264048) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 475176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 8855464081656258527296) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1130531061630828592) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 117656804606038) (lf 33537050976269) (lf 33537050976269)) (node (lf 5570617411) (lf 94564040261676) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 9150621005030519259220) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 6493974564656153624584) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3449251) (lf 6125012669280108625942) (lf 1220741)) (node (lf 30239321546787) (lf 7822194192156302082076) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285601153092) (lf 8486421108292781178934) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503521126143666798638) (lf 1130496974085505032) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214731785) (lf 136348770959400) (lf 999900283084193824) (lf 2214731785)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571222) (lf 126450683035706) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186360) (lf 1130525562596212762) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416458903) (lf 475147) (lf 999910180299456586) (lf 12416458903)) (node (lf 94905178124558541550665770) (lf 1117004865827602472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15034212566) (lf 8265105227498765598796) (lf 15034212566) (lf 15034212566)) (node (lf 3195157) (lf 1130514570298343492) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 125353654517850) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 8855301941074556616748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266394310) (lf 8855464093750886432854) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 828759097586614280) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292932182022) (lf 819740903148535836) (lf 972878684648833046) (lf 1188972292932182022)) (node (lf 57727112241161) (lf 8486322014807327686684) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679505) (lf 100062672404534) (lf 1679505) (lf 1679505)) (node (lf 141303419363505) (lf 1130496974353940492) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5570256915) (lf 1080958477629521964) (lf 972878685722574886) (lf 5570256915)) (node (lf 131953275011216) (lf 819749693805658152) (lf 131953275011216) (lf 131953275011216)) (node (lf 14564384981) (lf 16643981370) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 1130500274633703462) (lf 2105595) (lf 2105595))) (node (node (lf 972865490509791368) (lf 954875280248963148) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11732417495893667069982) (lf 737320) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179297) (lf 9150611993433217990732) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 5534653800828964536328) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 15033524320) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8412670155297269645356) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 126450951569498) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 8191264170624869285896) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7453250294686092181516) (lf 1138821)) (node (lf 10805813393) (lf 1106026) (lf 10805813393) (lf 10805813393)) (node (lf 1777861) (lf 8855473077860397006892) (lf 1777861) (lf 1777861)) (node (lf 58830516477995) (lf 1080989262411546724) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 10470088732) (lf 7969759136447480545306) (lf 112710479093893)) (node (lf 26941055131661) (lf 7822338307344378200092) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1008911876090232890) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1130525562193559572) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 1026920779927552054) (lf 8560199070791429079082) (lf 14295408787)) (node (lf 65424633159703) (lf 100062672109608) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 8855401031261475225664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 1130531061228175402) (lf 3260675) (lf 3260675))) (node (node (lf 86871888846986) (lf 1008922874092453972) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115691323553) (lf 16643981352) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264581) (lf 1117009263874228308) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440941) (lf 8191029983444245594120) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7969687075554907602964) (lf 1409359877)) (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1080963973643714614) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 137999850315814) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 9328869416) (lf 8781623041275036631066) (lf 647215)) (node (lf 130304007577741) (lf 963856088204754972) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 1008922871206674490) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 1130491477735243802) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 117657073008698) (lf 909831590682116158) (lf 12282159251)) (node (lf 16711622839) (lf 105559156588584) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1080969471202246720) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 138002266783818) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 1026938372113596502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624713411) (lf 94565114003500) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 9150666041026793046100) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3187075) (lf 6493974572352735019030) (lf 188423)) (node (lf 88859811084653856798556166) (lf 8412490002516081475612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980237) (lf 8412670160794827784246) (lf 13758980237) (lf 13758980237)) (node (lf 1966319) (lf 1130507969201946632) (lf 1966319) (lf 1966319))) (node (node (lf 10805715085) (lf 819749699509993516) (lf 7010528451209908797478) (lf 10805715085)) (node (lf 62125695672361) (lf 9150593952646429409308) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 123152416636986) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1130496975696117792) (lf 2056315) (lf 2056315))) (node (node (lf 14564139159) (lf 954868683447631936) (lf 1071975470918910040) (lf 14564139159)) (node (lf 4094124077) (lf 1026937269984591912) (lf 4094124077) (lf 4094124077)) (node (lf 14967029918) (lf 117661435084876) (lf 14967029918) (lf 14967029918)) (node (lf 3211543) (lf 1130525565549002822) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 131950724382810) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 7896125292435443646508) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266164902) (lf 9150621006130030886998) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 909828288926007304) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 864776899690758172) (lf 8191210135125922136086) (lf 106507)) (node (lf 1333122667527872520) (lf 85767947239452) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1974497) (lf 8486511180285328752694) (lf 1974497) (lf 1974497)) (node (lf 16175145137) (lf 1130512367516958732) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161191059) (lf 11543085063) (lf 7305766428382346068006) (lf 14161191059)) (node (lf 3959873587) (lf 954857684640038952) (lf 3959873587) (lf 3959873587)) (node (lf 1777879) (lf 8412634137495366893632) (lf 1777879) (lf 1777879)) (node (lf 2105565) (lf 1130507971215212582) (lf 2105565) (lf 2105565))) (node (node (lf 972878685320413320) (lf 1008918476045942860) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12886466742) (lf 1080987063388209192) (lf 12886466742) (lf 12886466742)) (node (lf 15101272225) (lf 126457528238156) (lf 15101272225) (lf 15101272225)) (node (lf 3244321) (lf 7453115184498247565320) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 1080989264223535204) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504384708614) (lf 8265105209906579554348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257893) (lf 868442) (lf 15638257893) (lf 15638257893)) (node (lf 3473749) (lf 6125012663782550487052) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7969687071156861091852) (lf 155653)) (node (lf 53330676293649) (lf 15301959780) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503909063) (lf 11543461932) (lf 15503909063) (lf 15503909063)) (node (lf 16175145189) (lf 125359358771296) (lf 16175145189) (lf 16175145189))) (node (node (lf 1269899) (lf 85771235835932) (lf 8781370839695903424538) (lf 1269899)) (node (lf 58827831861283) (lf 7527136358968959959068) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 125356540198966) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1130531059214909452) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 8560262118987189125158) (lf 14161240211)) (node (lf 12282388627) (lf 1080958476085461032) (lf 12282388627) (lf 12282388627)) (node (lf 1777877) (lf 7896161332227578953792) (lf 1777877) (lf 1777877)) (node (lf 17249018049) (lf 1130525563401519142) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 1080976069815566412) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356260913) (lf 1080989262411497512) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181475939) (lf 131955086458956) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 7453151213295266594824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3506533) (lf 909828289194442764) (lf 1335431)) (node (lf 12953329809) (lf 16107233392) (lf 12953329809) (lf 12953329809)) (node (lf 1777801) (lf 9150666019036560490540) (lf 1777801) (lf 1777801)) (node (lf 1941613) (lf 136354743648356) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 100064886702120) (lf 909828290133966874) (lf 7527046286980976582794)) (node (lf 11068532865974057410602) (lf 8855355975473992138780) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 121510330785941) (lf 1116998268757737530) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 1130496975025029142) (lf 1728691) (lf 1728691))) (node (node (lf 1745045) (lf 1116992772206690358) (lf 972878686393663536) (lf 1745045)) (node (lf 101717107859607) (lf 116553870164008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 12885639232) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 855780694075883568) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 1080980467862077524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 8264961094718503436332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13134604257418382426180) (lf 8855446078252865290324) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211569) (lf 828747002958528520) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 828753600833699860) (lf 9463472261)) (node (lf 1876131) (lf 85769020833820) (lf 1876131) (lf 1876131)) (node (lf 13691871370) (lf 8265006136212335362102) (lf 13691871370) (lf 13691871370)) (node (lf 15906480301) (lf 138004682154094) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 126452897726504) (lf 8560036935707285307424) (lf 1302667)) (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881991) (lf 117653784674362) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 101165405478938) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 7114014727) (lf 909834889216999492) (lf 118209782145171)) (node (lf 16711688377) (lf 12885426216) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 954875277229064268) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 1130511271360757822) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 1080981567642140758) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 7822284272944942678060) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1117010363385856086) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375425) (lf 8191102041038283653128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3441021) (lf 6494019608349008805910) (lf 1368199)) (node (lf 100066766635142) (lf 94568469331996) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989323) (lf 8412679167994082541622) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 1130534357481406472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 954857688062918700) (lf 7305703377987562766374) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1035913683316555804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987498068) (lf 15301640250) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1007709) (lf 1130512368859136032) (lf 1007709) (lf 1007709))) (node (node (lf 14563844233) (lf 105560230330375) (lf 7969903271426765963326) (lf 14563844233)) (node (lf 1564735) (lf 14227767336) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 13690945612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162395) (lf 1130531063375659082) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 1035951068926492768) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 918828889097732140) (lf 15369674949) (lf 15369674949)) (node (lf 57731273498665) (lf 131955757547606) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195211) (lf 7453340364479616499720) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 6494001588452941152268) (lf 155659)) (node (lf 87046201075363972919820304) (lf 1117019160754192486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564253893) (lf 8855446056262632734764) (lf 14564253893) (lf 14564253893)) (node (lf 61030211084363) (lf 1080987063388291168) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 24740152582149) (lf 1035913685262712860) (lf 7305658335394219212826) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 12214681654) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 1130491477332590612) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 954863185621057590) (lf 909828291207708714) (lf 10182981046450943836164)) (node (lf 1499191) (lf 864791188308672552) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 954868681233039424) (lf 16711950553) (lf 16711950553)) (node (lf 1157561459784024256) (lf 101166479220778) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85231410240267290920763402) (lf 13691314252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11806208975238779502624) (lf 1080990361923141672) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15369789635) (lf 8486466160781729382484) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 6272568599774962565128) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3342697) (lf 7969849200743446724620) (lf 1597579)) (node (lf 1335331) (lf 16643981323) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 918834384642457654) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742765) (lf 131956831289446) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 105562444922920) (lf 1071957876719599642) (lf 385041)) (node (lf 11068532865974057410572) (lf 8265096193911231774748) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 990909030104334484) (lf 1008918473160097850) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958549) (lf 1130511268676403222) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 12214951990) (lf 7969849220534656024624) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 126450682773544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 8855446067257749012544) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 1130514568956166192) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477269) (lf 14228185172) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 864785690750566444) (lf 4765294659) (lf 4765294659)) (node (lf 15906676933) (lf 9150611997831264501844) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 8191047997842755108872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 8560081965106489327636) (lf 10000375941)) (node (lf 1876101) (lf 774704901707366428) (lf 1876101) (lf 1876101)) (node (lf 59928551710733) (lf 918834385582129206) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856929839) (lf 1130488177992351752) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 131950455947304) (lf 855785095008075808) (lf 1140957193)) (node (lf 7449468971) (lf 85769021243420) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 1080981565829988410) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988130267224) (lf 1130512368456482842) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416376981) (lf 131950724382778) (lf 999907981276201030) (lf 12416376981)) (node (lf 34638710399003) (lf 1026932871938015272) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913153249393756454942) (lf 8855392030659290234956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 1130525565012131902) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084556) (lf 14362435670) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1008923971389489238) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522881) (lf 7305676339897124077576) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 8560081966206000955414) (lf 1188959098322862084)) (node (lf 1035927981061849222) (lf 819740900128636956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 1008906378532306998) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792527921200) (lf 1130491476795719692) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 882806693175001126) (lf 1543675923)) (node (lf 132504104607889) (lf 10469851164) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 136347495776314) (lf 123709622509781) (lf 123709622509781)) (node (lf 892989) (lf 1130531060557086752) (lf 892989) (lf 892989))) (node (node (lf 14564139169) (lf 12886007872) (lf 14564139169) (lf 14564139169)) (node (lf 34638576148511) (lf 1080981565829988392) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321437) (lf 123158993305676) (lf 15101321437) (lf 15101321437)) (node (lf 3293467) (lf 1130531064717836382) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 1117015862219309152) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 7896161321232462676012) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 15033172058) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342667) (lf 7453376393276635529224) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 8560036924712169029644) (lf 548899)) (node (lf 106113677910173) (lf 131948912394251) (lf 106113677910173) (lf 106113677910173)) (node (lf 1908935) (lf 9150611975841031946284) (lf 1908935) (lf 1908935)) (node (lf 61030076801099) (lf 8855473108646722584676) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 1080949679992307723) (lf 828755800259641370) (lf 80999653353768227677749252)) (node (lf 11476942986) (lf 8855301932278463594524) (lf 11476942986) (lf 11476942986)) (node (lf 14430134419) (lf 954868679756480570) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 138001058529300) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 100064886997046) (lf 7453340383171314171946) (lf 14295408787)) (node (lf 34638307581975) (lf 1008906378532012072) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 8412679173491640680512) (lf 51133398212635) (lf 51133398212635)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 87421711769747) (lf 963886877818667092) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 868392) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1035953273856082082) (lf 117661971955796) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309867) (lf 7231799291609604079624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 6272586620770541846548) (lf 7158066364012550996100)) (node (lf 1400995) (lf 85765799608348) (lf 1400995) (lf 1400995)) (node (lf 58829979623499) (lf 1026920777309962294) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 16643981418) (lf 7315693645) (lf 7315693645))) (node (node (lf 647179) (lf 117656804573224) (lf 8781505947684724785178) (lf 647179)) (node (lf 15906218155) (lf 8855392004271011168284) (lf 15906218155) (lf 15906218155)) (node (lf 52232775720983) (lf 13690830906) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 1130525562327777302) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291965446) (lf 116557292929082) (lf 8781695110963702595632) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 918839882200645672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 125357211287616) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 1130534360165761072) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280084) (lf 1008923973335646294) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5570650179) (lf 1008900880973905964) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 126458065109076) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 828750301493461000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 828747003898052630) (lf 13221666949)) (node (lf 30239724216359) (lf 7895981168451274506268) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601153036) (lf 8855355989767643299894) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503521126143398363182) (lf 792708309462679560) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473609) (lf 1105960) (lf 1044936279357980704) (lf 3288473609)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 7114276922) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315055288) (lf 1130531060154433562) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563942551) (lf 1138746) (lf 1044946176573243466) (lf 14563942551)) (node (lf 94905178124558541550665754) (lf 13690830888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160269340830) (lf 8412679180088710447180) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227925) (lf 1130525565414785092) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 126453166162010) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 9150449846254446313516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394278) (lf 9150611998930776129622) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 7305703361494888349704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122437) (lf 819740903416971292) (lf 999900282413105174) (lf 1122437)) (node (lf 57727649128457) (lf 100066027552796) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079629) (lf 1080963973643976758) (lf 16175079629) (lf 16175079629)) (node (lf 16175194289) (lf 1130500272888872972) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 1080958476085461003) (lf 999900283486847014) (lf 10134659219)) (node (lf 1080969475564863632) (lf 94561892663336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136904298930391) (lf 7822338327135587500096) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056429) (lf 101166210785318) (lf 2056429) (lf 2056429))) (node (node (lf 972878685320429716) (lf 954875280517398604) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732412989545260630046) (lf 1026943867054456872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17248821471) (lf 125358016593996) (lf 17248821471) (lf 17248821471)) (node (lf 3522845) (lf 5682227753418909384712) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1035953267949748324) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 954857686116761644) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196226605860028456) (lf 15435874394) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375445) (lf 8781650052977196253192) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 8191120057635816423436) (lf 1204357)) (node (lf 12953329821) (lf 868363) (lf 12953329821) (lf 12953329821)) (node (lf 1908933) (lf 126455380754476) (lf 1908933) (lf 1908933)) (node (lf 109412288176133265261609034) (lf 1117018059967381604) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552966797) (lf 10469212171) (lf 8560054946807259938842) (lf 112711552966797)) (node (lf 59926672416811) (lf 7896125283639350624284) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400632900) (lf 1026926274868150330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 1286293) (lf 1035927979182309430) (lf 8560262121186212380714) (lf 1286293)) (node (lf 11437512784544503578662) (lf 1080963973643681832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 117660629778496) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 85772310036618) (lf 1026937272333533268) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115288670369) (lf 819749694074175532) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162520133) (lf 14227816532) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457325) (lf 8781325793804024987656) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 8781343814799604269076) (lf 4630585349)) (node (lf 12013854883) (lf 963856087935942684) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 12214288438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 138000118751274) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590002182) (lf 123154631229480) (lf 6494001599448057430048) (lf 81605370723245044590002182)) (node (lf 15906218125) (lf 8265105201110486532124) (lf 15906218125) (lf 15906218125)) (node (lf 65427317907527) (lf 1026937269984591930) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130743) (lf 1130494776270176282) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 9328869434) (lf 972881985465417790) (lf 14429642899)) (node (lf 12953526455) (lf 1008911876090232872) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 12885770304) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 138003608961118) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 1035945571099918422) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 1080958476085575724) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 131955623329876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 6494001586253917896712) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3219847) (lf 828750302432985110) (lf 319495)) (node (lf 88859811120682653817520134) (lf 8486276978811053899804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931085) (lf 8486457137089800208438) (lf 13758931085) (lf 13758931085)) (node (lf 16108085478) (lf 1130512367248523272) (lf 16108085478) (lf 16108085478))) (node (node (lf 11879456909) (lf 94567328596012) (lf 7305676356389798494246) (lf 11879456909)) (node (lf 62126769446957) (lf 123155772080156) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 1080987063388209210) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 1130500274231050272) (lf 1007723) (lf 1007723))) (node (node (lf 10805747849) (lf 963875882433953856) (lf 1044957171689521246) (lf 10805747849)) (node (lf 4094124061) (lf 1035944469373550632) (lf 4094124061) (lf 4094124061)) (node (lf 1843297) (lf 1008918473160212556) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 1130531063107223622) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 136348770959450) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 918828888023990316) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 126458199326806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 972878683709308936) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 918820095219302428) (lf 6272613645666841002010) (lf 221195)) (node (lf 1400875) (lf 1026906483658801180) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 8855446061760190873654) (lf 1843345) (lf 1843345)) (node (lf 17248952497) (lf 909804098395127820) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403111059) (lf 11543085067) (lf 7453340380972290916390) (lf 10403111059)) (node (lf 1499315) (lf 963864884028997672) (lf 1499315) (lf 1499315)) (node (lf 16711885015) (lf 8486421113790339317824) (lf 16711885015) (lf 16711885015)) (node (lf 1941725) (lf 1130511269750145062) (lf 1941725) (lf 1941725))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 12886466718) (lf 1117015860944044072) (lf 12886466718) (lf 12886466718)) (node (lf 17248821409) (lf 1080976068272013388) (lf 17248821409) (lf 17248821409)) (node (lf 3277089) (lf 8190984947447971807240) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 1117018061242564708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736550504854511622) (lf 8412679162496524402732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136905372803303) (lf 16107044954) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 8781343810401557757964) (lf 286725)) (node (lf 10625612834976808796176) (lf 126453166194790) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023044291) (lf 8412724198492798189612) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016101) (lf 8855473106447699329120) (lf 16712016101) (lf 16712016101))) (node (node (lf 1400971) (lf 1008892087766876188) (lf 6272640667264605274138) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 7822284264148849655836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 8855473083357955145782) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1130534357749841932) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 864791193341919286) (lf 828759099868315690) (lf 7748434236364146507923)) (node (lf 1466517) (lf 1116987273641295912) (lf 1466517) (lf 1466517)) (node (lf 16711885013) (lf 954868680159297600) (lf 16711885013) (lf 16711885013)) (node (lf 17248952545) (lf 1130531060959739942) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 1080976070084001868) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356260897) (lf 1117018059967332392) (lf 35738356260897) (lf 35738356260897)) (node (lf 6778806307) (lf 136353133035596) (lf 6778806307) (lf 6778806307)) (node (lf 3424553) (lf 8191020976244990836744) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597575) (lf 3539301) (lf 972878683977744396) (lf 1597575)) (node (lf 15100813457) (lf 16107044875) (lf 15100813457) (lf 15100813457)) (node (lf 1908873) (lf 131952938975276) (lf 1908873) (lf 1908873)) (node (lf 7584194667) (lf 1080990361923174502) (lf 7584194667) (lf 7584194667))) (node (node (lf 139275) (lf 9060171816) (lf 972878684917268506) (lf 139275)) (node (lf 11068532859376786292748) (lf 112160655638556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990910679573217476) (lf 12885426234) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1126035161941164210) (lf 1130500273559961622) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537312389) (lf 1116992772475125814) (lf 999900284157935664) (lf 10537312389)) (node (lf 105015642841255) (lf 117653516009512) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 8412724209487914467392) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 1130507971886301232) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477275) (lf 1080980468130512980) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027620231053472) (lf 8412535047308448284716) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13134604257418583777348) (lf 123159530176596) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3244337) (lf 7010456377123196321800) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 7453232284685629177876) (lf 10000343173)) (node (lf 1417349) (lf 1080949679992406044) (lf 1417349) (lf 1417349)) (node (lf 13624688778) (lf 8412580088802280210486) (lf 13624688778) (lf 13624688778)) (node (lf 1957999) (lf 1130480481410842632) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 126450682626059) (lf 6494019613846566944800) (lf 1302663)) (node (lf 7449485359) (lf 117658213859356) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 1008923970718318650) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 138001058578458) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7896026205551422750854) (lf 9060565050) (lf 999906881764573252) (lf 7896026205551422750854)) (node (lf 2039993) (lf 954875276826345512) (lf 2039993) (lf 2039993)) (node (lf 1008927826794610844) (lf 8265096220299510841420) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211535) (lf 1130512370872401982) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 1117010364392734806) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 7896071249239915102252) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 14362034262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 8781397851398063046664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3473789) (lf 828755799991205910) (lf 1630343)) (node (lf 126455045701766) (lf 819740897981153308) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 8486466144289054965814) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662171752) (lf 1130484879725854732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1319057) (lf 954857688331354156) (lf 7969786164642314584102) (lf 1319057)) (node (lf 91882494649641645491191824) (lf 8855473069064303984668) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1549291054346977364) (lf 126450951569466) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1007677) (lf 1130514567882424352) (lf 1007677) (lf 1007677))) (node (node (lf 14564139157) (lf 105562445267008) (lf 8560262132181328658494) (lf 14564139157)) (node (lf 35738356244535) (lf 1008923970718318632) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517664) (lf 8412724216084984234060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195163) (lf 1130534361910591562) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 123154631311456) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 8855355984270085161004) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 136353804124246) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244363) (lf 7969849198544423469064) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286731) (lf 3244383) (lf 828753600296828940) (lf 286731)) (node (lf 10625756967207516225552) (lf 15436144742) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15637995717) (lf 123156845821996) (lf 15637995717) (lf 15637995717)) (node (lf 61030211084331) (lf 15033253984) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 24740957921293) (lf 1035913685531148316) (lf 7453232287984164061210) (lf 24740957921293)) (node (lf 94569476931722) (lf 8412580074508629049372) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 131953610063926) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 1130494775867523092) (lf 679987) (lf 679987))) (node (node (lf 1243039678052057092) (lf 954863185889493046) (lf 972878685991010346) (lf 1243039678052057092)) (node (lf 34638307680295) (lf 918834384642424872) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 8855392024062220468288) (lf 2040025) (lf 2040025)) (node (lf 3162371) (lf 138001058709546) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 13690830859) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702576) (lf 1117019159478976552) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369789603) (lf 963886875604074580) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 6493929528659879837704) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7969903243938975268876) (lf 1335443)) (node (lf 2886000675) (lf 16644137080) (lf 2886000675) (lf 2886000675)) (node (lf 58829174317131) (lf 954863182198292534) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584194661) (lf 136354877866086) (lf 7584194661) (lf 7584194661))) (node (node (lf 647185) (lf 112159246352424) (lf 7453340374375221149722) (lf 647185)) (node (lf 11879686315) (lf 8412670146501176623132) (lf 11879686315) (lf 11879686315)) (node (lf 990910679573102740) (lf 1026932871938015290) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023543) (lf 1130512368188047382) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 105557411708935) (lf 8560181059691454447664) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7114014760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 123158187999296) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 1130522265537675312) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477261) (lf 14227767307) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033730115) (lf 918828887084318764) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 125358553464916) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3424567) (lf 8781343808202534502408) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3408249) (lf 855785094202769428) (lf 1155205)) (node (lf 125355869618308) (lf 7084324429206577840156) (lf 125355869618308) (lf 125355869618308)) (node (lf 51132458639373) (lf 8265060179407863906358) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856897103) (lf 1130491476527284232) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731789) (lf 131950724382760) (lf 891813892027105312) (lf 2214731789)) (node (lf 4228243495) (lf 1080949679992815644) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061571270) (lf 14362001466) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 1130514567479771162) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563860629) (lf 136348770959418) (lf 1044943977549987910) (lf 14563860629)) (node (lf 34638576115739) (lf 112157300195368) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913148743045081579550) (lf 116561923440716) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 1130531062570352702) (lf 3326223) (lf 3326223))) (node (node (lf 990878240020267148) (lf 123154631229530) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8486367059599694495788) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 8855446079352376918102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 7453250292487068925960) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 85771235426332) (lf 855785094336987158) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 8264961085922410414108) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843405) (lf 1026920777310224438) (lf 1843405) (lf 1843405)) (node (lf 16175194345) (lf 1130494775330652172) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 94565113888779) (lf 891813892429758502) (lf 1812111379)) (node (lf 105564995944592) (lf 131951865233436) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564384981) (lf 868410) (lf 14564384981) (lf 14564384981)) (node (lf 761917) (lf 1130534359092019232) (lf 761917) (lf 761917))) (node (node (lf 14564139145) (lf 12885426187) (lf 14564139145) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1117010363385823272) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212065) (lf 1026932872340865100) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375389) (lf 1130534363252768862) (lf 3375389) (lf 3375389))) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 954857685043019820) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227497) (lf 125351439925338) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391821) (lf 8191246156226359771144) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 6494019602851450667020) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 131950724382826) (lf 12953329823) (lf 12953329823)) (node (lf 1630345) (lf 125355869110316) (lf 1630345) (lf 1630345)) (node (lf 61030076801067) (lf 9150621013826612281444) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000833945388945089052676) (lf 1080949681804935196) (lf 7010528444612839030810) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 963875879145439290) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 1130507970007253012) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 1008906378532012043) (lf 8781541985277836836906) (lf 10537312403)) (node (lf 65425170161703) (lf 1026920777309929512) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 8486466149786613104704) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 1130522265135022122) (lf 3227907) (lf 3227907))) (node (node (lf 711654513434574986) (lf 116557561413716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 1117024657037197352) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1008922871206723668) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 7305586267904576503816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3506539) (lf 828747003763834900) (lf 1089541)) (node (lf 1466531) (lf 864776894657396764) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1035927976698921014) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 136355548954736) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 117657073008680) (lf 7969903251635556663322) (lf 385055)) (node (lf 11879686285) (lf 9150539909450900865052) (lf 11879686285) (lf 11879686285)) (node (lf 48934106488855) (lf 963886874261880890) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1130531059885998102) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 116557561364538) (lf 882809992917844030) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 954868679756480552) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1035933474525855808) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 138001461477438) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 1008923973604081750) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6644392003) (lf 1026915279751823404) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 1080980466318524500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 7969714090555602108424) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3506553) (lf 7010456384819777716246) (lf 1613957)) (node (lf 56628540153895) (lf 774704903854850076) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 112162400469046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108085478) (lf 1130500272620437512) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288604689) (lf 327691) (lf 1071957877122252832) (lf 3288604689)) (node (lf 35737416622121) (lf 1008892085552283676) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 737338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531562716496056) (lf 1130534358689366042) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416376969) (lf 918839886428602432) (lf 999917876880851032) (lf 12416376969)) (node (lf 94905178115550791936065562) (lf 963886874261880872) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034212510) (lf 963882477557563468) (lf 15034212510) (lf 15034212510)) (node (lf 3277077) (lf 1130534361507938372) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 7114276871) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565911115702276) (lf 105564659515436) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8781695141208057757862) (lf 125358687682646) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 855785093397463048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187977) (lf 85770967138332) (lf 1044936278686892054) (lf 1187977)) (node (lf 1333122667527872550) (lf 864776894657544220) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 15101173905) (lf 12214550582) (lf 15101173905) (lf 15101173905)) (node (lf 16175177961) (lf 138001058463756) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 1080958477897957420) (lf 1044936279760633894) (lf 10403094675)) (node (lf 131954281685136) (lf 864785690750451752) (lf 131954281685136) (lf 131954281685136)) (node (lf 15101272279) (lf 918839883140268096) (lf 15101272279) (lf 15101272279)) (node (lf 2056413) (lf 101166210834470) (lf 2056413) (lf 2056413))) (node (node (lf 972878684649324680) (lf 112159246467148) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 1035951066443415592) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321377) (lf 1035940071595622476) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 6124949611188743929864) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 125353654567012) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 8855392013067104190508) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404901) (lf 131948912394330) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391829) (lf 7010429357724455305228) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 828759097855049740) (lf 1597573)) (node (lf 15100813469) (lf 1138794) (lf 15100813469) (lf 15100813469)) (node (lf 1613961) (lf 1080958476085968940) (lf 1613961) (lf 1613961)) (node (lf 109412288176133265261609002) (lf 15301689444) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 828759098794573850) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 8265060165114212745244) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632852) (lf 1035933474257109050) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056371) (lf 1130488178931875862) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 100064887128118) (lf 855785096081817648) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 1116992771199516712) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 1008911876090445888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 101166881873968) (lf 3293443) (lf 3293443))) (node (node (lf 86871821664394) (lf 1035944471588290644) (lf 86871821664394) (lf 86871821664394)) (node (lf 141300197695649) (lf 7084369473998944649260) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930430971973) (lf 8412724220483030745172) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506477) (lf 6125012661583527231496) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 7010483405318030360596) (lf 1409392645)) (node (lf 15235080355) (lf 1008892084880736284) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 7527136373262611120182) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177901) (lf 138001460928574) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 125353386082344) (lf 828753601639006240) (lf 1187979)) (node (lf 1062946280693907596) (lf 8412679153700431380508) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 116555346772026) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 765696606900404250) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282224791) (lf 123154631229498) (lf 999903583229689918) (lf 12282224791)) (node (lf 136902151184567) (lf 105560230330408) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 9150666030031676768320) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 127555697860712) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1035945568885194763) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 1116987273641410604) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 136353669906516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277119) (lf 828753600028393480) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3375485) (lf 6494001593950499291158) (lf 581639)) (node (lf 88859811120685952419553286) (lf 774704904928591900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480269) (lf 8855392018564662329398) (lf 15906480269) (lf 15906480269)) (node (lf 1958118) (lf 1130514566271811592) (lf 1958118) (lf 1958118))) (node (node (lf 1187981) (lf 864785690750451719) (lf 8560054953404329705510) (lf 1187981)) (node (lf 35737416572945) (lf 1026906484061798428) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882133) (lf 15033172026) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 138001058627616) (lf 1007707) (lf 1007707))) (node (node (lf 12416458901) (lf 105562445135936) (lf 1071978769453793374) (lf 12416458901)) (node (lf 4362575917) (lf 116555346772008) (lf 4362575917) (lf 4362575917)) (node (lf 53332690051105) (lf 1026932871938129996) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277079) (lf 1130534361642156102) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 1106010) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 8265060173910305767468) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1080981565830152278) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 999900281473581064) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 954848891969896476) (lf 828750302701420570) (lf 352267)) (node (lf 58827831877675) (lf 85769020981276) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974417) (lf 123157516910646) (lf 1974417) (lf 1974417)) (node (lf 9445818464107210014896) (lf 909804098797781004) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 11543863340) (lf 7969849215037097885734) (lf 12013723795)) (node (lf 1466531) (lf 1008900880973791272) (lf 1466531) (lf 1466531)) (node (lf 15101272277) (lf 918839884214009920) (lf 15101272277) (lf 15101272277)) (node (lf 140754267504860) (lf 1130512369261789222) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 32437673631771) (lf 1026932874555457612) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550622) (lf 15033172008) (lf 105565935550622) (lf 105565935550622)) (node (lf 9445746397716005191840) (lf 1117004865827848268) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 8559919828922833928200) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8855401020266358947884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145191) (lf 16643981402) (lf 16175145191) (lf 16175145191)) (node (lf 3178841) (lf 828747003226963980) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7010483400919983849484) (lf 548869)) (node (lf 10625756950164884652048) (lf 1080990363735162982) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035945575395639430) (lf 8486511174787770613804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081641) (lf 9150621011627589025888) (lf 16712081641) (lf 16712081641))) (node (node (lf 1663115) (lf 1026906486007955484) (lf 828753601236353050) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 126456051843126) (lf 5704933395) (lf 5704933395)) (node (lf 1007715) (lf 1130485979774369812) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 918834384642424843) (lf 7010555475006696325162) (lf 1220629)) (node (lf 1515669) (lf 11543085096) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 8265096213702441074752) (lf 16711950553) (lf 16711950553)) (node (lf 17248952513) (lf 1130534359494672422) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738740763) (lf 1117004866834595916) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 15301640232) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 963886874530332756) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 8559955857719852957704) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1044936278015803404) (lf 1204363)) (node (lf 15101075617) (lf 16107266160) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874094915720) (lf 136350985551916) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315742821) (lf 15435907174) (lf 7315742821) (lf 7315742821))) (node (node (lf 139271) (lf 3892641803) (lf 999900282681540634) (lf 139271)) (node (lf 90673421238059478307651596) (lf 7896161312436369653788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990910679573217428) (lf 954875276826345530) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991349) (lf 138001058545686) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 12214919222) (lf 1044936280431722544) (lf 117108525670533)) (node (lf 105015642742935) (lf 6040272936) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 8486511185782886891584) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1130511270421233712) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 8855256905078282829868) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906709733) (lf 1026937270387376212) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 7305604282303086018568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3506547) (lf 8560036929110215540756) (lf 1122437)) (node (lf 1876141) (lf 10469310492) (lf 1876141) (lf 1876141)) (node (lf 1679437) (lf 105565330604086) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1130484879457419272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86871083401350) (lf 126453166161960) (lf 828755800662294560) (lf 86871083401350)) (node (lf 3154468903) (lf 1008892084881145884) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 1026938369496236090) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264583272) (lf 1130507970409906202) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805764245) (lf 9329000506) (lf 1044942878038360132) (lf 10805764245)) (node (lf 16711688377) (lf 963882476215304232) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8412670172889455689804) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1130514569895690302) (lf 3244303) (lf 3244303))) (node (node (lf 720662262378037388) (lf 14362402902) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 864785692495446060) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8412724221582542372950) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 6494019600652427411464) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3506557) (lf 828759098526138390) (lf 1122313)) (node (lf 1035927981061849222) (lf 7084369465202851627036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 8855401025763917086774) (lf 6375989319) (lf 6375989319)) (node (lf 13577312605488510992432) (lf 1130485979237498892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1450129) (lf 94567328858156) (lf 8781442903887011250214) (lf 1450129)) (node (lf 91882494649641645491159056) (lf 126454307012636) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1549304248486510676) (lf 15435874362) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 958525) (lf 1130522264463933472) (lf 958525) (lf 958525))) (node (node (lf 12416458889) (lf 1080969473014235200) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244527) (lf 1026938369496236072) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457348640) (lf 1008918473831350348) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244315) (lf 1130525566756962392) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 1080987063388209163) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 9150503889449974857772) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243881) (lf 1026943867054456922) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260747) (lf 8191210127429340741640) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7010510422517748121612) (lf 286739)) (node (lf 10625756967207516209168) (lf 15435874315) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13356277897) (lf 1026915280154820652) (lf 13356277897) (lf 13356277897)) (node (lf 59930565173291) (lf 131956428636256) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 42334217707533) (lf 85771235967004) (lf 8560036932408750424090) (lf 42334217707533)) (node (lf 11544125578) (lf 8486367050803601473564) (lf 11544125578) (lf 11544125578)) (node (lf 14295916691) (lf 136351656640566) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 1130496974890811412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1243039678521843716) (lf 963870384875814966) (lf 999900283755282474) (lf 1243039678521843716)) (node (lf 34638307680279) (lf 954863182198259752) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189259) (lf 116561118134336) (lf 52233044189259) (lf 52233044189259)) (node (lf 3187075) (lf 1130507971483648042) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 13691347020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047702560) (lf 15435874344) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15504007363) (lf 8855401042256591503444) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 828744803935240200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3391851) (lf 8191264172823892541452) (lf 1597587)) (node (lf 6644097059) (lf 774704900767809564) (lf 6644097059) (lf 6644097059)) (node (lf 50032947060803) (lf 100061598400566) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 1117024657037197418) (lf 7584194637) (lf 7584194637))) (node (node (lf 253963) (lf 112159514787880) (lf 7969849208440028119066) (lf 253963)) (node (lf 97318390292621) (lf 8486457122796149047324) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 1035940071326974010) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1130514567211335702) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 105562444922938) (lf 8781541988576371720240) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 131948912001064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1026926275271098432) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521677) (lf 14228217940) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 954857684640153644) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8855473099850629562452) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 6125039683181291503624) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 972878684514615316) (lf 13221601413)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 8412634131997808754742) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076833871) (lf 1130494775062216712) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 136348502523944) (lf 972878685319921696) (lf 3288473613)) (node (lf 7449468967) (lf 10469720092) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 123151745499194) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 1130522264061280282) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805764233) (lf 1105978) (lf 1071965575314260038) (lf 10805764233)) (node (lf 34638576050203) (lf 1080976068271767592) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 963882476483821644) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178773) (lf 1130534361105285182) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489035404) (lf 125353386082394) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868503918561476612) (lf 864785693569187884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805189808295) (lf 123159664394326) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 8191120055436793167880) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972292462395396) (lf 774704907143184412) (lf 891813891356016662) (lf 1188972292462395396)) (node (lf 57727649128487) (lf 8412535038512355262492) (lf 57727649128487) (lf 57727649128487)) (node (lf 1974477) (lf 1035927976699183158) (lf 1974477) (lf 1974477)) (node (lf 132507192074417) (lf 765688910721662988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 94567328989228) (lf 909828290939273254) (lf 1812127763)) (node (lf 131954281685164) (lf 136349911810076) (lf 131954281685164) (lf 131954281685164)) (node (lf 136903762043093) (lf 16107044922) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020074998952721350716) (lf 1130496976098770982) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 828750302433935496) (lf 12886040640) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11732417495893935505438) (lf 14362001448) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321433) (lf 8855464088253328293964) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 1130534363923857512) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 15033171979) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 15301640282) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457357) (lf 8781541966586139164680) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 828755799320117260) (lf 1106053)) (node (lf 15100813471) (lf 136348770959466) (lf 15100813471) (lf 15100813471)) (node (lf 15637995657) (lf 1035922479409578028) (lf 15637995657) (lf 15637995657)) (node (lf 61030076604459) (lf 126459138850916) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1116978478823964700) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 105563585773596) (lf 33538393350187) (lf 33538393350187)) (node (lf 51133264076869) (lf 105559156588602) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 1130514567077117972) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 1008906381418037302) (lf 7969903260431649685546) (lf 117108525670547)) (node (lf 65425170161687) (lf 1035927976698888232) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 963875880487796800) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 1008922873824018516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389089) (lf 16107044904) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430972003) (lf 116555346821204) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391789) (lf 7453160220494521352200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7010456383720266088468) (lf 872488965)) (node (lf 1859747) (lf 918820090991149084) (lf 1859747) (lf 1859747)) (node (lf 58829979607107) (lf 100062672142390) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315497005) (lf 137999045009434) (lf 7315497005) (lf 7315497005))) (node (node (lf 647199) (lf 9060433960) (lf 8560262112390119358490) (lf 647199)) (node (lf 15906250925) (lf 116558702215196) (lf 15906250925) (lf 15906250925)) (node (lf 52232641470535) (lf 116554273030202) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1130534358420930582) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 117656804573242) (lf 891817192172601406) (lf 10671546515)) (node (lf 1515703) (lf 963875879145439272) (lf 1515703) (lf 1515703)) (node (lf 6241755165) (lf 126456722931776) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 138001998348358) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663780156267462668) (lf 1026938371845161046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13356277955) (lf 1035922479140782124) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 14227947604) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506491) (lf 8560009900915381501960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3539321) (lf 8191048005539336503318) (lf 73735)) (node (lf 88858040197222780681601030) (lf 8264916049926136627228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 954863182601158710) (lf 13758980293) (lf 13758980293)) (node (lf 16108085478) (lf 138001058430984) (lf 16108085478) (lf 16108085478))) (node (node (lf 9731940489) (lf 1138728) (lf 828755801064947750) (lf 9731940489)) (node (lf 35737416605737) (lf 8855446047466539712540) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 1026943867054456890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058409375531192) (lf 1130494776672829472) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14563860617) (lf 954868683179196480) (lf 1044953873154637912) (lf 14563860617)) (node (lf 4362575931) (lf 1008922871206674472) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340830) (lf 8855401037858544992332) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162391) (lf 1130514570432561222) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 9329000538) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 7822338316140471222316) (lf 14295802051) (lf 14295802051)) (node (lf 9076843046387410583718) (lf 8855473100950141190230) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211591) (lf 891813890416492552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 85771235573788) (lf 1071957876451164182) (lf 1138699)) (node (lf 1333122667058085896) (lf 918820090991296540) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16174915729) (lf 8412724203990356328502) (lf 16174915729) (lf 16174915729)) (node (lf 16175177905) (lf 1130507969470382092) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 1071957877524906022) (lf 12013707411)) (node (lf 1080969475564863632) (lf 918828887084204072) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885015) (lf 8265060184905422045248) (lf 16711885015) (lf 16711885015)) (node (lf 2105581) (lf 138001058676774) (lf 2105581) (lf 2105581))) (node (node (lf 972878685320429704) (lf 112159514902604) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105565935550622) (lf 123152416636968) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101304993) (lf 8855473095452583051340) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 6493884492663606050824) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 1080989263955099748) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 116559775957036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835916005) (lf 136347495776346) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424597) (lf 7453160222693544607756) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 8560081960708442816524) (lf 1138823)) (node (lf 106113677893777) (lf 1117024658043895920) (lf 106113677893777) (lf 106113677893777)) (node (lf 15637979273) (lf 1116987273641803820) (lf 15637979273) (lf 15637979273)) (node (lf 109412288176133265261412394) (lf 9150666049822886068324) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7526974222789667537028) (lf 94567060045864) (lf 855785094605422618) (lf 7526974222789667537028)) (node (lf 59926403964941) (lf 8412634117704157593628) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726246480931749908) (lf 105560230330426) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 1130491477466808342) (lf 1859795) (lf 1859795))) (node (node (lf 1220741) (lf 1080963973643681803) (lf 882806693846089776) (lf 1220741)) (node (lf 105015777091751) (lf 12214255656) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 1026926274868363328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 101166881923120) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 116557293109332) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 7527091331768779194412) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280644) (lf 8486511196778003169364) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 6272586614173472079880) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 6272640663966070390804) (lf 4630618117)) (node (lf 1417379) (lf 1026906483658653724) (lf 1417379) (lf 1417379)) (node (lf 99740291233317385788735498) (lf 7822284278442500816950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 138002266234954) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 125351036780555) (lf 7453232291282698944544) (lf 1187975)) (node (lf 3288719403) (lf 8486466129995403804700) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907479) (lf 1080980466318344250) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781943) (lf 1130496975293464602) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429708439) (lf 125353654517818) (lf 1044939579503476798) (lf 14429708439)) (node (lf 16711622839) (lf 1080969471201902632) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 131954281152576) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 138004280049768) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 117657073172566) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 11543199788) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 1026938369496268886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309887) (lf 7305658325498614562824) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3391869) (lf 828753600967917590) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 8855211860285916020764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 116560447045686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 1130525561388253192) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 864785690750451723) (lf 8781415882289246978086) (lf 11879456905)) (node (lf 62126769446953) (lf 8855464061865049227292) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 125351439925306) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 1130507970812559392) (lf 1007675) (lf 1007675))) (node (node (lf 14563942549) (lf 1008911878976176192) (lf 1071984267011932264) (lf 14563942549)) (node (lf 4362575901) (lf 1080980466318344232) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018337) (lf 112157300310092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 1130522267282505802) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 737291) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 8412634126500250615852) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243941) (lf 14362165334) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 1044936277747367944) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 954848892238331932) (lf 7010483408616565243930) (lf 614411)) (node (lf 32438747488291) (lf 1116978477548388380) (lf 32438747488291) (lf 32438747488291)) (node (lf 131956429389968) (lf 1026920777712959542) (lf 131956429389968) (lf 131956429389968)) (node (lf 1007735) (lf 1130514566540247052) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 100059450884103) (lf 8560145025396877279270) (lf 14161207443)) (node (lf 1466515) (lf 1035922479140667432) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 9150503900445091135552) (lf 15101272277) (lf 15101272277)) (node (lf 17249018097) (lf 1130514568285077542) (lf 17249018097) (lf 17249018097))) (node (node (lf 50029859676187) (lf 1035940073541779532) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819284126) (lf 1035953265466703912) (lf 12819284126) (lf 12819284126)) (node (lf 1859683) (lf 13691076684) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 6124985639985762959368) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 15301927012) (lf 35736342732817) (lf 35736342732817)) (node (lf 14430036163) (lf 117659287601196) (lf 14430036163) (lf 14430036163)) (node (lf 16712016103) (lf 1026943867457142880) (lf 16712016103) (lf 16712016103)) (node (lf 3277145) (lf 7010456379322219577356) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p38917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c476551918d1e1bbc8c88842a4371684347921b10354b0e026809ca58301fc961805b03ea4a5478b81df258202ec904874707021c5c1bc877f06160972961c0d501a63b640a78e50a58307d494a8f1703be01fc02d920b052a4b0405d80c901a6033c7288e7125734ae495d52c180b61d1c38b877f04ba0c2c1bf5275a4ea1dfa95fc05b25454af60e981a3017602543a188590e714aee040804301394ae637a814f256f05240e452b58dea010c02281cca56711942348f568e431f7c05d87210e991c7e3be87830e1e1c7c39687dd0f154ac638b92af8e8e02ea956c0bb0e861d1c38787170e5a1f643c5c78b00d94aae42487d8a553016c02e8efca54f08ac14952a59dd2484479d52a3845a096290cc08124314a86378869d0d220cbc1d38378a53f3ca494ec3af253712f41fe52998f5e00b41495297a48e3b6a94ac4cb0ab14a4e232846925233cac8d88f28a4bf185c1d78519087d002603e8299019e002292ed1b11eb147ae8f59241051a497492f8f0ca51f1d6c097528188d6467478b527f81d203bc9148ebea4bf487492e86f100fa49fc94083a706f20dec185832703a207e40f8925ea51b3b2c8d88ecca51703bc38d5281a4fe48748f5925d248207ac9408e74a5132e4413e8b2ea50f01a4001812ea4df49bc05d528180c60a64940928581ca031a941c4bd1e6d4a0604388ef0c2e3ce293fd25d1e4149e604380c6a4bb018c18f91f2a3d7018c118925d243a1bc48f581d103f207d40f881eb074e0de41859278a4fb49dc05d471b8e3602ea93dc8490eb549e6040925924ce3c8492fc2c51d4e3b74762805901de0354097925f24ef1d6c93ac8490e8d1c6e38d8748a4e349c472b51eba3d60204939c063018d49c61398f3ea4df1d2c172871f0f4d49b69358ed103c63a72935c1db03be3aca3c5c00707ed002616282e124121e84004805900ba1c3c7518ead0f1646c414392698c2e3aba933c07b00fa3afa932c8590ead48ae02c922aa4c701a4901c0bb24061cb2930c4bd0269497e7538f3b00b211ac05d525d863e098a3b4c8370ed147ae37880c101b247aa92dc27d1661496611c8292a4af16bc1fe525587020812929d23b0ee949461ca924f863e0de2922c30b0702491238dc71b0eba04ba926c2c100b602ec904874707021c5c1bc877f0616095a925c38106160de2909d20923fa484a924c1db025d491e0de9230a48b0b848d68256a487216c3b252418de60af491fc085247b08cc149523b90b21f5291cc85b0e8948de0f5839906f51c4e07780590e2548d606a9233840a02ec9018774a463020c0cc5201a402068c0408e84a3f31a74348806100c60cbc8fc522f81820bb2916c1eb072e0dea915c0ef01761c4e3a187450e8e1c3c38987170eea1d943ad8207031a1524098522983e21eba913c75d106e1e02912c12f00d2488e3ab88590e5948861a08378a43f216c3a8521da43a0d047a0521d86f20cdc7a0521b90d6210a90cc4590885485e38f8782905f218441752158f0602ec38f874aa42746747b6521186420e5c1bc520f8e2e1d4c084520b8106482a906c22d04ad482e07d819ca4130b84903c0bb240b1e84901c8590e8548060cf81a103463a6c74291ff809602728fec46708c647ee7ae91b11ec947e6062837ea3ef03041bf51f580c647ce1188262a3e30ce436851ef80c647b61188264907f199c392c725107d47ae1d3837a8f5f020c0ce472987be14fc252423d8e521eba11dc23b047a1a928f4c5ff0d9d1c9e3938854a3cf1f0c1c751e582820cba8f1c11b02e147068e087b0a3c30bec18451d38dde159c8e9885ea3bf1aec381833d0da546fe37f91bea3bb1bb41c751db8282134a8e6c23500651cae39587c289df122c27791cca3b3122c8e751d7871e0c743e187a990d61ea28eac3450611474e4308812a3a3122c27891cf8a82473608e84a6a3970d0409183088d931a9c36451c98d7213ec381880186861b4a3fbc8510fed1db6400886b0ed9471e07283a6a38b0c24028824c8f6f202440c87b6a38721ac40051c190d6212a8dfc5fb0d9d46f630386ce8e471c8c3d6831c85d70bac06351bb8d8a46e62b191b7909e214440a51b58b5a1bec252428d810a08cc14651b3877e11028d8c087077e11128d7c7010dad46b63be88590f4146ae3ed91a9906e1d7211bc6ef103e21444314235846a08dc35251a78d7215428d2c1ed0aa5468e38186d6a3431adc36a4cc9817e03141144577822208fc0194441810e110226ac69109a23322267c4d50d2a133a2b9c57b0aee1bf22b5c5730ad61bf28cfce5d0a32397a8cdc0870772466a8cec1ed0aea15528cdc45708814666377838d10be21843e251978496090c01951958a861bf28c9c51d0dde20048c8c86b10b9187e36e86290866187a8c7c6a70d8e16848c6c84d103b218440e518b85464626377879b108221928c3c643230b14ec37e51838d461a540f781f10659460636e8529086614828bfc47b018d45f6380833f22f7142c36941978206065a6e6c69f0d2a098c2eb4d8f9b1e368c26e8dcc9b1f137c2708d8ea2f31a9c35986c8a2ef0d7c1b08bd095272a4c1ae8a5ea2eb12342478032a2e718ac5c851718c92192c05d516f8c620b6c335516d8dbe0be41b2835706a145ae29286dd0a92122428e516985b618c4151516784aa09d2362c6a70d89) (ReplayFast.packedGroup 6 0xbc07480f5088a00547438eaf086206a404a5255a41607cc75993ab03e23aa416681e71d3e03440e88057275a02ec3a188590eea4c6492a935ea75b01f403c8ea32722399a9d5c46308ce3abc8d88eaca74f079c0f880c300ae0c4c98d8edf01a201a4396872f10b2216c3a187570e764e9c05882c1058e3c94787932327220a4c14a8e77005a024c9d4c19f03354e9e0f881e71dbe03440f98f4b03a2015c9d38e9501d604c425e8f4523623d1c03f846301754e9e0f881e71dbe03440f98f4b03a2030c02b931901ea39dc0cd8079033e02ec231846725ea3d1a99bcf2506263a9292ac19f03ce482c0e88e9f24aa4cda9d1c2c7045a01f43a487810176097c2d7864f0cba4e8a9d2c0c901a2032c75c8e6907360ad433c82f6a74747f47b653a181de076c03e834f06264e7e0c59375273b49ec3b3539ba662327a91cc015017648e4388479390221e4a9ccd23f1e111efe11683710f761efc42488110efe1d2c12f80bb0b5e11ac32e91fca72f3b541a78f1aa72b111479547d390921f4a9c9c74d07f61f7e3e087dea7230204157828ea71f4bb4783938d8cde19629c5c74501754c7606880cb1dae4c74736538981da03ac75d920b1d414c0e981812f010603a40cd53879e120d3c7925385810a49629c1d33507254e060cf81a31ceb4d7c73a537f810a0a4a9bec34f03154de602b80cb26f14dee06880cb1db64d7c7355379812601ac9bbd2cf0e794dd6077812ea6e70d3c14253718a4a12242a4851ea6df1524701536d83e20dea9b5c2750f0e214a9abd3570175066604186f505da030406d81990f5e03d40e7536986ba0b5c1c9530ba6c2020c3d8869d2616079c0cc81bb066e0c22985c7b126c2019c19b920b0d3a1a440b7930b06591ece43087b2a6cf015c06881d5040a04bc93d8778a6cb20443a0536381b60ad417653618f620cdc762535f81024d7a574c6f50392285c5748e6526bf036c15a92c2a68348dc7605335909e1f1a3d8c7b126821bc4998932f06c607f499a535d8d8e4d6e377884d10c2217a9aad27b02611e1e4208786a6831ec450c8c8b26823ae49058e9f062647cc76b53418f622874998932f26824d529acc01b0086073c0cd5357906e1d229aac7b126624cbc1a08ec4a6a71bc40ad816107454d46378934f8296051c1d1534d8ce619629a5c40309ad1c9e39387faa69346dc2b253378dea03040f3933705d94d161ca83788f631ec467653138d3a4c4a99bc2b5039d200e1cb8ef08f87218440147b18f6234ec1a0869d266e3cd23d8cb930db20e041ab83791c7a3cd464582f906a61ec43da886b10a21f0c42587ad268a0d14719534785be0e329a2c6b30d8e0c6c137838ca68749ec3c751e78f6221ac8f3534183ce086c0cc484f90a2213a99fcec724163aa299ec10706114cee9058ec48feb21843fa533982360c2299bc30926163b1299ac34107454cce1498f0ea6630e049948ceca65f4ca464f532d80b6483412b92a71d7d4cae1ca8ec4a653322c1b28d3a8e570e3439587b0a64f4b647a353259e8e11947a7532381060a3a990c1f106fd4c7e01d806ca63b079c923520b83de482a98cc08326314c6e0418037007239dc74a931981ea06fc0cd531788b6028298ac66d0cb11d463a8885b0e5d4a0e9418b06a6274c2c18453119d7e185c766528385a64a0c8f592211dee09b41378e57084a3cfa941d22105a61a7434886f126220dfc1bd83a725060cbc5838ef704da053c72b519fa33e392a941d31106f60dfc91083270cba1bc416983a70d221a6c2e6919d09ae3a9c79d928317fd4c46910828d05a61bc40e881f103ea07e40f5865d24ce0e9c95085cd06f20c2c5ea8f371e762c1c23382d505ba3a9c76284bd01de4b92987c2bf05823bba930c0591e2e3c4493f81e324c14c3602c80711ca14bae233846325d54c2e07a9228a3ff030406191fe9ccb4c2c9868e65034239a2986c1a903463a22985ce8b1d72069c7355309868e0cfc1bc5307860e391a982cee503aa3aba97fd2ff06fd4b4e9698e9d03a63a7a981c12f01de03ac7445301817648e43c65221866e488297fc33506f54bf623492d9082a4aca97dd2d9006e01a297ccf1323623c42926c22d249a496c5c952f7810a0a3c14982950456493297ac44325b2111c01b8094a5e708b42dd825ea5e321243bf52ef81a6033c72252e983ea0c841bf52e38ef24b3e4248730a423016c13692ce872f487416291eb25da1c3c38b839703ea482c19092111d760de476b838103a605540a58e4f1d1a015c0d09232872f47ac38b870f1d420e5c0ea81e325d23b5a38bc07700f601f475d8eef03e24a62387c0d525c63b5a1cbd1eb1d424b6c02c921d25da0b1405d87430e8e1c3c38b87750eb648fc77792ef1dae0e5c1bc830b025d4bbe96d8059025e04c418584af06f20e04106855b0aa23c0c25e85491dfa37e48d886171dfd4bb6232846925d73bfc8d88efca5d3467478152e7843a1552972c059017649dc09a52e381a6059c72752db81d203bc96d52e1895e12f42ac8f02a5bf21ac3d852dd8b6616ec7ad52dba4523aea96cc0872362110c22c8e78a5af16c471252d581aa034c72652d383aa076c75c52d189663702967c03900d14b3634e869103d648b4197837ea5973bfc2dd8f56a593216c39d5207a40e0b8a963c30b24194b1675d8ecd0b76)) (q (ReplayFast.packedGroup 6 0xe1c63a8ef127824e4441b8e6d0e7e024a9c4d3e1263a08149b3877b271220dc746873f2632024c736419981864e149f6928f0332118c235846723fa197432c93d58b9a4f167ab93a788de110a947c07d00f201fc738927da4323c4a0ccd38527ce4a6c0f381f103a2015c0cc8f0f1db203449d380bb0e8e49f44248003251d4e9e9c282d105863c6c98dd34d1e1149f694d81e7270a3b6406881f11e1e4fb49f381d10182030c02b87430e8e216442487390eea1d6c09793a701d20e041c3819b1e12067c17693ef052a024a0ccd3c527ce4a6c0f881d100ae0664001931b025e0b2493e4199a78a4fb49f3929b03e2074406280c300ae06640cd802d005e03a4222812f0eba20dc3a487db01760b2416582651e8e3d3c2d785cd253a3d129e2c1e700ce034496a80cb27aa3b6a0ccc1e700ce06649e281f103324fd40cf93ed27ce05ec98581d100ae02ec3a493ef106e4de43de829904fa0dcc79253f585920afc7924199a7da07c40e8805703324f549f780bb05920b2c9f9d34d1e9d4fbe9f3929b03ce07c490581d100ae1a7434887470e92212441b875b025e03ac9f793c118ea4fc619b832ca7df39ac98c8e8aa7ab05ec98581e701a239ac90c93d51dc906660cf81e703e21bd43788089039e4de414a8199060e0e8a9f6d38527ce4a6c0f381f303e2074406080c300ae3d2c7748f1701a201f416493ed01761d0c3a3885910921ce43ba875b274e04bc1c0838701d2000c0758f2f03363a64176819f26320a540498e80a7db4e140f98f1700fa030c9f58f61236211147ac802f077211a40cd8f531eda067c01d92190cb23a04339937905323cba9f3c43103e60c2c9f392551e054fae23084651eb23db49f4c5cd0cb94f9e21880c3275e4f6c9f2d23d1ddd4f6e21893e125d64a6c0f88ef9263a05ec98581d100ae01f416480bb0e861d1c42c88490e5a1f649ed8eff0c2e3c1c32e86590b5e4a7477e85c11e0a01a413993e38ce63bc29f0c037007239b498c8e8ca7bf015c9eec03b00d54f6e21892eb2536030c02b91b1088a3bf49ecc3a9097a0fd29ebc2d11e354f5630b93d3a69a3bb29e8d3850de21bcc32f867d0b9a3c447948ee31e8a0b240699257870e0b9a135c0c501863d1c8d884451e8a00c41d484bd24ae09aa9e7c4bd19994ebe1859254a5374ebc185929aa79b16bc1fb53b38b5e09923c5c0570cba17342d7878b1d594ebe90581f31d664eac0f88ea908623a849c28ea30592079c74f80d103a2015c03e80bb0e9220dc3de93af1d4a0e1c1b853afa41607cc75993ab03e23aa42188ea1270a3a8c16481e71d3e03440e8805700fa02ec3a5881110721d2441b87bd018a08c413285af27620744060865306e2197c9d6c38105e94ea62e1865ca537482c2188ea124ab03148f9443182f64c2c0f381f303e2482c0e880c300ae1a74348824f06664a6c9d48e9f1d523acc06882cd27564ebc9d692550176399c3a18745006e216442d87390e2248fc751822d0862066c0cf809304fa30ea953c0c3241a095c9538ea2a75f482c0f893a91d520b340f38e9f01a24a6c34e8691049e0ccc0bd930b00ae1bc41d28ea504da0e1c48193b2a753079c03393a9275e4f1606892d51db54ebe9d4929b241607c434e8691049e0ccc0bd930b03ce07cc0e88057278a09b47978edb27324ebc9d153c5a53607449e282cd24494f2e061920d04ae4a1e9538ed8a44b015c94388110f06095c007800524494a1e02b87350ebe4a1a9e4c46b23f94ea69d4929b241607c434e8691049e0ccc58f5275a4ea09729e2d29b241607c434e8691049e0ccc0f381f300ae4c6c76f8f4b01a201a439993af906e4f0463a53a983e209c49d493af276f4edc7a653af81824ea417a81e704e24eec94d920b03e21a74348824f066605ec98581f303a2015c9d793a3106e31d49e281e703e64f1c9e08f6d0cde3daa9e3ceeb0cde3bb29e2c05703ce09c49dd817b261607440f9929b01824ea417a93af274620dc116807d0c2e4f1433c8f6aa78b0b3494d920b03e21a74348824f0666079c0e8805708d602ec63a874710921dfc12f85bb27824f0e77291b11dc54f063bd875d03a2030c02b812f026603a42a4819b033e081a9d7d23f0cf23c629d4c1e704e24eec94d805707024ea416693af03e648fc78b8f190cf248fc0e880c105e2196415a8f1b1ce211ac03c93bf81760dc43a488370f794ef691f8ed8a777030406880cb1dd639ac15a93b98cf20bc29d7c2cd253605ec98581f303a2015c9d188370f7a0dc29d3c1d10186015c9d353a9a53605ec98581e703e607c40e880c300ae3b7c068923f1e1e4e8c41b875d0ef64e9e097820501d24ea294dc17b2616079c0f981f103a2030c02b93af06264e9c76f8f4b04da09c4129825501a23c947a6923f1e1e01f433c86591e9e11ac30b80bb1e8e1d1c8d8844510923d141d487d925354ede06093b58cf20bd29d7c17b2616079c0f8920b00ae1bc474f8ea901a20b349d783a5266e09b41c3896d2767482c0f38e9f03e23aa41c381f31d664eac0e89209052a4c8c751827d19494ec69a68eb6a75f482c92a8e67006e07cc75993ab03e23aa416681e71d3e03440e88057275a02ec3a2885b0e221d0c42c87750e5a1ce40bd930b0182030c03482510862066c0cf820501260e0414a82ec8863482c0f38e9f0186) (q (ReplayFast.packedGroup 6 0x3b04798807b01764a4c98a8f329ceb07440688205041a1bc412d830b06f207f438983a703f2066473a826d1d823cbc0d0855f1d2205947964e7583a20344102819f041a1bc412d830b06f207f438983a703f2066406080c300ae3a3407781a31cea04c43d28c7110923a04398804d013e01a401d845b1ea53a367688c71026203ac1838e889ceb067c0fc81d101de06840d1813118e23cbc7408e9905820b8414a91fe98e315245b8471384b60c2c0fc93451e760664762807b01a207440618057247e4e0478682050e260b1c3bd80bb106e118c233873f25ea3ce212dc1f901a206640e88057263a31c49858ec1247e3afc9d188370ef63b141028395033e096a638c1d1263a034402b807b01de4dd49b3875d033e068c41b825b0e921e0494d83951ce910c616a819903a210c4746931d18e23b1c79280ef26ce067c639c1a326be39da638c1d108623a3498e82d501a207f406180570de20b34912827118e20a3c63980ef26ea4d9c3ad819f0346212412d87bb074a0db41a7935f1ce131ce0cc80c11d824ee47694c719d1a0744218931d025a1a74348833305aa07f40cc86f50d3231c49858ec1247e0ad475f81cb04b60ba432c8ed52622185c8d892c50bb6321a638c1d101a20b340fe80570de201ec077937526ce1d743ad819f106e212412d87490f760e9417480bb06da19641a78185273e31c43248c729d1b10c40fe812d033207ec16a81d100ae3aec77c80ef26ea4f6c9b3875b1cda067c0d088491d1a1eec8ff82b11dde0b249f2c34f06d910c60fe812d033207ec16a84311d763be49f281a11d1a0c1c77b53efa59e1e929f2c1991d7603440e880c300ae4c5c1a793e4a7b7066475d807b05aa03440e880c300ae068c10293170ef60d3c41b8eef0e7e0a3c14a803701254c5e077807b2782062a218c1fd033203440e880570dea1bc41898431033e07240e593db040a012c1d2877910921cc403580c1018600ec7a182b5262d10c618993ee85ab0e0416a830b06f210c418993db27df4ccc0cc8ec701de01ec0fe812d03f603440e880c300ae4fdc035872d10b21c343ab801502620ea425784450aa23d1c2ad93eea7ef03040618035006e00ec73b93ed1e854fbe0cc8ec700f603440e8805700d61cb4398885910921c343bc8015040e0eb49f78f42a667030c115822d26654fbe06080c30342068c74a8e7700964fb622d809ea7b703440e8819f27da081c3bc88490e624f6a9f6c1fd03320c2c1bc83131d8e03bc09681fb03a2015c2ad8551095e04c43ab88590e5a4f6e37a81fd0332072c1858379025a034402b807104da4d8c99b53c18ece1d94424885b0eb61ddc0989389840e12bc2ad855088630e0416a830b06f203440fe819903a2015c37a8ebb1df201ec07783651dee10c40cf81c9031604740b287670eca3304780884910b61d6c3bb813109b6081a218c1991d7603040618a810342068c1008e8d1cda3374025846d013d0b561c080d1025a06640e880570862096c75d807b26ea1d5c3ae8859106e1ce43968749271202ec06880c10186015c16a8069006a00dc736935f013a3bc4158930e85ab066475d807b0702034406082d51de24d7c1768e6d052a4e3e01b93daa7131a7434c869125da4bac7838f030cba07e41998ef918ea0e1c99884351de23bfc9c791b10bad096e068819903a2030498e825b1d8248fc75f82c7244a09c417a86791da5096e0e8931d01a2015c03d93750eba20dc3a4878104b64a6a98ec0d104da0b04912425b80ae07449ba875d106e1e043ab88590e5a1ce498e80d127124f049128069059e00149cf825b27cf16bc32e53c181a2030402b827105da0bd414a93e727820b3c9cf866f247e3c629f3c07b018608ac00282931ce24f6e0d18092a7831d2403d81d101761e0412f85af0cba4e7c3278df919da0614575539fa47e3c6a9c4c05703a24dd43ae88370f221e043a4807b01a2030411682c70176097c2d782ed0cba0a5414382852746193c1a781f91e9d4c7606881d100ae4c7403d93750eae1d7442c88370e5a1d243c0938904da4d8c94dc1d1273208b416380bb04be4a4c2d7865d1e6510c61c081fd03321bd40e58431263a01ec37a81fd0332072c02b81d1263a4dd43ab88590e5a1d7441b8781271209b43ad88490ece03bc0cf929b031a062c28c936327323cbc13d81f9270d4e2606881d100ae489403482c1058e0b3c002939904b64e442d7865d1e354c76068819903a24c7491282c1058e3b049c88ebea63b06641369388a537067c068819903a2015c94d88370eba1dec9ba8133040e3b34257855b2362154476584bd1da14a6e37a81fd0332072c0cf80d1025a074402b8733263a01a41369389253603bc9cf5389a6c63b0298ec7810dea07f40cc81cb243200149c4826d26394e2606881d100ae489412d82cd059e16bc7a3865d24394a6e37a81990396072402b806904da4a6c98ed3631e554a6e061844301364d8c147830725424e1a218c6f503fa06640e5819f01a204b40e880571d7601ec07793750eba1d6c41b88490e921d9c0c5818d0862486477f443180f6074434e86910a323c0c0fc83331df24cc41b38435017506660e880c30d3a1a4490581f103e6079c218929b27ce0664199931d1df23c0c76b93e127b63bbc9918293052a00b4018819b088a067c77f807f2712) (ReplayFast.packedGroup 6 0x40fb8ea105c2066474e807b03f23aa416681ed1d3e034434e86910666074402b800904b216bc188865d1d4a3adc2dd8ead23623abc23280bb0e861d1442c885b0e721e3412d8ea3069e185c145431185c2066474e807b1d3e034475481d100ae1bc416983a5265e1dac75b864f1c790b86061822b045a0a4c751400980ae00040fb81f91d52066474e8ea103da3a7c068800900f60b3434e86910666074437887830efa204442c874b0f420b8499b83a505ce4cbc32f91710cb23ada170c1f70002066474e8ea103f23aa416681d10f0620443bf88490f761d0412d8ea3069e0dba12dc19903ee3a7403d81ed1d3e0344061828f27220a549c78e66801301ec16681d101864a9c3c1877d0efe204442c88490e961e843dd80bb06da0d3c7518293051e00c414a844505c23abc7528465276100060e880570d3a1a44096800104b60c440048363059a0c4c1998319076a31c479380cb1ea607b438b93cb1cd61dfc9c888491db21eec9f24f5386c604b40cc81fb06260b34061805718760d3c1cd825704560a4c9cc8e7126be084c623439b83a20e6a793c1d106260b3418c92249d9f119423493c298e3000412d831100120c4c096869d0d220d8c1998319076a0b3402b82d301a61efc63887171d9e3db238bc31306320ed41b186f103da0e9438b4ecf80f60b347678f17069e2c22767c1d101860a4c1478031052a111490484651ec131c602b82cd06260c6406987bf076a01ec0cc81d101863c9c61d8c7108d64efa638d213272e240e14a828e8f7f197432c85af0cbe0e5e1cb825c876b0b340cc81d101864cb41cdc77f10921eec1b8431986260b340cc81d100ae09b413883191d7210c47628ec11da60e6c91f93a512061efc75f431986260c649de838b869e30ea18cc26d062630ec1a7939906320e6c6234319a47e3c32004c25b00020e2c76f800904da09c479a8f2507360c62004c19907163b1c0008edf04b64ccc09683b318e20c4402b8ecf1e6a00241da8f4f1ea64cdc069876a9ea7196432e86990d2219bc7a985d6876b0664763807b266604b40e88057059e11ac71e9337250e09643c188110e961f7405d83b501963d1c73b85192722348494dc6171e1d4a1e2dd8f451ea746c47a38519167138f6167805701a602ec3a1874710b221243d0877f05ce09643238d3a80130664763807b2666074406080c300ae084c1cd933701a60b043b58f4f08d6482414a828f1e1e00249618e768ed70b0432e86590b5e197c12c8397a35a0b9a1c5c12d00020ecc638831104b606649668eb907163d4c1cb82c1058e0b3c76d8ed91dda0a341748658872f066475c807b03a2030c02b8edd072a3b6c06983971dda197432c85af0cbe0b9c3d288490efe096495192868e3b0a4c76c43979db611ac97b924d1db10e2e0cc8eb900f60744060805704da09c476e8edb277a4d141ca838a862300040968199072e0ecc1888ec7259a3ae21d9c1ed03f23b7a188c07b072e0e0412d8001025a0744060805718e20c44136827106324b341bc8edb277a0e2e18582f527760b1c9e3846b25150c669db8f24862304b4000839718e20e0412d8f531d9e0c4416082cf27e64cda188cecf06320c4499980ef00ae0ecc12c878310221f741da8f4708c614641c543b5818646c42228f45075212f423383fc876716bc32e8f4f0b6616ec7a684131e890e2e71e807b03a2015c36c874b0e3a1dac05d818d01a6067c1af93f7071600543e283b3076a211643088450d1d3b3e99981d100ae4a6c7678256a5370b0416793f31e493d4e12d8001025a4b341bc830b1e4e0b0416793d31db53c9e02b81d127963b3e3c188110ebe4dd2638cf4b259a3ba21cbc38104b6000409681990d3a1a441b1831306660e5c218871718e22c7a746d3650f0531c6060826d04e23cbc9da8f6a8e2f01ec18982cd03a2030402b81ed26ea1d7441b87810f224f2c1368edb277a0bb4116834f052a0a12389c8490c9b1d6c9ba44319da207b475c4397862631d41b1812d0332151c0fd8397033210c425985491d9e15e463e44318a8e04b4348869b18d2134420884d6872f0d8c09681990a8e07ec63a8c3b030a0844539425b800204b40cc80c30d3a1a4434d8ebb1dae4b340f683331df23c0c12d82d50a323bfc8d884451dfa135c01884bd05263bbc1a78ccc85ab31d41b28cd484b7000476b812d259a3be40cc8ebb04a63bbc1a782151949094e061923c80030b54218800104a6096c18593451ded096e12982d5086200040fc8f0325d64b6c38b81991d7603440e8805726ea4d9c3ae81a3106e39b43a4939101763bbc165934d1e0d094e21881f905aa000478192db01a207f409681d100ae3bc49508397262a3c14139807104a31cb4398885910921d5c3bc813118e20832000c1f901a206640e880c300ae096c389864d0ef21dec42488370e2a1cc43ad8749000201a4136825304a23b04797807b01de02ec00a846307524e52000c0d103a2015c0008003006e04c4746826d04a63cbc05d84bd08c64b647954e8d81a239d602b80708c9b1c4c12d80d103a2015c102819f1cea1d5c3ae8859106e1cb43d087490f023a3403480350002001401b803b1e4e074406080c305820b8417380bb04b20a5432f864d013a19647424f278182030c73993ed1e4d3a36068819903a2015c136827104a6)))) (q (q (ReplayFast.packedGroup 6 0x15c9d4800904a207ec12980bb0e8621643d092570e2f3cd4191925484a74fd41618f0e84a307f42a38001275200240cc938524ce074402b8253249e0e0412882bf04b7481405d42518002493c1c081f5270a074402b80671d4649fc128930c84a700042a381f503fa4ea400493850de20e9c1bc830b04a60afc7864253833200049c2926703a2015c05d87430e8e2164424872d0fb21d6c3c593751d890026000819900ce49c492a8323063e07ea000c19903a2015c004825b03ea07a412986590cbe1c5c0008ebb1dae3be478192eb00f6034405d874310b21e8438e8ef124ae09cc3368f048e3b4d34129400184a6096c0f480090186015c000871d1dd20344909934d1e5e0e1c3b5822b045a0a4c78b471d8e2e094c32e85af04b607a40cc81d10186015c909871d1d720344798925d052600c4115844505c201fc766525da4ce3afc11682e09e63118c233928c8e3b484c38b82530cba16bc32c825b03d2074402b807b1e621c7491e82e108c6119c9e1523d81a619cc76d471d818608ac116871c9e6301ec90980010e2e094c32e85af0cb2074406180570d321a440688f310bba175c1f891b1247a08ac002822d05264be42319262a47b197c170825908c61df442c86730f42495c7954f3181a201ec90980010e2e094c32c865f03a2015c9a68f31247a02ec1c39205a40a0b9a798c65d0186118c23385c1070e1dac115822d05264be22e0cf310b823ca2909c2530cb209b41389212a47b094c32c9213a69a19b479840018e2e094c32e85af04b607a40fa80090002074402b933f1dbe4ccc7a5807b01a23c9c170826d04e23c949c68f4c9e4f118c2338f4723623d1238bc2530cb2096c0fa8717059a0b043398f248e2f094c32c825b03ea3be416193e284a7096c0fa8253096f12dc16782d11df112de78382cd1e9d094e38b825b03d207d400480c304a63c1c7768f4f1eda12dc755d23d1e3512de0cc8ed500f6074402b91fd01761d1442d878d0eca0304061834f045a0a1414a92010316063c00185191eca110c22392bd070b486474242538e2e096c0fa800903320e147818f4b1da2094c78b834f096e11942348e3da4ba3d8225bc2531e2e08b40cc8ed100f60744061805701761d143a3885b10921e343ec828b0c2e3d848d884451eb20ea475543858e2e096c0f481f503a2015c378846b096e0e941c2921300f602ec3a388490fb23c9c71e8ed71df23bfc9538ef0a5870e1c6914e3da58638f41369398a5871bc40fa81e9074a030c115933305264e6476c8f13254f0e1c943c5191a4538f623581d100ae01ec05d8749106e203c3a388490efe1bc40fa81e9074a0b8412b85bb06164a9c9438e3d1dca146416a52a78b5e11ac0e880c501863d1c7a28f0f0a320a4c0188407095e1532943ce3d070e485416a4e3d80f611ac6918e3d242b146479552138de2096c0fa81e9074a11ac0cc81d101863aec7638eb91d823afc1368387052625b41158e3c870b1bc412d81f503d212dc1d2846b0332074403e83851d763b1c75c8ec1045a09b41c38e3c896f11ac38b819903a2030c02b84b7261648fc9338ebf262202ec30b91b1088a1d1c9628ecb075221248b8c7d907ed12de12d81e9070a4ef4235871703a2015c03d80bb0e8e21243ec83851e4e1d2441b880f0e86216439c80c3096e45c428c8f13051e4e4414a938f1cfd45c60e8854b0abe48fc7888e3988223c5225bc46b0e2e074402b807b01761d1c42487d9070a3c9c3a48837101e1d1442d87e304b607d434c86910db20fc42ed91711c723be477f8519075e10fc66a854d0a9637cc2c3860b069a0d2c25d84b70aba46428b8c5bb247e3d4e78985191be53c9e06180570852111401883a905263bbc75592f8870b11ac38b81d100ae01ec05d8749106e1ef43a388490fb21d0c42c873904b607a40fa80c3070a46c42218445088e0ea41dc92191e4e3bec7a98e7903464bd277dc07b1df639b401d81a301293d4e02b8eaa9e4f015c76b8ee31d5716ec1fb438583a20ed41c283191e8d0e1636c834f06de33541b98ced070a146428b85110c2a183477f8e3f18e30c541869190876b0ed476f47418c2e334a38bc25b03d207d4004819901a2034c0658eb91dbe3ba47768edb1cd64e4490c8ed9076b3b941a786170a32334a12dc0010186096c91e8ea285c3485412c425b8002002475993ab1d420b840cc8e9d00f6074402b82c704b63adc32e86590b5e0ed412c878310221d2c05d864f81a619cc75243b584da09c4752938d1d69096e0008ea1058e002475993ab03323a7412d8eaf06331464188c6171bf1096e17081991d3a01ec0e880c300ae46c42228ead07520ee42dd8eab00760fdc3eb87d910b621243888747002a02ec07680d11d0e3a7c0ae8ea6801300040cc869d0d2207e40fb83331d523a747508009247e3a8c1a7825b04aa30ea12dc00103ee3a84004826d1d4a09c475a938d03323a740fc8ea9247e3a8c1a782e100f60b340f68e9f01a2074402b831104b6339a188ceb70d321a441458ce50f1a176c42d91b10e8a3abc23280ba84b71a643488eb70bb6185c8d88eae801300040fb8ea103f23aa40f68e9f0d3a1a441998009070e4cc416a8ea527620b840cc8e9d00f60b3406881d100ae096c3c188110e961cd405d843508d24bec757425b859a095c1b28b308013) (q (ReplayFast.packedGroup 6 0x3ad41f88001270a06640e8805708d2119c38e8ed51e3648747b692191e9e07b40fb8e85069e3bb475b81a3262d3ad69a680089a7f12bc3ddc0ef02611cc62228f128e430ecc7a581eb1dd11c5e9288f3a84d749447534009800206640e8805700123b041358f2503ea07e48f58ea51e5e19749f480ef0b5e3ca423384bd026246ac1fd426b80020024061826b25263ccc32c93e91e5211849d38f2a8c9b185c676437185920d3c0088013032210dc145426b833200049c2926700123c2416481d100ae02ec3a488370f7a1d1c424875b03320024760800103a20314061805704d63cbc0fb8ea501de4ebc097426ba70a3c24164834f19aa0dcc28c830b1e561114128c03104c500260cc8001270a499c0e880c300ae094432e8659275216bc2e6865f04d60b0c00481e903da0dc405d874710921f6432683171ed63ad494e84bd1ec60ff41d48444862f09cc18b464d833200049c292670586074402b80bb0e8a216c3b28ecb1eb23c447568f5b069e03bc1398191240e146414c92d91ead0dc606183711eb2118c9e243718186119c23093a71ec1002613582c304a2196400093a90cba17342d7800903324e1493381d101863bac7718273062e11849d38ee4862f015c956426b84a2000432e85cd0b5e00240cc938524ce074402b83b304d63b6476f8ee31dd20afc0fa84671d3e02ec25e939284d700241d98251000219742e685af03324e1493381d100ae07a40f58ea904a63d147a584bd08ce1c841fd425180120664000938524ce015c8f5825304a209ac000938523d6094c004831708620dc225fc34f194910c6232864c86e30664000938524ce47ac12981d100ae02ec3a488370f7a09ac9d78370862f0664000938524ce074402b8eed272e07b47b691fd01761d2441b87bd275e0db2135c001270a47ac12980090332499c0e880c300ae09ac18b8ed51dda4e5c0f481ed1d6e3db407791fd01761d143a3885b10921d943ec81910a323d948d8844527b23d7218bc0570332000400491eb270a094c135838324ce07440618717097e185c32680bb0e8e21243ec83171d7210c476681e92362111474e93d91d951936767846b0c990c5e1a7819900024e1493381d100ae02ec3a488370f7a4ebc1b9430f862e0c3c8c844bfa4ce074434886d90d363b6475f8e3b250207a40f680bb1d463c5c3a287470e9203bc42d8849106e1d943ad880f09723c4c97c91b1097a135c09a8365199912e607785190c26182c0c8818d0a9615341a68531097e12e48c84717a4ce07449b0933106161c5c76c928103d207b47518f1701de4b9425e8df90a324be238bc34f19d9193623481ed1c790c668d88f6084d74e14933825187663b7c7638f4f1e1e3d2c0f48ea901de0c64038c1d11e4e02ec3a388490fb23d1c13591b106163d1425e92e4801300049c280090cb247ac129825100e20e1c7a78f350cc63d34118800103323b1c9c2926703a2031402b826504c6171418583231e8a3aa4234928a80e30024000865923d61bc40fe83a504a24e1412980710c9a08c4000938503324e5c76a81d1018a015c1318f4106160c8c1b68eb70e261eea326c00124aa0664000938524ce074402b864d01761d2441b87bd06160dc2038c19900024e1493381d100ae3b1c7a780710c9b192469d42518de207f400080090cb247ac1d282511a7e4e141c382d725123c3a128c001270a002432c91eb04a61bc40fe83a503321bd43798d3f070e094476380890346072c15e8a5e84a30e1c7a7825108ca11a49934251870e06647638001270a499c0e8805700e302ec3a3871710924954754875b06164dd2004c19900024e1493381d1018a015c37886f30cbe094400491eb0cfa094c0388295057a08c490c826504c61714185871d017649bc3a3838710923b1c32682e48e3b4acc7ae84611ec90b967a581f71d5101c60fe8001033201c40fb8001018a1a74348823127e2098a038c0c50e3a07ea004c25103fa0664000938524ce074402b93a900e20b9415f82990e6207e40048e811cea48643968f6110b24fac3d1c74301751cc600093a900ce1cc4938833724a91cc673a807105ca0a6415f80012752197432f81fd03324e1493381d100ae1cb4398885910921d0c3d280bb27a2495c2308e770e6b48647a342e580024ea4128865f270a019c78b8f1903f207dc13982531e1e3a8c92b93ef261901c63798001275219742e682510cbe06649c2926703a2015c39a82bd243201c478b8f191e223c4c0fc827308c2094c90340718de600049c28735057a486432e85cd04a2197c0fe819924ce074402b82bf0f4607e403882e5070e3b2c766846124dd1e8e000865d0b9a4ea40cc938524ce074402b80091eb23d84230920685cb0afc37886f300024ea49c28735057a486432f81fd0332499c0e88057074a01c41c3834f24de0b9464b8c9f0f4a1e8c21a884910b63d8c398878d04e60a14002806c8e6b00049d4865f03fa4e140cc86f125060e941298071070e2bd41398ed30f163c62038c0012752015c7a6827305c61e9c03888110e691e2e1c3834f1755094600080c304a211ac231846723fa4f5432e42518a8e197c0fe819900024e1493381d1018a015c37886f304a247ac33e81fb04a61c5c1c3926f052a1c7634e823104ca098c2fa8323238909462a381fd033200049c2926703a2) (ReplayFast.packedGroup 6 0x10c62188eec9c8701c40cf80090182068c721846525b2497a721c1a324020ad4742443ba5f2119478d41a598e607e400093851d3206941d9d24f2725069663981f91d3206140cf807100120664000938524ce074406080c300ae02ec3a187450e8e216442d88490e5a1dd43b2878d0fc61d6c8ff8e932362069477683b31dca0dc430b843b0512111c0488295014639aa0d2c1830a5606140cf81f703f201c400481d100ae1b640d281a3245615749ba84af091215442ad820d1c86492c30686150c2e3d1c71f830ea4970664000938524ce015c145800500d5390e18586d91c863d3c8fd93310c321844187522ba6be399a749c19f1d2547fe0cc8001270a499c0e8805701761d1c424875b0e8621643ba807100123c3c97c935f25113a660cf8071001200049f48e939dc6068c9af8e7898e701c4004819900024e1493381d100ae10fc18c8c7303f63a6490e82cb01761d0c3a3885910921dd43ad8e9323fe3acc9258ee8a3ff3a4c000938500e210fc0cc8c7303f63a6490e82cb00120c6493381d10a3247fc8d88ee524563aba8ffc071033200049c2926703a23b8c9158eac9d270664000938524ce0024038831903a2015c21f8c7303f63a6490e82cb01761d1442d878d033e06148ff8e931eb147fe0cf800900e214648ff91b11dca068c92fd35f1cfd47fe28c8ee31eae3bae0d192d89d330024000819903f6494403893e91e6d31ce000800900e20c649c2843f0332499c0e8805703ea1c841a782c9017631cc3a2885b0eca1e340c5800f050a0a540cc8001270a499c0e8805701761d2441b87bd0012030497a836e86334d349e48f5927d60c62639c19f00024e14038843f03ea1c84164834f0332499c0e8805701761d143a4885b106e1e343de8eb518e63d647b68e939dd246c40d081a31ec23a64740861723fe0a541444c738e420b241a7851923f60dbc6398ee323620ed2639c6f50de206841008cdd0afa05640a68e928e433d147a591b10a323d1a21fd2f90a323c5a038c19900024e1493381d100ae3ad477580711daa3afc97d82cb017509ae30b8f4680e309ac0388cd504d601c492f843f03a2015c3908c7303f20ecc98b8ea898e709ac92f8eeb1d6a0664000938524ce074402b81fb243a31cc05d82cb271e4cb60778ea298e71c84135938c8e4309ac92f8eeb1d6a060c63981f9271e4cb2135d25f087e3ad41f88001270a1a4434d81fd03d607b43908f0f1e9e4e0475484d7097a3d1c30b85191b8101c6038925f087e3bac75a819900024e1493381d100ae4e2413580bb272a0fc4348869b09ae07ec9b2921c84d7497c21f8009033200049c2926703a21d1442d8765031a03bc1358ea8a71301c492f843f1dd63ad40cc8001270a499c0e8805703124e2405d938f272b07e49c9cf0f05963d3a9c7c001270a06640e880c300ae07ec90e82cb1d463c5c25e85190aba3c4c3ae8445106e0ea43ed83f4a71310fc0e887430e8e216442487750eb64e342a381f907660b9617293890ab94e363a388490eb61d0c42c877524be0024000819903a2015c0fd92511dba4e34925c20524964dd29c6d25f1dd6000406280c31d6614649028eaea4bf10fc7758eb5033200049c2926703a2015c09681f505ca3c3c7a782cb01761d1442d87e32702497c7a35381833200049c292671dd6074402b843f1d6a3d3c78782cb01760314061920480e310fc75a83f1033200049c2926700ae1a4434d818503024e040fe81e903d607b43908ea909ae3c3c7a784bd0596370430b8070a70331cc0fc8eb518e648740fa83f100024e14348869b09ae4cb49b2c2cb26673a8c78b84bd1b894cb663981f5001200049288eeb03324e1493381d100ae02ec3a388490eb63a9c2ae84bd1e7531ce0cf843f001231cc76f532799aa0d3c7518f17097a1532986d1f3060e0cb297dceeb1d6a000406280c3256648169028444a4c7111c22152139db20684747455d80ae04c225dc0c10186110c04f8e7f0a323a0221fc19900024e149338eeb03a2015c75a924f01761d2441b880f0e8e21243ad874510b61f8c3b2874310b21dd436c921325664bec78d8e3b1e260ebc9318ed925124c349408f170a3210fc2a58cd5031a1534309860b0aba0d341a580f109764642986c009033e4d7a97dceb524264acc0cc8001270a499c77581d100ae493c05d874510b61e341a7930d050a0a5497d530d9d6a484c959834f033200049c292671dd6074402b924f01761d2441b87bd07e2002406080c504564e1492786990d22099413185d1061619e49d6836ca5f73ad490992b3069e0664000938524ce3bac0e88057249e02ec3a488370f7a0fc400480c1018a1a6434882f125f619e42e852fb84d20bb4185838106d94bd61c082eca5b71a6c2a3869107e2135c66a8ccd0a3212f475752b380024e140cc92ada6164a369888ed4a517185c21f5281833200049c28ebf03a2015c940528980024e1476c81991d7e074402b86f51ce2072c0d1927f1e2e4a060fb8ea326ea4c5c1b28204a4ff1464567526383a207a40f68ea31e2e12f492ac5190a99493e16493d6a4273bac75a819900024e1493381d1018a030c02b8445249e3c6c1689212a49f3bac0cc8001270a499c0e880c500ae0b24909c0bb240b1d1c42487d9075200c402b91fda7660fda8e2d3dd1d913d0618582629dd7))) (q (ReplayFast.packedGroup 6 0x4e149f48f131eae0afc2338316833314641a781990046007c01282930e6109fe13f84b91e964ba479d44b9869e0e5e91f8f1684ff018400080570a32066413f872106fe0dec185832707021d0498a86590cba46c47b1865f0ce616bc77f82711e56034c160839684ff01840cc8519031206140c3807b0002015c1f8846709aa1d0425c8f47019600dc0438443088a111c1d480950e7a1cec424885b0e2a1d1400a827f01751d0634c8691262a0dfc32e83270bad1356030800100e23c4c1dac0870886196423b80c683330d3c0cc923f087d0c460428217852600c42224199869e146400083f10332039403892791e25066623383f10a3201ec02b80711e263b6418c80870886034401b8447257a0b0c98d40718d321a4404292590013196432e866d0bad00060cc800901a6032c0008ec11cd248649a692b28003002406580d3000201c40f581ed06224b6410b82e5076a13547a58f611eda0d3c3a044d5842e135466a464f895e04c226ac3b500020024069831105ca085c06592d900e207b40f581e90d221a6c1a78ea91e9e3d1c30b84d509a24b447a444d580e207ac18883b5069e10447a243b580020c4410b807103da07a49c28f111d463c5c1da8dc5096638e21dac00100124e1403881ed1e2e07a475180ef042e02b40e88057095e15349aa880c85cb19649f486731e51085e00480cb06224b6403881ed03d607a400093850d221a6c390843f076a0d3c10b8f6105ca13447af84b319990b96188800901964b6410b84111ead085e188807103da000400480d30196193c1729385087e07ac390834f03d21a74348869b0a32185c7ac84111ece135410a8217193e336499884df065a0cfc675464f861e1962188c07103da07ac0f48009019600049c283110c9e1cd48fd826a99873db425e8eb684d71a6c34883f109ae3d2c7548f4f1cee12f490c826b1b811cd634d869107e2135c999464f8d3601c40f6869103d20fc426b81eb0012032c0698001270a0c641da84b9069e330c39a85190c9e3cba661d3cf0e9b48647404735a5b63d82327c009019601c40f685191d024d7c109936289733d2c73b85190e690ed621892191ccd0c6678b8e710a3249f2188c69b00e207b434881e907e2135c0f5800901a600049c286590c9e0c4433993871e5e12f466143118012034c32c807103da032c187c6731ce63cbc90c9214834b19cc78440718012034c06880011db601c49288edc80e3002406880cb1cd6486400093851db201c477680d30332031437a869d0d220ed477481f726f64c340e440718012034491e8658801300040cc807100123b2c8d893e9256500260388009033200049c2926703a2015c0d2830f03d207ac0f6922b063202ec3a2874910b620dc3b2878d0fc6203c72193e90622063474c932c8623390c8d884b90e9a48040778191069e0c447a3474d9d6e1d347a744b98db238ec78792f91d463c5c78d80ef032237e41ad84b89c873ab47888f450e9b03bc1a78190861f0694038819900024e1493381d100ae0c3c0fc81f724563ad43a68e4323623a4c74c876510b61d1477580ba9d3306340c780ef069e3aa2749c00100e207e49158199270a499c0e8805708763a6405d474d9d6a0c3c0fc81a500e2067c8ff874d1d2646c4775d1fb26493a4e7718eeb0e391d360cf91ff1d6a0004038830f03f248ac0fb81a5001206649c2926703a2030402b80bb0e861d1442c885b0e5a1d943c687e30e9a3a4c8d8920101de06441a78f4724be4a2a900cea91d5e0dc494551ff9d6a0004038830f03f248ac9c2843b23fd0c3e0009385061e3ad4038922b243a0b2c00492511e190c3e75a8001001201c418c81a503324e1493381d100ae02ec1879251243a492c90091b1033200049c2926703a2015c05d874510b61f8c3a188590e5a0694940928b1e714a0602b925f800e01aa925c0711e6d480600093851e190c3e3a48837101e1d1442d87e30f1a1d9493381d103f60c3c0c7818d0022152c1a78f451e9e46c49458f468a971d2441b880f1e223b6478b854b0abe38e2187c1d10182030c0cf830f0e9a47ec7a28edf236206840d18f471d2a39dc30b804b087a111c04f51fb869e33523a6ceed1e9e48041a782950322003c142430f9db2484c78b854b04024d4469142518e9a02ea0d2c07100120664000938524ce074406280c300ae06940f481eb03da1c84915843f06320d3c05d87450e92216c41b87650f7a3ad412891b105ca10c418780ef03150c3e1a786d90a5631cc7b08e3f0a2e33b41b783730c1a18541af830e98e70d3c32644319d66146475742e59eda14648fd4251a70a10fc1a78f590a323d5c1b98445061609420d2c0710002074463981f903ee069491582e52496390c8d893e9264a0d3c934925f086149a675b84651d5d497e02b93169c8707dc0fc8071033200049c2926703a2015c7718ead1c8603bc9e0524ba70a3c449f4843aa45748ac16482cb1e8a4fa47a7522ba70a3c3c78893e9249d0b960d28c7303ee07e4038819900024e1493381d100ae02ec3a2885b0eca1e3472191b127d23a64172818b001e03bc14592691d6d0b9663981a51d321d1c424875b0e8621643ba81f90a8e07440c4834f05ca3b7a74cc74710921d6c3a188590eea07e400093851e1e4a0476c4e439d5a3c447a280ef26f906960d28eb51c86) (q (ReplayFast.packedGroup 6 0xc4c772931d08e23caa147c51105a207740c1807b0002015c05d874710921f643ad828f270a3c4c1cb8f11252a144c751428f8a22060c91f828e8a2f000402b8efd252a3a84289cd3f0ab111c607380c6851f0b4403d81dd00ae02ec3a388490fb200047898eef051e3c4494a84711d450a3e0008057075e16ec14783fc8a23060c0d2836300021a743488f1b1eca021492c8f070a221c7421a929506663adc8ce933101de0c4c7768c37030a4d9a288cf1b010a49647838363096e077403d800100ae02ec3a388490fb20e5c7ae92951d6e11c62ac80ef062610be25792e4872f0ebc1a6c00100ae0fd4147c4af0ab106960ee807b00ae0d349c293e90cb23c44038828f0fb221243a380bb058606921a6c00103ba4d341b9834d00e24a5491f8eef1e123a8c1c2c26d07070c4c9124071845e01c4788422f87e21184117437385860b34778434d80024d340ee807b00ae02ec3a388490fb21dfc147837327ce0d321b9c559095e077403d9295247e3bbc0c48ea2869b015c77e8f111e520214149826d04560962147c0010ab212bc02b828f075e0fd2147c3f1045f01c4789418981de0c4c972418383120e140c191b11eb20dcc1cb83831e9608bc93581d3254908be7b6834d059611a403d8057045a0a3c2dd822f05c10e0e1cb807b03ba0e0a1cbc0cb0e990e0e7b682cb23623d64234808700ae02ec3a188590e72145c79792190c2a3a021b9c385072d08be1368f2e830706241c28f6d1ec2060c06880d301963ba47978e81246e3d2c9c8822e86df16c4672434b8b7633920c1c189070a3db47b081831e9648fc78b861706960d36781871723d50d2e1c2828f1e5e09b45c9428f800238e41bd418383120e147b68183270a08be6398f16830706241c28f6d08ca01ec0ee805705a202ec3a2885b0f1a3c0c0c18f170c2e0d3c116828a83070e1478181891eda119403d81dd00ae0b4405d8749106e1ef4289851b1c821b640c18f2f04da0a3c330822f06e60dbc6768315061a0e0c3099190845f198403d81dd05a20d341a5822f0b7216dc8c8428f810a0b444819206830702143a2885b0e221d0c42c8739070a01ec02b9391051e0a4c7408295045600dc3298093085e060c00a43858a2211c41c24715844e3372238c063010e00042218471018d185614c92630ca50e162888001070a10fe26a874a870b10fc0c4838519d60b2c28891b1010e4f240ef807b0002015c05d87430e8e216442487390c2a1c5490c919b0886111422380250752031c40680e50b763bec76b480390063bda38acf451dfa31c479446158a22145e00084d5810e13521c2c1890d2214448d886990bb610fc0ef807b00020d3c1c28ce719da191c38a8cee870b145c06583848a2f3c1c164869123621a642ed93c900ae02ec3a488370f7a145a26ac0e709aa111228bcce706e60954598443f8a2246c40c480010d221a6c28b8615270a10fc787837f06f647ac1858327070248dc75184d71db203bc25e9367030a333230ac61506221442675d21d1e9d185628b8511236206249e481df00f6015c78d8eef1e1e0b3c30a92b10eb600041bf830b24c23a8c9748f0c8e974864452473180ae3c1c7998f5504da4c7a28bc511010e06249e481df00f6015c30a851700c64e1421f924f240a02ea30ac0870002032406583190526008c0634517831214440438517042e1852329c037012d18560c493c900f6077c1b184b700ae02ec3a188590e721a4428891b10d32176c043843f1dde16ec6738185063200dc93180948a2f021c755422f81761d2c40888390e8e21243bf82e104ba194c11783150cc24642288c1890a323d9428885172792077c03d800100ae48fc78982cb04fe3d1c1bf830b0e6202ec3a287470e92216c42488370f1a1d6c3bf87bd19d61852398c0d101a61cc4772427f9e260d3c4a9894f018e039c13f47219eca1a64348872098e309b492647218bb64b2c67346158596000477f86151e8e0dfc1bd830b0e41185677f822d059638fc0ef807b0db20d3c142828b06de0dcc315835d0c2a31c2390c057241a09b479c83951e5506260008189076b021c2228025076906263908f61031201ec00086590ce619b4797923f1ed609cc78b8e9324d6074c0308ee901ca22a40634e93857e09cc069865d0b5e015c7218f5927d23c0c11692a305c21dfc21a88490f1e0a2a721c0d308c20c5a71dc26d05ce46b49064e39872a3cea675c32726ea10c2452c0d3019639ca406c05722e11e9e06984670b6a0c5a3d2c26d05c11c8628c81df00f6000402b87210cb2197432f86730cda16bc91f87151e8e3c4c7958f6306f6034c15f827307020b9c3d287a7109220443bf874b254602ec77f846727d23d5a398d2371e551c8628c81890002196432e866d0b5e48fc39087150973000432c8673247e19b4795827f1ec609cc25c88a5018d12e679586f309711c8628c81df00f64be418c81a51e32119c06582c3062d12e60408e7f057a0a6446d427f9e563c4c1b186f10de6039406e8ee5074a39fc15e819985321e2a0c4c185031209fc0cc8eb3000212e47a5837f06f60c2c1c093671dd248b479d4199800219640cc8715810e110c222847709ab009406341998cba16bc32c866d0ce6066428c827f031206140c3807b000210c47a38f2b1ec60dfc1bd80d306160e049b38ee5259a) (ReplayFast.packedGroup 6 0xa3c783834d0a9a3c0a147cefb1ece12dc348869907e2176c00381830e8201ec02b80bb0e8e21243ad87d90e8621643968f5b051e1cc47b687a708363dba77dcf671eb61d0403d805700123bec9fa80bb0e8621643968e391e8a3be4136917188124c7c7a14efb9df63dae91f8f0e9df73d9c7ad82c3247e3bea7b3c1dd03a60b2c71f4f5b8e823bac9108f209e9f3d3c209867c9e9f37e434c86911bf6191c20985d31be53bae3a080071dd53cde1a78313185d200e13688029dd748fc7754efb80f6015c05d874710921dfc3a2885b0eca1d0c42c87a10e5a001c7778f0f04da0b9403685af0006001432a819104ae197c1b282e69dd74e1c66a4eb59e5e12f47524eab87e23c5c7898ea3075e498425e87610fbe0fd274cd30f058e3bc2749c3af2515390625e81309c7f07740ef8f4a9c73001c8fd4d3fa4ea02ea638c0852536275a4a2cceb05163be2481c31318e9170600085550e3a0b4604382d0851f00042ac84af00ae0a3c2e04741800e000407389dd13c2031a309c9e108e116e60d1927e8a9b15346f984b10b623c042108f0485171a6434883f1051511d604280c6872f021c22142e580ae02ec3a188590e5a01b400282e0851f0fc41fa83fb07520ebc40692cb1ec90a2e2ed81838b7637ca003c00103060a3c00380c901a2034c06582cb08ea16e41bd8081072a1d32003c18300021bc414582e5000e0dec1bf831f233a0e9a003c2e505164e14003828f1e8a3c948d893e904a64c941cb42e58516060c000855500ce4674172925106fe0c9c2b7817685cb0b4c003828b05ca000426a828f264a1d02145c007030600042aa85590516184c8ce856f12064a544a292a096571dd4106494580024bfa481c6910d36134c9748f368c270a2c0c180010ab21a74348837b06fe0e548f2428b85161914003828f1e8a184c8d893248517060c1478ceb269a0a2c3ddc00106f61bc48ce92ff074d0a2e0c1828f000215642aa934d000e156c257807b1df23d1479282cb23624a5491f930f03a63d1c7548f0f072e10d4077822d0aba1d5c3ae8859106e1dd43c88207030a0a2a3a0d22b072d184e25b8397800e060c0008559095e0a3c03d80571e8a4a5475480ef03b605fe05d92770261001e0c180010ab212bc147807b00ae05fc1cb861319d647ac2348f2505960b140e980bb0e861d1c42c88490e5a1f64035800707e9184e1f88183000215542ac828f00f61a4434d865d0a2216bc2e1919d076a15bc48184d30e823c949fa8f4d1c863d1a1cbc17f07e20a3c0c1807b00ae1a64348800919d6176c234834d0c261f6442487470176074c0c38475233a3b5c2dd826d165500261f880088597467476f40098d321a44004417f87e2060c00085550ab20a3c03d80570d221a6c0bf84d5233a4d34675871d0a220b2c48180bb0f760e5c7a3490382f6074c9698edf064e0dfa3ddc3af00c612bc00080570e8e21243ec83fd0b5e099401480e724e514469c285550ab21a4434d8f0f072f15bc1bf832709a505fe1f8828f030601ec000805706e233ac23487bb069a1f6442487470176074c0bf919d09aa3b920bfc28f07e20dc4675846900f600043dd805703060d343ec88490e8e02ec0bf818703a61f5442c873902f61bd42148511072e022401b8095086629f48ce81ca869b11a41f880010ab212bc02b834d07520ebc40692cb07f5203604384448f770b2c16784b706f63bbc1ca808501ce1d368fc80c6869b11a41a6474b84da2e3a309c2c5059e3bc2147c18300020a3c06880d3019611d42dc80810c264674771871780ca11c2337c3130cc3185c61b461383060a3c06880cb0b7202040698475072e0d3c064800124e6486428845b9a33a39aa288c3f10d321a441b885db233a3b947768ed70c2e0d2a23ad19d1db50e5e8ce8ed9272239aa1b8c6990d221442147c28f010e0e5c0c1428f851e0d3c0ee818300f6000402b83710ab21554257855b076211d47ab8065252a3abc07781310eae1d6c42c88490eea1d9c0c5919d1dca08340d183871cfe3cac04084708a2f0c4c61d447583060a3c1b880010aaa0d3c2158435196225144a38475018d144e1c38c9e87630d3c1f8846109721c721b8c28f059207740c1807b0002015c05d874710921d6c1b883b118e63d5c94a85131d5d0ec61b8828f059201ec0ee805701761d1c424875b0e8621643d08363030600042ac84af0b8216e428b83b103123d5c94a8eae8b734fa432c865d0b723ca42e1919d1eb609cc9e845c18002156425780570f76146a2dcc2d305c90ec60c180010aaa1564257828f059201ec0ee805701761d1c424875b0e8a216c3c6834f0a2e08b414584330312146c1d885b70caa11cc65945b780ae16bc170826d04e2170228dcf5d252a3ada0c4c1dd00f606221d8c36300021a74348934d1eba019494a847106663adc189890086e30a3c164807b03ba015c05d874710921f643a2885b069e060c2a380010db20dc46398e3f0ab212bc1fa878d0eca01ec00880130762062c14582850a560d84306919286e30a3c1a7837109723d92288c6590cba19bc2eb4371851e0b2403d81dd00ae02ec3a388490fb21d1442d878d0eca060c1b8834c851f060c147843b810e0e5e000855505a311b4221428f83ba060c00081a50a220a3c234871d08ca10ec0329295010a4964934919d25da))))) (q (q (q (ReplayFast.packedGroup 6 0x20c000819d01d2482c02b80bb0e861d143a3885910b6212439687110eb61dfc2e1874d0f033a8497081308e9b020c000819d01ea03a49058057045a005401c8e911d0e09b4189920c8b87020c000819d01ea3c2474792111ddd10ee2ac8c710aa9002618a80071d823b34161807f001219742d785c31da6390c0eb842f233a3ae2129d3f504a63c2218ac007261600049a683151d8e33ac041819d005e10ec30b84d5888a3d1a21dc43b062b4d340008315270a12e426a4315800e000418a874d010e46c43a7c4451d9600bc0ce474da69a000425c874c8c2700042ac80571d6e3a6c78d8f071eba0784189803909861d047b487570eba216441b874f0f02042c906849904e23d542068f6e890f020c000819d01d2482c003930b00ae01fc23286171dde3a8c189812f0eba20dc3a480bb01a2032c76c92471ce1110e003842f010600040ce80e92416015c78d8f6d0e8201f49e4875d106e1d2430980ba862b4d3425b80070002015c5938559095e32a42148087088611142238031005e0ea41dc87af1d923b5475d92c5007611a41fe87d50fae1f7442c885b10221f3c388878307a20f3c14980072616189c2c18e3700ae1b649338ebf045a4a8c979801504e20c541868487243532a60008b270ab215541f8934d0d221a6c3a6920b18e313d42694b278d224d3434c83f10bb612dc003800100ae10bc5938429010e111401783a90f5e3b54962846907ee283c3ec88490e8e02ec06592191cd12c9e9a6800109722c9a59cc08300020674074920b000e10bc75b8cc31e0e0c4c972861381a2032c3094b278d221a641f885db000e000476a8ebb1006039c2dd8085141a031a25cc6f50971200e00392ac8ecb3a8c9b38ed889ab001c98580011daa1354988455d8d221a641f885db0b8215723a6c00726163b5491f93108e83015c75b86151e0d1cd60f08eb71d5e1cc630b8ea28c2b0c4c097454d8a9a3aba309ceed248e3a122e0cf1b0b763bba2aeceef1d4615361898c868a230b3477744b9810648c40ce802101ea031c06d80e3039d11de1fa843da4761cb221dc00700023b1c7878083253110be0f081e51d66482c76842d1a47e3c4a003c001000e032406880d305a21d044528edb010248b43a642d1800e034c77541a59df233ac34c86910bb63d142dd8df081730544199401380c6184a003c0070e82004c0d280b9243a47ac117854d25d902e60d280130e82001c00080670de20dec1bf865907020c2c32f82d1262a0ed405c8063063e0e9c072919d018e10bc93888b8817302e43dd842f08764bac781443b80ae38ea217cf2b08c63cba168c001247e0ed478984630f763c5a0d2c007034a47ec16843b1870e325a168c01305a24f249928f4b23621702168c1a500260004168806327d20ed41d88f4508c23d1a1d8c65900020ed4003834f0972334c49d842d018e11dc65442d19dd6004c05b800100ae0b441d88f271df23d2c7a2826d0ab2132c2578ea901de15743ab88590e5a45c21d8c2d11dd606943a0800700021a7434886f1069e0ec48ce83a5051e325c1998387252a3b8a1d8c3b1000e06941a78eeb1e0609b459343b180263bac975826d034a0d3c0038b2685a33bac0d280130002118423383b11e963d1c16885548763004c23384610e82001c1a7842f08760ec2217c27b0de63d8490c82bd1d020a645d8428f85aa348a0d2c0130e82001c37881a5279208bc12d846908ca38f48ce85c1074a3b3c8d892c31e8d096e3788ceb1e363db40429259233a3c1c1d28eed04da0e1c59c422fa5263cca0d2c013247e3c3c11792f90852118c0d28f16845f119c117843b1e2d004e3a080071eb6004c12d91eb10062dc212dc0131eb61d04003800100ce1bc41bd837f262a096c031831f074e49c445c928484b7004c3a080011eb60a3c15f842f0cb2197c98a837b070201ec02b87bb1e0a3c0c13981df04b510be7ad828f057e000400982e786fe0c2c1bd838100ae09b4906877d10b21e8417383178cbe1962147c00100260dfc185836300ae0ed491f828f27d20c9c2888eab1e210a3e7ad80010e82004c91f93151e3209cc32e85af076a3c4c1bf830b00f605ec02b86990d223bbc3dd85d7261e34fc960926c80273d6c3a0800700f6015c7b3828f270a094c05d874510b61d943c687e3062e10bc30a91fb19d63d148d88f4718e2185c945843d0022004c223818d050e067c14a82991cee03740514615885e0c5c7b3807b00ae3d6c3a0828f270a094c05d874510b61f8c3a188590e72001c3988ceb1d263d1c04392190c2a39da398ce39085f0c5c7ad8741051e4e1400386f10de63c6c786842f1e22104c33e8f190cc637ea217c28f270a3c3c7b3807b00ae3d6c3a0825301761d2441b880f000e0004378842f05aa348c1d2919d02a24c9a217d38500f60c2c19187351d461564077842e862f3d9c03d80571eb61d04147938504a602ec3a2885b0f1a1d943988e790cba4fa42d785c31e8a0c5c7a64e7980c6001c03d8001069e24ec0c8800f050a0a641da865d018e12e42d785c301ba3a0c9f48e431cf11cc69c2865d27d216bc2e18f11062e3c62147c28f1df61d0400386f10de61cc47838f4f1df91cc67ad80070a9b09b45b8434d85220a54903428f800e3bec348869907e2176c7b3807b00ae12dc05d8749106e203c3a388490fb2) (ReplayFast.packedGroup 6 0x2d4002800110060b9c75f4009800a000404b82970012095c1da91ea84af0b2c0008097000a0a5c12b8008852f000421f4009812e021c000822f012e01b48d88005000e015c34c86911d763b2c760826d0582002490e85db08d216ec92e88c525ed025e002809700020dfc18f837b00c61bc414b808324620b2c1d3821f018d0b2e00084b8852f001404b827b8002095e1bf831f000e3b1204bc0050d3a1a4404b825724161c4412dd36d26420e54197425781a60344002800726823ae204bc00500021a74348809706f60dfc1c0830b04ae020c9059231033a4b34197819f005a03a41ca82931d321d9212bc00500020dec0038ebb05824cac7604097870a01b400280071d823b3475d809708c61eec768409784da001c766807f000a000402b80bb25ee1d1c75f88490efe4b1c1bf406d800a001c000869d0d220dec1bf839526760cba002c007000200147638083033a00bc26a8007000a4cfc7638083000206740748021005a0c54388930b00fe01b477c93851e1e094c30b8ceb04b2025c02b82570175096623093e91e89095e02b874710921d6c7a0812e80db001c002933f00da025e0f181d505963d2a036c315000a3c94003933f1d8e020c000819d01ea3a5438892110e5a21643ab8743058201fc0748057017604c423184af0ab23d2a002c315000e000400291b100da4e1412983b5012e075c21785550e9a482c2ba8eb8812f46c4043800700021d3c0438001012e08bc003800100ae3b0474e92671daa034c23480bb0e8e21243ec880d07520fd425784bd0ab23b4204bc00700ae482c76092671daa034c23480bb0e862164396880d07724712036c00523620c54003800100ae025c05480b7085e1564406874d095e0ea41dc920b1d923b047658ebb007609b423b806c812f0c541b98005236210a4003809725223b2c77e80d324160e0a04bc315000a021c0008097045f06740178444812f0dcc0048429000e015c76a8ec11d764b1423480d304da0b9438f800d04b100268d880070002015c188880d005e0ee43d78ec91d823b2c75d8ebf0076034c136806d0e5a21643be92a30b5e16d432a866d1da50016003930b001200149c2880324161cd40048005270a200c0418001033a03d418a87112416493c14b805700ce025c7ab8e971e2600e403e825701764f241178f6084af015c30c4097801200149c28803010600040ce80f5062a1c44905924f00ae019c03f809701761c7423184651eda08be2ac919d098605c204bc00726164e1402b874310b21cb41178617012e3a3a117c74310b21cb402b8e9b012f00e40354005852e002418a8007000212dc12b920b246200140f081d7085e4b9c74f4005862a002414b84b704ae1c4490580050f064a42002c009096e0c5414b825724161a743488333000e4c2c1a6827b000a08bc2318465086a096a002d323052a01fc0418001033a03a4918819f0e22482c02b80bb0e861d1c42c88490e721d6c3a08443000a4f8404982b11cd9001603f805701761d1c424877f0e8621643d08739052a001c985826d05c6482432382d505c2097421980050626025c1588e668887015c75286151de10d360418001033a03d40749231033e482c24386130885095e00380011daa200c7608ecd1d963aec03f846504ae078421792951d39095e13680d3010a001c985805701761d0c3a3885910921cb43bf85151d3a0c4c69f82570c8e08ac1a6451584da034c003851501e64844744451580ca0214003805700d200d401d823300660edc764429780120c54003930b052e4e14401920b0e221cd440180830002067407a924f07e21c7402b85150c223c4c74b807d007202ec30cc74310b21cb40354611810600040ce80e92416493c003930b00ae01fc2db80bb0e8e21243ad864f0ab1170e1c382048a2b200c0418001033a03a490583f10e3a001c98580570a2a01fc05d874710921d6c2db85c30c2e330c09845c380ae390478b45b78e623ada28ac0571e263abc7b0807d097a05fa186cf2b1e12185c799429787e2002418a829724161d3418a8009052e0004348920b07e21a6c21d8009096e0c5414b808324161c44000819d01d20fc438e80570b8602ec3a388490eb61e040048315096e0a5c90585c3010600040ce80e90d3a1a44199871107e21c74186851526460a542db45c38d361a441f884d70d32176c03f8f651d5e3d8496584bd137916de13683f10d221a642ed8057167248242dd8ce706ca34fa28acf2b266e3a9475a807f25c90c3614b920b0e220fc438e80570b8615742218f2b00fa08b496587a4852f0fc434886990bb6001c76a8ebb0b76001c3a58ec08013001c0008009052e018c9f48ecb010648c40ce80c701ea0c3214bc31500120a5c1c2c083000248c40ce802101ea0e12287c31302690e16000830d018d0e0e1c28eac861b1bd43e7429786e6001c0008ec11d9a3b2c75d80d304da0a5c2ac84cb1d3a07841c14297800e48fc75f822d2616184430c807f1d8209b40698e3700ae1b642178ed11e620b8405d85b70e8e1954424865f0efe481c906829704fa1ad41868cd50a2a143c8c8400980021bd400480832462067401080f5018e1f3e07280dd039d1e0e77f83851d5d1d3600380010d221a6c0f081d7085e3a7c2ac85550ae2134a388c00101a2034c94b88a48b870ebc230807f06e6)) (q (ReplayFast.packedGroup 6 0xc6218ac0011c9a0e1c64f8315192d07fe004805b01160dcc37883a50ab215542ad819900e20d3c06e84af0002395476d820b07060dbc18c81ff1e424e840aa8ea487071a743488461086a3ca41b8cc9f252a0ccc998436f80023954116834f00b6077403d80bb03121d14752828590b61e34142834d852a4ae2038c5550ab6156437883a506e63c2476c838701aa082c0388319993e0c56219846d1921082e34e8691051e0504199407183ba01ec34e8691030a082c3bd88370e9202ec21a807126524a541994199895e016c0ee807b0dea1bcc15e81cb06320d3c116834d062a06647358299019e2ee41428435260106660cc834f062a1bd40e5838701aa1e2c64f8a75053210d473281890292399a0ccc0011c9a0664722434d869e3b6c73981a315010c660ee807b1e1239c476c81a3019e0e1c1058a9115121dec21a9356816b1d2405d408b80b61bc400483a506e6077403d82d105ca0c641a7834b05ce1464774838701aa327c21a80bb0e9220dc3de93e5016a022a173c6f1074a1a7434882e686971a743488f2f063f1464173c03505ce0a3a18cc0890de20e947848ed906324b0a173c15506650b9637a86f3057a072c172834f05ce0c5428c8ee903323a0218acc9717620e1c14c8e6a85cf3b6c7398f2f0346146453c42e59e1239c476c8f1703460e1c28c8a8885a300047288e551c9a467c1a783b08597175c32a422f82ce00d634e86910de20cac1d0828e801300249a6923f04ad002600480011cb2105401a4183800239640b38f3480131a7434880091dfe060c1998eaf06260e2c1684183801200041178e5c801348fc34e869100120ccc9a68035082a060a145c617273509ee0008e4f1c92467c4814009806a00240f481f7082a069600086f5233e397c72691fb1ca24e440e585b91c8901b6189838a806b00241b880351e8e33ac03686171ed501b63488ef906e233ac7a285bb0002396434c85db0dea06946728519030a3d2c5718f3503da05840e440358d2200241b886990bb61a7401a8eff1eca4b2c16583711eca4b2c34886990bb61bd40f487211be60d3c0c28f1315ce4e440e5403580120dc4348869d05ca0ccc01a81ed00da48fc34886990bb6060c13d842505163bf47778f05069e185c1b7406d8d221a642ed80010dea398c7838eb71eba10941898f6f0b6a30d46379397030a4e440e58a70806b1a7434882e5066600241b8803503f61094036808b042a0a3a172c69100120dc434e86f103d207dc01a815506560e8c002828e85970ccc2a6428b86260b941a78ea284f709ec0c3c34f0cc1060e0008e51069e0b2a004d23f0011025e2d98e2a80db1a4434c85db00da3c1c77e8f031e0a14642d88c6e80db1a6c34884d700da31bc63092dd19863d72036c5191eda4b7464340358d221a642ed80011c9e398c72d919f0305002634c8691001200d412b81dd03b638fc7a38ef91e1e33ac75492950c2e176c7a281a50b76061c672403580da3b1c0f0842f006a3a72036c1dd03b638fc7548035a52a0dc2004d267000201b49a682570516025c004803485c7000401ac4151cb1002634e869106660d3c0048eff0a2e3aba004c69d0d220ccc004834f0596037c01a82e3062631cc75b408b8a3210c41898f02806b0d3c47f8901185e30dc21a85190b6e185c21b80ef1e0e3db41168559095e062409a875d0eb620dc42487190f221d9c00a8285031600d40458295033e0274742409785164d3412b869100da000434d80971cb23d1c6758617034a14647a58f3502da134c2ac40978d224d3434c85db0516095c34e806d06660d3c04b8eff1d5e3d9496583131869025e145934d04ae01b404b86910d3610ea172c3131d5a3adc2db834a85c731cc78342cb8002393c724866f1cc50a2e9a6869d0d2201b419980011ca23c3c7778ea30626105413dc6990d223c442ed85c1190d085e34e8691066600047278e491cb2467c79b406d80da4d3412b827b082a085a13dc217029e1a4434c85db042e1bd413d8f471df23d1467589450b76185c6728185256e2b8a13dc34f0e420d3c34886990bb6025c2aa842504f6185c67292dd1dfa16c4782427b8d221a642ed8f071eba3dbc2da8cd119ca10cc2368cae812f0d3c32680971ed9095e9469360845f055479c421780021a643488e4f1cb23974731834f0c2e334c8cf92950bb60d2c72d40b582aa3cea04bc34f0a323352036c0011ca2053c789934d1e361194777805b0002394406f8ebf0012499c37a86990d223b6403680bb019a39c40408043084a10542e992dd1ea63c5c2aa846d256e027a036cf1b08ca3bbc02d874710921f6403692950ab23c4425783af0b820ff2036cf1b08ca3bbc78b85190516152a004c00905920b1c77c40098a223c3a003cf39000b146479d4001800a001c000837f063e4c4c002827b000f000404b8087045e025c04380070012085c75f400980da001c7608ebb04da025c8d88429000a4c2c34c8691001248742ed92c524b62bfc90c92408013002405480b5000a0004173409784ae025a14bc8370ea9095e0028001241601b41bd837f259a0e0418587bb010600040ce80e92462067c905800904ae4d9c0f18ee884af3a7c0ec8eb2812f01b400480a9016a0014003800100ae3aec760826d012e02141468293052a0dec1bf822b2489025e00380090152) (q (ReplayFast.packedGroup 6 0x60c13380330aee04e40824187a70a1bcc15e8699083a10942d681838462093205cc6f1074a4e141298f1b082a4e147848ed9070e4a1c78b80d508ca077493386910d363c4402e80bb0e8621643ba825d042d01c600480130de20e9401a93e90cb202e403840498dea1bcc0228043256a0124732845f14f229f42198a7681731a4434d842308f207fa045c13f09a501c632c865f01c24fa40ee86f1074a4e14129926700c60b940448081018e07ec09e828f0a320c3c7748f5927d60e1c06a805d069a49ba01ad3850002394472a8e4d069e022c1c38c9f192e1964219846f1921004e004806300021a64348934d002600d472c4013a69a002403180010d321a440098e5d006b105401a86790ba247b2009d34d0026002403186990d221a6c0388415006a19e42e88265005211c42118479030d00d606f86f1006a0bd2053c40309a501c69c280011cc631cc728401380124e1493380010d221a6c71f80131cb23d1c7878edf1e96118c28c934d19d60ecc30b89d505c63d1474987e310b61d1405d80cd04d6055c7a484cd09623712009c009270a00040098e5d04fe02e479c40139c7e00249c29267269a493c0d280df03060bb414a822f04f6066405380131eda3c5c30b834f00e20a2418583230f1e1c4c7594013a70a004c13dcf3b0a3247ec786422f88c611947b64199a70a493c71f926700263db478b8617069e250c980828880271464147832303f6004a0c1c6f1006b0e8c031833b23e50026004803500db3b1400081671c95002601a8ebb00b63b3403f80091d8e0dcc76093610de20e9475c81d7070e03540c182571daa021423280bb0e8621643d0806d2412495c14a8647052208ac17041839d8e3aec9b08183086a4b0a0c1c07f062e03540eb805b01761d2441b87bd0e8621643d0838724ae49bc14a8183051a3afa0c1c26f1da64d8413e836d194209542fe8c9c80db0004725826f084a3b4a01ac035030601b204bc00102ce3962036c03500123d1c03680970002109472c409799d63c9477c86990d221bc4379867d0ba63d34331809680db3be40008e5900da1a4434d8199082a085e21181ff8aaa061e2a881f709a501b676f81d300f63d2c231923f00d902e60aa81fa80db000472c8f2501aa016c16080bb0e8e21243bf8f0f00da19b47a6826f254616d420a8f4480db3c3c0008e591e4a0b0402d86550b5e4a8c13784251e9900d6036919d006901c61a7828a806b01b401a800100e100d60c3806d0012000401a82851cbd00d634e86910a3200d405c828e83130004728919f23f5061e3788009074201b40b3833502a209ea036c06d00120dcc34e86910de20e940c481871dfe3cac772805b070e03541178f6103ee0ccc1688eae830f0624004806d03fe07dc91f869d0d220ccc37883a506e6085c1658ed71db23bb474f8313030d0b2e14781dd00f60e1c06a932f086a16dc02c80bb0e9220dc3de82cb0c2e3bbc168c313188d0b2e0ee8f071e360c4c9f24217861a4e1c9cd41ff8de200241d28001042e0d2c72a41898de200241d2806d06e6077403d80010312397477f8f2b1eca3b9402d838701aa08bc7b081ff0112155412e877b106e1d2497e80ba83ff3b9437a8e7f039607fa117cee503ba01ec9e480bb1a4632943a1818510b21dd41024189801201b4000822f042e06247268edd0aaa156420a80011c9a13d4348869b02aa134a0c4c37303ba01ec1c380d503123c1c976855504ba1dec41b87490176016495492951d41062606a838703ba01ec02d82cb08ca062405d42cb80b603541c381dd00f615542ac84af04ba1de43bd8849106e1d6c3a480bb08c2146c077850e84bb156c10642178de200241d2806d04ba0b4416582171e050b4637883a50d3a1a4418f8ee885971bc41d282cb0de20e9410b8387082a1a6434885db1eb216ec69b42cba54e3db212ec0011c9a467c961422f8de20e940008e55042e3cbc2aa855909ea1054348869b09a6000472a81551e41085e34e8691063d07fe0d18a96811700047318e511c9a185c1a7851280e308bc72e406da47e002434e869100e2022c77f8f1303fe07a4199806d1d5d07fe789822d00b63cac32c865d1dca0e1c06a876b0bfa09bc7b1408b80e2196432e80090d3a1a64348808b03d207b419981ff05a2085a0ffc1ed03d216bc1b98f091dde3c5c75185fd00b614641898f1905aa0e6c137825c811701c432c865d00121a7434c86910de20e9404581f7066607fc1a782cb05a317f420a85d6859700047278e551c9a39241c38313185107fe0fb86590cda0dcc7848eef1db23a8c78c805b070e0354189826f0f7d022e3788009074a0b440458f030a320b9a038c009000201c472e81ff045f059c79c41ff9e260d3c79586f1074a3b941c38ca483331a643488415084a11e41654071801201c40cc81ff045e467428c828582ce3cea105c6f102ce0e820ffd19d0012000410b919f02a200d20ccd19d1e2e146401a800102ce3942038c00906e6077403d86f1074a01c47778ef11dae0d3c1c380d5125a327c64b84350a3202ec78181898e86155442c855b165501c63788009074a0dcc02d808b0aaa15642ad84af03320374038834f03fe0c54105836f050a062418c82dd16610a1634e869108c210d41b88ee2831308b41a7805b03ba01ec05d81890e8a0a1474f436f870e) (ReplayFast.packedGroup 6 0x1bc41d091f300d9059e0168262825f001c009920b01be4c640d240df8dea1bcc05dc41d08bd004e00480070002004c0b38e5d1cb202e603f81e7246206ec0cf92472416000472a8e4925de391472382c300b2078401e80b901261cec42d87450176118c8ce8e5e8173000414a829926463942009c009000e05ec0008013270a094c05c933f1cb23d1c76f8f2500b207540b0807f01aa3a54075816d1e92037c0f98f4b045e062206fc0070002082c72c40b98de200241d280072416000437a86910d3602e472e8f2b1dca3abc0b080d5070e05b47af80df03e63d842be84d10966157c68840df9ebe482c7578e9701d6016477293052462067c102877910921d6c09884af096615647b040b98012004c9c282530de20e9400380b902c205b40cc805903c208340f9822f01be3a2c7738ee901d612cc10b40df8d22482c34d84d10de21bd42be81e1270a02e406f80d5070e04ba117c46327d504be02c807f010604bc0cd819f2465037e79680df1e5d04be02c807f00c600b4074826304ca0c2c2d7812f0eba20dc3a487db0176035420a929f1e5d085e098875d106e1f6c20e84151dc23b8c1d683f4841b001c00486f1074a4e1412980b9000e082e37a9231039e035c0419272833301fc004938504a61bc41d2800724163a7c75283870332082c230926927d23ab20ccd38500ba258c75693e90b6d02e603f920b0002395496a8e491c9a01640f083870172391c075819903e6397c23180bb0e861d1c42c88490eea1d6c106812f02620c2c2a4828e833300049058e4900b201fc918819f040a1de43bd8849106e1d6c3a48131017612bc23185591cbd02e60008e511caa1bcc98c8e45057a0a645ea4013800e482c0bd800100264cfc72c816102da02e20c4c4b302fd02e637a869b094e3d2474a8ef90002396434c8691083a109420a8f431e9a3d142eb84d3093216d425a8d8a8027001c905869d0d220ccc3788009074a000437a869b0026397477f8f2b1dca3abc0b08313070e3a5c0b684a71ebe30fc24c841d1ea1004e003920b0d3a1a4419986f100120e94147837302f61ec4009807f086a02e40b6820b03c2062406080c9042e02ea0c4c0070012482c009837300fe1a7434883330de20e94147817b0f6210d405c816102da082c37a86990de6107421284150bae06640f9865d0afa19f423f845f045e026c991830d0312185c7838eed1ede0c4c1c3826f161508be00380092416004c1b9807f0d3a1a4419986f1074a0a3c0bd87b1086a082c0f0822f25761d741588837061a06243a48617017603547764199817205840b6828f02f61ec421a84250de61a640cc841d0b5a482c009837300fe082c0f080830dea48c40ce8217039e00b405d824d01360124189870f1de108be0f0920b0026020c0cd930301d20c4c0988f0109663c0a10bd20b0026020c918819d033e03a40f087430e8e216442487750eb604bc1898ef11dae1c3c2e1420ba4163a7c75281d701aa0e1c05d874310b21dd410682051d62157c0cf8eb303ff07cc91840b9851e05ec3d8843500fe0dcc90580130002393c72a92d51c920c4c0f080bb0e8e21243ad930701d604ba004c00900c6001c905869d0d2202e419691f2834b108c0b940b98012018c003817b0d321a4419b87b104d202e420a934d084a174206fc55f0966373a05cc009270a02e2004c007010600240f3819d005a0a4c003800924161a74348833303ce48c40dd817b0f621a7406f8308809301241474035806a3a9a0c3c0011cad037e0b380b98002397404bce510c2e4d347314009800e00247a380011cb2020c37a809727220a4c016819b039e058479a409782f6482c34e869106661ec47878617269a33aa036c06d051d0026003920b0d3a1a44199800901be05ec3d880830dea02e49c88293005a066c0e7935302c20a3c17a846f012d02e6003920b0d3a1a44199934d0de2061c1d1800901be05ec3d8920b05ea11bc05c4199808a066205cc0b91e71066604186f526b106262ae8f10830f00240b680df02f61ec490586990d221a6c21284150ba6134c1a082f508de11e42a880b91dfe3d9475792cb1eae3d8418984bd18c902e614785b7086631541898eef0c2e3c1a04bcf3900db10cc753803518a901262198c54806b0c4c77b401380b2016c750400982f61ec40008e5d269a398c30b923f1ca1001e0049385000e3b3412b93e91d9611841d7801300da4e149338ec71d72075c9f48ecb00ba3afc1648ec101aa02ec3a388490fb2018c11891fc8027001c0049385269a095a003c0071e6a001c04b8012800f004c024803502ce053c34e8691065a0a3c8ce8006806b004c0248035041501260098009270a46740c440358012004c9a680350092000472e8c731cc501260b3804880e307a4063404980c61a7434891f3029e0cb201ac009002600049c28e5102ce3c32009c009270a499c00980351e8e3c3c0248ceb0c2e33ac79280011cb21a6434886f10de6109420a867d1e9a17447a2866325ad01267928edf01aa074c9c2825327d209647a2805d075e02ec3a388490fb24f3432e40358de2004c1d28009270a00d47958ee51e260e1c25f40358de2004c1d28009006a105400480130de20e9401a807101720d3c0248187010200d41a780490d321a44379869b083a0f2421285d10b5a018c34e869b0462)))) (q (q (ReplayFast.packedGroup 6 0x19842ee8a810d2e048c3d18ab70d2e1e8c35d86b90d5a2b141ac848314c629cc12382f915c21e9e37586e70dca160490d47a58d6e1a5c3d2835b0f462b9a3d2c6b719cd1e8e1a293388f4310940bb479f8a721bf23cdc5390e19180635d86010f2f1bfc368478d81ea06523c5c69723a91e26252869f0b591e161b183a28f070ed441847818dfe1bf23bfc2890e4a19aa3bec0dd01411dee1a582908eef1c0437e47738d7220023b8c5250ac91c3e313870e8d131fd440e84350d12110a3b7c6030b591dae360832c8ecf0f8c3b2c48b09511d8e1f184ac8ebb122c253475b8d82050419647578e1208841d147559026158a3a9c3e323691d3e40988150fea1d36427849d0d061b223a5c62f08a51d262c6858b00651c6629887188e8f0c34145474589c2127408381cf0e8707f42b446f18a4e1bc23a0d335071d1cee16d82a68e73188c37e473582ca0722398d35b0d891c8618a88068e3f1404132471d80fe01e4229470f80fe01f4387471980f601e41af820103691c4e13488050e23213c364470f8b0612fa386c7090df91bc624284868aef08142bb80928ddf013c04f41e583ca076c37741e583ca41540f190b083cb07840ee81e520ad184607286108ddf077c0ee90788db3016425e850f235604d2365c1a901251b1e29e81ce8d1f00ec1fb843d00d519ee021809e8cdf190c22f4661a34646bc114465381ea079c0dd81948ca3093417e83088c9f07e42ab4573810207321e1c5410df90f061e183c10d490bde0e282f708bb0e7c37e42f7838a1bf42b9867b05ee026c23f42b985721172326c1eb018d18862a482068c3b0bc438383a28c37039c9da461980d618569bb809480e3018403846138cf619dc37e46118aea08a22e0c18b241e1d9a2dcc1f9018d16de276848b0e5116961d583f48b4707e423845a181e605122cfc1f500c2031a2bbd2c90eed0e561ca873c821303b4084455d8262489c02d454d85761bf22a5d2df0515148624c810a8a3f04c49ce818c85c70b8c32843b7876e00d228ec30b25c9117622e80a08a370e1414943bd81ba116c05043bb85260e141c74331877a0eec35240bb860e02ea194c3290d2e0cc228bc2c10f4d145608f85768a2701f49b9451180fe3a4a287c463253913be03c937889ab01e432944c38002467a034c05700d101be02b806e80d7015c03544bf8db6188225dc6db0c3912e636d861a896f1b7428e43fd8d52168a0c5c07b03150a1e03e8286831b01ec0c6419180f606421fcc05d07f10fde02e83f6812701e404943f580ba0fd21fdc05d07f9097e02e83fa831f01ec0c7405b80b6097a09ac059026904c602c813082670164099443980fe10e204ac0790129128635584a0893f1aac24f449d8d56127224dc6a70d8d0d4636f8350890f1b7429044778dba147a1aac6df06a90d4e36f8352888b1a9c36544438d56126a21fd177152510ee1ae9168886f1aa42d244358d52167a218c6a90b4110be42887ac880f21443c243b590a2207a147c861051d0ece43087ec876321843cb439b90c21dba1cac8490ea50e2e42c87a2802b216400a438790b21f821c2c7cd0f950e0e3e687b886e71f343cf43718f9a1e221b7c7cd0ee50db640c8816869b2064404434b90321fea199c8190fe10c7e40c8770863321044194317908220a218ac8410fdd0c3e420882084f721ac13d430d90d620b2173c86b104d0b963e0882a85c7204441c42e1906e203a16ac8370ffd0b4641b877a8597216c3e8429390d21bba148c8670ddd0a3e42f86ee85172174377428990ca1bba142c8630ddd09fe423868e84f7210c34740158e1a0052135c059249109a636e937084cf150427742658dfe46f2050c0810141098e031826284bb018c133425b80c6099212cc06304d1095e0428290828b01840a2409f8102027a04ec0810139028e04080a2832f020c0cb4195810606520cdc08303350016214800484a71adc8df422f8002397a10bc0011cb908360008e5a8417000472a41a5800239420cec0011c9d06660008e488313000472241678002392a097c0011cb1037e0008e6081773e0c0d38f78817321043cd40978e124612036c1a3034e42fc0ae9044806b0194203400983da1562002c0070d3a1a44002920b04b5001691f803526c2001c00493451bf2001c1bf81f9000900d60038009268a3b140048007006a4d141bc8f0d0c2e487432c82e919aa09f46014035800e0dfc0fc93450009002601a86910d3a0024197869d02920c22024c7c10fd500d60c380098012001c1ca837b0182030c91b86f5006a0bd4024804302c20724237809e8093001c1ca837b26c207e491b82d306c61bd436c869b0396011c06f930902da058457484a71cca1a9c5588a9114fa2b2c550852706ae12ec2259198806b0024003839506f607e491b8001233e4d8c0008e4d26c21bd40e58e4503462b2a004d23f0011004e42c87628013001c1ca837b246e00240fc80130c2e4d3490e40138dea1bc475f8ed91e2e14640b681610afa3c540e492130abe2b1a004c001012d001e0098f39000e004c79a4007800e482c009806d03ce1a74348832d0012020c0ce802102cd0026003817b0d3a1a449058013065a1ec43788009074201b405c81e7248e1bd4379803501760122036c0131e6a001c0048013030e04bc02f817b0d3a1a44905832d0f62) (q (ReplayFast.packedGroup 6 0x4d3a3d5c7b502a20204041880e8f0b17bc2f588cc8e471b7c3ff442f82b2112c4a980c306ee10bc439890506b6148c35386df0102020c391828f0f8a0e3c0fe87b50296204484f47238df60204042882d11b20af4169838d0f8e213c1238919114618cc2f78909088a14ec29f8850885f056429186fb0d4e112c4a986df025a020404282f90d661c8c43c8357063a1eac21787b3051e1f1c8b6838d05a60a6c15e886e8e47030c1bb89530e461e123dac0810106202440c478590921ed2391c35b0d660be4096872282b3112c44e89530f0a05340ac89e102a621923c2c78513c1205e35988669013205c81e81a7200d1ed64a9844b11060d6c48986b305f204b4061808106ee25741b28841063a205c1a987b30f551e160618027028a20243ae844b12a61e141bb892b0f6a20a61b2896e8f6b04b43da81850102020c81b8fff035221044b747b58d660be435386df10fe21e4242852706ae0d9418e87ab0f662114147916d0c1e223a3c2c0c3004e0514404875d0896254c3c28709044e15f42a3889d0f6a26ba40cc81920fd1ed60c2852b06b61a9c36f848508ee0d3423c846d144e263c31782908f0b030c013814510121d742258953025a0204041878502a21ed44148851100920a60418027029e04b406181450eba05443da818502ce02f401488291f46098c45d908704e2095413690a913c642742fe845d056e0bc2414c02702a2030c0a2875d105213844d747b590e6221443f84e10f6a210e1b188428f6b1acc17c88668f0b030c013814510121d7422589530f6a1e1444e818510b227c23dac87310a206143da47858186009c0a2875d025a0d043c247b58102020c42e90388f0b1e143da4865830a0204041907d1ffa06a481a47b58d660be443287b51109219617c88650d6621fc2708867863a1b2411e885690cb1acc17c87b586b61c8e0c283530e461ed242ed0810352400a404c0c306fe202242dc34b10aa45e2416c62b123920264168087000e051c0a586fd0746188c0918849028e052c08386a70896254c36f880910e62434482835b0a5606142428291063e0d340d984770402151c2be891690131a9c36f812d05f21acc404887f10f2149c1ab83650e460a12404c80912dd21260a3814b0896244c42d8882905b20b4424485b90122572424c1470296112c495889d101225bc38489f0905b051c0a5844b12a6020c091882d10e62434489818509c242041008859120920b64f0855b105a22740c288591092210a42cc087010a020c38389af0cb2138485c90b52132185c50e482d901221fc27088428a3700dc26ac06b26ee1352225c953004e030c0a2812d0102020c416851b0896217443288590df2216a432c0c30102020c1bb8839843620e2431c99509c22732430c9a109c2279242cc85910bf086c1d1485d8102020c37d885b8396051c0e64859810e001c8e88081010a020c08d86fd108e071c2a181fd10b62104424895512ba21644b2484186ae210242dc087010a020c48689171212244c48e84e110b310cc88b9163069e42d2428c90d09c2245a424c95909c2257a423c081010614f410e81ca9087021404190a5221a0d3c89d48418d660be41b291d68a37020404181510296071a225c027018620b40a291d112a61b7c0438081010621040fe821b028e05441bb81cd0df2148c2a18833131224944d489690d560d5c1b2902122720e3c225851a9083020404188398236071a41bc727093920ce35c86d2905b0204041814d02a6071a415c72505111dee3bd8442905302040418804904f1a9c362884d1043207414786870861207e35c84fb0e061b4a40cd03703523ffa40bc1a103463fd2407d09f2042069c82648098102203c4048811a042068c865480f8106427c404c36512a5201682790a5034e4092401c0e323de08c413186bf05da0e6417d8309028e0cb2400c04f01411ffe315827d05164b7c1a845718ae2155a3fdc0e708fd05fe077817e8fe707b406347f18c5a1e823f7c583231d1fb62f587eb886e1f8e8c6849a8fc30d741c747d98b060ff23ead17906ba4d6a3e8c6670f9f1c9442947cd8a3210e23e5c7690e7e02520c5c1db01de062a3e0c36d0521148602085208f7f12642724751893201ac3a8810a8f7b18dc1dd417f80b205fa3ddc05500651ee62c787b18d7e1a923d6c4690b620fda3d3c1ef01f605123d2c0db01411c562a1809b039d088e34b822323a91b962d183a684f7142c8d742238f4a1aec35c86ad0d2e1e8c091822304f60d5c1ad8359150a299c5438a4d05f2120c1238a35151a178c3d3427b95020d7c652422384f60d841ad8bbf0d721e941a281230d2e1c0c13d835b0dca33043d181070dda1bac1238715074e0854111815f0cc217743d886e719c61eb43fc47b18d72333238ac1070dd60ba43d88b25198e178c38a87a08f631bb437586e719de2cc467187f90bda1eb618787a18b0210c238ac6ed10460d2c66686e78906136c24e46e58d7609ec1ad83450e2a1c0c1d1837f03ea1e8466e427b8e061a5c1a281230f461e9408386bb0d721ab43d683a3074e0dfc0fa87a115020d64562827b155629b452b848305f2091c1748a3d15a22b5c2f387a684f72adc1ac86ed0dce1b9424184db14c629cc24e824705f21fcc570858104f51e8628587a1235d1eb634b87a3068a1e9410a822302be) (ReplayFast.packedGroup 6 0x12d4845493d810a020c86e908f069e43fa49cc7ff144d24460bf87ff1222091c3044911921200a4131817f0ffe0d0449c8921119a24445034939921205fc3ff83411272231c46486570c8e457a49cc90902fe1ffc1a08087010a24e488891530cae281430b915e927324240bf87ff0682195c0148263122224748af483d876a20f248ec6471239244612a90f4921b282c2f388d0921324242ee817f0ffe0d0448888cd140e17a44868a209223242448889358be2179446349119212235c2ee83410bce282c486c50d234524260bf87ff12121adc5138a2d0be2235a484c5dd02fe1ffc1a0882d1212288446685ef048e27e2484c17f121217ac2f88247118124261a085dd105a05fc46888a58bda091c4fd48518d6e20b638186d0903f05fc3ff894b10a224041a08909020e048c49a88a9048e24fc45285ed129a1c0c416881f127a24e437387f9061e1fc44a086b70bfe1b42452c247114a24fa484c17f06820c2434b8247115205fc3ff894b127e24041a088a506d62532452c5ed0c5a1acc8c78583128d112e0408083089521861f1842690a3214449e883f10ee14ac49d485fa0ce4384189911c90a3149449d4849a222409c14c912682ff05fc4a9482d86821c0c416417f82fe23f441f889d068227840c2885d010a020c84945538bf216b20bfc55302fe28b241cc1070939154e2a98341103e272a2a9c55306821c0c061837f10bd19de35b86d08aa712bc1a080c30106154c33b8851214d1e6e1d792388cef27c42a489e08a9700a4131436b8e061434369429f89e620ca0bfc92b02a2219c1a088fd02fe0dac41c889d0a960a7c3cd89cc853f1a9c04080850052020c295818505f20d6436f90931ffa414c14f829307060d4c1898263210d152e47e815106820dac44e82f906b21a9c36f80810106188c37b86770a560614149854b1ffa414c1c1829906a642741b183130746200c843467782fe273411386f7068202f41d3867705e1210e11383a6907323f40bf834106d6227441c89af04fa18ac17c83590102021429a854b13e2405c0d18227218d20e60bf89e50e120d04416c0c306fe204611383a284ff09fc404c34b0885201629988728acf18e437e417f82fe159a394c43322d5159e44e836b8102020c41c43698c6e20220bfc8fd06b21a9c36f834102a202140418531100a05fc416890d05260a2c1b791c312260614134891109160da4278909904fa24721b4c53109b21ca44848091036e06d408381fd02e505fe0a8834111fa2014353853106b21b7c0bf86350516470c149838305f2067c2ad836906d6275c408826906a626fc278886110850dae1ac863505f209f4424854a86d30d6431a89a104fa152c0c2899482ff1acc298855b06b21a9c36f8087010201dc042808312be0a44147836d109a1b2426f886105f214c413e87ab2126419480b910b06d60da404681a302fe118c2b3486189b2067c040808310c226fc24588110e5222947fe495f810e020431186370c56202450189a10a7e0fa422f48058a6223f41ac86a70dbe0d04270895f100a1acc364884d051e18d4501480589c214c43538081010620b4147874d109a041c36488050d6213e4488495f810a1384298819f06b21a9c36f80810106257c4b189bd22f22134147862b1022424c14f8ffc937b02141ac86a70dbe20b448e829304fa0dcc88885f10bd2248448d86390b1216b41f082a9012224224b1c92b0052098c1ac86a70dbe020c8bc884d051e18ac40785f5140a204412a908692bf14c427083590d4e1b7c4af828f109a45e4451495f8c5623224a2c74f0ac9250e31488ee925b14dc2958976922f13f425249038d66463a3ffc081010a0ba43ff48ff8102020c2a08129039920fe0408083107d231635e80a6917714e4275875c914b02444c048738e220a12435c081010a40540d3904890cb1a9c43248698b0610c2433c0c3010e0dfc0034865a6b621662f8849a90232044447483f8a7a08840e5474d8a5a1a9c2708291050a0d2c3a648098c5626023dac433096d13ee242849c8897086c0e34159886612fa0a8c809107e05642258953004e030c0a2837709f605441a2889689f728b406180bd09f620cc38086ff0aaa08a432c8851010e02140419095215a42bc858907f2166157c30b89e482a305440a587b4907f254c414880982b2009c061860b828a202430584fb145920263818a2c8c17030c013814502b2182a2a5c6df010a020c1aa8ebd0a951ffe31e82bc8ee720fc144460b8ee628b2217c289061e10d20acc60b12a6112c0ac842f113a0d8c3ff8809109223f442c885d84fa287242cc085010621640a8909290b3020404280831ff641ec0d490328fff254c414842e8c1710bc0ac89530c161ffc414c829125518361b289088c1702040ac86fb010a0af44a9844b113a0d6c29186a70dbe021c041865910b2278450e885d0c16425c3068291069a1bc44d785390a7e1fea42ec08310ba40ec0a590aa90bb020c04090050352420c0a890aa8c171b7c305861705260e0c1aa82f9125521664a9844b10a32274424c18513c1210615e80bd05e91d1e13e8747097510be225842f11391ffe37d8081010a0ba415e47ab8dbe0d643ff442f885e0564061837f0f55206614487250cd120460c289d6901f203c50a863111dd203e312862b11e91eae3d588098df2))) (q (ReplayFast.packedGroup 6 0x16b2790c6270c56296278dc503094d3c5678a852f0a622a7a78ccf1919ee14dc5454f198a5e14c45414f178a6e28f278acd650a6e2b42789cf131ad614dc56d4f138a5e14c45524f1185ae4662787cd9b0a523532786c6290c4e351a5f6cbed0a4a2fba784cf090a4a14ac5554f099b2a14c455447e38c4e1f8c49c4f078c6a0a3a404c8091045370e2418dc29e0314d478045998b324642782c5270a5a37a2781c633079a1dea780c5270a5a2b1a77fc5270a66358a77ec4850ef53bee1e686889ab7149c299852d1ab53be6293852d1bd53bc637f86070dad3bbe04881b89ddb138463b4eeb8c0e3ba628686d69dcf17542c882629dcb14cc14442e785ce212a771c20107251dee355877a9dc31b040a084d09dbf17ec3684ec78d5e3b1a76dcedb050926fe1e289be9dbb13742708dc69daf189c76b4edb876a1f6276cced90c6a18cc5f14ed9981e18dc6b64ed78c5618a45ef4ed581220a4419984549da73b4c76a8a990a5e2aaa76ac5310a6e3512769c5330a5a14d454e4ed1809a027a767ccf30a6e2a12766c20107753b2e314862719f13b2631486271ae13b1e2f0849a9d8b1af42e84abb89ba2aea760c6db0b06189c75fc23708613af62b291b70d893aee1b28e8895c71ac457147558f861d523a2c4e10e8a111275cc17b03953ade9c186c89d6b05047354eb38bde2e4a758c6b309351d162a1884d10aa1fd41b687449d5f1af42664ead893e3aae1a588229d53124c0194ea787c2154a752c32d1d4707bc07d81949d4313744394e9f86da15a274ec84d09353a6e147884d08893a661a5849e9d2f098c2ea4e9581ce0bd2749c4930d493a4627084a09cbf397c0bb4e8f8c4e1fba745c569236e1112744c74122f13a1e0f380c69d0b08043e04e8386760ca2740c6251c3d393642686c49c7b108420885d49c5f18943138e009b1738bc3168e1a95c7137c43949e595c62792638c0d1040d1b660f186d88fb3189c3ec4917810239320c8c1df032115c60f685709223039c9dc46cb807a1b2a38ec62f0e39144e16485128a231184288450f80ba143a277c03709dd1fc629c89168dcf07cc2aa461183e6065228ec8bb1c79130e01e8d8a85831c1c4ce42b98c4a2442117c5df0fe1085e29686e6841b07b4308419d81ba0ae20ccc07b00fe3b3403e83111d7d059e011937f004203143d7926700c2017c0cc816701de01941068025101a085c2308c7100c6067416084c3045e156425781db000e4b3496a851d06fd0a7e380829e928718dc4a14e798236247273bc6df12a5065e0f981969ce7007422042a7a3120a9a736c4ed094939ae27c84ce9cd3178c31a87a092c721544b14e678d42175a732c66b0f9e1112731c6a3065d39861d583f89cbf16840bc4e5d81ba028a72dc1f90aa926f611689bc9cb3454c8af861722211f661e687d89caf395c72c862f0c5a35b272cce571c3218cc6bd4e578c4a18a43138d6e9cab2fcc3188db49ca314e42534e4f8d7e16242e84e4d80be035c063467b81ae19ea119c2330499095e2c88032847308e412b4e4b83ea0df2724c07b01de076c91c49b38c6610d24cbc9b3132e137c4c849b389c213744d94e478c66463a722c543039d390e29f84aa821b04c43ac921f02193906293848508851f063e085689c7f15bc2ab4577819a15da71ec06100ca2cac2674e3ba4f604c271cc06102e938de0f184bd026137c616d835d0725362e0d480cd012926c62248094821700f4066810a8987151c062806500c2017c01280210d361a440cc880d0f5e135c25e84c3136134fe429844499d709f48b64ce58a92271a669c6a30d2e135a668c6b10d91331e1008568998712f413688b299530b1c95f495792ae0b6c4d14c918c7a1bf2638c05f18e2082a639c0bf05e931c6031805f004a2034002c005042d13ee29384fa98df160c31384308bb31a7c34984d28bab176434985d4821706a40854395895e155a085c095072a042a632c1fd02dd318631c85ac986f00ec0358c3587a20b2c3974c2f8c6a10da4cec2e9074d20b64ce88b0867b1aec19e882c9763120c2214b398d760ce453c49bb85be0e4a347c3ab0d1d26764ce82551215256e32c85d88c370d142868b2b00c20194267806322aa452c83990f3096a186c35b86bb1376243c12a88b28c374554032914b00c241cc25a84cf0da61b5413287031382256c30d88b305be4492595c0c50aa92c9e02f8fdc9617452c2dd915c95d33ebc1378fb095c709c413990ba9527412c7c08271208129e6031806105f60cba53bc5890bad29c60ed81dd23ad29b655e84df15a12796864826d2185278e1dc844093ab08ec13141918a3206424e5c1db01de04d24dfc3c70d4926f6163805a8edb076c07781a10a3d0c6618c8806836b1db40da49638d5e1b124afc6c10d4924f601a84269273160c21a491d866e478248dc1eb08e9154e2c485529223191c2c384b8903f0f641f380328d9b18d41ae82d705550dae46b817f121224e41b5891b0d9a24643f8817f1212244449c836b0d9a2464316891b123a1c0c40e883b0682030c1bf83a105a6199a366c24702fd0dae5088255068224441b5817f0ffe195c1a0881f1212244449c802904c60544061802b010a1ae401a837f127a1b344b18a1d12be191c86f4963a0c2440487c90fd0c8e12d44df495f81060d3c87889cb20a2) (q (ReplayFast.packedGroup 6 0x1aa906c3e30edd08de11b89b29e5714b42708f2a8f9f1f3c24d520980ca018c87684bd21e520de41b86c4a40f0be41b2831a8cfb18f438382e90cf9481635f8a78a40318e48ffc3e30aa527a62578997134e136c4f444f38d7213ca337c09b0cdd3c267808f089273189c49c491783f2245a365c0cd0d951c76297871ca2fb1aec8be471b80b21c6a538c1d314e10bde06e82f6a3fb07548c64f078d523c1a410c6a9104147ee294828489e713cc367503385be40cc42c510d89fe39423a0c74109350e461ae82db07213b8610085310ac9117e040808708bd3416180910c99eb0d941c6476b82823b84351876a820b1a5434b810481af035c05043dd8b160f742d6420b841633d42998d04a3f3149c29989769dfb149c77e51f3a4861cba2e5c5cb0d4947b611086c6a3d71afc2eb51e98c5247962978ae29b87370c6a051d789220f22810c6c12041471611890b08f730bec3dc519184fa0a8a105c5270a5233ca0c4c20b232206223aac5250ea946fe1ee848d095532c631b862b196146f631b862b19f93a4e35e8e92a373162c22051b78236073a8dac52d0ad146c605e82eca35f02fc17651ad85ae09e28cfc35d23270d5c5df5191851a4a0c14c81a4a31709f48c5518d81d604c28bbc69d204945c6018802d245245ae4068006a2d30f14220495f92be40d688690349ecb0d747b251659fb6448c13690f0a2c7046c0ba511b84b642c274dd11b184d370e6788365191d36663538e9a92bf0bec4af4d919b22370c6cc515586b20d74652514b8d7e0c04352512d86ca33b2893c637055540ee58f8b3106ca2d0a722d03b1c89449619780ff0d49446e719827d19e144363608e92a203045401950c985fa0bfc01948738d4e3d8c4394301860243221dec04f077943fe0fb8176a1930c0c01950c7a1c612f482e4fd39fa612f47c6506ba0d612f489650b7a23645941a790b6a18714bc2b450bf8bd22e4a85dc62919ed3a261b283571d1133964f68ce513b942e67ef90b5a24e09b487a50b38326071a108c1cf039a08443d7413d827a05c20fdc21103f542c636091e4a15f44f428c909e838b071437e50ab86ae0d5207cc53d0eed03de07b80f90d493f460f5837a9e1f3c3c87082711fa119be2a1866ea14f28a446985e914193c3e13782731f79201635384dd10091c3629e870c9dff3bfc7874025802e009402f806521330fbc21350978f4e05c284ac6b31919423e29385331895422e29385331abd3b6e31385331db5420e35f85d2a1031b6c6db4b3f8bde2cfa41cc7f5107141fe6fc85271b6d41f635b87010a0e47a26c8c4850912364283dc541094d41e62708dac9b13137c6c44ae38d4e2b8a839c5291acd3d6636d85291eb1419e35e86a504af163c12b506589ba373a82bc5ef16f90f6e1ed84aa9a7f34fc2184beb89be13845f550498c4e4122481c6270b0617bc48150558bde2dba389c4df0e25414e276875ca0a317bc583504f87621f1269fc30f1a7d41362c1890290d321a42224edb8d521b6c76d504b8c6a189c5f950498d8a21a68c68868a08b20744344ef99d561f62722cef91b49026609280991c8940f61da822ea07714b42928d9a8f03150c3c04edf8dfe1aec19c8ede84cb1ae427b82649e7713dc36a4c119e7618943158627182140e62968bec8f0318ec3c050378db608dc49c4ed985520dcc412483d907a19aa6fac6dd0db637d260ec2df183916f62c386b50c8e09542de44b987be3d4a18cc3190971114621984508943041c2504ed79dae3b62760c6a91d8113462aa84d08e271ac438950358922465a819c7cf0cd540961a093388ccf0b64333502189221a92803c5f105b239923b9c2db0ee50d1e2868347234540167b5804f0399400e19f86d49fff36546914ffd85b6199a39ac16b0e693fd62998d689f5f08c42eb4f838dee0e9a7c0c6db051d3de642983170b793b162c48ec49e9b05ec7a6476f8c721dba6adc6bd1ab53b162018ec49d431ac47504d5b8806175a6a2cd5b1a893dbe8dc86c89edb3db431b862917e53db66a4862b17ad3dae0e481cd01b202826cac485230135166a2852f0a4a350a6a2cd450a5236523d8c5890f613d3e36d8f4e9ed33da4314862b17b93da66b386371811258e1a589629cab3954312862b17e93d9e16c82a29ecb0b5c1c64e918a5a3a427b1c6b30d5e321a7b0c6a710e53d7e05f847e81b7036c1784573810615ca10cc219039e035c0b84f5d8d661ac46204df78dba1b6c6fb4d218dba1b6c6904f5b8a5e14946254f598516470c8c04f459e8a18a47abc62b17d13d1661086371afd2f967a2862b0c4a30923aac5490eaa45aa5f1cbe30c5218ac3128be49eab18ac3128ba69ea7150408e850309593a9e312862b181531ae31f8ea6989b31ac2948c4c9ea305ec2434f4f8dba37e27a6c1fd03913d2e28691a09dfb1b7477e4f47851e1f141c944538122114a1e3c3c70b593d167188631184135ee29685251b2d2f8e5f18d7b0c6e30727a1c5310a5e2a825f1c62f0c622f8a79dcf3b0c6218b46074f418d66322a79dce190c6a307204ec04b01393ce629785251abd3cde298852515953cce2a48c689e6314bc2928d5c9e5f3cbc292852f1ac53cbe6b585291bd53cb66b285291bcd2a26544852515151cc635387309e574d243644f298bde291a793d18d0d893c9631c85890bea) (ReplayFast.packedGroup 6 0x2842046cfb90c2e3f12024c0c30092023435f837e811b02ec046812d009216bc19f80c3010e1774067814b0ba21a7c26b837f0616063c0c88ff1097a270c45a85ed1371064604181910c2e3fcc7e58fac8323021404186d91f3d063e46489f50bda28520a5c659019f012406185dd06fe4964516408d811a02ee05d80c30aaa156435e80cf0ade11b40c840cf891613ac26940bb80920cfc06185dd017612bc26484c50aaa033c2ad89db031e11b40c88495094a1d740a5919d04a23ed4937837a84a3021c27187fd247648947ec41e58346081a0c8c02b0032177484c418f8a7614e44518a168177030c2ac408d8092021c04280830bba02347cf8fcd1f163f3c28c8190811b023402480c3004e02ec0c7860b06f9063e04383211fb102ee2ee804903220cfc0618027017610cc0c781450d7e0c8419385d50cb21e5c50b418f831e0646061802703220df40a291c913b5064635f8321064e175432c879713b5063e1d784610b5e030c04184af031e0fea05dc33f075e118402485af0186020c05d83f7031f1f7490b837f06160c9c4de8f9d0a323f0a05dc3af08c202ea046c5af067e021c0418f891f323e5c28c8467075e023405dc4390fca4aac1fb408d9f32021c7cb80831f1214644ed86b7010e3e5c0408f71017a00ac00c844708923e4c1f7907d0e3e11fa024c33f00ba021c0408077010a020c5168fbf02a23e447f081e501763e247b88f8b1f323e5c28c8467075e012428884391f36112412984191f2501261648519069e1fa43f380490f261da41288191031e02340078512819f030c2aa84f30ab102ee2ee8fbf1d2e05447c885af0102021404180bb1ef63eac7e7834f019e1f5c921818b034e0c1c7c240cf810e49d47f840bb8b5e021c042808308ce12f40678fa91f9a0d3c12f8083010e3ea404087d7248602ec0c540cf8b5e0204041850f0fae490c17080cf1ee60d3c077819085c3143c3ed82e1097a119c0f08085010649547cf40cf8b5e143c955846703c2017403b808305923f2c95780cf1f42152c9a685d49f2316bc04380831fc63e947f08f911f963f9a7f0c6b70bba3f84380856f0d9d3f8606185549f97076c07784bd243a143a74bc6b70052177436886ff0cb23a5a7dfc6b7017a020400c80850052177419e83390da21bdc37f82f5057a09327d3c0190ffe060a7cac6f705791b6607786d91f9d246647a8a1504fa252a451c9a913f6021c015801913120fbc1e684331fd10cfe19f8a2d01063e9c0428fcb010e3fac06185dd0d6e0d147f6433f8bba284495c8fef257624642f180c3004e00a412d8fbf04ca0cfc0a288a31f2a0c4c7f0834706f924667f780291182096c7df82550672246295dd2bb0bc6177c46652bb93f2179c46052b993f6178c46852b78866276a7f7c0831f4e02147e580871fd6030c2ee92b71fdb1b4438086ff0cb215547f78fed0c2e275a95bc0290d76197412e8fef0b663efa129c65904a6197295ac63f0b594ace36d86290a6e0a3a958cd070a622a12793cf27127141ce298852d1559347656785311bd52a2654485310a5634726f4cf3920e637a279bcf3715aa14ac6f452ad8db618947b052a986c214c414752a7879a24e2952c7ff02fd1fb631687eca54748ec3fe443d887a4892950c2210af94a7e21e806e8ddf037422d86eea53b07848c6442f8b0210ba81bc627206d1d063598740a537265c4e2522180824882300c3390c014a6607a8610a52f1b7c1ab9198a3230d648c846898d12393294ac6df0e61341629f83e9094920f66828032863720f421b40d384aa0c6a05ac05701a60afc05a51db8d82476a8ddc6b10a9246ea06bc04301ad4a4e026877ca52345ac1dc8006a51b12243da509b8d662162736c541095538a62458e6c9c2b01f403d909a986b00ec1d68449186a01a606580689c271ad412a92068e5745b41b2872a971b14fc2564b8b8d5614d41474b7f96fe38545c28b950bbe2e323e7c7cf0cd52dfe7098b8b170617945bf4b8b8bc217ac5c54e138bd217bc2f88e129c2b38a470f85e71c2938a62f185ed1c514a2e2a580c6a51309b48095287806e024a941c34102ed4a060778130a4ff17bc522527d81de06327f6cfed0a323faa908c1d5242149be091926ea4ef12d42725275875e11841fb5271806e01aa937c1fd083a22ec384853909fe05e42be8171094e0cec0fb926d81fe05121a9c2f906a549ae03e807b1ff549a632085aca4cf0efc01a52638306498617d833500a20c22235c46b0ac5497e0a081768ee315243b8525d8e4e3342279c70109e53cee35c8f3aa4b74324019811106113ba61a286ff1dd1496619c8796a4af163c20285d6a38b0cdc17d91c50f6d209e2f5862d0d52209c340867f1d7d493e09185030951493608d8218a4970d8c127832aa4930cd48f0524786b60a3a88dc70707491ede19b911a88ef1edc23b50b580ce3c3c85a52458a32421a5a6c62f169948f670d86331af948de0f38083250948b60df8194a3e700e407681a101a206348f9806a83c7078c259918ca457119c2d2522588c20ebc1fa461988921862638c55f03b231c207dc0fb0c211d4601c8750a4430eac24c83cea43b1f6c8d48130a4371b044e35137a28216ec89b4e8380c6018474152158a5e158a909c18504d13c6e2a0811d1e350c6e17c831aa4230344102920fa5c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e3538e79108e244c14188e710c61f544ae43fb91fa227419e84390c160a0473b80190d4e0a2405c898f01220fec154460d8c160a0419e8e7700320d0448484e30e0e39e40838439034a18341d381fd044e1a2c21c86a705220c7c44e8eef131d1a2e35388e511d213843e0460d921239e40d2833d0872182c1408e7705a6275c49d88e700321a9c8c5442d84fa021c0408077010a020c16d842d0c1a441a216c27d221242448319015220e10b40ed80ef011e0d9c1b2871a8ce326944c289671296248450a88f50a660d5c17c83650e45143e05e824705e6020404283371cf2143c4c28895123223d404890168a1f0cdc00c80850be222ac464850f05b622a413e9104834b069443b835910dd182e237833c8be71ac440245df8c6618a44fa45598ab2137427089b48ab3264c26f89988a97006443685e91119144e24184dd0939144600c894b0be222a2287c247114113ce47a8919099226121a7c63f069d13ae8bc91c122d9138e924890889ab21e44b2895d12aa24bc13e84c9810e02040428083012240647fd8433030a251a251c7050f3d06961af836106b624bc0d288da86d30da4441852908de21ea21cc4390a6a14dc298897308bf11cc4cc443990fe14cc296887b08e622121b4c5310a5624b423989cc869f14fc1f4845e867b00644ec85f111710c864c285f1115d0c661f18e2885cb14e427e876285070a0c4bc852512ed0a0e294852f13990a061b4894317d1097e8fc89950a5225ca0d2c0190ffe091c034c069118217c44fc40698f0a006201ac4330c520c6425b4019945a006401585dd00d200d40c8c3451e7505f61388273208101a6286806880db20a448040698d6e17741a286d48093190c8ca401f806e17cc03482e50e6d006602485dd00da05f400f80190d7602f4040808524b20ce417a8f950da1006646b801f0d7605f405e80190052177417692590672097c126825b0cb2393a00fc345003e030c05e928b02fa021c01380830bba06440d286d10d7205142ac865d11ae09c4879905f21de421c87690f70b623f2a12fc5dd216906962ee80bd0dfe0bd485a88d683231adc3cb895a82fb177419e834110a20daa036c94d0322234403687ff114a2882036c02904be096c02488d104e2285c0c881a500da20fc4f58273003202142ee88f70c5609f41ac83352492060c78581291c9e26a4296817c84bf01244688271142e06440d2808504be1ffc47b827d066a435a12fc8d10bba097c51086bf0bda29dc4fd41a580ae030c00f80bd010e02040428083251605441a090ef201a421c87690d720be032c01b8461075e0a0c1408e488323234450b804904e2015c061801f017a021c0408077010a020c4b48191251624944a6815106ee0d9486c9089201e43ec83090f905060a04065803703b603bc230879a832339e403640cf81860dea036c94d112e234450b804904e609c404280290bba0d6c036825b04c6033c727864503220694384834f11ee18ac13e91910f2a4b7c18684bb0d160cd41a8910506c60c821a7c7ff0cb1069612380bd010a020c17688f704fa4414848830710d5064644b8a17018602f404289eb032225a41148201048e0bb447b827d21890646298835b142e06440be86250c5628843ff88f68323020c19a89db030a3b0a0bec6450dbe285c0be8819144105f636f87ff231623da067c8d1142e012413989fb0d5217b43138a2108f227ac0678fa712d1033e298835b0dbe08047a3406d912e0124067806d02fa02040428083210a40240d38307207d01b6043808101064044036908c82fb0124040808302fa3fe40c289da82fb09f40658037256e1352067c057010e020403b8085010643bc806908721da435c065803702fa060423083af05020a0c91c4049810a00a40248191034a096c21c80cf142e282c4a6824711ee09f432e834e887306940c880490bba097c35d84390e0247c221cc5dd0d7610e41fb86f923e10fde31f83f6887302f423f43fb90ba254a1fbc3e108bd0d3e1a785b30b62436a1a7d1150b6a437a170c6bb24b1097623c8228834b064402480bd0bba393c1fb825d009206442ee8e4f07ee0b4c1a780bd010a18e4792867107960b84176833d066a0bec50b88f7129a0c24315827d2322041c0d287990dfa1ec43fb85230946120424f89a887ef0d3c32c8247010a180450b88d1129a23dc13e8fc705ae25a419a8fc8869f196420e8f248643200c1d1425d848e0bc20c8c0490bba064412e80c3003e02f4190817f0ffe4a2c19fc6590ba90c8612391b084bb064412e82e1848e012212fc90d1441097605e836b05d906460c880c306fd09462988e84832301240c8895312560944129c24711f909461b28a1d010a09f488382d711ad06464b78081010a05fc32082bc811b439c2da912e80930124046418f8186063a046c08d1459063e0bf837682971a5c733408d8bba3ba4061801f017a4a2c0a585dd12b602320a5c6b7011901262ee804901771aec2869002811b4aec5084049809227ec00c802911a2178c2f68a0b14421afc04680bb12d21ffc12640bb81860e041bd408d923a0cdc17d8149065901260468049017627cc50580cf140e17b446340cf8d76177492c40bb811a177450185e30bbe234435d9259144d0236024833f01761974014825d010e3f04042808d1f8a16c450240bb8b6a) (ReplayFast.packedGroup 6 0x238617d903491b71aac750427f8d5609fa181c3032249114e298845291b318dc803474b8a5e1d2a468c55b2071233602891cc83cb03340f248c983b64a02463c299250d23060f8847491731a5473148b5824e045c12b46618cc2397a344c52f079a138434448af8246414a454c5030ec50e261c48e8a878718f41e146b585164b7c1a940d38d6a034a452d34919a1228e35884e10a5a3dba428c5ff10a1228609083e509511d5e31786648b4349b42d084a68dcb1c2437287568fa31f4424d44a18796128244ac5331df5223629e92a0910b0d84318828491070f2c792487f8bfe3d2a3b5c7070ed521ee3188f6690f338b471a86471c65047e19b925b023e478243bc361012214dc8c482aa87c30f843b745bd8bce16f211dc23b065d21be17d895e908b1b7c17c884490db137c668486b85d6446a41bc4830d6220da42ec85d236d218e0ea820690bb14f472d4829905229341ab8a4a90530d741ac8a7490330d841af8bc8901f1b7c923480588ce157c25883f525461392056c7d70e5e0fd4056806a8b931724638475181da1d423e6c4630f99200e3828341044e26723fec6330c5238723f9c04b013d1fa6864916b0d49029e27c80a68f971384398418d807e03340d187cb03191f9e016801b04991f9631d870523091f762f8885905be4daa3ecc3cd13650fae1f58e428fab1a1c8c7475b85f60cdc3ad47c19bd61eee4f086af1be61acc63a86b11b8a2774356814109ea1e7c13087bb0922101426947bb866e1eec028804702e91eee019811112391e7e17d833721611e6e2018a768f2f0bec2c4895e8f2b021c3f947938dee0e82196c6bf06591e1634a86a306591dae17483a08c43018c310476989163412395c3610c6e3b521efc3df17191c7e1f184a90d3e1dba38dc5ef16c9110e26e84428d170f2c21b46718a82129c20c8e6c8887120c1e685330885188e34a8f1b0d6e37ac34586950d7a373c338884d0fea1c7c696871b103a1b7435f8c7d0d2239146d28bb10796188c37e870b1e4a380c1e6846f1ad51c8e1ae8f068c471a9c31187d5181a19043218e031c1a1f646b5471f8d2e409238dc6fb0a46150c2a08d6b1b4a2ec41e583cd0aa6380a345c6bd1b9e1afc63e86950d151b6682b8e028d1745e4338c4d909ba473c6d24115803604547b5466381ea48b2051c45901451886118854a8b9f137c2708d028b9711bc220423b8476096a2e4c779259e187a080c101020617242e786a48b8f171c2e5461f81a201aa306d2231ce9182e1ab872a8abb115c8d942ad855a0bc20f0c1f91c7d003e0fa8144801b078402c8313001a4abc97292f1001e016a006c00b001a15722acc07d05924aba2a5c3310f75146e15a83bc8a230684852450f8c6a18cc5f444f39a4a138468444e389c22e82263cd3719ce0d9464344c1990634cc1b28ce28977131c26086a488bf2f545d48365177d112e6878d2d09c2350221ccc27181a13845fb442d960e17a460d43f787561eb2099c1d5096a04ca1bbc0cb0a350cf60ed91a90ed20b440988621031909461af8250802300441fa4273867a09cc7bb826f1ee909ce138827320150cf680f92891ef90c8678790b8861b27945748fb682fb2a4c0be8f8704da411a12fc101032905f60be826f1efd094e62f8cc106ca343a0d2cccd18d20d9468d4069835e1b3200cc953034a094c00c80690c160ddc19e86dd01860d64216896512c218ac79283cb06f6097c1fb830d08f20f8c242877b066e0c82216c253003201a419e86a711ae0b5c12f8a1d06b21b74315918a84a7094c30543f792c248044ac41a586ee01a4305833d00321a9c3ff817f09c639e409181a507ee23bc475886f11b623943068185090a0fee3148f5887ef01a43ff860b02fe39e42718123087206941bb833d0dba006435383fb0c560fdc4a0871b10ee3c9449883cb08663b521fdc0690ffe182c0bf8e7909c6048c21c81a5020e0ddc19e86dd00321a9c4d08a0508de1214792828105220f2c74c43f784fa01a43ff860b02fe39e419d833d010e0214041910b212610cc0c2868b0a950dde00c85e911ad0da6219809120590c8626c80c30aaa1dac2ac430d925e1a9c48282f910521eaa12fc0810106149c292836904be11bc08e8283043a071a12fc45f04bd02f6353919880d30064034833d00320ddc1238321088e02f427988950d4e046c73c844b0ce102f619e86dd0032091c40783210a521a9c1fb828b061a10b42f880bd11520bc400c85f107f609f445043fb867a10cc04380850c3e198c88443f7803217c412381a50236112c45583570a210c86190898118d6143a190c321130a31ac1fd4321848e203c1bb80190bca1b641fb832109761c6e63589408977177400c833d0dba1a9c1ac827d05160a2418680b92322198c25d857f07c24ad21fbc52307ee097a36cc0190bca1834475468b98d621ea306cc6b17d1143e00c8a150bca2812190c32100310fee00c8935119a17a45034377869e0cf406180bd010e020c123812309c6143c179837702a210b4288860d09aa0fec5f488d910de10cc1b281852159135626a88e08c1b15042b9442d803228542f888c887f7021c042827d085a2614490843306ca444a19ec33d11720fec00c85ef0bd2274490089d287f70fec123860b8032235c2f78a0287f7183400c860b1cee0a0434581a507f5)) (q (ReplayFast.packedGroup 6 0x233c17a825520ba438c25a90e4915b0b7c467487590fa28a2250d2231191097643e8a291132249c43a88ad04ba138423c89ec84bb14d44a29179109a1fd412e85fd08de25fa12ec06500be09742508426928b261c44c425d818a02fc030805f04b922b643a8927113222b44a2425d84ba05c2456c8ad130f25ac29a84d90a1245e44f6893390aa080474f48ad92d6018c23c846f13da332445684e1040224ca4a2c87d10ea11bc4c3487592d621d423c8cc90d56249c23b806100be24d426c850d145222648bc884d2566286249bcd0922f124d6183817092670954860485b89c2216c74846898c661a22440c4dd24ba14d45ca487d868a11da436c50900be01843bdc21d23c51c9e09181708b3316643bd42378c66160411b466186ae24d223bc47712d6198439389ed126e25144c889970d6221b442a836d126621f410088811dc124ce030805f1a6e27b44c8886d10ae0e140fe8e791216392449949458e4e031405f84f91bc61e2408d8228926f031405f806100be140c3c48177023a08a2393c47713561424393466188ee19844d388718a061c9e091878888ef1984514872713da25ac24a806300c2017c284878902ee041c08d81fd128a11dc26e8cd1126e41c4878884d06261fd459c887088ef14243c4811b00c2019463284771cd6271a23bc96b0a8e11da632c11b12d621d61af835710e9251602f80610e4e27b4284817703fa1e24083896b00c60ca453c8363243624de26e8cd1109a215c3fa838523ba144a393c96b00c2017c29684e1126e07f41008de302de36ac0838726926f24dc270855b128a39e453c86ad1e5622060328cc9219a018482d84bd110124de270896b18ca38e44a289d5121e1b2442b8385126e39261ab8cc386ca0e3a440c96b00ca018c030805f1992220482d90cd217a3ecc1af8cc31d6d2516270852d00ca018427c8e6b0f12151c08389449c7331944b581fd040236ac6f1c06100be13e40bb4dab80c2017c4408d37823605ba632c4e10a5a018402f8cd1090621343fa849d020e319429684e119a2342674f885499570194030805f1f1e12f47eb472799a21c9c2894b398a6a144a330cb390cc1217e35b86d28cc3198430380bf05ea25ac062806300c20df4511892711a60b7c42f46619e76031405f806100be14348b18660995316047bc4ca78c4e41125a0c62516812fae295880e972b13745d849d58d621acc487469d8d421a5c34e86a313aa175a367c50323961a8434b869d0d46048c1a091e109521e24367815113aa0dac0ba841f081e175a3c4c05f1c711b3e8e586a306821b3c3c449f397360d8453247899142496c1eb89f28d9f0bf48e545018c0a0f8c28086cf0dee1be43c446498c9219925a5c54109592d063238664967f1a4c34a85010ea52c76281871e960b2fac5fc84dd17dd282e0418e8686e70dcc47a41c78f5e071a12dc42504b5274e03c807f20010cb68c1878c84b708c412d8a0b0462011c02f811102362c140c18b1d0c7a0cb4061803323ea10044e9867326fe11bc33d82bc865b282c0ad8047160a060c0b08b1d05820c148fa837b06592c760238b05141608c408d81110246017c8fa86bf163a22744fac019140626bc50e89530a6a27d22bbd0a9228e434c81381db0aed2c7612b803308022c4e32c85d0960b08c4131841d082a26767928659133915de01f81a30aed20f626e8dd689a71b0426985d90d361a8c41e4ae985ae0b7c6114a938d521aac6d5490d8d62243253ac07d00f201fc80c4a4b85be0b6c5174a2789fa288629c84ac942b45d42554a0b941608c419b82629423378c68d82df16dd20f6810883c941708c418482fb04c527ee35f89fa940f12644024a05920a12a24fdc2fb27e10f4e24c804107a527e6258906e93eb0d6c76049f3a2ea493a4f5c0a709223aa24f2c21d0a7a07223dcc4e116bd0f161e287b882031004080803293bb155426749d989ba13845b249d38d7e08c42e8858f023d273603e807f222d270e5ca8b0505b62d024decd31167e34f2196d1ef02920cb24dcc52f1e2d26d611682c7050d183630681309353181479d494192822a8c2988d68934b1a9c9ae499d8bf2393a4ccc4b31191097e0f8825e932b011c328461d818207d40f4861d245d264e91481c6931f47841bc498596262c742708b0e92f3169401d929e92ef25dc6b88637182525de31a863317cd25ce317828a92df140c1ef49698d5218b440749678d5240da4b0c36523ce24d24afc4e109f5257635785e90935256e6da86291a95253e7948ae088ef253c49389ab113227741b28535030a121423b495592aa1de223bc47706a525668d9916909a5255693d88c89297119497249438a623b324a0c52f0a6e2b5a49dce3517320b7c6a0493586ca0d4a498d2b10a6a14b4545492f994e1384655492d9a9218946a5492b969618b45a749259c62189c71049219a62189c69c4919859a0b2486b49138d2e134a1a8c35306a223249138ca881fb03f4007490d8d6631a2484c6b11b8924160898121006507960e981e4920318c47fe48958c662252326c0e50c99029e35e80a691fb074c8f945c98076172247ac62b232123be294928c816b01f405a48a18a062282446c709111914fe07382ec87b714fc1ed4189a4820622475c0cb24e123a635e925691cf12c4915476789da1d9a472c07924d5) (q (ReplayFast.packedGroup 6 0x20244d94167912a39320afc09b0cde07342148f50811f023c6374125908a166c72040c584fa10ea05fc35705f20d94359920711b60d4418e40978d662692047c3731049019600b81252201018e1309082802f023c00b8343002e071c30d808f23923392030c3410e12204202fc63f012d005e00b88d2804b452487885bb22b1008e3518912802f06cc4f6808f068221c401184d9002e492453c9205020e28a490d89ab141a429c4b18216802f03140478341004628a426c80170a461be40d989ed06fe0e8c0fe8937124d008e0d9808f068221c4011839b00ca01845958e6a8047023c1a0805f00c205dc0fe80170a4606cc4f6806300463a0c53c83990d5a0c842ee8a291a121b12011c08f06821e24083805f00c205dc0fe8871002e148c0d989ed0046269c01289c5042e1fd44098568804b023c1a088710046269c4918789020e017c030817703fa005c29181b313da019473585470aca204c3fa849d0902029c504825505d9008e04783410f12041c02f806102ee07f443880170a4606cc4f68065004639ac2a38565102a213c8bc874f1215008e4ea81fd011e0194031806100be45948a490f11fb641c41cc827122763af418984bd121d00862418844802f09cc438805f00c6023c0108017073a0e7c19081b3052e0e6c2109164802f023c1a081b3004202fc0b3806300be005c01186fd004a0c842d3824d192205aa012c0bf08ba0adc0af802505e105ae321847e8043023c1a0816b052e0834114830d018a06cc2ab806300be0e4c138802108420c82010c0c5011e1c1c05f802126be0bc414a81950842023c1c0806120ea10642bb4229811e059c05f8017004608a437e439380c642f4068806521da018482f920921e6108420c89c508ce43d487585e90d1d08a61d382b704520bc20b5c16b011e017c1a083931f6505ae14b81b308ee031402f816b0aae33947ee445d811e059c05f801708ba0e7c15b82f10ace194223bc1b3052e0e6c02f808f06823f6a1cdc9e925350e4e14b81b3018a155c0fe808f00c2017c1c9834102dd0e4e0fe8297061a05945938cab138a32ac0b3806300be10841c983210be2184c4e0439380be10847ef430d811e018402f9282852f019403082971cd50bb603190f0852f06cc595420d811e0d04106420f86b6209a104c2d90f9d02a610780a9041106ce0d982738682023a12ec35b171508a62b3824c836714240d9420d811e018402f821b1a6d071e28581b3811e018402f822702ed009631d86390cea00920bec647120105762f286af02b9023e23b8337011d057631286470fa1043e36e91fa811f11dc493815d0452071c35386b3060e091c047810f07c61834186410f92d6019403188b11346238c0d985f10fba18c43e8882d0c8a17e42ea408f817e0bb44b5806300c2017c00b846f0c062c744b880a108f222c4471863704e627b40be835d05ae00f404780910a5e043c14b873300d63e347298fbb062646620e3c22902ba071c43e86030726269a0e3c15d08ee071c114892708ee140c1c985f90c0a282410683070a3908a623b83451452005c011824d08ee0c1c0ae89270d660974114899b116217bc24d884d103a31bc4cf42298c7a059c06280bf0a060c344b7851d094607f430689ed04520f2c8e786950d3e33941cd89b71e62137c452439b80ca018c1cd85dd0bc217bc2eb88c287371acc24d884d103a10dc319898a84bb249c3598477060e0e6c186896f0c1a0f2c12e88cb130627dc2f786330fd509761e586b312d609743f688bd0be240ca306cf53144e33221cdc15d13550e4e032805f0a062182186c06100be140c393425d8c5a18bc4bd420d88ee0d1410688ce838f0d144d341b392ae238a0aec1b308f2057408d81b3124e21d435980c5017e008400b89ed0a5a1384364885506da097423787430142071a12ec875048e09744ff85ef11a50976123892710ea06cc4ff86b313da1384364884d112a11bc4c541b3924e21d44b586c3036605740b3825d109a0c344f684e10726232c16b88f1048e27dc2f7889513061c2c024439389c214b44b582db05be227c12388bd0bd60e24413430d90da057212ec06100be45e426c84e10ef627b2106c47712d60d144568a1e836721f4493815d14521acc0d981fd043a27b40dcc52d09c2342436441b38236018402f81710a1213e44e386b309b21b2442687f513da14b40d991af0e2a06e42a489750886091c4e741b98d9221541b6856313d906ce26c86c910aa0db44f6856300ca018c030805f0a92431c7e9842120d609c445b415d924e097443a897f110e226405f82f500be019444584d912d611dc359835f11220e4c3e3884f093617743e2839b0a6a01840ae8171041a39ac4e0909b11650576031806100be041c0ae81b3037241647d8830d03b603bc065860c9123136423b806100be07f449a488b92d60d7c35980bf00c601848bc8eb710ae08041c289ed071a142417a90e5062641a2443c97f12d621d412e892709ba45e442b8385130e27b4443835f1dc5221e664805f00c213748bc884d0fea27b410b810702e214b442a836d18e6108444889ed00ca01847af856320d617ac2f2888718d6222a4c3c875124e13744bf825d0a1231cc062806300c24394834831306fa44aa4bfc25d11a625ac16f8a22928b02a403548cf938a02fc032806300c2) (ReplayFast.packedGroup 6 0x412c5f8862b1b4d261e4c58535130d1e6e35e879a8fd341cc3f48d9c96732f2c2f78af495e3018c5d285ef15e12cce00c85dd0916100c45080a716571a7409d854a964f1acc2f788111ec12c66270889495cf2c7c2f78c82959b1b6c75988109577018c63f85ef16312a8e10093688b7304642dc4a798c6e18a460b4a3d9aea28f462847478c8a1d1a51ecbe119f626ac65749238d4e1b24491884c946714b47b04a2f9a6a18ac5e64a2981b20af2511c539115d287e121827e9433150409491bf094e285624782ec941b283455185291599283629b852b1ac1282e2d19052941314dc2958c4a940b2b242948a9e93ff0d845e549f78a5635724f6cbdf0a5e30124f5ccd70a5e32b24f4c9e906ae0d745dd49e997a20d6465049d99c1634ac63d8c0b1356336a4eac5350a662a8a24ecc570a523122202c2431e4a015400c85890d7a10141bc92910d4a124c24e49cf8a6a14b451e49c786c20d7c57a49c5881217524e0c35b06b228ba4dbc35706ba2ed24d9cd331c3a305467189ab84fa13aa4d3c707134e0e82202c0190bba1a74202839a934f0e8c10a82ea932b1b7c36d8bb891a323445f68527180122d645a8a7692c726542f48dae92b7255c2f485e512c524b6496862f12b5268e0268051039d267e1ae835715e617c45dd495792ae18943188c1693371b6c7134997932e368c2978d4a932f14b47fa492784fe249a08fc02f023d26565ad85e516bd26464c885e516b613745b4499196be13745b5498b968a14dc51c49878a6628da45ecb3d16662cd445e8b36930717a460c486f93061ee42f2886f16e91ee63dc8b78930717c42f48e0509c236ba4bdc243049609fc927413981820bc2031c063027225ec2f8897f8bd238aa4bdc06302722e5c2f28b8e92eb1b6c5c9496b92d617c42f48daf0a5a38124b8c0e705e125ae4b585e516ea14b45ad496b96f214b45af4963a2e62c0a4abce250c56306249ec35915e9210e6c785f1103f276442140638bba207c2c481390032196472780630802047a49bc7fb238e11fa49aca470bd22b9a493c5a322190fb600d83ed0b7317741ee80190b5a1a7c34c86930b71248e36d828f25663d5a48dc1171cd9233627084dd1aa104e64668139103d244e00c85dd122504e600c85dd066e092c121813918c20f6421d4913873211dc2d6490f87c63d4a485ce090bd22df22c6c3e30a0616320b2c16502c224f2482c6a709c2137446088771aa11a866d985e916c504e600c86a1027211da466c81f0c72154c1ec80191199240665a84df197123c6207825b14ed238e6d284df1b25173e2e78d1109ba341a0bac0f702e923867b484e11ed9230655d8aaa8c273b4415e458d8bba0f7400c85ad0d3e163430946a18d421a4c46048d38a923822467c11105d9232e46582c0919b090c08f48cb8032230e2cc876a918347bc197486b8b1a168a3b4c4f10ed106260c4886b000922f636d85f2916f0d741af8a58916b096c21348b397960d6464d48b1979a0d6464e48ad9a4e137c68a486f89c22d6a414c82910de00c61ad836117550076018801d0499229629b8d46913f306c1ac8ce6903f207c44cc899170e17a470b43298746498c0a38328913317842f78b8e90fb0064063482d8a5a14cc5a4481f8e4e207a2c7c0190bba174c2ea869f0b22163c2d1882c8b371a7c2cd8670905b38f420484a8903f1fb44168e79113221f423c846f1da61b2442687f510ea207c44a489988f21c6a44acb630bde36b238dc71b108617bc448cd891b39210e5aa84df16ad1c6e76e84dd09c21c6a416c403105a210a446d0511829222e1ae8bb2910f2d0c2f78d3290fb1ac443ad0551ba921c651985ef14f521be1af882890db149c2968cce90d749440c345b98b7212aa430c5291aa1210e75a8e5b0eb51fb63f685ef0bd62e5a3a4c6df0e9120fe0a184d2905b00642a7c4031d6a153c14b48278c6e21da40fc513020e2472409c26123d5204636d8e1c90130dd406347ed9c4217c45c347e9a0e614d456847dd861a24723cbcda90be22d623cac35f17151e261e68436824b1214092477b8436046c1a082c1132a05e20b7c21b02360d04160899502dd1d261ac8f068397026c2a181ca8e871c244214577844220fc2bb888c82bf150c0af4727866e1c420dac1b5090d1c4609191e08e1712ac372c48f091a1a3e1228675847e00ca337c541094e123c108464d8a4a46ea305c27d0c15190e35889a4802f005c50a461b802e282a269c01709a5040600b81008c27005c502460d802e27aa2dcc0171199168e00b89048b37005c45a4599802e19322cbc0171181047e00b811e8aef005c3724567802e1e5a2b2c0170f29095e00b82568a97005c833451d802e1fa228ac01710d5128e00b9278893b005c2a54471802e11c2240c017229511de00b874888eb005c942445d802e48da21dc01724b50e7e00b88e0873b005c437439b802e4322180c01706010e6600b881e8727005c48d4373802e11d21a8c0170b710c4e00b85a285d7005c175430d802e1452176c017232d031e00b80c6852f005c8bf4033802e00ca13fc01722e909ce00b8dcc84e308046f842298d621374388420d8c5217ca0e3c27d10f506ce358848305f206cc2cc85970b3a09fa0d9c6b109061cc4362884d0fea21142cd8bb0832b046c38a416b8a660f3434486810d06)))) (q (q (ReplayFast.packedGroup 6 0x36a20c9c1931c0116e60328e190bde2e422a3c0650c421acc28b80630bba304444387971c022244270840309f216e475785471edd22460328621110e38043cb8c110a2e018c00c85dd1b1e37448bc884d10aa1fd41b68217020e166c490834106120914446c69d08020e6a443c0650bde189c5c846238c4617942f88a409103281443ac53713ed21ce6eb85e916d521c663d84e118b921ae93f8ade8a2f0194769886b0a2e31ac2f587e890d7145c2f2886b0a5a14d4569486b9b3e14c4557483d907a2ac42998aa0907b14d429b8d488117275404548158cb23b1238dc6b3255919c63128b4c8c4729142f48ae48453018c1148b1a8c43018c64085ef163517562f78e208b1f163c2f78b7909be2daa2cdce01198e2b7a2c7ce0109be374228bc517156614c46d145178a5a14d456b4515932217a441e8dae899b1ac43598c66845317a464241fb9aae18a46ee41938bde2de209bc17901e605da045cd4b0a6e2aca032c08b04520192045c08b00ca00642ee81370a82166c094870b0ce2102434a869b0d46123c31085d6826f019404580630bba04dc33991f50b1e271434a924e826f11f4237863d01fb184c11f937e811711bc032824711320194123808b00c603f423c80650bba091c045819f052a018c1bc8a31047e04dc339851504c64d8c2ea871b1c7a40ac2778fe4826f11f400c80c700ca091c11f8a3100c60de423c819326fe04da0c9c06304c6177426c871b172a1af420181f704e6133209bc06300ca08fc13181d1048a11e40458019072e35140fd8137032618342a841fb80c600642ee82570066100447482730bae24341e48623083a10647b78fe5139a44ac87e851722c1064e0c9813703f5145635e84030a2920062c380208db3238c27090648bab105412d85d4811711f40454229848e2262045c065048e11e4045871b00ca2004566894f164e225443a88870db208a4440835f0402205457187710b3a37ba400c3411195022e032824700ca018c44c84f90032177420185b90116031a2dcc23f04e510b6458835d06ae2eda1f6c9b711650e8657385b884bf3b74448406588f210b412f83ed08de3d146a28f4f00ca018c1d08873113e17a4583835916610fb631c80190a8248341f183ed0d3e246c23b47b58c5635d23d5c3990edd19be24287b4885b11e421645b9914a2ab2216c66f04be16e426c842c8e3f22dc4ff8a8c8b7300642ee8639241a0f74435871e895716e425546a19b661384704466f885a01941d0442d80ca24d4485853108de10b230ec61d14b60d74547461d86be0d845e645d198f2138462d442d926a17441b0842c8ba33d140318f6310e6248c85f899a8b4333ac66e440594f228f21d0c90b09c21a82175c361177d097e032889881b3097c0f8878d0611019623c806305d601948e885410742136423781290cde101406b80d9018216840b844059696200433743a185d601942a0920100c60e840949053121a1014364884d0f663b5c7a785d10db222345ba88870c3a3d846758f388c770d6464c440580c60bac032920101f90e8617584b900cb11e41d08c6b1a8a01921d0c47900ca1b642968894843f04fc053406588f2019205ecc7d09c2317a032c0650c76018c7a7821f11c21eac20285cf103e2c141ae82d7017a271c438421f80c6019431d821f080a0e8443ed15523262f521d0c063121a1b244268f4f0d4e3d14147421f9e9e3b5c51883a10d6617447b0416f83f207d426740658c760bac031801902de087c792887d07b22004109824305da0194859477b8b22175a2e8c88d06b218721d2c213074914563398ee70ba1087e03180fd05d505be060821f06fe145207ec707204a086c1a0816f0ef60e8c27c80fc8f572c6436c46858d0a0d741ab8b9a8d0b30a41ac8b9c8c7718ec63586850f5626141ac8b388f570d741ab8be08d0b18ec6358a310742221c4a186d887431a9c55d8af116121eac1ac86850741250e44a84e1128518ee31d82eb0e0e45dc8ca408b8d7a100c0454b1f963e2adc2998aa4963f14d429b8d4c946f3b3c29a853315050bae1758b1f240211bc23c8a36964f253c29a8894946f3c542f789b993722d242988a36963f0bac23784791da52b9e29a8533153d0bae58f882905d524161af8ae685d7018c1758b1f080a243463592010d863d147a784791ec210e4471881f0b9e0b5c4824b1f85d63c941f383d90682090c00c843a95cf0d7453149c786ca094c2708cdc92871acc7a78f6122f221344d987230c4e3082438c25309c231f2175c94f08f20bac4e38acd0d4e28c4438812312de3b5c44389430db121c643889c786c20d7c4e385ef179528c603184c10bde221c30e8365163d27063158e1c930b2c842f78c9a90e3018c44386d9112a0804270861d1d762b9a30ecb310bde338a1d0cacd00c61b0c55d8af10c56320c7b085ef13090bae1a086cf08f20e840318ba5003247d4175861d172a28c443889c106b217bc52c4a31974a28c45ef8b27148d28c60318a310bde29ba5d2c6cf174a0d841ad8be195e617bc5da4ba5974a2f7e2378ed6974b11e45d28341074111d67d7827287431c1c1d083a703d6006423a4ba596ea1acc5668063068247d400c82eb0c3a3d845cac5dd09b21c6c35e84030bb2175a584c063161217bc6194b7580c62b9a5b4cf4315a92d6e36d8c8a9317) (q (ReplayFast.packedGroup 6 0xd5c53e45a39bd224e47988f2c86630cc402983ee8b1f098c3f8458d98aa14dc53945159b1e14522a3cc7b0a5a317228ac9d90a5a343462e8db517ea26ac65f44cd95c214ac6f744ab9b4214c455844a59b5a14d457044539b5a14b470144359a3a14942958ada87d72a9c2958d86879329bc2958c6c873731642968c76867f3c1419f42fd85fa168c1f5839a870723441c18f0504fa21b21c1c33f04fa32dc2928cb8867f35ec6d042d385a62b2c2948aa085a714ac29b8d5e84df3d0c5b485371acd098e1f283d7124d08a648689a481b71a9c14289a5076a1a0435886b3086a318a045c52305061294256848d0b450196114824700c901d6137912280cb098c114808b00ca01d4169836101b6188a03ac0630452092c44a8c6b04c6019403a83410612090c088891306331bdc49b42638452091c13142d38c7e17942f88afe84c7022c03289e90be2267c49e8b20845301943f6415f8796057a10cc21914f60d845da421986b20d6c52c40bf817e29ec1af8c9a83272b441af8d24817f0d5c1ad8a8c8117018c05f85e50be2022c58b806301162d6c11485dd00ca02fc2f285f10432064c6358815161e2c342f98b10845308a410c408b8116086622980be811702fc2f8897504c608648ff86fb063217741f18c6b017e17942f88193011600641258747048609fc3a984d9137217c403187c684c7098c05f85f112e909c629988cc84c7086463580bf0be2022c131882d16ae14bc5a2426380c608642ee80bf0bca17c40c9808b0d661a9c147884d04861b2440f823d84c61e6a10cc2190453163428181230df61d8a10cc0bf0be201942f2819301162e2436d86b30431064e3128b8918d619c20c1cdb71982343c6758bf68117022c00c83e305ca1fc40aac119091a0bb2045c0bf0be21794031808b171e14f410e811b03921b1c4d1850918d61c6c12380a10f4e4932045c0bf0be217940458b8e817f019405f862100c601940aa80bf0452060c487887118f631ac629852f0999060e0aa83c904e102fe169818302aa01942dc86db124a064c359833f023a47444b780bf23ca08f219fc1930f7228cc19f42d383061acc0aa806500c600642ee838305a612ac6358997099a22446c744ab82aa019434e86db04310b4e2818a18843325ac4378f6081b7046c1a090250436091c17e82ff0496244c37b86fb074e036c0e741838d66055403286a7030608642a3812312de37d45068e57051e213403186c90b1e22bc37a8b32843322640c1c155079209c435383830d3a1b6c032862302aa12ac298828f109a1acc43786c882ab0864511821900ca177436182d30baa087429e851516fe1af42018155134609340c1877a8a2b019410c80630e3614522eac08b00ca14564bf8b9685a7142403286c30e12089c23683410aee0e9c6fa808b16fe0b4c03286a7048e0e0c2f4862310ee18fa10cc21900ca17545cb421980c6019484a850900320e0c28a811b043a14f450c81c90d8e268c3d382190f4a31ac12380a08f4b019443989630d3a1b6c2f9846d0bd1145603286a707060f2404585150c46258c34e86c90a6a1b6c9ad4747825239b41258a1e899b01941c182471bea3d840328df500c6177435386810d6613346448ba718721d1c7624797856a1e922f4cb4f0bd235da31fc983160512ae5bc85e91c090f2603283e30486092c00c827f0fe212ac03185dd0ea613b426684d907060f247b086db0d3912ae29189410c7e12aa3a9c3e309521d4c2c585a28d3b01945c885e91c490f261f1824b0032090c13f87f1070601942ee858918d61d4c4a084d90f2d0e0e0328383048e256a1c1cc6b0527091c5f1423d969e17bc6b740bf96d617bc6e8408b8b5e019403186a704e20f241238c6b17c601d438d808b0be225d44c38293070622f405f8b0f16ba2be46758b22817f1a9c1498383047a236c58880bf1649022e031806504e20f2438d8075048e31ac84a8df501162f8c35382931ec20e0c34e471b8bba224234ec69d09ba36d462e82731a191a766338ddd1a32145e5fe8ceb19950f261e484538be217ac5c3415582aa114a1e4c06300ca09c403a83c910d614d419fcda90bde2d7a03ac50900320d04113806100ea05dc09b813f052d01d61a087430032177403988950612096c19f807508020c34178413782ee04dc00743c980ca09c46fa86210b5e1b0c35389bd07920a4c11e83831c4217bc5af80bf165d114e2ee806308061a74284801908a60c24039823f029218320aac5090032114c0398155047e1832229c5dd00c6100c34e86bd084e11b45188379025e0cc412283ee879311b472b427397ea33ac65f427180c6177438d889100c61c6c1258895110e17c463580650bba091c5f185890a2e1a9c00c827106820c24083811104860bb41cc840104e60f242148975050a0a443fb833308a6144c5b1445394762d1c5b2845315f5225600c85dd11191f1e3538285109e33447b086b3162109c6032871b1086221c2f88c6b048e2f8c28b86a7112a1f1c14286db16ee290c59e827116012256031884f19a245e458848878e361774031888711231e6c1218262910f018c03284cd1b1e1c6c635824717c6145c3cbcdf51ec11c6e28b806500c6151c2f885eb16e62e043cb8b1509c21c6a2a3c51700ca188435985b90db61ee42a38f608f73064c3dc84e10bde) (ReplayFast.packedGroup 6 0x14563598933093513ae48189ce87db1acc35383ec88a71acc032845320921fa2246c35f156d114e35980652092380c359849b10aa0db46638ae08707008409086b30062019424d884d0762114c246846f0a2a1ba437688d107060b6c151448d80ca00c4090802108a61acc24d884d0f661b6c353919f134a4ab4315846f1caa2eec246851688a7046c359849b10aa0db442687c30fea412412384530e2a07f42b48d9d1b8e379c241815f176108367a289a48043048401880650db6008410684eb0b53351404b44eb8d66019424d884d0d4e18ac3148f6d17b22eb4246c48307db13ac3078844841b00848cf80308043091c01041ab9dae1b6c359806512d608341f6402183560484359803100ca126c42687b30db61a9c08d848d129e16a43308e8909d605ec0fe81c90a46025c46686290c1e00846a945a98db627ac49b8cac891b00c41ab86b31286338a0c7c6eb071104860188121024625bc03286b3024614e427f84ad07961f8c886848f091a1b6c44482470a7212b417685a9010602140c790b712a5222609180650936213435388d91102222413180651dae22dc4d2488993a222244be85df17d624fa46cc53909fe048c47f821d039e072413188b181ae425a090c123024222c41a785ce91670d949a348b180621acc032849b0242243c455824710aa0db436d8f13134a18ac31488ad9ed2331c52748ab848e20a2090c5a3024121ae0bd866119c5048609081ab806201940d586b300ca1b6c4b58f15134a18a46b941ab86be06ac57041218242168e091896e82431acc02ac8ff00ca126c426881d0db63d4c78d83cb07ae015424787e30b4600cc11f81208ccb019436d8b1f012d17a6359849b109e213436d86a70c524acc08780970a5e2b1a26ac88317610e261c487ce87d3359426f8d52841b27ac4d589ec82433b5c1f640318d66083409086650bd20fa436d80650936213412388c7152e343c0188b8a87d313fc29c8123048e39448df84ad091e0fa426a82ec8bd311e409045cf87d20f6c50a8e4283571bac43441218cca083436d86b300ca1a9c24d884d0242173c45581ab048e21aa0d5c9310d66126c42a836d10a60c5c42686db048e22c43fa8247087e17cc338821711c616f430e8c6b0bd2236486181ab149922ae49886b300ca1b6c12388a908de22f2090c665041a1b6c3598065048e048454488c7115320a44d2482d8d660f760328e8e82cb1b6c41641218c0618e428183e3163a4804906812107ba0594089825922ae11dc87a88ad04aa22aa400c11b0a7a08740e785091001098e513823f04c508361068665114714f410e85090236073c0e487a7100305c4123846d01ad1ca629e811d115119963598065093621346538d328c971acc74746498dd60194362885506da214c392819f0db622cc32486650cd6242c8da864b01aa0b6446e88df123508364bf80650d661ca42e786c5109a1a9c4008d071a22120c1068cf718d6349c2c388451931083645186db0419228e123863b8c762f22400c97f00ca1acc39485cf0d8a21541b6884d0db61a9c4c18c6b1146046c68787a5130a18ac5178bc510022eaa4c2c71503fa46d24c1c97f00ca1acc39486db1146260c3d282471179260e36d8d0323d233ca451c97f0e5226141238983048e228c2a48c9706b22f1a4c2c2470d911d1604d8744930732541ac8bc492ff019439485cf1a6625ae35990488e531acc0328e9d1ea60f2c40e87c312721ca24b1c6c5109a1f0c08e850316960f2c79387298972243c67c8d251a261ca468f495b929e34ca3a3c3e90e8d253e359894380ca41224a0c967190524f635986db134905561a78d0507d205545c649378c52025a490c92117e524d6491912d124f3d9460e838c92472c045c88b2d05b633d2490cf6506ca32f2449c9e70e32224a48dc52d236a3dbc0ec92328a973a4c2a548918bf22242485cb3b166a2bd459088e986b21e92459cd0d13d222ca471c6db0d4e28d459d882d15e9049e1ab835d15e5045e093811708ed236e31e86fd06f2130479a48cd8db63c3465d8357012d09b6136911c8fef1fdc33048cb8a623662463c62b0c4a2f42460c52b0a522a9245ec62b0c522f022d0c5a1181922ce36d806517a2276431587a491632694956862b17a12296649827d17850fb603283ed134922666a4810f1b2d22563148c52910f18ac3148b9e90ef14bc04b487386be0d745284871941229a40878a6a90df0d7c1ab8a6490db0d7c1ae8a4890d72f145438d11105b18ac954481599622ee23fbc1a11d1118660658618873f1a6c1cf42fd8d460bf20b5c4e102d51fc606588c6859b19fc166464d89be19323a3c8ff0e8d1f562fc8ec48f3717e43cd47cb91fe28623e3c605167d1ee603d89d28f6f1a9c54943db891a0f6a3a2c52d0e890e2637683888e5714dc39547a58a5a1f2a19ec0ef0679186601f8618873f1a7c1cf42cd8dc21f52006c2cd001900d629480348ef70bec3db47639182138426f8aa68e371c6c1b0835914f91d4e1ad8a488e372ee41ad8a5c8d931b245e1835919251b261ae8357175d1a765338361173919c640c8a8a8c7f2f141b08a868c4718845e78359193d18861ae8357177117ce5e18361150917a62f48a8306c22f022f4c35d06be293a2f2c5e5179e0d8454845e586ba0d7c52e45d5997a0d5c68545b986be))) (q (ReplayFast.packedGroup 6 0xc40108a230d660154032849b109a1f0c40e811b13ca05ec0d581df0d66126c42687b302f6198465941dfa54e36546f741ab98de36b2045c35f0c962ab202ac24700aa0194045820b1d9624f2045c24701160154359806509363404426881d1a1e4a9c05f412788f200c2045c03100aa0194758811b13ca05ec42687c31a023ffc68740558062288c010403180421b6c03281270062015404581ab11c23b4c04b41ab80ca048c4578523012e1d9c76b408b8d66022c1af835d0936295c42684e1103a21cc091876718de22da045c67109c217cc2458123249e1d9c1e587e30e3d0156018812700421acc03291d10326015424d884d0f66022c0ef82dd03562f720efcbef19d632e2045c6b3093621343d984e101162f5c0d5cceb125d01560188065024e00848e881930d6601520c9c6c909c2063e31d8357111500c609380210db60194018818f03263b4c04b86270c5206ac1238d64835713841238f0c8327019426c8123048e22bc3b285230bd20f2c4b38d72831f00c409380210d6601940c7835f0936213440e81ab03be2aac54e92a7048e064a0efc35f09c2192c1238aac8357019426c8123048e1d941e587e3017d063e359818f0c96091c279418f89b2048c3b283cb048e1f8c69940318042049c03291d1031e091c359849b109a20740d581df00620b746b241df98de36720d5c4e1062d063e123818f06ae1acc032849b109a207401081ab03be09c46378d6484e34a9c66b41dfa3a20f746ce41ab824e1384359802123a20f746d6418f824e00848e88247105a13ca045c6db0c5221da02ac6db0936015442684e12176022a093c0210db61acc032827103be049c414818f1da63d14398418fa2f221541b686db0d66019445785230bd21cc431588ac824f077c13880210db601948e881ab024e16a4032827103be00848e881ab024e063c8bc884b0f5212bc3158f691eda2f8c5d68af705f2384c17284051106216a0c7c6db0c520b7404b852f17de26ac65c41278d660d5c1ae81271766063c13b89e885cb45e442687b30c563db45d683650cc23a241f68817090a1db20efc24703be0194172896b0bd235ca172c1df04e201941af896b15c1077e1238065004247440ef82e50d66250c6b943178db63c342d442e58db61acc31482dd012e14bc8248d9c83bf008413886b312860d5c37682e51ae6067c8bc884d0f861fd46f7848509f639046ca8433096e010407681df0b810b968e88dac85bb1b6c3148533012d09c636d86b300ca09c445e82dd1e3220a439842dd84e222f401086db0d6601948e886c5109a0b74398808b19e614bc68342dd80ca1acc13886db0042474445e895b12161b14429831704ee27a42de8891085909de27c88910c0610b412a8259220509c6123895a81171a9c14787a50a6633da02ac6db1a0e33cc314852f134900c636d86270fc6125c4d240218062008402a846d0115097e5fb84dd17fd048610e81948117136435980650936215c1c2884d0f661b6c045824702aa2c141ae862b19d6207c04b93690ac232e426e8cc481171acc0458e8f04bd022e26c812307bd0156010812100aa022c0c182710c5618a47b684dd17b109c6018802102421364045812f00aa060c33281af86be0d7443984dd14a5060e09182e48117048401086b30062019424d884d0f661b6c0458b0511c20d74675809704e22402045c0550242008426c86b300ca1b6c09187cb1156090c1f18b1d01162f8c4d2412f843a14f408d86c711620722090c24700ab0084359803100ca126c426881d025e395c02a8183035e19941af848d09ba048454d41af8db601943f788888307015446c80210d66019424d884d103a31bc0b2cdad09ba3752097c47900a904869538abc80ab0084359803100ca126c42680551d1e1a9c536835f25660fa202ac0210d66019474786b300aa097a010c03100ca0594097802105ba048429a86b30936214c3928a6322de2bb2090c12f02ca0b7401081210d6600c4032849b10ae0e1442683b102db2adc5fb8dbb0dd21bb46f882db035e0aaa0aec6b300ca126c42687b3030500860b6812f02ca0084090803105ba11b435980650936213436d8be304ee26943ca843f0a120bbc525913102ba17e430e42dd88f2008213bc0651eda21cc4d2416d804211b40b2812102da1acc0329049074105b6097816502421acc0188065093621343fa87b30db620a404b86270c56262c7908bfb176a1fdc289412f848e059409086b300ca04bc0b6853520922b820b6c6b3209236b2097c1650042019416e812f02da189c3128e2082db1acc24d884d0db609da097c53b0e0a1f9432584c106f2236c7a4816d025d0b760b280210d66019424d884d0db611e472b8277934a329c05f41658042087429e811b03921e9c4008021043a046c0b2871500ca25ac4d941658042087408d853d03921e9c4008021043a046c29e81c902f604843598065093621343e190491ae637bc6ca8dac804300c4090838300423c042298065048e1acc24d884d0d4e2fdc55b81651b4900860328031024200841c18453048e1acc36d8829134a4ab43158bf705ba09dc52f85151d4d0b76359849b10aa0db45298cc717f109de35986db134a18ac2ca84470936214c18b8787109a1fd45d883cb1e4a298c28a8afd180e161c12a91670b7e09dc16e83f3186d) (q (ReplayFast.packedGroup 6 0x9cc29a81aa823b008405f820b023908f609184ff0d1612b2105c1c70d6600c4032849b109a1ecc010821d0a7a046c0e4817b0cc2337c01886b300ca126c42687b30236071c10e853d039205ec33086c701120ec405f80210479071e359803100ca126c42b8385017e00840e3820b15ba303c6ff820126d22e0208ec5e50d660472105c5e50d66019424d884d04c63cdc10542638c6a3082105c0651041071e359803100ca126c42b8385109a1ecc05f8021023618840e38cdf1022303c1b2866122da1f841c6817b053607f44d285230391071e05f80210062188408d86b300ca126c42b8385109a1ecc0e3854304c6082c37486e304e209cc2968cd906ca19847a687e084e71acc032849b10ae0e144908b5c84e3019460487a517e5082e01080bf00621884359811d0dc2082a08ec0650239098e08d81c70a8615cc3598065093621343d983b1103a0f6c17e93390fce0b3410586e9086e0f2c10884ad01121cd40bd8661047b2ee43668b2c84171acc032849b109a1c8c61041c79dae18846f481b380ca3d3c04b411d859a269205fc247017e11b408e41ab80422baa0b6c0850102210208ec0bf023a0a5401080310b72168c0d5816d0d66019424d8857070a212c3d4884d0fea1ecc0d98da119b20be41b2866122da481c18e838f14e206044da81a10f1e144c71d41b380ca08048968740835716e435980650936212c3d4884d0f661a9c56e8ab115aa29f4270852d0dbe0be41b2866122da481c0d9831d14e203bc4da9343026105b629a85311b4104963fa8124817f091c05f80211afd02fe3fe80211afe02fc0328021023a1acc24d884d02da06ac1af883d012e1a1c40e8e1d0fb236da0d5c81d15422b74558818f8c661e220b6c6b300ca126c42786a7048e05b41af818f032626044eb85df021d063e123818f0ffa35fa0c7c35f0d66019424d884d031e359c6b685311041063e1af86b300ca126c426884f0d4e14dc08788211bd905b635980650936213440e8aa1048e2b74319888f02d902fe123802119fa34bc319818f017e288c68583cd0d6601943f540bf831e008467e8d2f12ca1acc0328d17017e064e0918262831f008467e8d2f0c661acc0328d290d12342c0c78d1709e2048c3b283cb0fd5063e01080650d6634a43448d0b0c66259426f86c5109a20740b6c245047e10dc13f81678796493a08ec0210d660194018849b109a1ecc08d811d0a86026c0e6817b0cc233b20aec4e1236904760108d7f023a00840ae862f08f238c20aec247023a059c03280210d6600c424d884d103a046c3d989e502f619840ae91d11979059e35980650936047401088d91b6e213440e806502bb1e2470e411d848e00846bf811d23a2008435980650936213440e81671bfe368431983cd02b9059e01081670c6638720b3c52f023a474401086b300ca059c27090810baa26920b3c52f023a0084359806502ce47443598065197a175494a411d848e00846bf86b300ca126c42687f5023a00840b68dcb088637fa0b6c6b300ca059e3448e1c823b091c010811d1b423634032864d1b2d057621b8dfe823b23fc2a0811d004235fc3fe870b07961acc032849b109a207421b8e1c81e318bc3ab90c3242a19ac23582c503b248d205fcd0b09ba059a018cd3b00431acc03286db004200c40e3849b109a214c3928271017e08f43b480f102ba05b4312879522de298a0b6c021038e09c405f823d00621da4078815d0d66019424d884d0db62bb45f2879482bb1acc032849b10ae0e1442683b10db621cc72a816d012d03c6018846d0062008411e8769017e09c435981c700ca126c42687b3095e1b6c0ae80f10c4a082c31286b303260e240c740f1833e1acc032849b10961ea442681ab0c563a9c5dd84e101e108f611e846d006108f60108031038e09c405f82730b6e304403286db047a0b7404b84eb0fd10b760e380bf120a09ce018846d0042071c35980650936213413880bf23a230443d986db02ba467c105c7a50b4106ae3598065093621343d986db13d209cc3d28cdb19d6302a05fc247017d057e27d8e41020e057a05fc20b006209c40e38065035611b424a86b3093621541b686db017e0b7478489a485bb1ba431386251c5e13842cd41ab8062008435980650936213440e85b70355082e01886b3038e019424d884d0f66150c747809b041509de1008cc281e31ecc1b286611d12074c3d986b305f219841f6831d01e2121428f427188de00c211ec6b30936213440e86db10e6025c63787e8817f192c05f420b823621ac0e641c7806200842db820b038e08f446388290db61acc03289a51a1e14d454b423d80ca1acc01080310b6e082c0e38473126220a436d89a50c562f520e3c03108da082c018846f118e00842db86db0d660194485849b109a0ec411e82710f4a2f2464c81c71a5509c601080310b6e082c23780650db61acc463890b093621341d8823d032619240c7423d9786343436488a510f5082e123803108da019401080311a661acc36185b708964122093c4850e8901562fc823c80630084018805503be049c1058be30db61acc03288a883bf13d410e853d02361b1c0e480d7241605c2045c21d02364a4c3634055848e1acc02a80650936213440e802100621b6c51181271cae077c105809706be022c05f92a71549082e5118b1e83bf) (ReplayFast.packedGroup 6 0x386a235cdd91b62136c703445386be0d5c53f444b8c6e18c46c044438c6a293a21fcddf09ba36da0d7c6c3070606bc26e863e87bb346c26e8d0e87b71a0417e40c5818a14d41ed43b58d5e1acc2e8404f809e0f7219ec33d076a2f4a217c6a9085d0ed619e83b4885b0f3475687d8880b14cc78142a78a6e024415343db8a4e2b3a1cdc3db07350fce293853515710fb687f8e5e87d3338413e8c1287bb084405080c10f5d0f6e1ac835d19450e6e5de835717a50c7618e839b1c3d0f2666e8d2d06ca31f20e7c0d702d2073a112c22502ed06be0d7835d076b0d7c53043a188d20fd21cdc62d0c66360204bc09719050e3e47b827d12990e2628284a70df21b4a1c1c8730be50cf61b0835d15290c76317862d1ae10c5e13f858e85fb1aa475f42e59ad213846a542dda6de37ba14dc35919d90a1e1ff842684ef38446fe85491bc909be34b86a32695098e7b1849a84af1af412b85da847b0d840489126845b12ec2eb410d81d60432114c1ed0aa9003e0078172843b278c003924123ee3b420e3c1c70581080e381885e839307242d985b5229d072687685b121ed071e3ff88c283673d04398412f868204ba09bc137074504be4b88742823b1a7c34a847481b7353c2958a9a818b2adc2958d9a817f02fc29b852914a902fe527852b17b500c635888610f8100860188021191500c601080db006204bc0934031806211b401081b3018a04bc08e80bf0db6019435381c9038e269484a8f63188e2ea43ea86450ee504be08e8031017e091c09741df87961caa0e4c247017d047608e80db0042049c08e80bf0db600840328247038e06cc7aa8228836711e4018411d817e228c01840db817e00c436d802100ca1ca4137823d048e288c443858d045103163128894817f008401880bf01b6047409380c5025f11b40ef40c582420312093cc5f0a6a29ca08ec021190602fc03285830dd224348c740db8a461ba437680650d4e13fc09184ad0796036c1e48939076a25bc43840db944611b446c40c5a11e127205fc0c500620084032811d017e036c62f40bf990604bc10e853d023602fc0e4868318be05ec62a92a71036470c8c087ba823b11b401840bf8b0602fc8c740db9282320c1e68c54818b00c4091802100ca25bc27f8539024612b41e58a230db602fc06d8a2311b204ba018c127023a00c40108065047a091c2378547018a1e644278445045a126a062c1b30a5a310c5d180c5186106ce5d08c3f018a30b2093c065004200c408e81270b4602f2093c5a30dd221a41cd411d8062008436d8065023a08f41238685024e31ac2e886af134a18ac101412780420194018811d048e1a1436d8d9908de3d5208ec263024e008436d806504ee06cc313811c84ef049c01086db00ca36643138c82824f00c401080650d0a098c093827709c2310c1ab8c3084ef30fc1ab8c2c824f1114426881d024e31bc63b4127888a213440e8277024e311c1af8ca714dd049e3a281270d063a3c636427798de3162139c6b11d1d098e2d18030845b1abc63585d08063008411682730062008405e403180ca008401882630db63664123888684e7098c01880210db601940918247110e1d9c114426384c600c2137c247038d098e01082470d0900c60108031045b3d6c626420389c62e8a018c6db004202fc03280311b3202f4032802100621b6c05f8d9909b2048c1148765079625020e3c86d0d3900c60188021025f21bc623403180620194010811b017e1b6c6cc80bd1b3213648e88b4b0796036a018c0210d0a0194010803106ae04bc6168c31186605ac61541b39dda3162097c11b11fe150438583cb23a20084032890d0fc6320a018cc3d0062311208ec0bd1b3102fe3138629189d00c6621816b187e47446208f5d09be258a010c0bf023a00c411e802120fd00c605f8031023a008435980650d4e126c42782d30e521ba4376908b113102fe05f846d006102fe05f8f45017e008409785e5036506ae42786a71e9e0a12097c031017e077c284812e8063047401081ab006209bc11e84ab0a5a14d456a4031817e00840d585e5023a1acc03282030062126c42688570f660e1411e822d012e098c66c8c0906ca071c8b642638d66019424d8857070a09cc13184e115d608049b48e89165909ce5dc827714b909c6100815c84c72ac45f98aa316b908f61a781230b9d080e05f80210356179435980650406126c42688570f660e141168097102a3da41b2916d071e0e34100829b14b908b635980650936215c1c286df132a29f466c820126d22cb2105c2012369080e0d58021017e2f3c8de85e50d66019469089a48357008408e80bf0d66019431181ab0406126c42988570e4a0e146f4846f1246249c1b28bb922de33a2101cd290a5a14bc685874719f906ae05f80210c46046c35980650356126c42b8385040611bc49a42038d66019424d8857070a21541b6884b0f5221343d9819f1e9e025c40a8f6905f20d94330916d240e0e3c1c6831d02f60afc11681fd04060a6c14381c90f22150419e88e10ac506ae05f80210c461acc0328bcf1a4226948de863108de34e208ec0bf00421acc03286a70062126c42688570f660e1410585e5023a2b7460781ab19be0d948b6880f038f0a6c1c641ab8a5637b208ec0bf0042082c0e386b30062019424d884d103a098c08e8523047a))))) (q (q (q (ReplayFast.packedGroup 6 0x12d487990ed082a46940bb4003a0be43bc05d90eb092e105487692250fae1f6c96491a91192421c001819f037606fc85e900d007e03344d84003882a43b491287db2352232484380bb21d6056c85e81d5026604c4185800307a2111c224867b20190f4691287db05aa1f5c16580bb21d60eb41e881250f1a13a40f98666892f136482f90ef017643ac7de803b092e128439692651192421c329817689433ef403788eb06424d7c8064497817643ac01d819f0c3240340e181bf217a421c250861e8177106420e840921e23ef487680bb20be12d48cd90ef087a489480687db0dde46a420dc1bf0c9902ee8cd8147217a1024876841d1f7a106487890ef017607bc20d819f037e19dc80690f3072a10f220dc1ef0dde403421e84af0962155c87940bba1de048c20d8147217a1024876841d1f7a106487890870d0e1bbc806843d034612bc258849721e602ec1f64687806e106c87a8019028e42f420490ed21de10747de841921e2067c33b90f303ee031a33bc4b10cee31c2342c15b1f79132e26585568cff019c0bb4677a4a64892338c1491f7919ae0a390bc8c9b2324843443d887a23aa0abc15b2179038647e90868193051c82f40c182ae417a01bc0c901ba03848068fbd006e030403540e7881243b2060c72f259203847de80e5217a037480680e721c2030482181a90d961fc43264651851a435a060c72f259203847de80dd201a00dc07290bd01ce438406480c10ca2067c0d1878d210d199e2af90f28ccb07640eb81d521e643a482f84c503c119463f880930c9b435c14a828c8c971aa4316828a8c931bfc33b463f848e026231dc34310a106260c480068c473c8c94b41178c06045a310c46d024d18763578ca91d8d184e1a8808110b9183e23b92b48bef12bc2a845df938230521c4c1230bbe0e222f9c70122f517a61a2871084931adc12443a78be20e9a2efc6a323a9125e3b18496878f18e4220919b078d176e8dc876e8baf017403f8461255d175620f85528ba334c456f82011c01173e1ae8f10891f39e419f404f8a8241ec5a5848f009d15ae7ee85191f4511ce03183da85bb0b746ea44678c5a11ca226c6ab1dc90aae3548637103a0ec41478c2f089a0aaa1efc4fd07bd0aee94982bb0ad50046932923b097a119c0088e3685eb030417a42b7856e0bba2e0c6a90d562d622dfc05700ba3f5a2c5d0ed08ce43ca21bc4370f3d0e3e1c78a1682874784028824302860e72124c5f70da1045e1f181170b59050e34f86990b16050a120c241049200ca0a1c6c10602050c01945bd9452184a2dcc6311056199a2dac65510f244ca2d8d261014e4712279c4f316fd16a628691de8b431bfc30386d08b3726fc22045639df2127a11bc6a90a6608da2b0cd85079a36f2298c1a104d1029e0a080a70c1a098445c44f584b6037a279c1410806029c269ceb51cb61e1221bc25b24bd089627a8141014e100c3c288b902de098426980c700e6089219fc021017b019405e8707024a1654172c09905fd02f6092833f017a049e38482fe817b1b3c19f812705ca02f2093c33f088a213440e8c6f024d0ece08d834104360bfc32886f9134502f6093904d01790cfe09285950133046c1a0821b01321c5432842fd86fe0e8a107c85506da214c392884d07661c7407841278ac635fa092c0210b2a049417e87ec824b10dc092833f0d66243453985b7024e11b405e8341038e30ec1079094867f3a3c367849b109a158421b8aeb067e11bc718896919d90bf62378436824b158417e8e8f02490bf6340867f0d662ea463e8a7309e618d429882fc824b1b3c38d85611e12126c42686c30d523d3c4d28f0717ee10e45d48bbf024a300a2b0c46d086f16542b085a90b2a158421b86eb0b3510de2ca84370b4216542b086271afd16a62f78b528ac301942b080208b433c4c1ed4561886e1b3c2b085830ac515863198e471a7e1acc05e4437886e15842f585ef08f22d3a2b0c561086e166e62a86b3231e160c6bf456188f215822c6cab706be343a21bc43708f21fb221bc58d0d6618cc723849b0b06213440e8437079a0b4c1ed871b047e09146db8a1d062d1636319858d07b629cc1ad8c3a893f0f3424f458f8a6e0f6a172c6330c5a0b92280c7c70a01040604181008ae717e445a41b58a5606d220fc41f11e106360e9818c8ad30b6441345639c1a05ac6db45618c6618b46c143db859a0f6a11dc2d90cd5050e0a1823a83f707ec26e892c8a8f1b6c6ef41fb83f618943178d54822f1a7c08b8e6c83f724b426e81fa839f058c0e7452d8a5e1dfa28fc35918490b9e1738ba885c70b8c3af451782fe0082175c51705d62a021edc3db1349145e1ac835b14c5112e22589c289e317b4637444b95d234f457484f0854b0b6415243a78c62112a17fd0250236086c1a082ff074e0e8c4c98515809a1e5a282c35712c10ed61da8d9889d73b2491e44b7896e13ac5c143b5876a2692279c9f306b21d4a128c4d904a113c616c8bd289d718bc49544e3849617e444642e7a1360b9c2de44bb8c66352a11bc3cd046d12de319892a895b090c25344ab903e2dec5b684db16c1129e23b87aa893b0f8c927449795b22ad426d8ac288970b643e8421188962f9c3178c22809f0844027900488a7114c54a835b194512366c586271d0111d6755821688e740f414243e987d2) (ReplayFast.packedGroup 6 0x46a43998685013b007c00180371dee23ac806857b013a461c3f940f381e600dc30d40f3809604b401f90ed019310540bb40b58076187a01fc03f08da000a01fc037003e1fcc80683f1009643c4001855b007e417c25a80b50b1615d485e80c92532421a064c95503c900fe02590f100a643ac00f81491f7a23ac396923b11ce43cc07d803e816b00dc00f87f3201a012c878805321d6000c2ad84b50b4a1f6c3ef82d50e6e13a44758fbd084a019487a408983e243a2029c04b21e2007c001855b006e102487686ef201a014c877841d1f7a23ac21e8733096212d416890f320be15d40fb90bd03ca421c04180c680a7012c20e8fbd0772115c043801f0dde403420490ed00a643c4475872d0e66499416882d5011212541f782ed01e603d482f9087096a2322044c04b21e2007c001855b24ee139482f84b101e6051c8798611210e079485e40518dde4032025c5090005007e02890eb003e40340e190bd037e421c0e98003033e156c0258fbd0076019e068920f040d012e20a800321da11b402890eb02c643c400f900d038642f40df908703a6012c0cf8003006e028415a855b1dee438406a82070ef24aac47382bb21e5014600f900d038642f40df908703a6067c001840900a2016620e8fbc80a3156c068820705a20ef422d8ef70a360ac415d90e121ae162c05a401f80ce421c02c90bd00a23ef400f90eb0006022405dc41921e1022604180cb033e156c01b88eb0e5e1ccc96482d1040e31c40eb90f321d2165c18990d70fe24382033c0590112000c29e8eb880b3007c875819f000606ec84380c903b615d42bc90f321e226643ac924324fa14648cd90ee80a3007c022c41d21d5007e00f80cb019a055c7de401f8006007c878804520be058c0cf855b1f7a15e485e88630ef24b3c4754045803e04c201fd0870006156c475873305a20794335401f803e417c0cf803f088e11241cb90ee807f00fc00a8670803f136400f84b5096643b48798003025a10542ba8176803f00fc0cf80450fb61cfc00f809521da111c22491b321dd01160cf80030ab646a416888c910c6421c0dd90bc803f0eac1fc83f50b5e11a432e90f6802b23ac06586148007046c0018037002a11643f94015802a3ef401b812302b642f420a90ed02c643c40a4905f096a109487a80450006021c05d8ef7003e11fc02880591086019c6f085ed0bce374c635846a80cf21fc8d186d50d264ad403381111b92080455f41118bc6179c2e840679a2a178c6894059947612ac5b291a304022cda028cf3b0bb24ad42798b7f029604742a5401f800611bc1cb4015a01a01e405d90eb006e015c47580cb0e5a4b3c91d801f0bba108420990f121da239c1d590f3002a014423f86790cda438487b82c508d24abc2d281d10729014602888eb0e5e4b2406580bb21d600fc0918e451de63bd42238377012a30dc14a83610b2a18d411990d7053209d42038284802b007c80680bb21d6104c87683ab11d61cb491d842121e2239c0918037002a11fc303866d095643dc25783a0802b014487988eb0e5e4b2439680cb00ae02ec875803f00f2048c7228ef31dea111c1bb8095186e0a541b085950c6a1f9c12686110456421c00a81a30302474c594401f822243d480688eb0e5a48ec0338003010e02ec01b801f0642014402c814508fe0ab4223860f21ae0ddc14a82ef068e01941f44145800602ec0a290ea80b3019c19090f511d61cb491d8003017643ac01b85ef0bda01640a2c46f0ce643dc1fb8133a36643b202cc47f088e0ddc14a82ef068e38d200fd0f500ce403400180bb21d6048c08380371de63bd4028801f0b2a167402c8377052a007411990d7053243842e5806505de0d1c5cc4059810e111c1e6847f16ae28e40488af9061a071c1df8b3504a2109a00fd0f511d61cbc16580cb21d600fc0438e45006e3bd402c8447089e11fc32f85db003e28fc5b98b5909c21d3c0ae81ad0e99016661b83d507520eac17690ed16e6104487884db09c22d9c79d8b848007000c02c8131829a43c202cc0bb21d6000c0a48fbd00760164098900d0266187c25081c3217904ce098900d006e000c0a48fbd017643ac87783ad0e5a1ccc1c382d1026607dc0f481ef21e642f48438c710f9a067c22387f2826704c4806805921ea006401b81230006052405d84d9084e3bdc09980590006052405d84d9084e04c48068fbd21d6067c0e190bd0b92132c8794133829203cc04e935f061a0c1419083ff078212ac35d81448263016487a80190006052405d84d9084e3ef487590ef075a1864065844906ee30dc14a859500a2051c11990bd21ae068c14c908721c207bc38b4059a1de104c8768461017643ac00181491f7a00ec0a390bd0c3e1cb491d88e70b4a17dc8794003a1de02ec875905f00061084209842521e243b47de84b5007610f4912900d0fb61f7c8d487371192187c84390bd03ce198a001d05f21de016400190f080b302ec875816308223ef4876846100b210f49128979201a1f6c19091a908364d7a02cc41121da11840b18fbd21ea01fc05d90eb095e12f48798131033e004c8d290bc802700ec00c8059006e03440ea921127be1cb4009838b03c243a4063836703e6062c8434131882243b405d90eb02c63ef401d90f509421cb491d92750b5e19740e44003a0be136400184af0966)) (q (ReplayFast.packedGroup 6 0x53c7de8153007243c421e900d015a1bbc16590eb2442111c7684041802242f401e81e921da12bc02090f1096243cc2ab90ed008243c425890f3002215d485e4041802242f40a9803da1da004485e905f007a010425a816921e1010600490ef21da417c9128003208603ac01b87db235238dc464929d21e6421c874808306a100f682f90ed001243bc00190431f7a00e4020803d2449010682f90ed095e12f425a90f321e200442b890bc807b1f6c3ef91a90e6e25148c64013833a0bda008c01303b200248778003208600f487580410022012c21184111f7a43b4068806b259e175a025d0f1001243bc03f803d21d6004c23181d9002201147de8003208612641d68415100a43b2008c01300a600447de8415084643b425890f08023014c0558003208600f487580410026012c035872d00b243b4258801121e2417c210805100ae43d4870801908e101660019043006e104420990f121ea078c00c905f018e015e00490ef03de491407040538156014c7de8003208600f48758041001243bc009846300d61cb4399923b05aa1694876841121e2157c3df4053801243bc01e90eb075a004c0019043082a108c8768a0721e1014601b82c3057e43a486b80850b3d012e8d487330156000c821803d21d60104035403d817600f400981d90006410c2af80590072019a01ec0032086067c0d4805080270024877803d08c243b40098043881243aa009d0f300260024877803d21e2000c82180431f7a00e430f872f059600dc24c83ad079e1124215900d11fa020484381f3018d010e00490ef007a118407d403d807a43a40eb801321e243cc00490ef00fe000c821803700863ef401c80d10c3e015c39787330586246496482d121c20dcc03881f3201a421c15781a10ea20ef48754043807a43a400990f303fa000c01b805300ba010c48c804b06e5014e879801303fa000c06680d5201a43840408471009707dc0b94043807a43a40eb801321e20024877807f0006410c01b92af27160e2c3e992c90eea01c480680430096067c04f8447082a1074876922121d5012e0eb800921de01fc9c592c907161dd4038900d255e1f4c02590e1083a014c875407183ae000c82181a90d96012c102829521c20e0429f405780ae480c30f405d80ba03ea029c00921de0eb40019043093201041e784470a29011602b80d1240602d201ec01303fa000c0bc80032086004c878803d21d61264879800921de00dc48b8351201a020c224810b007f03b4843403d80b203440019043007243cc0fc803706e6435c30f872f259200f480681a901261fc414a90e10152244487a403d806e02041a84013a1e61044876800921de000c8218419002612bc262922500e2417a009c00921de1044876846100fe000c821803721d6108c2108fbd21ea006406381f303ee421c82f81a1002500562fd8648801300242088053201a011485e8003208606a401e90eb008200240448447007e00547de405388b2014a038d1ab23f9014e02290bd00121044044404580121044876803d21d6021c0019043006e159422e807121e6162c843905f097a03b471b87610fbe169201ec4190013002490c900c8013002485e80f321e643c402981f70139002601e8fbd21e2011487688eb0e660b5439782cb0e5a48ec21480c121e6000c821919b001243ac25784990756169473084e707a611a42f0861c808b10a401e80c121e63ef48788045210e15d437340458196000c82181a70ea21574875403d882a0114878814f20be43b41d58003208612640fe803d1de63bd407584b5021204442d280b70219044624c803d0fae1f6c165921f05aa0f3c29084e50a5e113c0d891d28213078c8d588e681e710a40608003208643c406681d90352157c103841d0ef243ac95588e701f503067de80cb018243ba070c003208607a40f780e12179030600190431f7a00e4079806b0e5a48ec8cd80c121e103ce0019043007200dc2238459201a00540d481a7217a186c84340c1a1d6239c09940a980b2000c821803d002a23ac27784470e5a1cbc399923b243e0b4406080a901cf042484340a9a1c20a5405490f7233643bc07383af0f5902a601b867305e61fec30d83810ab602a485e40c1852a0a64328403f888e10a422b845901e643ac806873d0e7e49ec16880c1210e105401f40c18006410c26c80ed03ca06343aa88c9018100fe0019043007e07cc71f84af098a47f482f403fa1da000c821803721e6076401f918d20be07bc25140898112108c7de4089822243b40019043006e034408e872d0e6648ec1688089033e06a48068e73013d022601b841921d604b423f842121ea0fdc87b86730cca4384251804b011104b62ad856f040e0764879411d81a2000c821803900d50446001904308463ef401c80d1241e43b42118fbd01a2000c8218039210e074c0d084d90852081c20c806b11fa43ac39687552476499404e88c90b4a417c0fb858a81e7000c821844708b2130c806409d806e128a029c1fd000613640b9404b81aa170a01fc4b1097a03048784003800600fc82f805321d605247de80b5013a42f200fc6970be5000e01b801f000611b43f9900d0e660b4401f905f0ab6051c85e81e51d46421a01fc12d01e6012c7de803f01f71054876404b809619fa079c00301e615d487940f381e6421c02590f11332) (q (ReplayFast.packedGroup 6 0x149408482470f0228043258a24821b27244f7854913bd041604591a70aaa07cc0f681f70f72072c2a884f712b1022e04581990136041437f83c31c8a01ec03f807913be26344d686f1100e0c540888455079a0432088c633021b091c500410b93be042696f91c300f601fc03e848712a225b434690aa8117022c37f810593de026c03d807f00f226340828267144a277c4d6874b0e421bc2082c07b00fe01e451289df13921d2c390826881f3482c8d986b919a6166a045c1c101f61532024c7010a7a022c07d854d0e0203ec02480f9072e29d207cc0fb056603e207dc19922e24dfc947408b88da022a079c507007103be51580eb8a1a00e2073c0e7091e1c9c09240e781d602f414a80e71cf20baa076c2fb066a498c85840eb867e4554073c0631c8a18d41ed406980d24da2065c0cb024a18cc03180e701d60d842c740eb81962b6c31981250a5e20a423940e78196298c09280630c6614dc239881902d61c9c1c140cb982a2e1c7018d3315c2080416b9369209e08f205dcb7f085d0016245924f0e4e001405d80cb07ae0f8c24588a109da039c11a8033027623142c9851c81cf474427680e70276044c08281ff246239ac0f3840f02e1039e39380cb07ae122c4508674819713b424580c302a2231407380cb06d60082073c48b14461342065c6b9145902ee39386cf06f1001627685b70e4e1bd44338e2907ae474450589e3000e0874118837f000a103c0b7404b8e0e0f0a023c6c1080615cc2fc879b002602dc01683990646030c4ee403986861c0c36b860700961c0c36b8605019602ec01c8833008e2e1c117882306961b3c07540478406477c12c80bb01ce011c63e40e78e061b5c302820323be096405d80e70e06080c8ef80cb017600e4419822f104601ac1a58c69042e1b3c62f40eb96de2df410b8b6281cf320c0238b868197032c05d80390e061b5c2ee86cf01d618142c080e7124a36ec23a843081d71c0c36b86051c41039e0258e0e819702ec38182031066477c6338259008e2e5a05dc7030da61a5c18480bb0406048c6d940bb8e06080c4198ddb0e06080c36b85dd0072181407384831c2e38240658823069602ec2368d7881cf085c3fc830f1c2e032e6378e268097089c38186d71066477c212813680731c0c3698697267900c6070843f0072039c6ef80390096008473c803100ca0f74562835f1d8100e601c8164809700e40b280eb08da00c419f9249020e377c6c98d590ac612146e240398072032c07680eb08f207ec01880650d4e091c2a3812f035e012c5628d591422209a01cc0eb08f203b40fd80cb00621374840803909ba2adc1b0824704bd03b623680ea8197032c075c6d901c3048c367891d0041012e4d286b117fd00c6018846d0095036e73c8020809700c40258e79024e0082025c0c501b600c426c80e10d6203ac02583cb02462882075c2d302460f7a073c06504e5038606d80310dd201940708583158a14ac3dd918e81b7136407380eb01da2ae455e852902aa036a076c0eb0a6e14ac6a781551b7d03ae1f983ea81cf00c426c84dd01d614dc29580e708da350a073c0e7030621d2075c0eb1592060c55440eb8a5203ac2368a9881d7039c0c1888081cf055426640e1958214ac6e04031886a39140708e450972243c7a98de900620f2c0258f2c81c314bc29284df0972353a034c35d0c6a0ec4034882081bb14c43b840d580c6126a066c5670285032e73c88a2818314a433740138036004a05dc533093d02a629480a8813f0d7404f40a381ba028a05bc591102502d61238516815b01940d940ab89ba20da054c62908a1027e318873a813b092c25640938a6610b2046c27b0a1645f42be842507d9022619d9156810f18bc29640438fea1f0c02140858a263692041c62902b101c61ec855280df0d04001406b84b2011a033c3450711017608c812b0959016631c811680af14bc107405384da3f52028cd411c2208045774009848600241cc828705d9012e03287e2808f09540014043890a057a020cc8d190e191c645403f8a761dda01ec259000500e60328642806f3a9c60486311c1500b6016879b0012061c0a1802d00060c2c00484af0106021403b8081010e00648138fdf2222454c85480cb058e050401b907522be076c077894a806f00b43cd865c805b0024257823123de16bc2018055061616fc0168083010a02040438019204e3f7c8889153229a42a4065927508c21f6c95591a9139641d4193913f03ba1562016d1ef0b1208c402a8009030e0e72013c2f11f05002612d8191005a009c1ec800905d9009e0c8802704b600b6123879f0a2e28b2013c009008e11dc307841505da0e5c8eb4013804e00b441f401186820042004c41d0012011c008c02f004e00b421d400989f21054249825b0f36064409d91db0bb23184123865506820bbc0108e2d089621e404685b4800700f40218003208601047de8039007a004485e8ef70826002439788eb00de12848068321009a004a004c0032086012c878849900823ef400490ef075a00e400890bd006e0b2c90f83cf088e11248068ed1033e06f401f85208097104401e4041882a00f600890bd007a053c7de8003208600e4025819f0082002487790ed075e004485e843d015a403490f81bd01cd012e0208011217a00f400490ef21da0ebc0019043006e) (ReplayFast.packedGroup 6 0xb0417483930c7a11bc2de401b80ce048c3c540118036004200ac6ff1dd500060008dfd00b216a469180011bfa016435d83390b420e0400a8c03048e01f46f7405996e231d40008dfd068a21fc03b40018002278402c86b30d5e242463a8df300c60bec02f8c0301ce37bc3ea879b073e17e427a85c680bf01643598c7500c6242434180011bd6091c0028def1b36391403d84e11a4611149248839109901665b880591bde17bc24d884d103a31bc6fc4059800237ac35389e1048e300c02f8dfb1e9e37e4032862b093621349548acf00b2366c4748cd480bf091c6018b710be218c4104400196e21eec23c8dfb0002348c16f8859109a0ec402f8247180637e447a8cd480bf00045b884791bf617c469182df0f7637bc31687ce800300040378c748003022c6f7824b13c2090c18b8d9b16e211e46fd824718060b642f887bb2492035419a810710a61e1c13c800100be033477f80ab1b89022e5b884791bf617c43dd862d231e160c6fc407d80f617a46cd407b80f601f46fe407b80f601fe3038ee880fb0cfc031848f159e0d7c03e87c109363d3c4268b8b0c4e37e203ec4e1088a21541b6820a80f7125403d8dfd00fa123c062407d9bf601ec6fe85eb0c5a01f4567835f07b501f603d848f1bf901ee6fd8b710bda37e42c182df00f618b424a807d1c8a1c0466a808f1806461c2188001104a0dc413c407d9bf62dc42f68df91d820d5c66a407b9bf62dc42f682df1ac60f34316831a802b348c5b882d7052a0bbc6fd807b1bd60d1478f8f1d002a2b3c08d8e79131e335463a83652239005631882012552005203dcb71068a45f42f98c750d6e01de0358df280df2dc4185806f1bfa18ec03b82551be501e61a0803c80df01e418591f500dd01e618580bd1bde1acc5b8824f04aa37cc635879b1b8a33541238c031ac618dc121824b13c22dc436f835923ca37ac18b84791dfe21946fd4077868618ec01e4049848e243c024834f11ee225c4ed8989071e1322024c3e312f500563e28df0801b0d642dc400b9436005400580650019005650d800b002a0e04010807b009220c441a884f069a035450086830d5e283c635898d2302277a024c00b002a0e04010807f00f201f403b8625140212fc34080d5109a0ec404f804880ef01dc507808b144a28042fa800b00ca01fc03e923f078e4462045c077141e31ac500407780fe01f42c384bf140218ac024c24711f5007e3128f80802b25b400f800b00ee005405e833508f216c404540159402005400fc01f1449005646a8479002a0124045c00b00f6277c4f7871313910126005847912ba283c2c485f509f2356c02391f4803f002c00a801f09360194005401f8016197c00a86b10d5e283c00f896d00ee498419a80a71391007e005892911aa426c512401592da005400f800b009201ec03c807d066a492491f90172632424a024c0bd1401007e426801f01162524005806324c2091c92482430091022e005884d003e018c1d8807900fa49841239249048601244798359055218ac509404980ee129c30180f5051a385200fc2470f660ec44a888fb00f601e403e835906aa0aa417c8637123e11bc483401592da005400580bd003d005642683b1002a25b4426881d003e18b4417870f11da03ec005806300ee01ec03f807924c20cd417d9249047e1e842188a0f0afe1afc35280492146408c0df832c80931afc07b83c50065007e42683b11402091c47d801580f201f4318801505520d64453401580f201f4152400d98de1e0c387400b81de25b400688fb11aa007c16b835f00f201f4150879d063e1c640248a2b00160d140458a25002a01ac507408b922a11e448f400b85ae28ac1a2800d01de197c177800b00fe01e480e80a32241012600f835f001a28ac00580ef00f601e403e86bb0092197c16d809f05de02e43e4838d06c60ce417d8ea52139012600f835f1456002c03c807d00922e5c16b82a10f3a0c7c8be8892809328ac35d801f06be01e403e833905f6180476f82e1141e177402486350b023b64218404980f201f445f82d705421e6405c84070f9209d4925838c803f002c44d400d9456002c077807b00fe01e402489df113625b44f7852b06be00344d686f110160dbc0db8107068a007c8ea400d945601244f787010016226c077896d06be277c295807b00fe01e400289c90912121c0da880b03fa0dbc0db810700190126005889b01de01241af896c809328ac077807b00fe01e44ef896d040206d42428489135a272435c8066801b14e427f8a27221a1bbc8cd857d032e1ee2005ca2b01de01240058e7912a223ec4b6887d00f624a41b283530f661f147b288d48017022c07c87b900f201fc005936d2051002e03f80f900f2022c006903102121ee49058ff7020a40bc73d8e7d001602cc05780b100f60434257826712da25444ef898d1e5e26b4085836506ae121409a897307f60b8a006c08b01f21ee4905810500fe01e49b690290222003427b84ce801b12bc03f80790f72482c7fb865d014a02cc03f80790b5e173400690108223022c03c807f01f21ee49058ff7020a40bc4e484b30a1a40b2084c08b00fe01e407c8e7f0f0228941238105205e39f4086826712da25444ef8a011c8a0d5c084864a81f30c4403c808b00fa041480d88e51cde39c408689ef12da25444ef80f906ae)))) (q (q (ReplayFast.packedGroup 6 0x433c0cd85108097153c8e2403b81b6006402580650052017470e8e211cf20064641909b109a1f0c3108e030702000401d8dad0b4647446b9809b1ba900ee00c8c83213621344fe819f09c200ec02b8d7280bb02641d9404b9cf2027c0104029809600a4125824311ae09fc24e402980322e1c598824700520d645834029848e25d4014855b1c8a2d8c58384e100ba18ac5c9405d80ca3662014c029004200a402582470496090c05a8b7d0022129c097404b80322e1a014c019170e00a492481070d9e004c42687f5066e018c123824300de1dec0218b651c8a0212021c479025d00a65a18019170e00a45be40179c8a01741f18016805311e45cb82470052011c5c740298026214c3928063160e05f45c9401980521b3c00c402ba2ee012a014c0210e4e006619f80190052004c426881d00c631bc009884d103a018c0c78d7e805339e40148019014a004c426881d00c61a9c1668c6f005620f4147402b8052018c009884d103a31bc37680668053004c42780630d4e00a41668e790056010c31984791c8a16341424043805600646a6402b9cf2018c009884d103a00a400c818f00263404552802b08f235aa015c85506da09c2014c045005100662d18029067e004c426881d00c6165473c82cd18de00ac3ee888f1342251c00c825c80570cfc0318013109a20740148c6f123a041c11f82450b4600ac0348031109a1fd4021800080d31dec0a0860c80cf32f455889691b69010e27d8db6807714942708042805300ec0148c20807700ec05e8013109a20740318c6e8053039c01d80bd0b2a4984030824d06ea00a414b405b8d662ea201dc48f0076156c0738a63091e00ec2ad8595019604940098857070a21541b680e717aa156c36180a70b462fdc21c820a8077019c09280b90076168c02d850f0026213435380770001016e01d85a30b2a016c319808080b71a9c05c81250026213c01d85a301862a9201dc12500d200ec52680c508da28da01dc06900fa02e453181250026215c1c288530f0e21341d8881d00c618d45238c2f1eca39a49b482d7235a1b34166843105560a8c13a803b01a202542c282c91d1a016a034c1250026215c1c2884d00c60334067806901aa25d439140d58a6a2d8a067c125019e14d45fb40cf932a004c42680b90b2a1a9c147846d1dad0336687853517aa0316009884d0e923292061c10f000102e619f80630026213440e8e7918de1792051c4791c4102260518089044e0cdc3ad91c5019e0892044c0a3018a13e43cf82150186028c0a08063017202242e2919d099d02e60a080b8818b028c7e8875a81874714051c0c3018a089c09280a2818b030c06281250b4600140668c4f0d9e032a066c6cf00f9031606181251c0607f406180c5024a36b435981b8818b049464140c38436036a05cc4d908062772035c30b00d638b205bc48d08de13aa027c12920f61b94027409b80020b74477408b8116026c2a18d41023639e40e68c8f02f6141467840b3a28a450c28c90a08163376c5b38b47046e2d52057ce3509e238ca055c84f0025029e6b58b5315462fa2052c62d0975028e03e8c82813f1c1c172408b83fa065200cc0190dd21bac5018ec1143902062218a9e80fb0c2c01040798b5e320c5c3825500f101ee0728392806f00dc2708e5480ef1b74295828e80e7004c1314047866e00ca011c1ab0027018c22280310e4e4714031844509b2100c009849123b5004e0118073002627d4423889c8027018c2228403008e1364009868e8047100c02380770046018c22284d90c82004c038816d048101ce0238063088a136420191db092201cc27089af0fb901ce4f887dc808f018c22284d901aa1abc3618047238a01dc0a0854f019e27ea023c6a10872011c073907900e501de0a0833b00ee018c22284d901aa1abc350840309a6231203bc063088a1364113833b086d008e23c8063088a00c4393802280e7380c033c0e71819008e031844509b2035435786ad0d42050402385fd0806231405b8eb500461a6c2aa822901861834039813d084e11bc1984045866a071a005c00b0089013600580f0806716242fc807724d20a342d686f704921bec3798c6100ce018c00c8c6b0d7e01f4130899d080246cc2e680330102022c192807b05d900ce200804d1cba00cc080811481171bdc3c983a30272038c939408188960adc88f9105224244a480e84490c2e35f203ec5f90b1201dc03385ad0de6006435f830314ee100417640778bf201dc1ec806700320f9c18086bf0b1202dc20f81870b5601ec48940778d7e107c0c383d900ce00641f383010f621624205807705d9019e2fc8589011647ac8a68c6b0b5e096c7ef806713c6454c93a87df0e6e01f404088eb204d01f62fc808b229a16bc635806713c6454c93a87db23520f9c1ec8589016e3cfc1cc807d0901019e2c48c6100cd022e2fc806f011631ac8d991530b9a17e463585890b2a104420a840923423f7c9348c61228e4a4c8138c3508920c844c4813908e1022e03785f918d6162435f85d31c9e46cc2088409234249a46308971252608e44248e59183d01de07f817480df01dc3ea806e80ef16242fc807722ae1064630865880fb0c2c07480ff020641d413590a880f703dc18440778bf200b4018406f8bf2393c208803122ad019e35f8b1280bf091411f843a80b3) (q (ReplayFast.packedGroup 6 0xf2c3b380050b4602043678085013a017c03e409d813602ec04a407d89da1d7437a876507ca1c9c24584031656231203dc4ed0036122c3b28767117610343048eaf043e155202bc05700f618cc04e809a80f7150c02340578a4600042a0804d00ae1b740148055002e1aac2e7805b9cf2019202bc543008e148c02b80010dba150412387b70516470c02d80290182006202dc0010a8200a424286ab0a7a150c023807b00ae1b7437d852300b6026c03e809d1dfa0f2c04f855304861dec032409f80aa01342e78082813b18dc041c247002d01f601486ab009a00c42af8e79048e01943de801680b700a4355804d006218cc202855f1cf201941dd405780760d5c026402380ae016c16f802280f700c42a4803680d70d5c45940498a02012202cc6a908cd011636f86b4806b009c29580008057006401583410cfa109423e82e90e0e18f43b582c100b2061c03d81c5057900ae32e82470136160c3ff82e90e0e17f402284790cfa11bc23e8645018e01ac0159177074a084c2cf8613006a100c35e826f099e135c34f91f5045900d6000807d010600d4023406b8c7a11f4174846f01f9001e003806a8137001c7114099800e02da045c0070115025e00380ae8093001c0244051800e014204ac0071c59024600385608113001c2294085800e0cf2041c0071b210206003821080fb001c13b4079800e0c7203bc007073501ce003844a80df001c49d4069800e25da033c00710f101960038dc280c7001c74d4061800e37da02fc0071459016e0038cfe80af001c6c04055800e2e62026c0071a81012e0038e34808f001c6c2403b800e33c201bc0071bc900c60038e10805f001c6474029800e36f2013c00715dd008e0038b508043001c5b0401d800e36e200cc0071c65005e0038c26802700bc04e801c801f49243838328800f005c367800f048e001c0078013016a005c00c8021048631ac38d80230aa61bdc17f402380220e62003c00f002600640038021112200c46358e451e9e3d1405640218db6003c00c80130042189401188910061008e007801900ca001c63580290046391400b8381088a3664429885506b20d6c392836d17d223e40268c0c8047019466e8bbf19820b642708e6480431b6c0108013000e39140328023212a00ea011c00f00321624009800707c23d144488e4500ca00c46cc40218032004c0038e45001e019412180550062111442687f500420d646128bf709aa2ffa010ccef1982135466640198026001c72280651e9e008400c802708de255c01b40198042004c003800f0052091c7b1846f0046308400c8c2480473d3c7b18e4500ca008c676835900772f944d240239ec639143158019076a0d6467740219e9e004c0038e45001e019401482590042091c301847d051a008c01d80470c560ed41ac8c3b0496095405090dd053a404a023ce451e9e3d8c676806506b2083201dcf4f00ca30847228bbf17d218a41da858700e6212c3d4884d105e0004041834901a62ea2011cc1b1e9e39140328023006f227c1da402394f21ed2010cf4f1c8a01943538073109a0a4c147824700ca01cc42987251ec6227c010801905363082010c0651c62147c5a08cee803300ec17340139cf2005c0078f4f2492041c12380070032004c42687f51c8a1a9c175828f006e395427d80008033005c003800f00ca18e438382fb066a180c79f86fd204a11bc2a240178042003c12380170a4600647a2887d0045006629182470042004c42686a70a8611bc00c4017801e091c0108013109a001c35380db002e168c2378e4500333d3c4148be5051d005e06d800f0486092c12380070032005c4148243048e00840118281023e027200bc283002d00660108be310523c4c011400788da003c1238001001e11e4003801300ae21346108be9184a20bc21982b9008e306a003c04b0a7a003c01087090442268c1cb805b0032169c37e8007031247dc050405b8a7a035c8f681cf02c215da00cc04b004214f411089a308f2019406f80190e19015e23c805706b233bc014801310a61c947a280650475015e007804b1e8a008c4878efe80973d1400082eb1182008c00088c105d63d147a7847900ca00a402586a7134a1acc84a8a730ad23152025c05b017e269201dc647074d009e123800e803308843be847b23da0c1c013400f803200ec570800f0032305470e804b00ae122c01d88110d4e000402f8e5d1ae6007404884330882408c276830703be12a202fc5a30095015e01880570096003c01d801d0032204403285a31dae232c72e80010882387460a8e031ae613f41b440578096003c01d80190d9e1c7a025c00f0076006410c804b001e00ec00c881100ca1a9c02f8ae1182a015c44280ab012d015e01d804b001e015c00c80a280bf00ec00c84a480af00645708e450032204435380570026213410c828e80af391400c881100ca025c1b08c148097003c00c85de801f00ec032801915c2015c0318dad0a6a012c0188dd50d621b1442687f50a26041c284891d00420d040088061044e003a025c03b00ae017c00c8a030095017e01d805700420064501880306820044122805f23ea196403c83ff04ae385a031c03b00ae0064501819280af038403280191c0636b4270844510aa0db442687c30fea2b84000895f020e037448e8dd50042022427c83410022) (ReplayFast.packedGroup 6 0x43278557234a450489c83b703a2432c16785b308ca44d4005913f082e3f52000c0070b5e007400f801924ce00e400280010f4e392c84f9139004644f2000c01d003e00642d782590006001401085b3000244ec83684b322790006003825900060b3c9338039001e0df41db81d103e207ac00080b3001a456c8a890d1082e1194005856a801b00340084021a0ee457425991588033001c01c85af04b2000c002800f226e392c3278018803b001c2d7801d0a1a001c7788656803b00742d7825900060014007864f228244dc2d98413227d00762d782590006003c00e801f1b9e008401285b3004e104c8ad40278abe104c8ab4025a2b2157c8ae4021800e00e400280252282008486a4025800e00e42d78259000616cc2098005227e434c010c1eb06f9007e2868006803b001c2d78259000600140078b0b1b9e44dc2868007000600e4012855f06fa07ac86685bb21a900660018025161612cc4fc401790fe001a006c00d04aa0202009c0eb000d001600380eb000900467998c7c801316a40034005800e21fc003800505f60d8c35d91ef0655001681d80050012001c03f82470c0a21fc177825906410026003801b04a6001403f903b001e0f2412389a90c0a002428682ef034a096426d800300ea455a004c0070d6e092437b85d4800b001c260903b001e00242ee85ff0c0e131c00881a5000a391401e82550d5230ec6238c8d00261b7c1ab862d0efd004600380090bfe181c00783c90036094c26d80108027311c16f8c8c8023001c263903b04b2000c12a850d0cb601048ac4009800e3cec0d2800f0792002400d850d04a6136c8ab4009800e002443f84c6801f001c13d85dd001e41f412c86050a0e3bc400980112076131c260800304aa005c22f8c47191a39a440e883b22dd005e003800f0022004c83e84c720760964001825500da09ec30284c10b020a7c0d287010a0e1b4c34b86910bba461c18481070326094c241809318a9004e003827b084a001c0098011002a003c2f986b704b21a4400b80190006014c15b803f072d0066003801504f6181400b80010dba10a42f986970f46177435b801b053e170400e80190a7612dc11180b1052212241a68487148e06145984019800e005c2f986910e0200648c383968033001c38080110be6007c00a8b97003609ec30285c100021b7434b87a3003a1a4439c828f0f8a0a7c04681fd160e0e445a14017800e09ec30280150be61a5c3d186b70036005c00f8001003a006200fc223000d0076293852b1471006636e8b97170e01645c74017800e004c0088015001e17cc35b82590d2e1a44285829f0e02000c89c805305ea0adc72f86fd0612194c2b690af0001004e0078379002303cc003400fa2fa001a006cb6f0a922df2004c4c10bc640ea003c0090092001a004c00d008e026c3198011004e003c01880350012022435480610076001c00280370516470c9098000801f11e40078011801a001c02f8503009d003e006800f0012022403c8035000e0044393806480230024030809b0d5201bc8cc400f80120132006c5a3000d002636780078076015400480070bce025400e85ed0136197c01486ab001e005c16c801301061b7c1ac828f107619a400f8010800f003402a80290d560024007801705b2017c00e8019000e31ac2fc84e3008e0d0481280431e7a009c0188361010d001e006802f00aa001c00e4019801e026c02a8009002e0b6400c400d80aa0024007801705b2003400f809b003300ec0478018803f007419a80090cbe00cc033400d801e002401486ab00aa005c0098061001a00ea008c17f18d60d04008812f05da0c6403840139c8a11b401a801d024e3912007c0550052091c04d80090bda003c023818f10460ccc048801901520002007c07b001e0154013803500760d6c03080090cbe020c144830f048e025c04d400f8c7e0072004c04b003e0074015800f02fe004c0048243049610ea004c04b003e0084004801d001e00ac0bf89a68013002400e800f0c9e00ac0bf801300ba0364146880d00c6424c887910b00471464000400f803a00ac924805f0026233c007847d1011002600e801109f2008c3018009005a4a92011c01d005603b40bf89a700461664034402389f2085409f80c902dd008623c804a803f0d0400ec05b00960134010802900321aac00e80350112007c3e2804700aa26ec2368050804300a402d801d01061aac00c86db009a0224013844d061e00ec0108017048e01f404d40218db60b6c13e82a6803b39e401d804d005e01dc0228e4506ae019402d811b13ca05ec33087b30f8a0e340118533003a01ac010404586f2019402d8057010601cc08d8083008a091c3db404586ae1b7c0228f4d077501de1bc806500b6020c03b808b00e701cc177862280ef3914090805b00e6005c305801880b700ec014805b08de011a02dc019009a016c123809b06ae3b6a02dc479002e018402680771c8a020c01480550d560a3c2e787c526d2016c02840838132006431580828103234c6ed407d812e0152003c341000d01ee355802880d31c1c17e40058092048c24584ed000a2314393815100f617f403e400580f611e427691d90036026c04a85810b460014034848b0d9e059c1fe8825070a015400b804d00a24da203dc12300f613b400086dd0036122c83d80350eca))) (q (ReplayFast.packedGroup 2 0x36ba006c007002e000400580eb001e38140028d2705be3a5488e40038016005c12c8003000e099479d91c9000a3a5421280528017005c5c78001800e00048e48379000e16bc000800b1e7609640018005082644da005c00704ca195a000c0070b5e007c778865b003e00742d7825900060014007801924ce) (q (ReplayFast.packedGroup 1 0x417d86bb06560cbc0fa800906f50006000801306f100060038015000e005c00080031bb6002c002800d0026006c286913b1d2a136c88e8d0f05be) (ReplayFast.packedGroup 0 0x383450002005c8f74001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38917 : (runProg 6 (evenMask 217) (s38917,get4 s38917 0) p38917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h87 h90 h93 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z6926,(R u1 Z4 1)⟩,⟨Z774,(R (R Z4691 u63 63) u127 127),Z774,Z774⟩,⟨(R u100 Z1794 100),(R Z5285 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2703,Z5840,Z2703,Z2703⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4086,Z7303,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R (R (R Z4978 u63 63) u93 93) u127 127),Z1038,Z1038⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6092,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),Z7604,(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5069 u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2282 100),(R (R Z5607 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3302 126),Z6436,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z605,(R Z4540 u117 117),Z605,Z605⟩,⟨Z1606,(R (R Z5179 u84 84) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z5750,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z6737,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R Z6992 u28 28),(R u65 Z25 65)⟩,⟨Z800,Z4724,Z800,Z800⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2744,(R (R Z5861 u63 63) u127 127),Z2744,Z2744⟩⟩,⟨⟨Z296,(R Z4124 u84 84),(R Z7354 u28 28),Z296⟩,⟨(R Z1097 u18 18),(R Z5008 u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2162,(R Z5518 u93 93),Z2162,Z2162⟩,⟨(R u121 Z2962 121),Z6184,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4360,(R Z7691 u28 28),(R u76 Z481 76)⟩,⟨Z1373,(R (R Z5102 u84 84) u93 93),Z1373,Z1373⟩,⟨Z2320,(R (R Z5628 u109 109) u117 117),Z2320,Z2320⟩,⟨Z3328,(R Z6496 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z653,(R Z4576 u117 117),Z653,Z653⟩,⟨(R Z1654 u94 94),Z5212,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2582 u18 18),(R Z5770 u117 117),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3545,Z6768,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z7096,(R u1 Z44 1)⟩,⟨(R u82 Z897 82),(R Z4916 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5434,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u126 Z2816 126),Z5942,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4168 u84 84),Z7419,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5025 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,(R (R (R Z5550 u63 63) u93 93) u127 127),Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z6252,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4404 u93 93),(R Z7740 u28 28),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5125 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2393 126),(R (R Z5652 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z6568 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z687,Z4610,Z687,Z687⟩,⟨(R u65 Z1700 65),Z5236,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R (R Z5792 u109 109) u117 117),Z2645,Z2645⟩,⟨Z3613,Z6812,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7218,(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4935,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z5473 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2882,Z6024,Z2882,Z2882⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4204,(R Z7578 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1203,(R (R Z5046 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2254,(R Z5575 u93 93),Z2254,Z2254⟩,⟨(R u62 Z3181 62),Z6320,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4452,Z7778,(R u76 Z586 76)⟩,⟨(R u62 Z1520 62),(R Z5155 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2467,(R Z5729 u109 109),Z2467,Z2467⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),Z5263,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3661,Z6849,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z6959,(R u1 Z10 1)⟩,⟨(R Z781 u12 12),Z4702,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5294 u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2714 u84 84),(R (R Z5846 u63 63) u127 127),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z247,Z4100,Z7323,Z247⟩,⟨Z1047,(R Z4983 u109 109),Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R Z5503 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z6108,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4328,Z7637,(R (R Z461 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5088 u84 84) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5611,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3306 126),Z6452,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1620,(R (R Z5183 u84 84) u117 117),Z1620,Z1620⟩,⟨(R u121 Z2535 121),Z5755,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,Z6748,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7003,(R u65 Z29 65)⟩,⟨Z808,(R (R Z4730 u63 63) u127 127),Z808,Z808⟩,⟨Z1871,(R Z5418 u93 93),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z5866,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4136 u84 84) u93 93),(R Z7360 u28 28),(R u7 Z304 7)⟩,⟨(R Z1101 u18 18),(R Z5013 u109 109),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2186 u122 122),(R (R Z5534 u93 93) u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6200,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4367 u63 63) u127 127),(R Z7696 u28 28),(R u90 Z485 90)⟩,⟨Z1388,(R (R Z5108 u84 84) u93 93),Z1388,Z1388⟩,⟨(R u62 Z2356 62),(R Z5634 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,Z6508,Z3339,Z3339⟩⟩,⟨⟨Z663,Z4584,Z663,Z663⟩,⟨Z1659,(R (R Z5221 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u82 Z2602 82),Z5776,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3572,Z6773,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7107,(R u65 Z65 65)⟩,⟨(R u82 Z909 82),Z4922,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨Z2828,Z5964,Z2828,Z2828⟩⟩,⟨⟨Z334,(R (R Z4176 u84 84) u117 117),Z7442,Z334⟩,⟨(R u7 Z1143 7),(R Z5030 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2228,(R (R Z5555 u93 93) u117 117),Z2228,Z2228⟩,⟨(R (R Z3094 u28 28) u64 64),Z6264,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4411 u93 93),(R Z7750 u28 28),(R u76 Z574 76)⟩,⟨Z1449,(R Z5141 u84 84),Z1449,Z1449⟩,⟨Z2402,(R Z5713 u117 117),Z2402,Z2402⟩,⟨Z3386,Z6588,Z3386,Z3386⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4619 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z5240,Z1706,Z1706⟩,⟨Z2655,Z5797,Z2655,Z2655⟩,⟨Z3617,(R Z6819 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3879,Z7244,(R Z162 u12 12)⟩,⟨(R (R Z968 u84 84) u87 87),Z4955,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6040,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z387,Z4228,(R Z7588 u28 28),Z387⟩,⟨Z1223,(R Z5052 u117 117),Z1223,Z1223⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5581 u93 93) u117 117),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 Z3191 62),Z6340,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z590 76),Z4464,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1564,(R Z5160 u84 84),Z1564,Z1564⟩,⟨(R (R Z2480 u40 40) u64 64),Z5735,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3446,Z6700,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R (R Z5267 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2675,(R (R Z5819 u109 109) u117 117),Z2675,Z2675⟩,⟨Z3668,Z6857,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z6965,(R u1 Z16 1)⟩,⟨(R u76 Z785 76),(R (R Z4708 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5300,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2729,(R (R Z5852 u63 63) u127 127),Z2729,Z2729⟩⟩,⟨⟨Z267,Z4110,Z7332,Z267⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4987 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5510 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),Z6128,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4336,(R Z7650 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1355,(R Z5093 u84 84),Z1355,Z1355⟩,⟨Z2299,Z5618,Z2299,Z2299⟩,⟨Z3319,Z6468,Z3319,Z3319⟩⟩,⟨⟨Z625,Z4554,Z625,Z625⟩,⟨(R Z1630 u64 64),(R (R Z5187 u84 84) u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2548 121),Z5759,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z7026,(R u65 Z33 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z4906 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1877,(R Z5424 u93 93),Z1877,Z1877⟩,⟨(R u62 Z2787 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4150 u84 84),Z7367,(R u7 Z309 7)⟩,⟨(R u82 Z1108 82),(R Z5017 u117 117),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2194,(R (R Z5538 u93 93) u117 117),Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z6220,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4380 u93 93),Z7728,(R Z515 u12 12)⟩,⟨Z1392,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1392,Z1392⟩,⟨(R u62 Z2364 62),Z5640,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,Z6528,Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z4590 u109 109),Z669,Z669⟩,⟨(R u1 Z1674 1),(R (R Z5227 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z5781,Z2619,Z2619⟩,⟨Z3589,Z6782,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3861,Z7175,(R u82 (R u65 Z69 65) 82)⟩,⟨Z919,Z4927,Z919,Z919⟩,⟨(R Z1945 u40 40),Z5459,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2849 u63 63),Z5984,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R Z7450 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2238,(R (R Z5561 u93 93) u109 109),Z2238,Z2238⟩,⟨(R Z3119 u122 122),Z6284,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7756 u28 28),(R u76 Z578 76)⟩,⟨Z1469,(R Z5146 u84 84),Z1469,Z1469⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5718,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3413,Z6608,Z3413,Z3413⟩⟩,⟨⟨Z705,(R Z4628 u109 109),Z705,Z705⟩,⟨(R Z1735 u36 36),Z5244,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2660,Z5804,Z2660,Z2660⟩,⟨Z3633,(R Z6829 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4062,(R Z7253 u28 28),(R (R Z166 u12 12) u36 36)⟩,⟨Z980,Z4961,Z980,Z980⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5484 u109 109) u117 117),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2913,Z6056,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z405 1),Z4242,(R Z7593 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5058 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u76 Z2272 76),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3195 126),Z6408,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4514,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1578 u63 63),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2487,Z5741,Z2487,Z2487⟩,⟨Z3456,Z6714,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4672 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨Z2684,(R (R Z5828 u109 109) u117 117),Z2684,Z2684⟩,⟨Z3677,Z6871,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z6976,(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5304,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2738,(R Z5857 u117 117),Z2738,Z2738⟩⟩,⟨⟨Z291,(R (R Z4118 u63 63) u127 127),Z7339,Z291⟩,⟨Z1079,Z5002,Z1079,Z1079⟩,⟨Z2151,(R Z5514 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2958 121),Z6160,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4348,Z7676,(R u90 Z476 90)⟩,⟨Z1361,(R (R Z5098 u84 84) u117 117),Z1361,Z1361⟩,⟨Z2310,Z5622,Z2310,Z2310⟩,⟨Z3323,Z6488,Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4564,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1640,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1640,Z1640⟩,⟨Z2563,(R Z5766 u109 109),Z2563,Z2563⟩,⟨Z3530,Z6761,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7064,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5428 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z5902,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4160 u84 84) u109 109),Z7394,(R u7 Z316 7)⟩,⟨Z1118,(R Z5021 u109 109),Z1118,Z1118⟩,⟨Z2202,(R Z5544 u93 93),Z2202,Z2202⟩,⟨(R u121 Z3047 121),Z6236,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4388 u93 93),(R Z7735 u28 28),(R u76 Z522 76)⟩,⟨(R u90 Z1424 90),(R (R Z5119 u84 84) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2386 126),(R Z5647 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6548 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z678,Z4600,Z678,Z678⟩,⟨(R u65 Z1692 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,Z5786,Z2631,Z2631⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,Z7191,(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,Z4931,Z940,Z940⟩,⟨(R u104 Z1954 104),Z5467,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z5996,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4196,Z7569,(R u71 Z362 71)⟩,⟨Z1195,Z5040,Z1195,Z1195⟩,⟨Z2242,(R (R Z5568 u93 93) u117 117),Z2242,Z2242⟩,⟨Z3124,Z6304,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z582 76),Z4432,(R Z7765 u28 28),(R u76 Z582 76)⟩,⟨(R u62 Z1509 62),(R Z5151 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R Z5724 u63 63) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3424,Z6644,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4640 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),Z5259,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2664,Z5809,Z2664,Z2664⟩,⟨Z3645,(R Z6842 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4072,Z7262,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z4971 u93 93) u109 109),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5489,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2923 104),Z6076,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4249 u63 63) u127 127),Z7598,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5063 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5602,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3202 126),Z6416,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4528,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5175 u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u104 Z2498 104),(R (R Z5746 u63 63) u127 127),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3471,Z6725,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z4684,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u36 36),Z5278,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2695 100),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3712,Z6919,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z6928,(R u1 Z5 1)⟩,⟨Z778,(R (R Z4692 u63 63) u127 127),Z778,Z778⟩,⟨(R u100 Z1799 100),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2704 100),(R (R Z5842 u63 63) u127 127),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4092 u109 109),Z7306,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z4980,Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R (R Z5498 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z6096,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,Z7628,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5070 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5608,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3303 126),Z6440,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,Z4542,Z606,Z606⟩,⟨Z1608,(R Z5180 u84 84),Z1608,Z1608⟩,⟨(R u57 Z2512 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z6742,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R Z6995 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R (R Z4726 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5310,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2772,(R (R Z5862 u63 63) u127 127),Z2772,Z2772⟩⟩,⟨⟨Z297,(R Z4132 u84 84),(R Z7356 u28 28),Z297⟩,⟨(R Z1098 u18 18),Z5009,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2169,(R Z5519 u93 93),Z2169,Z2169⟩,⟨(R u121 Z2963 121),Z6188,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4362,(R Z7693 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1375,(R (R Z5105 u84 84) u93 93),Z1375,Z1375⟩,⟨Z2348,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2348,Z2348⟩,⟨Z3333,Z6497,Z3333,Z3333⟩⟩,⟨⟨Z654,Z4578,Z654,Z654⟩,⟨(R Z1655 u94 94),Z5215,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2585 u18 18),Z5771,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3546,(R Z6769 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7097 u28 28),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4917 u84 84) u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5436,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u126 Z2818 126),Z5950,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),Z7421,(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2220,(R (R Z5551 u93 93) u109 109),Z2220,Z2220⟩,⟨Z3071,(R Z6253 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z535,(R (R Z4405 u93 93) u117 117),(R Z7742 u28 28),Z535⟩,⟨(R u90 Z1433 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2394 126),(R Z5709 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6572,Z3382,Z3382⟩⟩,⟨⟨Z689,Z4612,Z689,Z689⟩,⟨(R u65 Z1701 65),Z5237,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z5794 u109 109),Z2646,Z2646⟩,⟨Z3614,Z6815,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,Z7227,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4936 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),Z5475,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6028,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z368 71),Z4214,Z7581,(R u71 Z368 71)⟩,⟨Z1205,(R Z5047 u117 117),Z1205,Z1205⟩,⟨(R Z2263 u36 36),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u62 Z3182 62),Z6324,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4453 u117 117),Z7783,(R u76 Z587 76)⟩,⟨Z1553,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3441,Z6668,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4656,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),(R Z5264 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2670,(R (R Z5815 u63 63) u127 127),Z2670,Z2670⟩,⟨Z3663,Z6850,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z6960,(R u1 Z12 1)⟩,⟨Z782,Z4704,Z782,Z782⟩,⟨(R u100 Z1846 100),Z5295,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2722,(R Z5847 u117 117),Z2722,Z2722⟩⟩,⟨⟨Z259,Z4102,Z7325,Z259⟩,⟨Z1049,Z4984,Z1049,Z1049⟩,⟨(R u121 Z2112 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6112,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4330,(R Z7646 u28 28),(R Z462 u12 12)⟩,⟨Z1341,(R Z5089 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R Z5613 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3315 u127 127),(R Z6453 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z620,(R (R Z4550 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1627 u28 28),(R Z5184 u84 84),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u121 Z2541 121),Z5756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z6752,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,Z7005,(R u65 Z30 65)⟩,⟨Z811,(R (R Z4731 u63 63) u127 127),Z811,Z811⟩,⟨Z1873,(R Z5420 u93 93),Z1873,Z1873⟩,⟨(R u62 Z2781 62),(R (R Z5867 u63 63) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4140 u84 84),(R Z7361 u28 28),(R u7 Z305 7)⟩,⟨(R Z1102 u18 18),Z5014,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2187 u122 122),(R Z5535 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6204,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4368 u63 63) u127 127),Z7701,(R u90 Z486 90)⟩,⟨Z1389,(R (R Z5110 u84 84) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z5635,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,Z6512,Z3341,Z3341⟩⟩,⟨⟨Z664,(R (R Z4586 u63 63) u127 127),Z664,Z664⟩,⟨(R u1 Z1663 1),(R Z5222 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u82 Z2605 82),Z5777,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3574,Z6776,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7126,(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4923 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1934,(R Z5456 u109 109),Z1934,Z1934⟩,⟨Z2829,Z5968,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R Z4178 u84 84),(R Z7444 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,(R Z5556 u93 93),Z2233,Z2233⟩,⟨(R (R Z3097 u28 28) u64 64),Z6268,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4412 u93 93),(R Z7751 u28 28),(R u76 Z575 76)⟩,⟨Z1450,(R Z5142 u84 84),Z1450,Z1450⟩,⟨(R Z2425 u63 63),Z5714,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3388,Z6592,Z3388,Z3388⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4620 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨Z2657,(R Z5798 u117 117),Z2657,Z2657⟩,⟨Z3619,Z6822,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,Z7246,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z969 u87 87),(R Z4958 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),(R Z5481 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6044,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R Z7589 u28 28),(R u1 Z389 1)⟩,⟨Z1228,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1228,Z1228⟩,⟨Z2269,(R (R Z5582 u93 93) u117 117),Z2269,Z2269⟩,⟨(R u62 Z3192 62),Z6344,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4466 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1565,(R Z5162 u84 84),Z1565,Z1565⟩,⟨(R u104 Z2482 104),(R (R Z5737 u63 63) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3447,Z6704,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),Z4668,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z5268,Z1756,Z1756⟩,⟨Z2677,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2677,Z2677⟩,⟨Z3670,Z6863,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z6969,(R u1 Z17 1)⟩,⟨Z787,(R Z4711 u117 117),Z787,Z787⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5301,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2731,Z5854,Z2731,Z2731⟩⟩,⟨⟨Z268,Z4111,(R Z7333 u28 28),Z268⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4988,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2125 121),(R Z5511 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6132 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4340 u109 109),Z7654,(R u76 Z470 76)⟩,⟨Z1358,(R Z5095 u84 84),Z1358,Z1358⟩,⟨Z2304,Z5619,Z2304,Z2304⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨Z626,Z4556,Z626,Z626⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),(R (R Z5760 u63 63) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3524,Z6756,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z7056,(R u65 Z34 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z4907 u84 84) u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1879,(R Z5425 u93 93),Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4154 u84 84),Z7369,(R u7 Z310 7)⟩,⟨(R u82 Z1109 82),Z5018,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2196,(R (R (R Z5541 u63 63) u93 93) u127 127),Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4382 u93 93),Z7732,(R Z518 u12 12)⟩,⟨Z1393,(R Z5116 u84 84),Z1393,Z1393⟩,⟨(R u62 Z2365 62),(R (R Z5642 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6532,Z3355,Z3355⟩⟩,⟨⟨Z675,Z4594,Z675,Z675⟩,⟨(R u1 Z1677 1),(R Z5228 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R (R Z5782 u63 63) u127 127),Z2620,Z2620⟩,⟨Z3591,(R Z6783 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7178 u28 28),(R u65 Z70 65)⟩,⟨Z922,Z4928,Z922,Z922⟩,⟨(R Z1948 u40 40),Z5461,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2850 u63 63),Z5987,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7451 u28 28),(R u7 Z340 7)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨Z2239,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2239,Z2239⟩,⟨(R Z3120 u122 122),Z6288,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7757 u28 28),(R u76 Z579 76)⟩,⟨Z1470,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1470,Z1470⟩,⟨(R (R Z2449 u103 103) u109 109),Z5719,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3415,Z6620,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R Z4632 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),Z5245,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2661,Z5805,Z2661,Z2661⟩,⟨Z3635,Z6832,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4064,(R Z7254 u28 28),(R u100 (R u76 Z182 76) 100)⟩,⟨Z989,(R (R Z4965 u63 63) u127 127),Z989,Z989⟩,⟨(R u104 Z2070 104),(R Z5485 u109 109),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2914 104),Z6060,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z415 65),Z4243,(R Z7594 u28 28),(R u65 Z415 65)⟩,⟨(R Z1232 u87 87),(R (R Z5059 u84 84) u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2274,Z5598,Z2274,Z2274⟩,⟨(R u126 Z3197 126),(R Z6409 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4516,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1579 u63 63),(R Z5172 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2488 104),(R (R Z5742 u63 63) u127 127),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3458,Z6715,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4676,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R Z5273 u117 117),Z1779,Z1779⟩,⟨(R Z2692 u36 36),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3707,Z6882,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z6979,(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5306 u63 63) u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2740,(R Z5858 u117 117),Z2740,Z2740⟩⟩,⟨⟨Z293,(R (R Z4119 u63 63) u127 127),Z7341,Z293⟩,⟨Z1080,Z5003,Z1080,Z1080⟩,⟨Z2157,(R Z5515 u93 93),Z2157,Z2157⟩,⟨(R u121 Z2959 121),Z6168,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4352,Z7683,(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1363 u28 28),(R Z5099 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,(R (R Z5624 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4566,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1649,(R Z5208 u93 93),Z1649,Z1649⟩,⟨Z2566,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2566,Z2566⟩,⟨Z3531,Z6763,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z7067,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4912 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z5906,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4164 u84 84),Z7412,(R u7 Z317 7)⟩,⟨(R u82 Z1121 82),Z5022,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2206,(R Z5545 u93 93),Z2206,Z2206⟩,⟨(R u121 Z3048 121),Z6244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4392 u93 93) u109 109),(R Z7737 u28 28),(R u76 Z523 76)⟩,⟨(R u76 Z1426 76),(R Z5120 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2388 126),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,(R Z6560 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z679,Z4602,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z5232 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R (R Z5787 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3609,Z6807,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R Z7192 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,Z4932,Z941,Z941⟩,⟨(R u104 Z1963 104),Z5468,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6004,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4200 u93 93),Z7571,(R u71 Z363 71)⟩,⟨Z1197,(R (R Z5041 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2243,(R Z5569 u93 93),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6308,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),Z4434,(R Z7766 u28 28),(R u76 Z583 76)⟩,⟨(R u62 Z1510 62),(R Z5152 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2454,(R Z5725 u109 109),Z2454,Z2454⟩,⟨Z3425,Z6648,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4644 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5260 u109 109),Z1743,Z1743⟩,⟨Z2665,(R (R Z5810 u63 63) u127 127),Z2665,Z2665⟩,⟨Z3647,(R Z6844 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,Z7295,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z4973 u93 93),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5491,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2924 104),Z6077,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4251 u63 63) u127 127),Z7599,(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5064 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2278 76),Z5603,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3207 126),Z6420,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5176 u84 84),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u104 Z2500 104),(R Z5747 u117 117),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3472,Z6728,Z3472,Z3472⟩⟩,⟨⟨Z754,Z4688,Z754,Z754⟩,⟨(R Z1790 u36 36),Z5279,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2697,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2697,Z2697⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z6931,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R Z4696 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1805,Z5292,Z1805,Z1805⟩,⟨(R u100 Z2706 100),Z5844,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4096,Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z4981,Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z5500,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z6100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,Z4320,(R Z7633 u28 28),Z436⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5071 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u76 Z2284 76),(R Z5609 u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3304 126),Z6444,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,Z4544,Z609,Z609⟩,⟨Z1609,(R Z5181 u84 84),Z1609,Z1609⟩,⟨(R u57 Z2516 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3510,Z6745,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R Z6997 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z802 76),(R (R Z4727 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5311 u63 63) u127 127),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u62 Z2774 62),(R Z5863 u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4134 u84 84) u93 93),(R Z7358 u28 28),(R u7 Z302 7)⟩,⟨(R Z1099 u18 18),(R (R Z5011 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R Z2183 u122 122),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6192,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),Z4364,(R Z7694 u28 28),(R u90 Z483 90)⟩,⟨Z1378,(R (R Z5106 u84 84) u93 93),Z1378,Z1378⟩,⟨(R u62 Z2351 62),Z5632,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,Z6500,Z3335,Z3335⟩⟩,⟨⟨Z655,Z4580,Z655,Z655⟩,⟨(R Z1656 u94 94),Z5216,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2586 u18 18),(R (R Z5773 u63 63) u127 127),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3547,Z6770,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,Z7101,(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4918 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5437,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2825,Z5956,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4171 u84 84),Z7423,(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,(R Z5552 u93 93),Z2222,Z2222⟩,⟨(R Z3092 u64 64),(R Z6256 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z545,(R (R Z4406 u93 93) u117 117),(R Z7745 u28 28),Z545⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5138 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2396 u109 109),Z5710,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3384,Z6576,Z3384,Z3384⟩⟩,⟨⟨Z693,Z4614,Z693,Z693⟩,⟨(R u65 Z1703 65),Z5238,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2649,Z2649⟩,⟨Z3615,Z6817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R Z7228 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4952 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),Z5476,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6032,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4216,Z7584,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1206,Z5048,Z1206,Z1206⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5577 u93 93) u117 117),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u62 Z3183 62),Z6328,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4456 u117 117),Z7792,(R u76 Z588 76)⟩,⟨Z1554,(R Z5158 u84 84),Z1554,Z1554⟩,⟨(R Z2477 u64 64),Z5732,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3443,Z6672,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R Z4660 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),Z5265,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2671,(R (R Z5816 u63 63) u127 127),Z2671,Z2671⟩,⟨Z3665,Z6852,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3753,(R Z6961 u28 28),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R (R Z4706 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1847 100),(R (R Z5297 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2723,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2723,Z2723⟩⟩,⟨⟨Z261,Z4104,Z7326,Z261⟩,⟨(R (R Z1072 u87 87) u117 117),Z4985,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5507 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6120,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4332,(R Z7648 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨Z1352,(R Z5091 u84 84),Z1352,Z1352⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5614,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3317,(R Z6456 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z621,(R (R Z4551 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5185 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5757 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z6753,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z7023,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z4732 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1874,(R Z5421 u93 93),Z1874,Z1874⟩,⟨(R u62 Z2783 62),(R (R Z5868 u63 63) u127 127),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4146 u84 84),Z7364,(R u7 Z306 7)⟩,⟨(R u82 Z1103 82),Z5015,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2188 u122 122),(R Z5536 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3018,Z6208,Z3018,Z3018⟩⟩,⟨⟨Z493,(R Z4369 u93 93),Z7716,Z493⟩,⟨Z1390,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R (R Z5637 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z6520,Z3351,Z3351⟩⟩,⟨⟨Z666,(R (R Z4587 u63 63) u127 127),Z666,Z666⟩,⟨(R u1 Z1666 1),(R Z5224 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),(R (R Z5778 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3575,Z6778,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3859,(R Z7128 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 Z913 82) u84 84),Z4924,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1942,Z5457,Z1942,Z1942⟩,⟨Z2831,Z5972,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z336 7),(R Z4180 u84 84),(R Z7446 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5033 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2236,(R (R (R Z5558 u63 63) u93 93) u127 127),Z2236,Z2236⟩,⟨Z3105,Z6272,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z576 76),(R Z4416 u93 93),(R Z7752 u28 28),(R u76 Z576 76)⟩,⟨Z1459,(R (R Z5144 u84 84) u117 117),Z1459,Z1459⟩,⟨(R Z2427 u63 63),(R (R Z5716 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,Z6596,Z3390,Z3390⟩⟩,⟨⟨(R Z703 u94 94),(R Z4624 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5242,Z1729,Z1729⟩,⟨Z2658,Z5799,Z2658,Z2658⟩,⟨Z3620,Z6823,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4052 u84 84),(R Z7248 u28 28),(R Z164 u36 36)⟩,⟨Z976,Z4959,Z976,Z976⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5482 u109 109),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u104 Z2910 104),Z6052,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4239 u117 117),(R Z7590 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5055 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u100 Z2270 100),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 Z3193 62),Z6348,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4467 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1574,(R Z5163 u84 84),Z1574,Z1574⟩,⟨Z2484,(R Z5739 u117 117),Z2484,Z2484⟩,⟨Z3451,Z6708,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4670 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5269 u109 109),Z1758,Z1758⟩,⟨Z2679,(R (R Z5824 u109 109) u117 117),Z2679,Z2679⟩,⟨Z3672,Z6866,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z6971,(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R Z4712 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5302 u63 63) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2732,Z5855,Z2732,Z2732⟩⟩,⟨⟨Z269,Z4112,Z7334,Z269⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z2136,(R Z5512 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6136,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4343,Z7672,(R u90 Z472 90)⟩,⟨Z1359,(R Z5096 u84 84),Z1359,Z1359⟩,⟨Z2306,Z5620,Z2306,Z2306⟩,⟨Z3321,Z6480,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u93 93),(R Z4560 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,(R Z5190 u84 84),Z1637,Z1637⟩,⟨Z2560,(R Z5761 u109 109),Z2560,Z2560⟩,⟨Z3527,Z6757,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3808,(R Z7058 u28 28),Z35⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4908 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1885,(R Z5426 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4156 u84 84),Z7384,(R u7 Z314 7)⟩,⟨(R u82 Z1114 82),Z5019,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2198,(R Z5542 u93 93),Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z6228,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4384 u93 93),(R Z7733 u28 28),Z519⟩,⟨(R u90 Z1421 90),(R Z5117 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2367 62),(R Z5643 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3357,(R Z6536 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z676,Z4596,Z676,Z676⟩,⟨(R u1 Z1678 1),(R Z5229 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,(R Z5783 u117 117),Z2623,Z2623⟩,⟨Z3593,Z6789,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3863,Z7179,(R u82 (R u65 Z71 65) 82)⟩,⟨Z926,(R Z4929 u109 109),Z926,Z926⟩,⟨Z1949,(R (R Z5463 u63 63) u127 127),Z1949,Z1949⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z5988,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7452 u28 28),(R u7 Z342 7)⟩,⟨Z1187,(R Z5038 u117 117),Z1187,Z1187⟩,⟨Z2240,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2240,Z2240⟩,⟨(R Z3121 u122 122),Z6292,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z580 76),Z4428,(R Z7763 u28 28),(R u76 Z580 76)⟩,⟨Z1472,(R Z5148 u84 84),Z1472,Z1472⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5721 u117 117),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3417,Z6628,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4633 u109 109) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1738 u36 36),(R (R Z5246 u63 63) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2662,(R (R Z5806 u63 63) u127 127),Z2662,Z2662⟩,⟨Z3642,(R Z6839 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4066 u93 93),(R Z7255 u28 28),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4966 u93 93),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u104 Z2071 104),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2916 104),(R Z6064 u28 28),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u65 Z418 65),Z4244,(R Z7595 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5060 u84 84),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u76 Z2275 76),(R Z5600 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3198 126),(R Z6411 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4522 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,(R Z5173 u84 84),Z1585,Z1585⟩,⟨(R u104 Z2489 104),(R Z5743 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3469,Z6718,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R Z4680 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),Z5274,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,(R (R Z5832 u109 109) u117 117),Z2693,Z2693⟩,⟨Z3708,Z6892,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R Z6982 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z797 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5307 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2741,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2741,Z2741⟩⟩,⟨⟨Z294,(R (R Z4120 u63 63) u127 127),(R Z7343 u28 28),Z294⟩,⟨Z1084,Z5005,Z1084,Z1084⟩,⟨Z2159,(R Z5516 u93 93),Z2159,Z2159⟩,⟨(R u121 Z2960 121),Z6172,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4356 u117 117),(R Z7688 u28 28),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R Z5100 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,(R Z5625 u109 109),Z2316,Z2316⟩,⟨Z3325,(R Z6493 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4570,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1651,Z5209,Z1651,Z1651⟩,⟨Z2572,Z5768,Z2572,Z2572⟩,⟨Z3533,Z6766,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,Z7073,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4914 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z5432,Z1895,Z1895⟩,⟨(R u126 Z2813 126),Z5918,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4166 u84 84),(R Z7413 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z5023,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R (R Z5547 u93 93) u117 117),Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6245,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4396 u93 93),(R Z7738 u28 28),(R u76 Z525 76)⟩,⟨Z1427,(R (R Z5123 u84 84) u117 117),Z1427,Z1427⟩,⟨(R u126 Z2390 126),Z5650,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z6563 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z680,Z4603,Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z5233 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R (R Z5788 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3610,(R Z6808 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,Z7216,(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R Z4933 u117 117),Z942,Z942⟩,⟨(R u104 Z1966 104),Z5470,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6008,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4201,Z7576,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1199,(R Z5043 u117 117),Z1199,Z1199⟩,⟨Z2245,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6312 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4440 u109 109),(R Z7767 u28 28),(R u76 Z584 76)⟩,⟨(R u62 Z1515 62),(R (R Z5153 u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2458,(R Z5726 u109 109),Z2458,Z2458⟩,⟨Z3427,Z6652,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5261,Z1746,Z1746⟩,⟨Z2666,(R Z5811 u117 117),Z2666,Z2666⟩,⟨Z3649,(R Z6845 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,(R Z7297 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z4975 u93 93) u117 117),Z1032,Z1032⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5493 u63 63) u127 127),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2926,Z6079,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4252 u63 63) u127 127),Z7601,(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5066 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u100 Z2279 100),(R Z5604 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6424,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2503,(R Z5748 u117 117),Z2503,Z2503⟩,⟨Z3498,Z6729,Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R Z4689 u63 63) u127 127),Z758,Z758⟩,⟨Z1791,Z5282,Z1791,Z1791⟩,⟨(R u100 Z2698 100),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3725,(R Z6922 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z6937,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4700,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1817 u103 103),Z5293,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2709 100),Z5845,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4098,(R Z7322 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z4982,Z1046,Z1046⟩,⟨(R u57 Z2093 57),(R (R Z5502 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2942 57),Z6104,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,Z4327,Z7634,Z440⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u100 Z2285 100),Z5610,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3305 126),Z6448,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z615,Z4546,Z615,Z615⟩,⟨Z1614,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z5753 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,Z6746,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R Z6999 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z803 76),(R (R Z4728 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1868 100),(R (R Z5312 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2777 62),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4135 u84 84) u93 93),(R Z7359 u28 28),(R u7 Z303 7)⟩,⟨Z1100,Z5012,Z1100,Z1100⟩,⟨(R Z2185 u122 122),(R Z5532 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4366 u63 63) u127 127),(R Z7695 u28 28),Z484⟩,⟨Z1384,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z5633,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z6504,Z3337,Z3337⟩⟩,⟨⟨Z657,Z4582,Z657,Z657⟩,⟨(R Z1658 u94 94),Z5219,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u82 Z2599 82),(R Z5775 u117 117),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3550,Z6772,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3840,Z7105,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1924,(R (R Z5442 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2826,Z5960,Z2826,Z2826⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4172 u84 84),(R Z7424 u28 28),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u7 Z1141 7),(R Z5029 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,(R Z5553 u93 93),Z2223,Z2223⟩,⟨(R (R Z3093 u28 28) u64 64),Z6260,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4408 u93 93) u117 117),(R Z7746 u28 28),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z5139 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,Z5711,Z2401,Z2401⟩,⟨Z3385,Z6580,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4618 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5239 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z5796,Z2652,Z2652⟩,⟨Z3616,Z6818,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3878,(R Z7238 u28 28),Z141⟩,⟨(R Z967 u84 84),Z4953,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5478,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2900 u64 64),Z6036,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4224 u109 109),Z7587,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1207,(R (R Z5050 u63 63) u127 127),Z1207,Z1207⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u62 Z3190 62),Z6336,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4460,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1555,(R Z5159 u84 84),Z1555,Z1555⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5734 u117 117),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3445,Z6692,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z4663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1754 100),Z5266,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2673,(R Z5817 u109 109),Z2673,Z2673⟩,⟨Z3666,Z6853,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z6962,(R u1 Z15 1)⟩,⟨(R Z784 u12 12),(R (R Z4707 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1848 100),(R Z5299 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2726,(R (R Z5851 u63 63) u127 127),Z2726,Z2726⟩⟩,⟨⟨Z263,(R Z4108 u117 117),Z7330,Z263⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4986,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z5508 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z6124,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4334,(R Z7649 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨Z1353,(R Z5092 u84 84),Z1353,Z1353⟩,⟨Z2297,(R (R Z5616 u63 63) u127 127),Z2297,Z2297⟩,⟨Z3318,Z6460,Z3318,Z3318⟩⟩,⟨⟨Z623,(R (R Z4552 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z5758,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z6754 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z7024,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4904 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1876,(R (R Z5423 u93 93) u109 109),Z1876,Z1876⟩,⟨(R u62 Z2786 62),(R Z5869 u117 117),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4148 u84 84),Z7366,(R u7 Z308 7)⟩,⟨Z1105,Z5016,Z1105,Z1105⟩,⟨Z2189,(R Z5537 u93 93),Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6212,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4372 u93 93),Z7717,(R Z514 u12 12)⟩,⟨Z1391,(R (R Z5112 u84 84) u93 93),Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R Z5639 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨Z667,(R (R Z4588 u63 63) u127 127),Z667,Z667⟩,⟨(R u1 Z1672 1),(R Z5225 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5780,Z2613,Z2613⟩,⟨Z3579,Z6780,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7133 u28 28),(R u65 Z68 65)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨Z1943,Z5458,Z1943,Z1943⟩,⟨Z2837,Z5980,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),(R Z7449 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2237,(R (R Z5559 u93 93) u109 109),Z2237,Z2237⟩,⟨(R Z3118 u122 122),Z6280,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7753 u28 28),(R u76 Z577 76)⟩,⟨Z1461,(R Z5145 u84 84),Z1461,Z1461⟩,⟨Z2434,(R Z5717 u109 109),Z2434,Z2434⟩,⟨Z3412,Z6600,Z3412,Z3412⟩⟩,⟨⟨(R Z704 u94 94),(R Z4626 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5243 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2659,(R (R Z5801 u63 63) u127 127),Z2659,Z2659⟩,⟨Z3632,Z6826,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4056,(R Z7250 u28 28),(R (R Z165 u12 12) u36 36)⟩,⟨Z977,Z4960,Z977,Z977⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5483 u109 109),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2911,Z6055,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),(R Z4240 u117 117),(R Z7591 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5056 u63 63) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2271,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2271,Z2271⟩,⟨(R (R u62 Z3194 62) u64 64),Z6404,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4468 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1577 u63 63),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 Z2485 104),Z5740,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3452,Z6712,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4671 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z5270,Z1763,Z1763⟩,⟨Z2681,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2681,Z2681⟩,⟨Z3675,Z6868,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z6972 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z791 76),(R Z4716 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1854 100),(R Z5303 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2735,(R (R Z5856 u63 63) u127 127),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4116,Z7337,Z270⟩,⟨Z1078,(R (R Z4990 u63 63) u127 127),Z1078,Z1078⟩,⟨Z2147,(R (R Z5513 u93 93) u109 109),Z2147,Z2147⟩,⟨(R u121 Z2957 121),Z6148,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4344,Z7674,Z473⟩,⟨Z1360,(R Z5097 u84 84),Z1360,Z1360⟩,⟨Z2308,(R Z5621 u117 117),Z2308,Z2308⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨(R Z647 u109 109),Z4562,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1638,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1638,Z1638⟩,⟨Z2561,(R (R Z5764 u109 109) u117 117),Z2561,Z2561⟩,⟨Z3528,Z6758,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7059,(R u1 Z36 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4910 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1888,(R (R Z5427 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u62 Z2792 62),Z5890,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4158 u84 84) u109 109),Z7393,(R u7 Z315 7)⟩,⟨(R u82 Z1115 82),(R (R Z5020 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2200,(R (R Z5543 u93 93) u109 109),Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z6232,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4386 u93 93),(R Z7734 u28 28),(R u76 Z520 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5118 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2368 62),(R (R Z5646 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3359,(R Z6544 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z677,Z4598,Z677,Z677⟩,⟨(R u65 Z1689 65),(R Z5230 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2626,Z2626⟩,⟨Z3595,Z6791,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,Z7185,(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,Z4930,Z938,Z938⟩,⟨(R u104 Z1951 104),(R Z5465 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z5992 u28 28),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7568 u28 28),(R u71 Z361 71)⟩,⟨Z1193,Z5039,Z1193,Z1193⟩,⟨Z2241,(R Z5566 u93 93),Z2241,Z2241⟩,⟨(R Z3123 u122 122),Z6300,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),Z4430,(R Z7764 u28 28),(R u76 Z581 76)⟩,⟨(R u62 Z1504 62),(R Z5150 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5722,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3422,Z6632,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4636 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z5258,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2663,Z5808,Z2663,Z2663⟩,⟨Z3644,(R Z6841 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,(R Z4068 u93 93),(R Z7256 u28 28),Z194⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4968 u93 93),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u104 Z2072 104),Z5488,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2920 104),Z6068,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R Z1234 u84 84),(R Z5062 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u100 Z2276 100),Z5601,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3201 126),(R Z6412 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4524 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5174 u84 84) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u104 Z2495 104),Z5744,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3470,Z6720,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z4682,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u36 36),(R (R Z5276 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,(R (R Z5833 u109 109) u117 117),Z2694,Z2694⟩,⟨Z3710,Z6911,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,Z6990,(R u65 Z24 65)⟩,⟨Z798,Z4722,Z798,Z798⟩,⟨(R u100 Z1860 100),(R Z5308 u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2743,Z5860,Z2743,Z2743⟩⟩,⟨⟨Z295,(R Z4122 u84 84),(R Z7353 u28 28),Z295⟩,⟨Z1086,Z5006,Z1086,Z1086⟩,⟨Z2161,(R (R Z5517 u93 93) u117 117),Z2161,Z2161⟩,⟨(R u121 Z2961 121),Z6176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4359,(R Z7689 u28 28),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1372,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1372,Z1372⟩,⟨Z2318,(R Z5626 u109 109),Z2318,Z2318⟩,⟨Z3326,(R Z6495 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z652,(R Z4574 u117 117),Z652,Z652⟩,⟨Z1652,Z5211,Z1652,Z1652⟩,⟨Z2581,Z5769,Z2581,Z2581⟩,⟨Z3534,Z6767,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7095,(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z4915 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1897,Z5433,Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z5930,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4167 u84 84),Z7417,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5024,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2208,(R Z5548 u93 93),Z2208,Z2208⟩,⟨(R u121 Z3059 121),Z6248,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4400 u93 93),(R Z7739 u28 28),(R u76 Z526 76)⟩,⟨(R u76 Z1430 76),(R Z5124 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2391 126),(R (R Z5651 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z6564 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4608 u117 117),Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z5790 u109 109),Z2637,Z2637⟩,⟨Z3611,Z6811,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R Z7217 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z4934,Z943,Z943⟩,⟨Z1975,(R (R Z5472 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2878,Z6020,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),Z4203,Z7577,(R u71 Z366 71)⟩,⟨Z1200,Z5044,Z1200,Z1200⟩,⟨Z2248,(R (R Z5573 u93 93) u117 117),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6316,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4444,(R Z7768 u28 28),(R u76 Z585 76)⟩,⟨(R u62 Z1516 62),(R Z5154 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2461,(R (R Z5728 u109 109) u117 117),Z2461,Z2461⟩,⟨Z3428,Z6660,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),Z5262,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2667,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2667,Z2667⟩,⟨Z3651,(R Z6846 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,Z7298,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1034,(R Z4977 u93 93),Z1034,Z1034⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5495 u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z2938 57),Z6080,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4313 u93 93),Z7603,(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5068 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2281 76),Z5606,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3301 126),Z6428,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z603,Z4534,Z603,Z603⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5178 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2507,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3501,Z6735,Z3501,Z3501⟩⟩,⟨⟨Z772,(R (R Z4690 u63 63) u127 127),Z772,Z772⟩,⟨(R u100 Z1793 100),(R (R Z5284 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u100 Z2700 100),(R Z5839 u117 117),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3729,Z6923,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38917 ok38917)
