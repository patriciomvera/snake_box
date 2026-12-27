import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s32641 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408193) (lf 8191327237512327004198) (lf 90117)) (node (lf 35736342749209) (lf 10469212184) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9150611991234194735176) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 675616916899020812) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 85770966892555) (lf 8191291226307494019142) (lf 1138699)) (node (lf 10847144912192639614982) (lf 8855211860285916020764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 7527172396562072010796) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 8190984947447971807240) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 8191102048734865047574) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10404098780955983101962) (lf 14630838358) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 846777897163456660) (lf 9150620987438333214772) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 132505178546321) (lf 7969759126551875895304) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3260747) (lf 7969885249331675054128) (lf 1138823)) (node (lf 123708011454621) (lf 105558888153112) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 8855464088253328293964) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 738667311682322444) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 9060401176) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879620745) (lf 9150449837458353291292) (lf 11879620745) (lf 11879620745)) (node (lf 57729259987013) (lf 111060070252556) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 720657311219318804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 14631141420) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 6051207670890045292552) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 7453367393773962166294) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 125358956118027) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322663) (lf 1008926175513018422) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832836805) (lf 7453340364479616499720) (lf 14832836805) (lf 14832836805)) (node (lf 3195163) (lf 7674728328156437577760) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 972891881070067792) (lf 2483134469)) (node (lf 11476983971) (lf 1008918473160097816) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1035953265466703958) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 891813890684928012) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187979) (lf 1138712) (lf 1187979) (lf 1187979)) (node (lf 1417387) (lf 14631010332) (lf 1417387) (lf 1417387)) (node (lf 57729796874249) (lf 108862389141536) (lf 57729796874249) (lf 57729796874249)) (node (lf 15235375275) (lf 7969885233938512265236) (lf 15235375275) (lf 15235375275))) (node (node (lf 810733704834072708) (lf 1080963975187660854) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751766673) (lf 7379562419573154644020) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 7674539163777948139528) (lf 7449731143) (lf 7449731143)) (node (lf 16711876792) (lf 8781623039076013375510) (lf 16711876792) (lf 16711876792))) (node (node (lf 121506840682645) (lf 15033171979) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150503900445091135552) (lf 16711688377) (lf 16711688377)) (node (lf 12617996333166656798742) (lf 8781541966586139164680) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3227943) (lf 1071944679627227168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3457393) (lf 972881980096708670) (lf 188423)) (node (lf 125905692565667) (lf 1117015860944044056) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 16644784248) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1071933684510949388) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 1080949679992307723) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059301) (lf 7527082324569524437036) (lf 103915460059301) (lf 103915460059301)) (node (lf 936859236700815496) (lf 13288407110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 1008916277022687304) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 6272631650169745866760) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 7453376403172240179226) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 15435874315) (lf 6375596059) (lf 6375596059)) (node (lf 1581245) (lf 126456722931776) (lf 1581245) (lf 1581245)) (node (lf 136354476007624) (lf 6272559594774731063308) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260721) (lf 792724800862027814) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 792726999885283370) (lf 155659)) (node (lf 53330676293661) (lf 1008900880973791256) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 126457259802696) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 7453178237092054122508) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 85770966892568) (lf 8781623065464292442182) (lf 614411)) (node (lf 12282355879) (lf 7527082315773431414812) (lf 12282355879) (lf 12282355879)) (node (lf 113812943986883) (lf 108860778528776) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 7969687075554907602964) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 918828887755554860) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 6124985639985762959368) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 7969786155846221561878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671595675) (lf 125353386082390) (lf 10671595675) (lf 10671595675)) (node (lf 170428463505446) (lf 136351522422836) (lf 170428463505446) (lf 170428463505446)) (node (lf 8855378520966094717072) (lf 7305703361494888349704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3227925) (lf 8781442900588476366880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3440973) (lf 909831590682116158) (lf 1204363)) (node (lf 1008911880453079196) (lf 1035933474257109016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 9150621000632472748108) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457315920) (lf 747674510937079820) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 123154362794008) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 8855337961075482624028) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 9396092940) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227529) (lf 792714905257377812) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 123156845821996) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132676) (lf 828744803935240200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130743) (lf 7674737329858134196246) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305635348) (lf 131956026204272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960776290500) (lf 7305793433487435923464) (lf 120960776290500) (lf 120960776290500)) (node (lf 3391773) (lf 7969885240535582031904) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 118759604682840) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 13690830872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 15435874390) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 7305766414088694906892) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695889) (lf 819740903148535836) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 130852622024736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 129757540335786) (lf 7969930269934786052116) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 47832447000599) (lf 900825487650652224) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174817457) (lf 8412580087702768582708) (lf 16174817457) (lf 16174817457)) (node (lf 14966989007) (lf 6125039683181291503624) (lf 14966989007) (lf 14966989007)) (node (lf 15839494332) (lf 828750302701420570) (lf 15839494332) (lf 15839494332))) (node (node (lf 8117288054694580748428) (lf 1080989262411497483) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685041835) (lf 12885606464) (lf 12685041835) (lf 12685041835)) (node (lf 53332287348761) (lf 909801898499457032) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195179) (lf 8191120070829955956772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8191246189211708604484) (lf 1237127)) (node (lf 15369347237) (lf 1117018059967332376) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 126458870415456) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603338648727093284) (lf 6124994653782087483412) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 2214731785) (lf 10469212171) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 13959495760) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 7305631311597431685142) (lf 16175194343) (lf 16175194343))) (node (node (lf 48930482233367) (lf 1080973869248479243) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 1116991671688151092) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 8191093033839028895752) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 909811794104107034) (lf 3227913) (lf 3227913))) (node (node (lf 10805829787) (lf 16644104312) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 9150503904843137646664) (lf 12953559221) (lf 12953559221)) (node (lf 120410684874907) (lf 7969660049559096819724) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 101166210678822) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 891806191687614506) (lf 548883)) (node (lf 53330676293649) (lf 1116987273641295896) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356162593) (lf 1117004865827684428) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 7231844329804901122060) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1663115) (lf 98965106622488) (lf 936859780147445834) (lf 1663115)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 84671790792716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365720846534) (lf 6493974571253223391252) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 11543863340) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 112161729380396) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920055308) (lf 7305577260705321746440) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 936849887629803542) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14698127515) (lf 126453166162006) (lf 14698127515) (lf 14698127515)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 882806691161735176) (lf 1794259) (lf 1794259)) (node (lf 3277079) (lf 909828290536620064) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3178833) (lf 936856486981271620) (lf 1597587)) (node (lf 1335331) (lf 918844280247222296) (lf 1335331) (lf 1335331)) (node (lf 869299194305052832) (lf 136353133035596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401054597152) (lf 7305676342096147333132) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 6346382602072256233604) (lf 125353654517784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882259080) (lf 9150503880653881835548) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852101) (lf 12349259798) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196226605860028488) (lf 972878684514615316) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10182728842672787832836) (lf 918834388602028086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 9150666019036560490540) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 7453160220494521352200) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 8781541974282720559126) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 88521223397525) (lf 1785991) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288719541) (lf 8855473083357955145782) (lf 106115288719541) (lf 106115288719541)) (node (lf 120960776175764) (lf 8191237149027105013768) (lf 120960776175764) (lf 120960776175764)) (node (lf 3522845) (lf 909815092638990368) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3539301) (lf 7969885257028256448574) (lf 11074117765)) (node (lf 55528894341157) (lf 136347495612440) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 15034171488) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 882782499758440460) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 85771235803164) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013063) (lf 111062083518506) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941709) (lf 1071938082557460500) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546408279848181766) (lf 12886007872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482931) (lf 7527172400960118521908) (lf 1482931) (lf 1482931)) (node (lf 16040714443) (lf 7231844327605877866504) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7305658335394219212826) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 15301640199) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819259547) (lf 8412724209487914467392) (lf 12819259547) (lf 12819259547)) (node (lf 66526963769417) (lf 8191327221019652587528) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 792723701350400036) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 8191327254005001420868) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1117024657037197336) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 8855473108646722584676) (lf 13758931077) (lf 13758931077)) (node (lf 129757741858980) (lf 7305586274501646270484) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 5436088337) (lf 819749699509993516) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 8412535047308448284716) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 6272523563778688778248) (lf 13893214411) (lf 13893214411)) (node (lf 132507192058031) (lf 720658410730946582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945329673) (lf 13422878792) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916265447589) (lf 8412724202890844700724) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353743) (lf 7305658325498614562824) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 7674584212968361459744) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 810733698323546136) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 13422477384) (lf 12685058205) (lf 12685058205)) (node (lf 990912328639266970) (lf 6272568601973985820684) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522869) (lf 8781505954281794551846) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 7305766433879904206896) (lf 1138821)) (node (lf 123705863954589) (lf 1008905279020367896) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 8855446073854818779212) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269373598) (lf 7969714092754625363980) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 42334217805837) (lf 109960223064088) (lf 999917871512141912) (lf 42334217805837)) (node (lf 12416589991) (lf 864776896133988380) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 96766418878476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 7453205263087864905748) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161191059) (lf 119858847449099) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1080958476085805100) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 8191020976244990836744) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7305766419586253045782) (lf 2023651) (lf 2023651))) (node (node (lf 14698111123) (lf 136348770959446) (lf 14698111123) (lf 14698111123)) (node (lf 135802102669463) (lf 8412634131997808754742) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (node (lf 3424537) (lf 101165808025632) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 999907981276201030) (lf 1409359877)) (node (lf 11208532131) (lf 1080973869248479256) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 1026943867054456918) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 765688909446594572) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046286980775231620) (lf 131950724382744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745468587) (lf 1116978477548617756) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 108861986488346) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906463915) (lf 7305793440084505690132) (lf 15906463915) (lf 15906463915))) (node (node (lf 99516339626117) (lf 1026920779659116598) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 819754093999734836) (lf 16174686383) (lf 16174686383)) (node (lf 5302214727) (lf 675614717875765256) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 8191291199919214952470) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186389) (lf 1026943867054456843) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622839) (lf 136351656640566) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 7674737322161552801800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 8191327234213792120864) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 909831585313407038) (lf 13221798021)) (node (lf 11611185315) (lf 1785880) (lf 11611185315) (lf 11611185315)) (node (lf 11953832472922519257092) (lf 15302606948) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15504007331) (lf 891789699013197836) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 1026906486007955484) (lf 1695903) (lf 1695903)) (node (lf 1351106279510409228) (lf 126454307012636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119310502109321) (lf 14497022040) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 7305604289999667413014) (lf 16175177901) (lf 16175177901))) (node (node (lf 86871553228934) (lf 109960491614280) (lf 86871553228934) (lf 86871553228934)) (node (lf 12282388643) (lf 109963242962996) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 7969714090555602108424) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 909828290133966874) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1080990363466727526) (lf 4228128799) (lf 4228128799)) (node (lf 104466222563482) (lf 123158187999296) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101272265) (lf 1071931485487693832) (lf 15101272265) (lf 15101272265)) (node (lf 3522861) (lf 891802893152731172) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9731907717) (lf 3219847) (lf 7969903275824812474438) (lf 9731907717)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 131956697071716) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8191029990041315360788) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 94567060389932) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 981890283426283564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 7305541231908302716936) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 7969732112650693017622) (lf 1974385) (lf 1974385))) (node (node (lf 10330573015638421454856) (lf 1026932871938015243) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 846777897163571364) (lf 8855464075059188760628) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709085556881) (lf 747672311913824264) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 7674593220167616217120) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1026906483658555416) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211743) (lf 9150593976835685220424) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853197) (lf 7305586270103599759372) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 7969885243834116915238) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 972868785957175334) (lf 155653)) (node (lf 53328528793625) (lf 864785690750451736) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 6272586616372495335436) (lf 1810637) (lf 1810637))) (node (node (lf 106507) (lf 9060401163) (lf 936857581124190278) (lf 106507)) (node (lf 10847144912193109417990) (lf 94568469331996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 7010456383720266088468) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 1035922481355735084) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 900814489246040108) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 630578721601978376) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138928) (lf 747680008495218710) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1270031589472165898) (lf 14630436875) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 8191120055436793167880) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326223) (lf 7674638256163890004000) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3293515) (lf 891809490222497840) (lf 1204359)) (node (lf 123708011454609) (lf 119859652853784) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 9150611993433217990732) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 7305658327697637818380) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112709673787525) (lf 14630838296) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491657) (lf 105563585773596) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 114358605185036) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 7305658332095684329492) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 8412724198492798189612) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301325) (lf 6124994647185017716744) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 7674728322658879438870) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 125358956437604) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 1080983769551077430) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832836757) (lf 7969849198544423469064) (lf 14832836757) (lf 14832836757)) (node (lf 3244315) (lf 882793494874718240) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 999913478834339920) (lf 4630618117)) (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1080989262411497558) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 936849886958714892) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187975) (lf 774704900767711243) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 8412724189696705167388) (lf 11745452195) (lf 11745452195)) (node (lf 57730333745161) (lf 114359947362336) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857723248842) (lf 8191246162823429537812) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1237015) (lf 1080963975456096310) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 7527136372163099492404) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449862223) (lf 7969687068957837836296) (lf 7449862223) (lf 7449862223)) (node (lf 1941725) (lf 999881587628425238) (lf 1941725) (lf 1941725))) (node (node (lf 103914654638221) (lf 1035953267681312868) (lf 103914654638221) (lf 103914654638221)) (node (lf 1116998273120780468) (lf 112163071557696) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1777753) (lf 7674755336560062316552) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 7305676355290286866468) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3482023) (lf 1071961172301643838) (lf 319495)) (node (lf 125906229436579) (lf 15033171992) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 8486529217773582450784) (lf 15369543875) (lf 15369543875)) (node (lf 195720049893444) (lf 5682272796012252938260) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 2214731789) (lf 1080949681804935196) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 810742496698466348) (lf 95119232770189) (lf 95119232770189)) (node (lf 972888033719779464) (lf 118760812511306) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856897071) (lf 828750302432985110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 20669964324) (lf 112162266251316) (lf 20669964324) (lf 20669964324)) (node (lf 101553310987325458780586000) (lf 6493992579054663139336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 7674737332057157451802) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1117024658043895920) (lf 4228112407) (lf 4228112407)) (node (lf 1548469) (lf 9150666030031676768320) (lf 1548469) (lf 1548469)) (node (lf 121510733373595) (lf 828743704692031500) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 936849888703545382) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 101166479114282) (lf 286731)) (node (lf 35736342700049) (lf 1026915279751708696) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292319) (lf 9150666034429723279432) (lf 12819292319) (lf 12819292319)) (node (lf 53332690001999) (lf 7969687071156861091852) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155211) (lf 85771235328024) (lf 999907975907491910) (lf 1155211)) (node (lf 15503581351) (lf 8264952078723155656732) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 9127657480) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 693635713455046676) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1204243) (lf 11543085063) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 981896880496148524) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104516) (lf 6493920521460625080328) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507191877809) (lf 855785094336987158) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407194837147) (lf 125351037157387) (lf 120407194837147) (lf 120407194837147)) (node (lf 170428463505430) (lf 981890284097372214) (lf 170428463505430) (lf 170428463505430)) (node (lf 8855446076609906966672) (lf 7969786148149640167432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3457357) (lf 972881985465417790) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1080969471201902616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 126457528238156) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457315872) (lf 6494019602851450667020) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479093893) (lf 123154631229464) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768164659336) (lf 109961632350236) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745223) (lf 130851279847436) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 882806691967041556) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465171) (lf 12080021515) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 8855464070661142249516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898132620) (lf 7010438362724686807048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781943) (lf 7969885235038023893014) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 136354072559627) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960776290452) (lf 7453367386077380771848) (lf 120960776290452) (lf 120960776290452)) (node (lf 3440925) (lf 8191246169420499304480) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3424613) (lf 122058139566174) (lf 11074084997)) (node (lf 1351717) (lf 123151745466392) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1117024657037197398) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 7969849200743446724620) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 12349374500) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857051963562) (lf 936830093333495828) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 47832446984211) (lf 900825487919087680) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686353) (lf 8486367063997741006900) (lf 16174686353) (lf 16174686353)) (node (lf 16040730831) (lf 6493974564656153624584) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 1117018060974129252) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685041819) (lf 1008926176184107072) (lf 12685041819) (lf 12685041819)) (node (lf 66526426882121) (lf 7969930263337716285448) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244331) (lf 765702103586127908) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3408249) (lf 891820485338775620) (lf 1368199)) (node (lf 12148056197) (lf 15301640216) (lf 12148056197) (lf 12148056197)) (node (lf 15369576645) (lf 9150666047623862812768) (lf 15369576645) (lf 15369576645)) (node (lf 125909316706469) (lf 6272568606372032331796) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473609) (lf 10470121500) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 7527091331768779194412) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175202411205714526218) (lf 5534653800828964536328) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194319) (lf 7674566193072293806102) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945346057) (lf 1117002667811340360) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973740197) (lf 12080300084) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595533) (lf 738665112659066888) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 936833391868379162) (lf 3260681) (lf 3260681))) (node (node (lf 10805829783) (lf 16643981323) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 666609717644263436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424565) (lf 7305766428382346068006) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 909828291610361904) (lf 548899)) (node (lf 87045020344130017658339344) (lf 11543085080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028272) (lf 13690912844) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 7305631306099873546252) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155085) (lf 100064618266648) (lf 972888577166475338) (lf 1155085)) (node (lf 11879637157) (lf 8412535038512355262492) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 87970325725196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 828750302298767380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10134659219) (lf 864790088797028363) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 119858310856748) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 7453151213295266594824) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367919390896) (lf 972878684648833046) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579283) (lf 131950455947350) (lf 10671579283) (lf 10671579283)) (node (lf 135802505339063) (lf 109963377180726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 891813890416492552) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 936849888300892192) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3244369) (lf 107764488405060) (lf 1597603)) (node (lf 2617548835) (lf 109956934729752) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 123159932829782) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212113) (lf 7453250294686092181516) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7526974222789667537028) (lf 126452897726488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 112160655638556) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 114359276273686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960227) (lf 101165002719252) (lf 16040960227) (lf 16040960227))) (node (node (lf 99516339626131) (lf 918834388870463542) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 131952938975276) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 7674521149379438624776) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 7674755344256643710998) (lf 25233924200) (lf 25233924200))) (node (node (lf 88521223397517) (lf 1785867) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639157) (lf 126456051843126) (lf 12416639157) (lf 12416639157)) (node (lf 52232775721031) (lf 882780300735184904) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211553) (lf 7969930276531855818784) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 8191246185913173721150) (lf 13221601413)) (node (lf 55528894275589) (lf 704536) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505150531) (lf 1035953273251348580) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 7453376395475658784780) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 119857236639755) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 125354795368476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119310502125705) (lf 13154844740) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941677) (lf 5903651740395191353366) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279781031942) (lf 12885426187) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 8412616116499787612212) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 7305631303900850290696) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 7305676349792728727578) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (node (lf 12819194011) (lf 8486511185782886891584) (lf 12819194011) (lf 12819194011)) (node (lf 53332287234073) (lf 972852293282758664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440941) (lf 7674728330355460833316) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 972885278631592004) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 16107044888) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9150621013826612281444) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909249589412) (lf 7453160227091591118868) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 5436219409) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 8855256905078282829868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 6493884492663606050824) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 8781370837496880168982) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233353) (lf 13422362635) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916265447573) (lf 8855446060660679245876) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 7674593206973476683784) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 7969732118148251156512) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 900805692213133336) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 14631370824) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 6493929530858903093260) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3359031) (lf 7674728331454972461094) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7969849220534656024624) (lf 1204357)) (node (lf 123708011454623) (lf 12080021528) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 9150593979034708475980) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 720652913172807692) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 80999653353768227677749252) (lf 109960491499544) (lf 1071975465952804952) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 8412580074508629049372) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 12349177868) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 7674566191972782178324) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 119858848161844) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1116987273641639980) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871693) (lf 666607518621007880) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 7969849206241004863510) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 1106006) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 112162400469046) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564352197) (lf 999900281473581064) (lf 14564352197) (lf 14564352197)) (node (lf 3490073) (lf 7969849211738563002400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 108864000032838) (lf 2483101701)) (node (lf 11476967587) (lf 13422362648) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 1080987063388209238) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 7305703363693911605260) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647185) (lf 136348502523928) (lf 647185) (lf 647185)) (node (lf 11745468587) (lf 10469687324) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 111061009776666) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878283) (lf 882786897804951572) (lf 16040878283) (lf 16040878283))) (node (node (lf 10537312389) (lf 1026920779927552054) (lf 10537312389) (lf 10537312389)) (node (lf 12953460909) (lf 8264961099116549947444) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 8781325793804024987656) (lf 6375989323) (lf 6375989323)) (node (lf 16712122584) (lf 936831192845123606) (lf 16712122584) (lf 16712122584))) (node (node (lf 103914386186381) (lf 1035951068658057312) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 8265042170506912530496) (lf 12953526453) (lf 12953526453)) (node (lf 1540282755513507910) (lf 7969885227341442498568) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3227941) (lf 972865487422292000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7969930293024530235454) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 1026943867054456856) (lf 12148056227) (lf 12148056227)) (node (lf 112713432342723) (lf 15436824678) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 909804097522712588) (lf 1859779) (lf 1859779))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 9150666010240467468316) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 1507432) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676941) (lf 8191048005539336503318) (lf 15906676941) (lf 15906676941))) (node (node (lf 100065692762246) (lf 119860190306376) (lf 100065692762246) (lf 100065692762246)) (node (lf 12282388627) (lf 981896881033019444) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 8191075019440519381000) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 972878684917268506) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 104466222497946) (lf 9150611986836148224064) (lf 104466222497946) (lf 104466222497946)) (node (lf 16711950553) (lf 5534689831825006821388) (lf 16711950553) (lf 16711950553)) (node (lf 3178801) (lf 936838889426518052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 8191264204709729747014) (lf 13490004101)) (node (lf 30239724199971) (lf 981879287236100124) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 136354743648356) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 675621314945531924) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 94567328825388) (lf 14026940557) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 8265006130714777223212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 7453115184498247565320) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913489) (lf 828753600967917590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573015638421438472) (lf 1117004866834595916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 846777897163571348) (lf 9150611980239078457396) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 132505178579089) (lf 8781397851398063046664) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211535) (lf 7969741125347505913888) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 1035913683047514136) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853149) (lf 7453160222693544607756) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 7305703380186586021930) (lf 286725)) (node (lf 35736342732825) (lf 900814488306286616) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372719) (lf 8855473093253559795784) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810589) (lf 828747003226963980) (lf 1810589) (lf 1810589))) (node (node (lf 221195) (lf 126452897726475) (lf 8191327255104513048646) (lf 221195)) (node (lf 12282290339) (lf 6715425576528734748700) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 82472499068936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7305604288900155785236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027071633) (lf 1080958476085461003) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 8265042159511796252716) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 5534689829625983565832) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792259289136) (lf 6494019608349008805910) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1270031589404983306) (lf 14630871126) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 9150666023434607001652) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966728) (lf 765686710423339016) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178773) (lf 7969786161343779700768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3342667) (lf 909823888732012592) (lf 1335431)) (node (lf 864779649745649808) (lf 1008911876090232856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171377) (lf 125358016593996) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332689952801) (lf 7453232280287582666764) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 95118293082253) (lf 14629928971) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589961) (lf 8265042150715703230492) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 118756651761676) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 747678908983590932) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 6272568599774962565128) (lf 130306155323533) (lf 130306155323533)) (node (lf 135255098540210) (lf 7969876227838769135638) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888187405) (lf 126458468032614) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 14631223350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 8191210127429340741640) (lf 14564237461) (lf 14564237461)) (node (lf 3277083) (lf 7453376406470775062560) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 114361558171728) (lf 2483200005)) (node (lf 15235080355) (lf 1080976068271767576) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 15301640278) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 972878683977744396) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1302673) (lf 810733698323546123) (lf 1302673) (lf 1302673)) (node (lf 1433771) (lf 8486511165991677591580) (lf 1433771) (lf 1433771)) (node (lf 99135754527527676485877828) (lf 118757993938976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857723248810) (lf 891794097059708948) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 981890283963154484) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448523) (lf 8191047997842755108872) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 1071939182069088278) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 1035953267949748324) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819341483) (lf 119859653034048) (lf 12819341483) (lf 12819341483)) (node (lf 53332287348809) (lf 7969903241739952013320) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3539313) (lf 7674737355146901635140) (lf 581639)) (node (lf 12148121765) (lf 1035953265466703896) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 8855464099248444571744) (lf 13758963909) (lf 13758963909)) (node (lf 195720049893412) (lf 5903633724897170210836) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125925) (lf 8412526040109193527340) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211819656) (lf 118761215164496) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648379043718479918) (lf 7010483406417541988374) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 48929945346069) (lf 1026930672914726923) (lf 48929945346069) (lf 48929945346069)) (node (lf 20669964308) (lf 1008905279020646452) (lf 20669964308) (lf 20669964308)) (node (lf 101553901283135817486237712) (lf 7305649318299359805448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 7969885237237047148570) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (node (lf 1548461) (lf 131954281152576) (lf 1548461) (lf 1548461)) (node (lf 122610245066907) (lf 7305577262904345001996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326257) (lf 972878685722574886) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7674737340853250474026) (lf 548875)) (node (lf 53328528744465) (lf 1035922479140667416) (lf 53328528744465) (lf 53328528744465)) (node (lf 864796144030826654) (lf 131954818023496) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 6272613637970259607564) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1269899) (lf 94567060045848) (lf 1071965570348154950) (lf 1269899)) (node (lf 15503646887) (lf 8855247889082935050268) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 81373255860236) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 11543830572) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8265060173910305767468) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104460) (lf 828743704423596040) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057660081) (lf 882806692101259286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10537361555) (lf 125353654517846) (lf 10537361555) (lf 10537361555)) (node (lf 170427993604118) (lf 8265006136212335362102) (lf 170427993604118) (lf 170427993604118)) (node (lf 8855446076609906933904) (lf 792708308187611144) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211543) (lf 882806692772347936) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3490125) (lf 104465953521726) (lf 1597579)) (node (lf 1008911880453079184) (lf 1116998268757737496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194305118384) (lf 9150666036628746534988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457250336) (lf 828755799320117260) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552835717) (lf 125353386082328) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166211170440) (lf 981896879422406684) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964745) (lf 108861583835156) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 891813891221798932) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004497941) (lf 12080734260) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 125355869110316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854107422429315212) (lf 7231799291609604079624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136356019617974) (lf 8191246163922941165590) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1279038238836817932) (lf 136354072715384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653869361651826838) (lf 8855464076158700388406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118761350267028) (lf 7674728314962298044424) (lf 118761350267028) (lf 118761350267028)) (node (lf 3473693) (lf 891800694129475616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3457381) (lf 130854232637544) (lf 13221568645)) (node (lf 29140078338083) (lf 125351037157400) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 16107044950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7305793435686459179020) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433739) (lf 900805696441352220) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 8486529180390187106332) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125765) (lf 111061680865316) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974509) (lf 972858890352525332) (lf 1974509) (lf 1974509))) (node (node (lf 84022336846697872777953286) (lf 1035933476472012864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 8855301945472603127860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893198023) (lf 828750301493461000) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615939724) (lf 1117018059967332363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684976283) (lf 1080983770222166080) (lf 12684976283) (lf 12684976283)) (node (lf 48934106505241) (lf 8191291192222633558024) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7969930296323065118788) (lf 1630343)) (node (lf 15369412773) (lf 1080990361923141656) (lf 15369412773) (lf 15369412773)) (node (lf 13490495621) (lf 131956428636256) (lf 13490495621) (lf 13490495621)) (node (lf 130307497435301) (lf 6493929535256949604372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 981884785868062764) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486230763019452426) (lf 5903588682303826657288) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16175194287) (lf 7969714098252183502870) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619751945) (lf 1117002666804314123) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973740181) (lf 1080983769416859700) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573321) (lf 828753600028393480) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 972862188887408666) (lf 3293449) (lf 3293449))) (node (node (lf 12819112095) (lf 16644137080) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 1008916274136924232) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 5903633720499123699724) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473717) (lf 7969849215037097885734) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 972878686393663536) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 864790088797028376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028256) (lf 1008926176989413452) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269373646) (lf 7453205258689818394636) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 24740957921293) (lf 105557411430411) (lf 972891875701358672) (lf 24740957921293)) (node (lf 12416508069) (lf 100066027552796) (lf 12416508069) (lf 12416508069)) (node (lf 1035937878814244998) (lf 90169349013516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071983720075411622) (lf 7231844334202947633172) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403094675) (lf 900818890580885556) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1008900880974135340) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 7674512142180183867400) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507124760752) (lf 999900282413105174) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120407194820755) (lf 131950724382806) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 981896881167237174) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 909828288926007304) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 972878685319921696) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 936857586492899398) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1008916274136809496) (lf 2885984291) (lf 2885984291)) (node (lf 869298094524989600) (lf 131956025983062) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025179345) (lf 7674611223571009454092) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046280383705464964) (lf 126453166161944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 1008892084881113116) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120437257) (lf 118757322850326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960203) (lf 7305766418486741418004) (lf 16040960203) (lf 16040960203))) (node (node (lf 10537312403) (lf 100064618528822) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 136350985551916) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 7969669054559328321544) (lf 6376005711) (lf 6376005711)) (node (lf 25233924184) (lf 909809595080851478) (lf 25233924184) (lf 25233924184))) (node (node (lf 103914654638235) (lf 1785995) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526455) (lf 9150666024534118629430) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 8781532959386884407304) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 936836690403262496) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 891817186803892286) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 123159932829720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505183301) (lf 1080989269525135460) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 7674737324360576057356) (lf 1892579) (lf 1892579))) (node (node (lf 1695879) (lf 119857237549084) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 8855473069064303984668) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311039013061) (lf 13289062470) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177957) (lf 828747003898052630) (lf 16175177957) (lf 16175177957))) (node (node (lf 100615985488019) (lf 918844284206678088) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 8486403092794760036404) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 7453205256490795139080) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 7453250302382673575962) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 12013887643) (lf 8855446067257749012544) (lf 12013887643) (lf 12013887643)) (node (lf 66526963769369) (lf 8781623031379431981064) (lf 66526963769369) (lf 66526963769369)) (node (lf 3457325) (lf 7674737337554715590692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 999906876395864132) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 16643981336) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 126459138850916) (lf 15369543813) (lf 15369543813)) (node (lf 1062975421309026468) (lf 7674521155976508391444) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9731940489) (lf 900814488306286603) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 828739306377019400) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 6272631657866327261206) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421454868) (lf 13422911560) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 7969741112153366380552) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 918820090991050776) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 828744804203675660) (lf 15101305051) (lf 15101305051)) (node (lf 3408183) (lf 882796793409601574) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 7674728336952530599984) (lf 1335429)) (node (lf 106113677893777) (lf 1035927976698888216) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 123158993305676) (lf 106115691421857) (lf 106115691421857)) (node (lf 123160269275294) (lf 7305649320498383061004) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 81000833945388945089052676) (lf 112159246352408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8486367050803601473564) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 104463000387596) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 1026919677798285323) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 5682272789415183171592) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 8191210135125922136086) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 123159932829707) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 1026920777310191670) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352149) (lf 101164197412872) (lf 14564352149) (lf 14564352149)) (node (lf 3522841) (lf 855771897110446112) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 972888582535184458) (lf 4630585349)) (node (lf 12013838499) (lf 112155958018072) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1117015860944044118) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 7969786150348663422988) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 647215) (lf 1105944) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 1008926173768187932) (lf 11611234467) (lf 11611234467)) (node (lf 57730333810761) (lf 91270202834976) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040878251) (lf 7453376399873705295892) (lf 16040878251) (lf 16040878251))) (node (node (lf 12147990677) (lf 1035927978913873974) (lf 12147990677) (lf 12147990677)) (node (lf 11879686289) (lf 8855256909476329340980) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 828747002958528520) (lf 7449731147) (lf 7449731147)) (node (lf 16712122552) (lf 8191327228716233981974) (lf 16712122552) (lf 16712122552))) (node (node (lf 88521223348365) (lf 1117015861950873696) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184565) (lf 109964048269376) (lf 136902151184565) (lf 136902151184565)) (node (lf 1540282755513507862) (lf 8191246156226359771144) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3162407) (lf 8781623044573571514400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3408241) (lf 936853183077679166) (lf 1105927)) (node (lf 15369281699) (lf 1035951066443415576) (lf 15369281699) (lf 15369281699)) (node (lf 13490495683) (lf 1117024663613931632) (lf 13490495683) (lf 13490495683)) (node (lf 1859747) (lf 8191327223218675843084) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581133446) (lf 1035913685262712860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511147) (lf 131951865233436) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819716) (lf 114362497499206) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906676909) (lf 6051252714582900473878) (lf 15906676909) (lf 15906676909))) (node (node (lf 100066162565254) (lf 119860190339144) (lf 100066162565254) (lf 100066162565254)) (node (lf 1466531) (lf 8265060178308352278580) (lf 1466531) (lf 1466531)) (node (lf 62127843418185) (lf 720650714149552136) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 103366039781530) (lf 125357211287616) (lf 103366039781530) (lf 103366039781530)) (node (lf 16711885001) (lf 5682263784414951669772) (lf 16711885001) (lf 16711885001)) (node (lf 3211569) (lf 972867686445547556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13490069641) (lf 3383707) (lf 909835983359918150) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 8264916049926136627228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 9150666050922397696102) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 5903651739295679725588) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 119858310512651) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 9150449846254446313516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 7674476113383164837896) (lf 14698504387) (lf 14698504387)) (node (lf 62129856913457) (lf 7305658333195195957270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 13690830855) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 125356405981236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353737) (lf 6494019600652427411464) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244303) (lf 747685506053357600) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 1080949679992307736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1432179870104141854) (lf 8486529204579442917448) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1843421) (lf 7674521151578461880332) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 891803992664358950) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 7969786166841337839658) (lf 548869)) (node (lf 53328528777241) (lf 94563771711512) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372703) (lf 9150620998433449492552) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 7305604284502109274124) (lf 14832738461) (lf 14832738461))) (node (node (lf 352267) (lf 1105931) (lf 972886378143219782) (lf 352267)) (node (lf 15503515811) (lf 7084360458003596869660) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 87970057289736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7453178241490100633620) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 109962706092076) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 5903624711100845686792) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107217) (lf 828755799991205910) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87421711769747) (lf 123154362794070) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973036613654) (lf 131953475846196) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8265082710607389065360) (lf 7231916385199915925512) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195157) (lf 792721502327144480) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3391821) (lf 972874283515314224) (lf 1597575)) (node (lf 1008894837821505680) (lf 1026926274868150296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557171361) (lf 8855473095452583051340) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332287299617) (lf 7969741114352389636108) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 14630871064) (lf 112711552868493) (lf 112711552868493)) (node (lf 828759099600830600) (lf 8486403079600620503068) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 122055186694156) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 7305703368091958116372) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 9150593961442522431532) (lf 62126769446959) (lf 62126769446959)) (node (lf 130305886822541) (lf 6493929528659879837704) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 882787997316579350) (lf 16712130791) (lf 16712130791))) (node (node (lf 10477894764999764770828) (lf 131956025982987) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 855758702970912776) (lf 14832672917) (lf 14832672917)) (node (lf 3326235) (lf 7674737335355692335136) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 999917876880851032) (lf 9463472261)) (node (lf 15235113123) (lf 1117004865827602456) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 1080990361923141718) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 101164465848332) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433745) (lf 810733704162213916) (lf 1433745) (lf 1433745)) (node (lf 1400995) (lf 8855446047466539712540) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 10738270240) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130857723052202) (lf 909808495569223700) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 47830836387863) (lf 12214919222) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 693629116385280008) (lf 14027448519) (lf 14027448519)) (node (lf 1810621) (lf 6272613645666841002010) (lf 1810621) (lf 1810621))) (node (node (lf 6936696433977169445004) (lf 1080989263955099748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341467) (lf 1026926274868330560) (lf 12819341467) (lf 12819341467)) (node (lf 66526963769431) (lf 8191264170624869285896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 7969759141945038684196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3252619) (lf 7969885260326791331908) (lf 1122439)) (node (lf 11611185285) (lf 1080989262411497496) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 125359358771296) (lf 125907840344261) (lf 125907840344261)) (node (lf 195719848296484) (lf 6051207677487115059220) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 8855247897879028072492) (lf 103915460059277) (lf 103915460059277)) (node (lf 972891882211803272) (lf 122059750096976) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1648378493358686254) (lf 7231844335302459260950) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 18143619768329) (lf 1080973870792310856) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347742228) (lf 1080962874132316212) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298454544) (lf 7969732104954111623176) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 891797395594592282) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 16107044875) (lf 6375858207) (lf 6375858207)) (node (lf 1548445) (lf 136352327729216) (lf 1548445) (lf 1548445)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 999900283486847014) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7969885246033140170794) (lf 286739)) (node (lf 53330676293657) (lf 1080958476085461016) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 136352864600136) (lf 1581121) (lf 1581121)) (node (lf 12913153249393488019486) (lf 828750301761896460) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1400971) (lf 94567328481304) (lf 8191291228506517274698) (lf 1400971)) (node (lf 127005875298467) (lf 98966515908636) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 82472767504396) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 6272613642368306118676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 11543085067) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 8855355984270085161004) (lf 7449600047) (lf 7449600047)) (node (lf 1495237412451287052) (lf 7231790284410349322248) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990160) (lf 891813891356016662) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120407060603027) (lf 126452897726550) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 8412580088802280210486) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609772716176) (lf 855785093397463048) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227927) (lf 891813892027105312) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3539277) (lf 891820490707484740) (lf 1335443)) (node (lf 1008911880453062800) (lf 12885426200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305118368) (lf 131955086458956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12986944728738332016672) (lf 7010528436916257636364) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552966797) (lf 125351036649483) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275464) (lf 8855355975473992138780) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259986953) (lf 87970996813846) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 936849887495585812) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 29138736029701) (lf 900819990092513334) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 126455380754476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854109071898083468) (lf 7305586267904576503816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2039929) (lf 891795196571336726) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305586188) (lf 1785863) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653868811560468630) (lf 125356540198966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960373522580) (lf 7969876220142187741192) (lf 120960373522580) (lf 120960373522580)) (node (lf 3490077) (lf 8781541979780278698016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3506533) (lf 7674737351848366751806) (lf 10000375941)) (node (lf 55528894275619) (lf 131948912230424) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 16643981398) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 7674728317161321299980) (lf 1876195) (lf 1876195))) (node (node (lf 1695883) (lf 85770967367708) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 12349390886) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941733) (lf 999880488116797460) (lf 1941733) (lf 1941733))) (node (node (lf 84023517438318590189256710) (lf 1116998269764829248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 105565196386356) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 7010483398720960593928) (lf 14966972619) (lf 14966972619)) (node (lf 3219847) (lf 7305649328194964455450) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1117018061242564708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819259563) (lf 14631305280) (lf 12819259563) (lf 12819259563)) (node (lf 66526426882073) (lf 936823496263729160) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309867) (lf 7969786163542802956324) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3449251) (lf 936856481612562500) (lf 1122313)) (node (lf 15369281669) (lf 15435874328) (lf 15369281669) (lf 15369281669)) (node (lf 15369609413) (lf 136354475212896) (lf 15369609413) (lf 15369609413)) (node (lf 129757741859012) (lf 828744804740546580) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 3288604689) (lf 819749699241558060) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 6051162634893771505672) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 8191075027137100775446) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 48930482233365) (lf 13422362631) (lf 48930482233365) (lf 48930482233365)) (node (lf 99517816152213) (lf 14631206964) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 7231871349203642138632) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326217) (lf 7305649331493499338784) (lf 3326217) (lf 3326217))) (node (node (lf 14966595743) (lf 774704900767711256) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 1080973869248593992) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 6051207673089068548108) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506485) (lf 855775195645329446) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 101166881767472) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 98961818288152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 14631403596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 7674566187574735667212) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42333143965709) (lf 105562444922904) (lf 999913473465630800) (lf 42333143965709)) (node (lf 11208532105) (lf 7379562406379015110684) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177416278150) (lf 93467883945996) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108012517094375590) (lf 7305631310497920057364) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013707411) (lf 98965106901044) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871749) (lf 7969660047360073564168) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506990543024) (lf 101165136936982) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14698143899) (lf 136348502523990) (lf 14698143899) (lf 14698143899)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569923) (lf 936849886690279432) (lf 14698569923) (lf 14698569923)) (node (lf 3408153) (lf 999900283084193824) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3359063) (lf 972886383511928902) (lf 872488965)) (node (lf 2886000675) (lf 1026930672914726936) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 1785942) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 7969759128750899150860) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046286980976582794) (lf 131950455947288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1342097980609806346) (lf 1080949679992782876) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 57730333745221) (lf 93468823470106) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960171) (lf 855765300040679444) (lf 16040960171) (lf 16040960171))) (node (node (lf 12147925139) (lf 119858981683211) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 7084369478396991160372) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 8191029983444245594120) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 7969930271034297679894) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 86322065875085) (lf 1026943869403299936) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184567) (lf 131953610063926) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 7453376393276635529224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 8781587015776552484896) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 8781541996272953114686) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 131956025983000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505150469) (lf 1117018066544164964) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007363) (lf 7969885229540465754124) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 1008892087498440732) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 9150620974244193681436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 13960151120) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177933) (lf 7010456384819777716246) (lf 16175177933) (lf 16175177933))) (node (node (lf 819742003734659206) (lf 109960223178824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499315) (lf 8855337974269622157364) (lf 1499315) (lf 1499315)) (node (lf 16040845519) (lf 7674566185375712411656) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 792718203792261146) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 15301959780) (lf 2214846487) (lf 2214846487)) (node (lf 104466222563498) (lf 9150593972437638709312) (lf 104466222563498) (lf 104466222563498)) (node (lf 66526426767385) (lf 999873891047030792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3506477) (lf 7969885242734605287460) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 7674755370644922777670) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 9150666049822886068324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741613220) (lf 7969669061156398088212) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 10805715085) (lf 918828887084204043) (lf 10805715085) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 864785692227010604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 7231754255613330292744) (lf 14698520779) (lf 14698520779)) (node (lf 1080995317645164718) (lf 6493992586751244533782) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10330573011789929414664) (lf 112159514869836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 8486529193584326639668) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353741) (lf 8191102041038283653128) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 85767678558232) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 8855446071655795523656) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810651) (lf 7231799293808627335180) (lf 1810651) (lf 1810651)) (node (lf 3522871) (lf 7674737338654227218470) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 7674737344151785357360) (lf 1597573)) (node (lf 123705863938193) (lf 12214255640) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389105) (lf 8486529206778466173004) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610177917086) (lf 7969732107153134878732) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 81000834017446539126980612) (lf 112159514787864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 8855301932278463594524) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964805) (lf 108861046964236) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273498697) (lf 8191075026037589147668) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 1035926879402246196) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1008926174841929772) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 5903633718300100444168) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 7305793441184017317910) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 123159933182048) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 12214517814) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161584277) (lf 7305766411889671651336) (lf 14161584277) (lf 14161584277)) (node (lf 3162395) (lf 7305793446681575456800) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 111063023288394) (lf 1409392645)) (node (lf 15235063971) (lf 119860458258456) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 15033172054) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 792710507210866700) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723245044590002182) (lf 196619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 1080983767806246940) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852041) (lf 12349341728) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040681643) (lf 7674737328758622568468) (lf 16040681643) (lf 16040681643))) (node (node (lf 12147925125) (lf 1035927979182309430) (lf 12147925125) (lf 12147925125)) (node (lf 16174686381) (lf 100067638165556) (lf 16174686381) (lf 16174686381)) (node (lf 6375989319) (lf 7305604282303086018568) (lf 6375989319) (lf 6375989319)) (node (lf 136905708208312) (lf 972859989864153110) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 103914654638229) (lf 15033491552) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622837) (lf 981896881838325824) (lf 16711622837) (lf 16711622837)) (node (lf 1540279456911376406) (lf 891787499989942280) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3211559) (lf 999887085186564128) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3441009) (lf 8191327250706466537534) (lf 73735)) (node (lf 99517413499043) (lf 1080987063388209176) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 16107913328) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 972854492306014220) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 1080949681536499740) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 118760544075846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 6125039690877872898070) (lf 15906480301) (lf 15906480301))) (node (node (lf 819742003734659206) (lf 1008916276754251848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466515) (lf 8855355988668131672116) (lf 1466515) (lf 1466515)) (node (lf 62128917192781) (lf 8781370829800298774536) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (node (lf 104465551409306) (lf 8855473088855513284672) (lf 104465551409306) (lf 104465551409306)) (node (lf 136904298930377) (lf 5903624713299868942348) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 7969786164642314584102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 900799099506311300) (lf 9059893259) (lf 7969930297422576746566) (lf 900799099506311300)) (node (lf 10847144907794593103878) (lf 8412490002516081475612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 131956831289446) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 6272586620770541846548) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 7969624018563054534664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454063665) (lf 7969741119849947774998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404098780955983101962) (lf 13690830859) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 846776247694688404) (lf 8855473082258443518004) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085524113) (lf 7305676339897124077576) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260687) (lf 7305676353091263610912) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1116978477548142616) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 8855464086054305038408) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7969669056758351577100) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 936839988938145830) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p32641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c05840b7811602da0acc06902b1428e04690a2833702340cd449580da125224bc06d092d46ee393873aa1a7110c86950c7809a431a18cc06b0631084e109807082af01a40ab417f810a043c0cf817ea2c7196c01a4e158226056e034815a8fab1fb43e5c8630fa91f26075916283930fac17a415d80d205720e3c1c90e8e071a13fc0630f9609fc3e44de79c2a06840cf8de69c2b38540d18e9886570c0c0778411065546e603481eb02b91e9604381df0f4a05fa8bec1df00c60e148be50c98c72432224cc06d093146de0f7861e8f4b1e9415b51b58c6e46ce0f7861ca363438430e517987ca0f6a3d2d1790f49209608285888ff720e43fd47dd8e8e10b23e0c7fd10491eee2ba85288f3f21dc3cf427f90ce21e43dd87c10fba095413f869b065946be0868161029946b604681f5234546ae08a8034a35307ac06e5133a2660ada85bc04d216d469e16880e522451dfe031827e817f1dfc05f51a5820e151c06e51a3820e152406e51a1866e03728cfc33901b94676406876490cb21944048807082d45168a280bea24b0c1c892519b901e207643c881c8ef3017c05f877910ee1d9403a8005224d0d161a280dca333040c1135147817e451c0a7516983be02148b451978a92187a8cac3850f2545a6088838522d120c63b487ca8ea703ac29f867f0ea5159641885648f071e0c05f5193817e1de443b876500e9464602f8167029d1d4e257805f0ea5463e3bc80bea24f449c13f518d80aa43428c4c05f2311462e3b487de80ef017c03b5189807601c28a8c16701d20c043c9513180be21823e2c411065d1e4e02f879310721f1413e800f000a44c23c9c05f0eda1e4c8a85145a28a0a0a3fcc85b0ff1461e3c787a28f9f20e43e7518581b616328c1c06903f2056240bc7fd102d1dee3bd80bea3030c5c387517fa2ee105a109d16b042545f6088814c856b021c15a517b8b4a13828bcc85b0f99458604580f905d245828bbc86d100545d62c7862a90db21bc43647818f0202fa8b9c16106c945c634e90ae8f0f1e1c43c8766a2df152c06e475981ea1d62899c0bf22661f223e3c8770f8d45b643387c0a2d71ed43b4c8670ed1458e0319162a2d3018405f914702a5459e0828641045945961b19117a22e1cca86ec04921b9458e01c80708ee721e43b947db8fb60cb28b0c0510161457e43c87c8a28b45143e05157844210d28a0c06322ad20460ea81a1017e02743bc88770ee11ef607282d106591d66045804701611d2e3de87c50e961d643b2881522811df63be80be8ea702fc3bc877d0e961d4c3b288112283450403a515d90ce20428adc1f700d20e440ae51598f8a20e440a5157846e09fa8aac4390b72121a8a9c0dd005205628a8c071000605328a7c09b065645363b988790fb9452e048854501b945268a380bea287450c05f478f90ce1e3a8a3c78f228b219c3be51438efe43640a647e38eb21f8a8a0c00709051e2e43b878a8e9f01843a7513f80c200ec074816710c301c405f88610ec944f642d87a4a277132c23b512da25a1ef289cc1dd029944de43b87bc8f4321e43d0480d90ee203289ac0bf0f4244ce43c877a8e9f044405f877b0e9e1e840c041578226055a3c8c79110b61f0a898c14d00e244be3c5912d90ee1d92895c0ef224544a63ac87c4a24f1f1405f87590f01449611b827ca2470cac3edc0bf0fb6218643b87788ebf1d7c4305121940e172c5024c2984da30a288fc5530c3d43ce2a986429e6317442b086ad21e51fde23287638c0616a2122c7630fed090e12182450e493bf67988efd0cfa3cba88ec3c10e79446e2ee873aa233081c315511790d61fa643d87e88ebb21b43ae8803082544561928412a22704141155111869e0dea887c0db0c39443611f803490fb083c20a47ff8ffe1fce43e87f2a217082420a47eb8fd610543ae8802a21317e43a4479b82920e2a3b0c7610f35441e0a48f2aa20b0884325483790fa20da881c7ab220321bc3f550ff8b9205242de50fd87da1d2287dc71921f3176c39d50f78da243d62fc84f70a5143ce39890f18c52163e436886f108116162c280c90b1d43be33787430b5108f611e823b07b943b63a385fd0452089c0f6842ca1d70dbc08b8140a17b110c85e4c298776309e1f483789847044c0a04c1f983e308c34d86a71851308e616869d184d307e6118c210d42307a7d9d0eb1f52129c7d950eb897a12ac7d350e9a1d2372c2538dbaa1d3437c6e784ab1b71439e19687bd10ee1f6a872c3e507b9438e1f58748a1c3032406c8226a1bf12f42528dbe892301b424850dd80ce03f403f50db9026436642d8790a1af0f8c1a88378a1ab033c06a8034847f08f411f8724a1a701b42a68490a1a30dd40a050cf8e1e1c5c18b90cd8aae0372865c5ff0a5543262a481ef0c2d431e07e806709b201fa862c5ff0a5d08be06180d1045508a611780c50451430e2ef8740a183040c1a650bf862e1bda85ec0910a9a13fa85dc63f0e9142e63198748a16b024421e90b48c33151c03684cb0876124a30ac61901b2185285bc0670202135c03f50b58a26151427f50b38baa1cd2858c6070e9142be39990ad8cca42ae435884990f62122854c5ff0e91429e2b6857f01b942962e78734a147048c0cd50a18b26165401a509f86521c1218cc24106320a4284ec32905a5306e2ae85611835) (ReplayFast.packedGroup 6 0x1a745ff52b98d4a4ade84d90030d02421a95ac6a70cd242ac39952b386320aaa958c31b01ba02341ee52af8e064ab63af8870a43b487424052ab8d961b4427f4f25897e12d479251fb83ba47ea04fc041013d4aa68c88774a3f3038401b919d0c72161c0ce91f88637023c18d80dca28f01848a352a7846e0ad2952c059006908d611a82cf05694a8e32b92a18e561c928a6c2ff046a0b2c15a409f8a0a0b4404f914d06594a060f8811b02bd45262a6928082a3075c8a481508f5b0d3c1f8837a8a23026428887ad03590bb6176929f81f202d294ed10110054a6e1ff835707ad468e21a91a30c954a664248664a52f0cec21a529587821d02949c26506f14a462fe8748a51f17f42d4528d8e521cf2945c71f0cdd4a262c887f6a50f0c6c20652858b2216a2941c5db24ed4a062218492a4ff1b5438b527d81f602d293dc73b0e3219c293cc7f106c549de2fb85910b5549d61a883dca4e7212433152718b2216ba937c46f0b5d49b61a48710a4d711ac2d852698afa192a933c3e906f549962378674a4c70b0487252618c1217b292fc64f0d854976110842ea46f17e491b525b8bf606442f6525988d643ba92bc349086949561078630a4a7113c3315251827616ba927c6530ca200d2926c5c70e690d162c885ea866b0cd41a2524b87ca1d22924c735248f45dc20a5245843e086406e52438b961cd2920c5c30e6948fe1f3923d8d9a1d2291dc13d06fd48e619482d4a46f13dc2f5523585821b12919c64f0ce148c61f08748a45f0b041eb52298112020c914522d8776435a915c33b085948a62af850ca44f02140419225841206aa911c3e1244317dc3a451298a92160c06e47ad90561eb240ac063102a4574894877d00161dfa8f9c08b01ee03727aec5f90be13c7621d84cd09213b6e02980b29daf3b5c0ee8f1c9daf3b6c76b81e51eb93b6e0f181df03ce3b6a8cec10523e53c760f081df1e39436e21c84af0ff7120c8ce807482a701842dc886721b6054a3c0c6550d850fee18184110f021fec1fd521f8c02074290ed19d00e5486e02380b2a4331b7c29645e58bca428a90bc1e3070a05328acc6cf22b1485606d8588a42707dc0ac5163a3c21bda847c65d22c541ee2a4861ca0ef41ec29a853f20ed41ee847853320f51a0e34186890e4948463028748a41f0c541a6520d888e1114392517d8bfe14a2896d12d0efd1e461c2917d0f2209f2892c385021a44943c8814c885310a43a444858c0a0732140c4850501482e1a78378a413134c03f52078eca14d440d52058c7208b2901c4250e91480602a811321a147fe36886c8a3fb193c33751fb822206028f8c40d07ce47c28d4c069235147e6280809c8e1b1c343a451f781b6161a8fac1030b0e162438690baa3e718e411542b786121e7c3e391f3001e0ada8f9c1df030147c61ab83dca3df100c06e51a3862a07ec8d150cd83f643328f6c6f723d7195436451e98dd603728f3c77f0026120a8e7c557239d47962a98498a19b0c8c86651e38aa6125a8acc64f0d9112168ac8484a3c3195434b51df8d9a1b228b5d16b0429477621d91db8aa612428ecc54723a5475e30185aa9ca7394c33f8e5aa3ab151c24851d3887612428e8c03308ed439e180867d0dfa439c3bf4565903615928e7c3230ded47360178276a30f053c8c38180a39710ec24c483190620ad28e4c6030e91471e11f82768ed31da403a4817902e120a8e2c5470931470e36982f4a38307dc0ab42f78afa1c5a179c2f70e8a0bca8dfc6d10e9146be191840ca34f00bc08e837b04ed469608881d50f861dc28c8c76900e1463e07d8521016945a636982f8a2ab0414113512fa25e01c2293c5ff045510fe220843f0e490bc602882f10a4e02d28a8c1e1103544e6038912f227143b618080e500820b44876514f820a161a893c11302b11f0e3cf8180875b449c3e143a5874a1c741d65145850644fe8ac8482a24f1fe41fd474f83c21d3a876c083229d437e04191a690f7018c893487980c64512408c0e310211d4e18087528e9701943a5487783ae44fa3d2c3090f491f1618187c490df0c2c8b448678a764552431c60521d9216e0eb91ae90ab01b48d2485383ae4642426c1d722a1212e25f90de80eb017c03a407180be01c2039c05f00e509f6031827c813f020c04f4181810a06020c2c0850309120e03284828137020c04d448180ca1202243c065090d12160328484830702140c1428180c60a02141c0630505054e0308152829f01840a7415180c205420a6c061029913ae04484ea813b020c04e42b7810e0ada276c08909d91e664378798908b21bc425482790f6209a3e8c87b0fa11ea643d87a88ea3219c3a8478990ce1e2240dc877231d202643b881a900f202440347f190121fc23ecc8090fb11ec640487b08f3b20243ce4843908a210a416c8451059206642288188f5f21143d7482b90c620aa41dc86310991ff63fe885490731ff441d48358ffa20d2405c83910a51ede42d87b68e9b21e43a647b990f2202a3adc8790f7100563ad80148eaf1d5c00a47558eaa00523a8c75100291d363a68014842703a402f8212a24b018c89251398222018489c417f83aa05fa8dec727223543ae02a90ea89ff024427f40b9811602e205ac08b01690a460358290892701b4249415f80d2057a03fc06700fd02ce04580b28163)) (q (ReplayFast.packedGroup 6 0x19a29b0c0d1018608b44064f7380da019c6c984a71b393cf603680671a36129c68847fba6c23cf49b787fb1ee605242ee892f26f70ee49464f73a6de4e0479e47fba6de03447b980c3045a3cf49bd80d501a201a430e8eee800b004c00287faa70317744ab537b8bba25229b7d05300ed4d9e036806900ce34e42538d2ea6c301dc9b09053a6fe414a9b0cf3d0bba22628c5c3e726c13dce1e08f730e7a1c9c9bf88b326ce01ac9c08fe6a0031b54337480d80d2019c9b744818eca20342404f739e7a0edc2ee8f72876f1ca41db873c9ee73dcc1e09000a0a701b40338fab211613046de500180ee019c9bf93671f5712a42538dd69ee724bc7b9806907824dfc78a4f3d9e7a01dc7d5937f00da019c6e884a921093fee036806909523cac0b38fa89f7322a42b088b69f5701dc2ac8f391e7a0344061806911324dec1e083b9045a25244978eed1ee705244ab4f3d80ee156439f8f3980da019c2724f01a61a19924afc06d00ce37543408dba865b462c1964077a6fe01da405cef91ace059c7b9476d80d601a40338d751dfe059c7bd473f8e7e1db44c385d312ad1db62e485cd12bd1cfe45488990b8a228203bc73f07823eac0358077200201a479e899b20721cfc06980d1018608b47dc81670772224c1c2840d20bd01de7d5899b00d23fec79c9053207201a40368f2d095a0344061822d1dde03a40b9894900d201b4796806b1e021cbc06a80c300ce01dc2718f430eda119433f880b0b161be4357505387821cfa7fdc73f0782266c2db8fab207205ac39f83b900da03440358ffb01a6224c1c2840d20a540e6036806900ce374469b85b71b791cfe7d5937f00d201b4035904720723c547f385b70e7e1c9c4c793818cfe412a9bfc0d526fb034430e537b81aa0344034937b26fa05ac30e8f14a6fb0354068861d208d4dee06a80d100ce18746cd53799b3205a46944fab81aa034430e8faaa6df4db49b78d0d00d2019c9bbc1611a514dbe034936d00ce35329b6d36d02ce05b4737536d9d26058c771536b9a66058468a504381aa030c2c3937122113efe0b18f109f570344061904326d622f42ee90431f7e019c7d58dcd26d24dc42d187489f7f01b40338023002e4dcc7d58dbd1bae356c9b485a506e636c40a084a107da25227d5cfab07824db27d5c06d02ce3efc7d584af12ae05241dc892ea087177445e80d5018601a4821858726e2180c3a4937326de3c549bac1671f2d4dce06880c3045a0fb4113537181aa030c2c686d70b0d4dbe0338d9aa6db01b40348f431e5a3bbc2578948a6d301a40338d3726d2356a9b5c3c104594da60b08d18a6cf01b481c53658e924d8e00b80250db61b7c13b53618bf606440e5535f8fd20d9287fc325055520f641e90fe9cd301b4035806902ce05b47348e710cfe39ea4a4c95f1132083c4a44f9d870a3e7273ac16702da39d29aecfa109763ed29adc3e711114d660a48edf1de24d5e33f8ee88f0f00e4098878700e14d561f890b0a6a70f8421853518bf61d229a7c357075d4d36036806900ce3c3c6c981671f1d4d2e0358069069e0eaa9a4c06900ce3c446cb81671f254d1e036806b268b193434b483d906e20f2039c76b102612a4240800700e54d0e35f86c10d214d061808814a67f0c0443d474b8e961dfa99ec2330ed30c343bf45638ac61da4419533b808e03d403f53398de6195434853378a324cd621e84fea667043c0d18180a66302c405a932f87ce42c2996c0f7036602c2995c44b0e494ca606180c1087a015c01a532780ae11dc2d284e4a30f0774088819f02c2461a992c47500aa19d2923c20f248e1cda991c159075d4a6e1f0929aa2a701a48a95273a4e621aa8e2c4e3238a139a990c72907721cfa98fc7f106cd4c763008646a63711543558662a6334c6441d8664a6331fb41b3431b83da0c6a98bc4f70a594c56326866ea62720b4427531186aa04dc1bf530f80a602e28f5c091011e47aa986d27910a14c2e048808f22b14c2623584e2a25b44b403a500ba016391c1669016a60f033c0668091011e1c6439392fc9bfb024404685fb0bdd37de9838dfd0a0637da983c5050a0e3c8a982c7270e7939fe2ff8e7ea60709441b353018c0e14aa97fc3490e2d4bf636486cb0d9a1bda740c6e90e21378e7498e810342378a47dc14911f539fe36b8e7ea5f70d9497cc7f125ef21d439a52f58bb216a2979c6a7215d3d1e1f5808b011e0d0c7a352f1825a0d92976c3ed0116023497652ef84a242ba73fc091011615dc2954de1811e39fc6f081a103463a3a6f0ce7f0116023c6f0819f1c194bb630082210399398e048808d0bee4baa6edce631bb6068473244858116023424252eb8b2217c2972c3ef25c94ba63af87009e8f1b6417c4e7f8116023c0468e031e8e069473f52e7806e436e29c90daa5cb099417d52e387161cd41228874a5c311bc13b52df8b1a14aa96ec0290196057a94bc3eb252d4b6e3a38434a15b42b439852d980a602d296bd27d07e602ca96ac61d018a162a969c5390872121c968d19b09d94b3e083858a8a7b14f421c8681090d4b360889146a597022429d881aa59303940778cec8c4f188c3138dcca58f013c07c82df01694b160f680dca587040c960c1ef01b94afe2aa8496a57b151c2c452bb9c8e00fc759404b809601fa602c6ab0d4e30125ffc6a10d4a) (ReplayFast.packedGroup 6 0x38c6c0870b1bb20c342a086810011360603386391aba038c0348d3902d216dc24d938b0e2236341f28d811b0a0b3447c4d81879a1afc966491f80da019c481cdbf093e36ca004d14700120044243424d80ce18cc061849b01aa16249c78cff1ba618cc9e183730046005c9db806b00ce35d40368dbb0cfe18cc9e186391ab2038c04180691a6a075c6c091170e161a546ea829f1206247c18685411ace093443d4d8180d6019c6ba806d1b7619fc3a280e3010601a469a81d7064a0c043888dc3059a36041e683e70dd2350c0d088dc9b871be402e8dc30fb54f0e033806d1b76126c3a48dd3271612846d7538f8186005c96b927d0db21d2287fc5bb00da019c87f938f278336ec9dfcdaf0942374a9cec0c3002e4e729c7d0ff25c301b403392e11b5212dc6df52e180ce127c2558db2a1ff26dc34c85bb1da2147c85c837321fe008c00b802525c2050287fc699136e16ec768851f271e42e41b9857701a6030c011801721fe445c9dec34d276f0fcc0a0511780da019c88b50ff80d6019c87f52cd80d601a403384ab1a7235e46ae8dc91a8e16dc18081d7011214e4966538f8c6648c288bcd8d1b1212ac6c55069a22e0d92768c06d00ce37446de84ab1bad16ee4db869900da019c2dd8ed10c6a36f46eb84a10b4a36c2768c6990b763b44834938f093a4eda9ddc023002e0dcc1f38140a76f019c2d28db2a71f1a642dd8ed120d24e360338dce9b8711f447c4cfd9b86141c67e537f83220d5c1ec506980ce129c25085a51b593b462dd869900da019c6dc8ed1096616946d44ed18b76019c0368dbe8b77170c4db806d00d23b4425a84bb0946176c83490811e5218dc7d38167117616ec450506980da18d48454ed18d3226dc76886350b4a01b48349065095e41ba834c06d095240e6260906a9da301b476885a520d13b4625785a520e926de9c689b69d8736742508d90936f26dc7618e69895e39a2761c1c501aa03444c3861d207126f625d9086936f4e340368067136e3b0c6dd49b7936e126c06a80d1018601b4761908520ce12d483f85870c064e3c2d449b7838a1a643fd89bd1da201b42d2846f136e1aac8438ec3838a1fec76189bca6bf4d7c4354ed189360354061806d00ce161c2d2937f1da23aa46dc537f8936035406185870b4a01b40338ea91b753b46036806710953aa675484bf0982421a754d07f0986420a34cc06d00ce1a646888ea91d7e3b3e2608ec49d531a64754494d80da3a1474b81c7129a3792761c5cb130d3aa6033806d1a223b0c06a80d11d8a130c76086350c391a6634c84a9095e12b47668ecb1d9e18d49bf48619da21c2c3a48ea9060221827a5c1a11e9525360d088888d33019c68c849b0d321fec39f85e11a2d1a6603380691a0a253468393a70d32345a9d3c169272716dc450494d8c6e18e4409cd17094a345234cc6351e7a34520e2c0670c421a640e2937f1a310026409915d21b21df4004814e838b253431087fb0d32126c0368067038a17846dd494d8c424e9a0e2c7fb272607123ccc6e100da01ac33d86951166083c936894c838b414c34c81c50f32126c3fd85e1276d4ee62508dac9b6b37642508db4a76f126c06a80c300ce008c00b80251b96359c6e9858726e20dd425081410c0636bc3a492e187e64b823ccc7fb0d32126c03385e11b31071634c90530ff607149c9862f108221b43cc817b1fe71cd445d41c584961a6424d80d5018601ac0338ff30b1a071438582aa995b193433841c589363fcc9b880d50186161c2c6824b00d6019c9db82ad00d601b434a850104961fec033805d0046005c65685a50cee168c3a4837302820cfc0dc81c513964ae46bc8dd91a8e340c2a0830d010a010440852b98d4a1aac4e14cada39201ac036869500d2019c2128cad0ba24ae46ea8d351aea22144a68541061a075c119821110f54ede035824b21db019c155501d903221ca4a7c8e50412253a7f9d0530ff6019c7f993931b953fce03390530b4a36b42508dce9c9f021440841bd81a2030c0358fa11fe64ebc113842b037a4074207819d21da393a9dac08910ed4ece1859194995b276c23f89968d331a6482987fb276a32b47349393276539a62568e68995b4ed424d80690b8616942d193b9094632b4837937126fa4edc7d153b980da01a48418f2f26e24df47d693b782ce22f29dac49b0ff6130c25785e127670354068806d0c3a42129d8d3730a3a1d229bed3730e9139a606a937d213132b679f85a51e4d1a6634c84af26fe3b3a430c86126e63a82430c05d1cd2075c430469980da32b234ac6990e321a529d7c0d1018608b29d6c03710c14e8603693a127573ab42578eb2a7434e849d4c06d27454e9e3fd9392a7474e8c26193a5895a40ea7c6cf0d02ce3e329d1d037095e41229d0c06d0b4a4e7e9cf84bb094640ea9cfd02f095e40ca9cec1c501614e6e38682ae9e9700dc954809c8b771cdc43488370b75381e7038f4b0346384a703c1a5033e381a9ccc1631d2d4e5e9398736a4df180c937539589ee1b0a0a8c385061605429c9c5d10b8a265a644c06700da32229c6c49b27194e4636f80af0a5d4e3e2c88616a71b1fec2f0538b804e005c36b86d508ed466e8cd84eaa71310e4275538781a2008c997819aa70b034c06884190819272e483892304a2272a9c1c86b27031fa41b1536f84a2))) (q (q (ReplayFast.packedGroup 6 0xd3475a8ea7070a0fea313c1670c4d219e0e2849b0012182406a80c30b0e16942898ed10a3a166c2f5852110cd220e39b901d0989219e03680691ce2019c6888749270e4dcc4a6883982ce3a5a40ec5ef1301204e33f919b10cd1e5640e84ea8e7f019c0e2806d0b4a4eac686460f8f2a16ee41c860e838b07142fe81c5093616ec06a80c30c06161a313c0e91e9516ee0e2800900da16ec2fe824d0f66189c39f907f1f523fec31288a88e7f01b425c84bf0b4e4192126c0d10186070411341c58d3201a41268ec9095e12b479f849b0012071412688130e7e3b2425184af095a422430490731d9a409c768895f110642ec0b38fbaa11301ac8014ec9849a01b40348ec920e33cac2618f2e9faf408426190229d9300240e2824d10261cfc304849b00da3b240b581671d823ea44af8dc321753b261268009038a204c39f86091d9216d44504ec9893601b4760895f0e92370e76889bc910714fc02e81e50b72220c07583011036451c3b2800300e11cfe39f849b01aa030c2c3850100d601a4033805d0046005c6e184af136e3b3481390031e7e144c29080eb060207948498e5f259600dc1558771013a0dd40ce81409b871cfc24d80d50186161c280858d0df201b4035806900ba008c00b8ec120423cac7fc89bd01d6079418085130a4241e472b80890a764b2c01b87db0ee20274168819d21a23f5a39fc49b0e7d204e9d4824d80da019c12681c50012126c409873f09360354061858700da01ac034806700ba362c6dd8d351aea14fc0f28dd3094219fc6d785130a42371467f886701ca4d02409c00900da019c7648dbb0c12204c4af849b1ba612846e18dae9d930024304881312be126c9708dc39da21d224c3c4ab096e36a24afc1bf0c89204e03680671025188e3a484270c8907160368067038a188c409cd111a2e12ac68d4623838a188c25784ad1d99188e0368ec109863b122ddc06d0b76188c76084bf1d7d188e25684a91d9116ee0368067102634420e2c009038a1a6403685bb2746182424d80d5018601b40358069053e06fc322858d0b0e1c2c34a8623095e12b48018f3f213616e4340898e8c4701b40358069137a144c4af84c31fae3ea47958ff92112188c83c495f80da01ac034908d1fb23ff47978fad20fa188e2a1830d276916ee304849b01aa030c036806900ce16ec0df86450b1a1c2c4af8dbb1a5e354c2da8623130d257e035806d0d2a01a40338dc31a6a35d44af85b9131d370e03385b30956261c3118d5c8b7701b4033824d9b2636642558d9c838b126c06a80c300da01a403385bb049a4ea46c98d291b32127c3868d910b1a3b4485d81c4849b01b41268dc3095a12a48204dc3a06e12fc81a47b380da019c80787b28b7716ec0044d858b72264c3568996937b26f483384c320d526f625c89bc936f128c25784ad20e516ee304849b0e9216ec32293710d311e4e2dc89868c4f1824036806900ce354c6dd86271a5e16d44c3469980da019c34c884b0f2636146dc4793895612b46e746998d32370c6c2469980da019c8748dd28b771d2406a80d301a2030c215822d0c8647d438686df0699002634c89b70b7600243c984a9094612bc2569071222e425424d84a9094612b483884af00da41cc768874922824cf49d153b78046005c1f793b6a67b034c061806b00d2109414f8fdd1f76400c79f803b01d2059c0388765226e0f941a6870b21361a0499e50718b4e41c4319906ca22f00243c984ad09521a644db85bb222e4ef482081bf0c954f0e11b887aa77b1a644db85bb00121e4c2569117228212bc036806b00d24e8c7dd90031e7e409c074816703ae2134180919507064e1483052cd860e08d28a0c639037e411a88bd00f095a12bc251849b0e923b44839500f895a370e25784a921291e4e2dd800900da3aa44db85bb0012370c24d80d100da01ac03486330c721e4c81b8f2b1ff23ea4074816703ae421c25d90671da21d248079021060221348ca838320a210648d787110d2a422433e86fd13b1403e0368425053e3f5c01d806d00d63fe406980c300e21d943b391370eb6403c1a6870b211219f499e500f84660b2416e8255201e1a7c87fc30722811e4e2dd800900da4e8c00484c3097226dc34c85bb1b8618e4319849b00da3eb483587931da21d2487f938520a943fe034806d1e5e075c0b380e900d643b69d98ffc9da30354061851f271616223c9c06900da3cbc0eb816701d201ac7fe80d501a6030c01180170706213481187930b12147c3a48373084a4ef23c9c06d00d23cbc0358ffd0e16423418687929b8701b484284c3211536160368ea89b03078c8ca40098b7601b4033800921d236fc03680670f6743a46e9806d00ce43a42528dce837f008c00b8373037e0502126c06d00ce364c6cc84a51b2d00264db85bb1da201b403480670c7200246c98d291b3207169d38d4c801326dc34c85bb1da218e431981c509360354061806d00d2019c87f8589049a002425584b71a5e354c6d4938f02d24e2c67c806700da42e41b986391aa6008c00b87b31a7e06e40a047b381c6019c03680691a5e075c0d082150f661e848fd491f80d643b2004c49b0c66002406180d50b12019c9c78d02801301ac0338d79049a01b4033891f1b7e126c06180d50b124e2c85c80830c7201a4033805d1a7235742db816903ae) (ReplayFast.packedGroup 6 0x161c291874890234aa40e247c38f86126c06a80c30f32161c2808c89001205b4074803900da01c43b38773038a327a3e1c0d50186126c3cc858d26e2005c3e182ef26611f0e0618017123e0cfc9984799991200240b680e900721e648c887b48f331884644800902da03a4036806b00d208540d287991c46381c6fc87a3078e0f3472491251c611e8e068819d004601b40048c890f32381c0cd85f5034a126c3a48ed11c9a12ec72c4799833a030c00b80b30bfe1e6424d8dea8f33030c0ce80170f130f9405845bb8c4a414a263c307254d07160d280e3013906e62dd878282a304c43c487a282971c7c2d740438c0611bc94585ae807b1cc480e84c68013126c06a80c300da01a40338023002e00240e28151007a052c75a858726e2140475b87991b5234bc68881e5113a354c2d1874906e623e40a08cf9033a06e40718043013a34fc3b881110f851e6624d937101aa030c2c6806d00d601a4033853f1022343c6b78d2d1b6622740f285b90cfe35444428d870e161a546da87991375221633f830101de2054243800d00264cfa408c49b0a7e035406185870a024dc42c6806b00d2019c02e8023002e10dc2508d1b1a7216e444e81e51aba35e4442870b1b1a0c042d1874906e623e40a08d030372020c02188111a8d2216036806b00ce1a546da805d061a1a044dd88b3110a121c8ae820d0ef93ade01e8151037b01b403381bc9d6b054401e806d00ce3a9c75a8da89d4f3a2c6d9849d1b9d052e01e8151038a01b4033814b1d4e36a46a986411d6b36e42598dbe9d4f019c7538d510c823a2c6d94ea780ce128475386411ab93a9e250849d2719052e01e815100da019c0a581bd9d86364a0a5c03d02a201b403385fd029636a468881bd1b7d37ae752874891f34edc9ce41bd80ce01b42598db9093606f49dd8748837b1b3406a80c30da216220a5c1c502a200f42fe800903fe052c304806d00d606f432385db1bd623e433f85b9131e265c34a86ad0e0e264a752c0d5018614949c78588837b00240a8803d037a1d22751c06900ce34b424e8d329d17129c9dc4deb807a344e0338c8a91f301a403383fb9a5a0dde2508d38837b01a40338377037a34e21bbc06709424eec68741bd80ce06f41b88d1b07ce3a9a0dec5b90e8a019c68d8d6b0cee0dcc9db88f9122e09444c4414b807a0544036806b00ce35c46b784a11af100f6036806b037a0fec25d8ffd07f600f425d81bd038a0024036814b1a2637ac310863b0c823a2c0ed8ea51d5a1d247518ea706ee435a753c023002e0502751c06900da3c3c0748ea29d4b03a431d862100da01a401180171d8a3cbc3a4837302823a8e0ce82e49d1701b47d64deb82960fec25d81bd00da37ac762889d1f5937ae0a583fb097606f40a881c5001201b49cf806d1d8a182403680690046005c79781670b3a168c3a483730282228c0dc85ec9a270fec25d84b5037a01b48414d09870a2132172c16704af45ac038414b87f612ec0de93a104ae052c11b823300da005c01290111fb20b941ba86cf04ed095e0368ec482970fec01e84bb096a06f40e28009093601b4034805d0046005c797908303ca4dc44c086211f5a03a40b3887f00e21d9c3b5875b0f6e08540ce814106c20dd41d988a11fb2224c0a5825708a21d324c0c64126e10fee0de815100da0fec433d03920c90fee0368151037a40bc0e28eb900d23c7c24d83fb26e2219c0b3889d1f3d219e036906b0046005c43388bb077e05042d1895f87ce1d221fdc06d02a206f40e280691e3e19047cf816707f6219c2ed88ba90cf1a9435686ab116622dc45688138daa4c521fdc151037a01b483541bd895e12a4251815120de07140de8641102612bc25181510c4e059c7d141bd90260fec25784a90946054424d806910ce3aec0de824d82ce3c9a0dec95f037a3e847e981bf049a0dd49b2495fa6e23e8c44ec24d26f9219e036939e902700240a884a3095e189c39fc5b91141189e0348f2687f712bc25484a3001205440e2849b01aa030c034906f1e4e161c2dc86411f46059c4504151838a002424d80d5018601a439f83fb02a2169431384a9095e39ec76585b90b0e190445081671d41189e033849b004e005c2d285a108ee0354061806b00d234146848f3d1a3616e468a867f1da2161c2ed898f0e9214f69a3864d07c21cac338826d078505460e285a50a0200241fd853f09360714035805d10ce14f42ff889d0b72204c2578ecb1d4a3b4428985210c823b1c6f58ea10e92022407081670c4e054474583c71d6d204e280853f00d6019c02e88131a292276033806910c114f603383fb001201a429e85b910c334142578e7a8a7b219c00483fb09362274257889d0a0214fc06a80c300d601a47658ea51cf63b4428e85130a4216347638deb011210e401b80e12336121c29e8860913b019c280853f00d601a402e8d151a0a204e68485131a2610e44098d1a90cf0fec03384a9094e346a1fdc06d00ce0fec4338ebf1d9e3442433c5a503890fee0e280090936219c2d2863b00da019c76887490c82030c03480171a2239c474b816707f64b5c6f2889d07ce222404c83e511192536068802307ce066a1fdc06700da34440348e7103ca140428985210aee3af46f280890a76189c742806700da344407480691ce201ac75180d3018601741f083e5078e)) (q (ReplayFast.packedGroup 6 0x203424d81bb03ab035406189810c82053e9d8858680e3019c038814f03773dcc6cb414f80ce01c40bf8ec30012019c03480711a5204340358d6d02fe126c06a80c3045e1404289851d1b2a14e421c81bb0b1a1e543c69217029e363c0ee8d3d078e4e6a0a7c07100ce0174004806b1ada01a4694849b00ee33d4117850102fe144c6ca8539087205346a681bb021a485c0a78d8f0b72366c86485911eba0f1c821414d807e020c08681d7038a038c3ba87710f1e1d4440d827b029906ee0dd807102fe019c0ea422f80e205fc24d80d50186019c2c381bb03ab190431c8d991b3616cc45041bb80ce01a40388d2902fe35349d388a11b3216e431a8d9a80ef3b4406a80c3002e14842c392d7252101c60bf849b01aa030c03684a9095e01c407080e9273e4e8c8228e471f321484320858680e3002401c807102fe12bc254849b01aa030c036876510124e7c9d1904500ee19042c385010a2640fc29c938880ef1d943c58767001200e40bf84ad024e01ac034805d10fe075403b8f951e263f9443b885b03ae043481e8539087206ea0eac00900d221fc3b2878b0ece05fc254803900d601747c98f111fc6216c0eb810d029e11ec23e81bb83aa1d3203bc00900d2126c3b3877302fe12a401c84ad01aa030c76881bb0b0e22a428085210a6208bc304807721e23fca298cee3038a37d20ddc76b0f6e002403486210c7618d43a4822f1dc63c540ed8215034a067c6fa81bb1da908be004887f0eca1e2c0bf810d045e3e5c173c1e50b72053a117c009021a1d943c58767007205fc035805d10a6216c0eb847b0b7211f43a68fe703ab09ec40d417f80da32240ea939f05ce3224004806900da0754787816302fe00e424d80d5018640ec26090351da219042c385010a3a148472080e100e21d9c3b9809d033a48c411742e7991201b49d181d582fe3224004806d0a6207547eb81d50f8e05fc0048c890f1201b424d80d50186005c1738ea90b76161c96b90ba8f131e7c086816301d6049c24d80d501a2030c036806b00ba3aa443388770f12130c7fe907d06021f243b287670f161dcc90b9055084247e4418908a8f13058c07580d501a2030c036806b00ba3fe43c4907906021f2421087650ece1dcc8fc8831210921de93b90b490cf39642618e5690630794965479f80da01a483841d589360024644817f0f4614c406880c300da01ac0ea8163021a21fc4188421275e089431b819d10ce13047fb901f21021f240f287650f3e060445181911ec5219e0b1806d00d601747fe90832046422c18080ed0f920794903483183aa01b403588311ffa420c8119055060203b46c0483180da01ac2608ff7203e413c18080eb1b010756036806903a91f1e0bf8c8900da126c4de87a30f311f0e19484168f47035406880c31302190411385870c0e4df23c4c0eb00da01ac0348f2b1ff241441808d808a6314c4215849b00da16ec4c087890f33219c25a84bb21051e2606980c3004e005c9c5834d0dbe1b7423b45bb893601b46e18ea88a6301b4093849b01aa030c01380170b7614c475489bd0b0e11dc31f85ab0e3e1e1e14f86708a6310ac9d7863d0a6116ee21585270a6310ac06880c312be0892293c0d10186181c29342e79d5214844de42e583c64eca0bfc17f00da33020eacf2909823cba0bfc1d50a463224260817f001203a401c82e505cd148e31085ba85cf01b40348f2e8427075c10941d582fe148c644800900d201b4794810d02da03a43c3417f8a463224004816d01d2030c036806b00d2005c0ce81a5033e05fc7fb8f291caa3d8c0eb80b1059207548b082df1faa40348c48233060e20c20eac06900da3ca40358ff7203e0b9c3e491950eca413c3e383d3254e40320bfc009033a322426081d5034a01b40bf8e5885df17e4295417f82fe030c00b80b301621b7c06880232212066a173c06d06020c2c183901907a640120eac19f00da3d9a0bfc5231912002403680c300d601a400b878902fe06740cf81d5096a13043cc8e071ea23d7c05980b10a320b9c1778f611ea63d3c04485311db20c1c43b41d580da39540dd8f6282ff148c0bf862119120024074803900da01a40ea8f2905cb075c17241d5991200240b6817f0f121884074803900da01a4260879900e21dac3db821503ae075476c479980da06ec72c4789991200240b681a526b518ce2dd88d682ff148c3198c89001205b4074803900da01a403887650f3e05fc7948f63033e47ea0bfcc89001205b4074803900e21d943cf806d00d216ec3c4817f1db11e26074803900da075c172819f197118ce644806d037618cc72a84c11cb118ce00481a5037618cc0eb8c8902da03a401c806d00d61e242dd8ff7079a0f1c806904f060e46523c4c1d701d20b92319c00900da01a47948df90b7618ca0ddc0c3002e06ec3c44633834a0f9c46b452380da01a429181d703aa076476c8f19078e148c0eb806900da076c7968c89001205b4093849b0f3242e431987a31d4a0744444479980d201b40b680e90072126c06a80c30b0e140479784bb1e3e01c429087671bf21dcc0e245239912002401c849b01aa0344061806d00461e642c393710a021f0c29187490c0e17e428e819b1c0e221425d889d0eea071472c489d82da03a401c9190910b01b40348e4d1e3e3d7c8d281c48a470354061849b26e2) (q (ReplayFast.packedGroup 6 0x1e4e36787930da225e23c9c7b30da61e4a3d9c087010609443d1c2d70f3f1f4c3cad10106c51e4e36888f68f1b0d5c1d347758bb21dd23c5c72722391e2638d873a8eeb1644947477187c60f5a3b5c4bf097212b47ff8ff50c323ff23b4c7210d2d1d3632786cf0ce11d2e95586c48e7f1c1495687368d3303ac002463f8e460eaa31dc35107c60f62319c0fb016d0016002874a8c4f17f42d5460f8e5612522ddc6a90d461ab4639453d89521e62293c52721d114c62938dcf1096374a293d00f1d51148e34d86a90d4e301a28ecc0117fe2ff223ec0f5243511ee2c885ec87f71c9421f83778cb200d2173c40d07c20f7213dc54f0bce186a12bc6d10cb613d4361421583ee10320dac239052105fe16082f482a70b7c0a6c0530161038e34e8077a4e61cca013c6810ed10026034817f004e002403b84ad095e3cfa03bc06900ce34d4038c4ab1a7100260348067004e05fc24d800900e2347c3d181b480e3126c257806901c61e8c7784009829a054c034802702fe126c00484a3095212bc03880771e764dc43a4407780d201dc28e8f2680ef01a479d4071893612bc254806901aa030c2c38f3a801307fc0a68153004e05fc004812709360354061806900ce01dc67581a5042a161c0388d330c6616840e842158012009c034806700ee33ac0d281ff029a054c0bf8127093608543198d3326e21d2428e83fa842b181c0e8407780ce009c034817f036a019c034849b00ee0fea0a6c02702fe01a4033814d09460dda0a6c15326e601a4033802702fe002424d80d50186085468f8d2d04ae34cc2c380770a02144c6758d31007e053212bc02726cd085603484a9095e3cec257806909361e8c3138ef1093601a403b80d50186161c28084af007203a40b688111c01054e013817f0012054c10a84af0c6a1904034825704f6076c7a1427b80d23bc212bc4af0c8201a477884af0946126c03482571e4e01a403b8e0084af05b407480390c42069412b421580ce009c0348c8482a701a4033802702a606d69b38d3282a705fc01380e380d212a42578f3a80e301a475184a309523c8a013c17f00e2128c25484af004e41bc071849b0f460024038816302fe038c24d81b502a506ee30185ae836b0024038816302fe12bc2518039004e038c086849b0c4218d47d180e9037606d2038c02701c600240bf807102c20852117c1b30165085624d80671d4e15643d1847b09423542038c0e302fe126c038815384f61782038c02701c605fc0338ea7114218d42dc8db10942375a013c2150936038c038817f0012049c06a80c300d6019c11788bd02c611ec173802702a635246ab867f13b64ae423785870c6a263c2dc936882a7168424d806b00ce1e8c6b9867f13b61ab44ec938b26fa18dc4c785b91b99009e0b1849b05ce11ec033802727163b446ab85e10c6e36146e6402782c6126c17385a1004e005c3a481530a7a11da0a9c49b02c616843a482e7021a049c036806b23c219e406880c30e5617849c28153084e08949aa83c282a701ac0338d491aae353c289863503c60e146aa815326d10b9e39c849b00d6019c2d085db0ff616e4173898908f61aa44c9938b26fa0ee43a48d49126a4e141c28d4e88f7019c6e787a31ab90b9e06a80c300d6019c23793470b0e263c6e7867f1ae5053e0a7887284f71cfc3fd422f8012058445e422b8d9e11da10ac17f094e12a468941e58dd21a520eac5e70335071631d8748836b075c08681b50f1e1ed410a81a51ca106ee0748077225e06d61739074829b071429c84390ee2202427540e382fe1ecc071817f095e128c256907302fe053400480e302c606ec39f81b5093612b425780771da242e47dd812702c6075493b894c83ab049c0e38889034a067c70541bb8012053431c862102fe038c0b1810d037606d60bf84af095a42620a6c00901c6058c0bf873f029a038c00481630ff622ea0a6c17f029a1e4c73480e2829b126c06a80c30d32161c280817f01c612b40048163095e12a4093806b00ba1cdc4398843136e400c43b80772126397c29c8439029a18c20a7c8430c61038e00480e302ca4e4c0bf40e382fe053c071847d1141038e0a780670012049c0da8d5900d635d4038817f09360354061805d01c60e146d181d51ba612846d7887700ee371467f8439029a069428088890b0e487c1e381c683ab019c6ac8dcb0a4622a40dec5fd0c95038e43f81d700ce043424d805d112606f48a180f101c6372c0ea8cfe837b01ac0338d7506020c346c58dd50d321c2c6e988b707721ab445d41b582fe1ecc0a7807102fe002424d81bd03ca109c0da41e582fe03440618009029e06f4115849b01aa161c293937112bd0776421880483ab01dc9df41bd821a019c31086391ba206ee0f2853f0b72183c173414f80ce01c40bf8009024e126c06880c302c235640a78daf093a372c0de81bb045906f60938427036a06ee31f85b0836b035406880c30b0e4dc48588226829f05fc24d8009024e01c403381611ab21ecc03380d1018621dc768814f0bfa18e485d8dd10c4616e411281b51039053e76880d50186053a038c00900ce01c40dd81bd02c605946cc41bd837605fc03480671a5212b478941bb8012049c038880d00ce05fc24d8069037634a425184a91e1a07547df41bb801201c40b181bd00ce01c40048163024e) (ReplayFast.packedGroup 6 0x83c20b50f1a1e21cd297cc1cb039e03dc05a52e9809a0aaa950c64d25414b86137867689df15242778528a5bf022c04880c1019e4b7a96bc00911310086046802125554b5692f83d6a59709746564b6582b20e925a8c55f0ac22d4250cc54f0c39285e50b8a190b9e2d92964c42f053e10c250bc5d50b8e285a95cc3e724660f64956c1ed03954aae1ec83db011e497a954ca110b922c6a953c08d011e0f6a519c5d50b8e1744519529d8182032c116848497db4a742e785d717d94a7651a85cb1495497e1ae835f0069491e046808b039d48ce0e581cf01ee08b2914c44d0069486e1eb86bd0e49481e14a873ca3f3177494a51f58e36166c39d51af90e2157435692e8a35721d485251a787fe0d5c99151a58d2e1a4c8cfc5550921467636d846f26291fae3f58362a3371ab439f450d813214328cac0991929464601a835d07f546262e192faa303013c058517588de1b6c337516b841218aa8a3c6d92495450e2f085a8a2831cac32c8724a25f013c07c80b0a24b083c87451178dae180c9184cf5841233d2832c4bd096e12ac83251158e420f5a884c52f0eb21382874d1750e6942ae8558730a1a3049c0d650c98bee16442d49277216310f402b8476a11b026491250898ca6097433850818ca609843385075a1a61a52838c2870cb2092242dc44f10b5414e1ab840907ad410e2fb8591207f016481cc0550b5d407e36a870ea0330d5c3948724a0231b5c97f475d8eba1cca807c40d07ad1e36146878c9ff72bd458e8149142537ae2ff8dea9ff315f438a4ff784a245c27fac34b0e2d3fce1fa91149fcf0d242164fe3a3021c5a7ebc3571fab1cac1d54fd38bd21c927e4c0d704493f161288fbfa7061cd27d0c34b01b93dce2bb86469ecf0d2c8cf4f618412081450c4f5f8aea1c3a7aac5770e1d3d4e128930d0ccd3d4628793130ccd3d3e2ef873a9e9b014405c4f4b84a20d8a7a1c44926553cf634a82930e293c8e39e82990e213c7e2be870e9e33026416b4ed58dc21a52768c3e106ae0ffc1ec478d8e561e32767c05101653b3698f88509d930cfc17a4ec78a8a190a761c24b06c511f6158847d05f933362a28ccc9d7b16640cc85ec9d77024c17e4eb98d3a1cca5fec43d17f93ade1ab840b07ad3ad61eb81f303353aa611286469d4f08241028a5a99730fac65c4ea5812242842d485ab087a04d401a4ea3a5f20d9a554c6a70d562aa24ddc9bb15352fd67518bf50bae296a751c5d10baa28da745c0d9081939a604885a90b5610f48d54e51876a0e92726c11502813926004897092d700244b54e23981a31fc34f8c7883bb077420b4e0ba2fe1cd26f5c5770c85373619f82fc9b871a9c3994d73851a1a52650c1890399112e2258d72848f091c6504db58d421cc26cac6ad0e61361e0f8811b03353616082858c9b034e0c39b4d73887a19ba6b7c6a70e05355643587329a7b08240d742db855e0b6c15645318e4e1a42293c5270a61344e1b2929d082d343e41481ae99eb105c8bb8732999b15443894cbb86820bf22c7c58f0e6d32e619d82fc996f15dc38b4ca1847619c2644c209249131ce2398c0784e619d2602c1e901b930063528c6297ff288423f8a2897fb09a433a49f1801224524e6c2690ce126f643587309377081c51349b7801223324d9c2090351269e10789f0930308245f1496d867a0bf24b4c69b1e01158e076856292cb1754923495f8226469a3b5c4c30ed501ce0768072929b152496a479186161e4229ec5590a7905fe369817e923f12bc74548f9936e26f247ac1e1030923862fc931691af1a7460242b586120ad23e2c0ef0f8922a62fe92f4910b17ec44247b58bee1ed213dc1f504f507560fa81d482a703e40a9487f8c0e4e42433c1eb02b120b607592c8901307ec8d7480581f64b5a3ebc1ef23391e4e36a92328ee30d443b846258d9e497a2f2c1f50bc908f60448083047a328411e86cd10121b3c4e4892b0f26022404386d3120a094428080850c4a3d547e28051017206444d34625847a1b3440486cf139224ac04486d3120a09441638805199908f604180870d72325c35c86cd10121b3c4e4892b0f26020c04480870da6241412882d70fae20b4287845512d21d140428625134e179c7a6823d100b014413b46258112020c3c98087120a0b5c3eb882d0a1a15643d7850110ce2014312887f134d18960428083010e238405c81ab00a218947e4489d8d020012442c1910bdd21fe3a28743032221de2f6872307b9219e3a187fa9097155c417c31d01b920a68818364903b157c3144809925620243c9884b0da61b3c3a180850112020c41481f50bca20bc287844f103a1f5c3d788e9035a216e09385ae909720a40c889b290530214044808719761ae465b480992561e4c3a180890106212c414850d0ab22024321484b8d9e1b4c3c98805245220be41787d9103920c635c83dc905320bc3ec86d30d9e20760418087121e2754408c25105ad20262e187930112020c2ec85db0d9e20243698811103a157422a850d10522114331481d902225b447a82512159204635486a712d92026044808312ca27342ae86ad0a1a1cdc4368828900b1e4c3a180890106021c36986cf11fe26e412882d70fa61f5c880882d0a1e113c40285af024e0da2402c59113391fee2ec86428f9321b439947c784424c723dac19108f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c304881b137e083c104925b1111206e4738929102e26fc39a8875100e105420b830303ce1c6c304886b0f52220443988430012019c02e86310a6a03cc40d87651f7e4bec0228075275e321a440d2271101366e78a93751b3544961f383d880231504119801091cf205c4df8951224a22f240bc9b1137e47e440b85c71335205e06a80d10c3a239c4df91f90e36266c45e90a510e6210c88c88169dab01ac0368ed4a8b313dc7ae4881a4b62202a2bc0e31311239e473899aa8ab1754a2048e7a3f226fc2e389b10c1224a438d925b11ce4bec09688bca8a3171c39a88730ec251440968816a8a305d41038817a4b6239a00ac817002925064a0855f1261278ea2889e289bf113c2ac84dea8a7128c83751f9801227a48fc8970a1fb181487e54518abe25eaa27c46b2001513635387c91add512e0b181611ab9500639087190755000e2dc8002a79f1b641a18710a78b1c942ce837ea69701b403580690e56506c39083aea45f0f9491752858e564d2a932c06d00d61a5291ad21d0582445290ec6d3246944fe9188808a0ef182483b50078d9a401a86cc3e9278942062fd93ce8f77180c3dd427587e209d2639c6df18e52ff636d926482ff0f940bf48e18da22382433c5fb17f9214e36e90808e9f0f8ca0043418bee4a1213fc11310cd01ce180827e804f02143a740118d0244fc013400382ce01cc25490d910a60044001921c86670d0419980dca89309a46565447809201fa949c5d90c89217e1f792928f931f2442f544587de1d22a21c10522dd510609692faa87f0c5c9614eb19d6236640b18f129977029465d543d81160244296543b811a02442f853c191f24f02842d099210a12bc6e8543987520a541d7543787261c92a12c29f284950d61528526a8671c6c38e8124a5c31b5423992e080430f9c046808f019603348f88020a8631934395828d234903d607a80b4a85f1944231866ea5cf0384973542d87da4f92a15c0c127e550a60b681611a4d509e36a847525c125864b085d10baa226a4b0c8ab0bae2582329c65304ba0a141ac8248a84b0e94149867128471c8438c83a892b3173c2eb8958a843032c30e541f8d161c92a0ec3ed0442487aa0dc72b0d2d506636a83e72826193c337867104de0974302846324624a7472493f9a4be18149fc8034a82f00d40c692aaa82b172c62452a987321c92593d2a9164d4dde9b68d4d26ee3432a09c3e727c950465c186a516b1503e23f8c4ea81b11bc297540b88c6164c2d750078dd21b127e7c08d011e0f727e3c6d50ce139de0488e769c6f07ec1ec4e1f9c3e401c71e82cf1f9d387e70f82cb05a238da70fce1f059a3f1a5fec18f17f9502630e85eea80f0c4418b86c4a6e303149b841f183e20562a02c0590cdd500e36a8e80a8030d441bd4e77887a00d268bd3fd1d3a345c0b38e76a7ff0d0c17e53fd9ab234d40b68eec9ab305840b18d58a0ef14ec83b4449889213fa909c3ab24260e9a9d8c0c5276121367dd8dd3204e3cfc4269002a7f7061c0e581eb024913ce27985288317062c2f653f9826a063495c53f38e2e4fcc3884bed8e564fc43924a3394662fb284bc3ab2117047c3924faba1163eac84b53f7894e13046c941338ce21c84328865306fe04cc01a53f586a60d5401a53f186b24fc28c7c053231d4fce2a58586a7e30d6c01a53df841e4fc2919d3df24654fc62ad8630a7df4c441bf835300694fb630290a1006a04d42d553eba05640542088f94a7d31cb439253e7981a156c61753e58c021d2208bc11702321c929f1c0c901b208b29f0c35b074d4f7e0f781caa7bb193c4e6c6d313992ff62cc85ec90ef0fcc32786d305821b149ee8bfd032217ec43b83db064607ec8f84bfda7be2ff25abcb5f0ab62d5a9efc6d305820fcc057826905f54f7636993dd17fa1b4c30390e297fb0b0432786d30d921b142a88bfd09fd47be20091eea7bb17ec87153db83120f6a9ecc6d30c02438a9ebc3f3014a0d0417c53d596d62d642e68a1aa7a730dc5f985cd14b14c6612893189607154c2724a05940a2c0c2eb8a06940b172c2e78a04a5e7094497953d18312187a169c2510f2a1f4c1694b7f8d3a1a9c5bf48f3801223ca9e7c1910be14f3606380c508190a9e12582a6a79710ec24a53c9855e012c1544c7d8d3e31f29e3c57d09c94f161dd9256a77f052478953bd862a10329ddcfc516654ee69c98378a76f0fd492453b5889e038a9d9c7271e9d4ec6064861e8af315e42b480dca75718142d54c398b9e30e29d4c5c70baa29329d3c14919614c6e424931aa7471c7c2c991a486ef195c1bb47bb8dae11943dd531d8cb24c729d0c19107b14e7e2e78a62a73b117c2d7539b876a3f9a9c9c25b04d600d29c8c72b051a195c2458696a71f1034191831f0d294e361a585810e2945de20a917721494e26128896890332064427538780aa47329c2d33b05554e0e36b87488fb31f64428485da53221722e0c1490b81219643287048f2f1fa43cb537d89121132975c60503224baa9b9d20d09314dc606c8586a6cf047c0ad483d907a18a29b2c105045a4d6e06c858a84eb04e413a837ea6ab0f0492b5347a5f24d0602981cea67f1c7439e528787ba4a1c1ec533d86521c0a998c31107ad4cae064861ca647157c878531f8ab21824314531d850e1a5a98bc6d519594c4e36a8676a5ff) (ReplayFast.packedGroup 6 0x2348bc4661811e02341c7c3e107b50bce047808d07c649d2108ccf11ac20b446be4027804e08446c982f30e8647aa179c2f3071e50ec283c0cf0196187a1c7c0cd0196023c046871b0e3e1c8c34b838f011a023c1ef438f871e0b9a179c08d01222642108c7270e7a1c9c0478d7f01160efc2838299052a08446c482f31aca0b2c44745078cf202340478d7f003200ac6b8869721fe1c843df915f0a0e359487282768a0f023c6bf808b259a33e2108c0cb00520ee40af8d2f011e35fc0458299052a36241798d65059623ec4784027819a032c060802d0052006401588b513da24fc2838661113e1a7c1e083b902be0a446978d710cfa370401382111aa608b473f89dd08ed08460b081691a2216946dd4027811e35fc11b8307019600a40af8d2f011a34fc0458cf9012236dc060889b0f22225c4ee8d9f045a22ac4048d531b7a08440d0853b004d227e4bb893e8cc324fc0658029126624fc06580290d360ee40af88b9128634bc0a489948a0f022c67c80911b6e0064047802b1b52141c44f89770cc235941df829f04ee4cbc90c4977819600a4499c3b91162057c4c694cf1275227e06580290772057c44f893312ee533e0a48d2e93bb00b400c857d1cfe1394a5084e0932317bc4d6493fa60e1cf245ac9dd019600a49bd893f116a057c69781491321052e301846f02962ff218ac3e505be0c541ee81f301b953361f294cb057a4b52a65c03503324aaaa64c64f00620b041af921d22b243942a8819909fd301e36e8475180d531e16083e502fe0bec059c0f9016553161f7826505e904ae09583648fb30b643ec866696ff03f40254b7996fe2ddc3508b78a9870884322529b85824a6a780c2511e013b6e2908edaa9831a845334ad795ae1a6c56d543fa87e1c3a1d6c30b070a0eb414154bf8e560ebaa5ec6550d8952ee30191be9fd33fa478b8385205946660f49198a4370f542f2921aa97307c41d754b787e6484284bc3a7075607dc84b8158a96b170c85651d1803a4742a59c55d20dd52c602780b8a95f092c85754ad8e6652ae43587e929530d8c125874ca94f03f411354a58bc24252a51c60308de16a2a1fc557287d221627b88849c6f07d471b54a18bb211da030c05f00c1527e07580ef01e6355a030c06100ca34baa4ec0ed01d23e0aa4dc7430e8a0732a4cc59128b1525e3538acca65f1d0c3a382f881eb18149974047808e03d2a46c05124f9512602b85a89fa73f4c1ee50078dba51220eac6d305820f6c1eb87210242075436449098caa401a3f0d48d0fc22422a4ac6db0ced524e08a81190bd9524630285aea4170ecc905517d8aee45f2a47c6e90f0152360d28908a9170c0433f800ca28b19fc1859144913b150444e548981c201d274ec547092d3a2630185b09bd311543314de58c8604143224925924a37924e7cde91d12068474e49259d2e068474249099c1e067c70247e183463d223e4c7c90e091ede4e7890904a2249210bc2170f6e1f829bcd37902e6059c7894d679ace05cc0b38f089acf522469349299ace05cc494548982d2362a6b3cd6702d23482a43c02f028152160168476a907045c0a0548187da0732765cecb09523b1273dc1671cf551fe2fe863503f216ac2ca815880e301c4697547d898612b4797547b888211daa3cc477006205026a1cd43095a12ac6a34d439a8612bc7b654778e92147c3869475820e1622a39c67f0009476626591d8a8e310e429c8482a8df031406c8588a8db02645085429960e02645f54ac580362b12115c03100361b441154e6d83f20572685ce6d2852342aa35c059006a118ca2e4e03810e021470154699ff602645cd8a490292304a562c03108ed0bfe04382ff0596448a553c04d216e01fc26c864a953b2b144fd820f15392a6655386a915a907c608d81f090f705740ad80c5003601fa40ac54d08861262006c81509060034009887a94432884107820913ed288651082071531519ea338bd9145e081c5515467a8ce2b2c1028a62a8cf083c1048a008a6f150c29b8628a8cb1b549364e9f8d9e3a7a031c06100c60e320e4c6d90391518e3a287169d8f184476385ea865b03ac1968074a8c3092c7df545f864206d2a2ec05904ed516e366926ca8a30f8c1bf53af8bfa15f43fd53758c1217aa9b4c6a721591eb609e87aca6c304f493b534f8caa1a4a997d0a10b5147e62c684f10a59333666686eb0d85464e1f49192a34f13f42f543b1876244428c9c3b12415440e02c8e768d330c0434c4fe58da24cba77cc05f2325107620e87489cdb05b40b38e6c9d3f193c362447b8bee11ea153c325054d26c623292d89253059c77c48e79fca0e14815481b8c1218aa40bc9291036239c4cd88171d3e26c42e189bf0e6a21d4403806b00d2251c45e83b512a221f41fa934e9363239c4cd88bd137e0354068861d13613a7e4df80d501a2187474f88bd136305244d8859128a13a7e2e18e9f01a201ac01191a7128d3a7e97d812726c222f273cc6552439321e0349369190e3a7c0b38e78990f058c0b68eee91cf206c4f488898bba392240dc81b24ee26c240dc0d501a21874011801702821ed44d841a9a20606a240bc9bf102e22f42e4899a902f266c40d881713d122062dc8cb0902f205c4a88729137e251c06880c300d208b445e820f02923b8c39c8eec9037205c4a889b111ce)) (q (ReplayFast.packedGroup 6 0x1872022c045210604346df80ed0d9a1c5c0e981f903f607bc79790551f5a059c81d829921d9043602286cd0e2e0a9481d40458d9a1c5c0868044826312cc83f410d81fe01fc152804d205e12cc81a4045800a149c0868db9096636a402285db0c29011636687170e1e3f8c3758e492586354c11b81311ae20a4c6b285a50c3a34440e981f903ea01146978d3f022205840cf8151030108de36687171c92184c11b41318d9a1c5c3878fe30dd639249618d530b4204c40fa82378696433a098cd3f02621afc6bf82370b4a187468881fb021e067c3d28d9e826347d42f8410d8d9a1e6408685a10e91043672486cd0e1e1bac7f18717000a4b0c2608fa70f321d1c2ed85a50b36187430a8ebf03f207ec0fa816d00723ca482785f11ec6043435f819f201a04c415b8784911f09743a64861827a2182445c28d055d21861f88605248d20e6048808f23bd207e2af86308f9f162c27347838122023c04683db07be1d1c39185f0800b398c1798004890b022c04792e4800b246c73188a7090a04b4002881f25f6398c3c18005114e17544cf85c30bfa49a44ac44858f0600143e784851116173c46847cf9cc61e0c045808d0f9e071c46a48218bb249a23e7c1270f9d207e002881f1042398c46a9441114d208e235928b1151207e002881f0d5a1a9c1b08029003220840a088231162173c4c648238b8620e42fe89610e8611ac06780c1005a208c2c593150932137241cc5c324d6256444d48238c0611bca1e48218f06121240fc005117220843c187cf0116023409381c7103d1f3e97d80048f071e0c731930b000a1f3c4d448218b9e265240fc8b9025a238a407c5fd0bb249aa3e7c6a713451e0e06580c10f0608b404785070e42242401f4783819603043c1822507ce023c04683db019603043c18225011e033404691f08f6f1b3417b4783a6160bcc0608029003200ac7a3822104ee05041a485070cc21c8c21082b100fe1da62ec8626800b00144f646b18dae3d7a2f9c0cf019602440469408800b0014067802d09320014067802d237a1242283c3e11f9d13b619f8710804f1b4c8f5400585e6009c00289ec890f00dc35894890ffa1dba241d1ed0d8d08d67c581671e15001611a800526f6120c06580cd01820894206801900520504065815f011a121c460816302da3b4a243c0910116020404684871bba3a1c7418e851cfa038401b830903b212bc29c8ef8800b0014241c483090b0f9c2424483846a120c983873a8907032c06085db04590e1e2578798800b08d406580c1044a001211ac0cd0196023c04683b7223a198438e82e6800b00640148141019e033406580c1000a454c731808b011a08d42ee83871116120c44d438782c605b42768ee8846b01bc460817127f9001600c80290282001446088eb0196022c014808d139e05ac0b98ddb1d260ee40af4005803200a40a080910116023400282351bce12bc1c385dd11350e1e28384af070e17744a54387819a022c01582051bbe3a4c07080370772436c33c867f05223a32002c01900520504463937b1116032c014808f011a057c465848706ca1f9c3f9800507ea0f7c1ed87230e8e50ec46a400580de02442f9876901d2059c1c38e731ce22184183853900091da6048808b1d2e377c9738e988be70e241c5867f1071141e0658029076e0f040af936c89db12bc4ae4487811e37847478e6b02ce222a241c4af04690e7e06780cb1cc6176c30b439b86ae3f3a1c8c67f1b810ad63908672846b381c4924211842208d467782cb19e508d616682cf1ac5009e9858026812b19343938697240e32b2013c027012a27b20d1c71d0ed1060e0a48e66812b4c1c39d80c10032177403f4027873e009c06680cb011e023401f872105ce0f7a01fc0cf019a024404792fc804f0334065808f011a00fc013871d0e560b9a013c03f019a032c047808d23c2009c34887210305009e15a91e10346141c04a803f004e033c06680cb01220064047802b23da1b4c11a839b07224e3a11ac0cd0196023c11a42b5807e0334065808f011a0ad439082e7073f4dec4f642b58346141c04a803f004e032c00c802b0d2e0ad41cd938f1e8e0e46179878b0f6e09dc4cc85b91ad10ad60478697007e03340658235811a060a0d1c03f019a032c048808f011a08d40d185f2846b00fc45a80cd01960244047808d0bea17c40d1c71b0e3e1c8c34b8183851a0b9a04ac1a3012a00fc065802902be0244046872b07220e7ca0d871f0be61cf44d64095804e34dc0488d310872023468e853f011633ac33c84ed03c214fc40f882122ba44f42438483266616cc2508d051a6a1694696403f804e0194048808b0102023c04689ed111e4b7445581a31dae00fc68e8ceb1a4a34dc698853f087213b4184882310421f043e7913d0f0623d40c18095001e0ad20d1ce630a0d00fe393888f260a4b744558679011600a4047808d11e234046a28d83061200fc407915f0f4208d48fd8d69033a068c8c68d18807f02446e384390a7202346a2808b1a02019406580c1005a006424384830b6e126c25090851b6211dc28090f90b4a3464330803f045a393c6ad48f18b72398c4c248ab8cf202446d088f11a5622ac6d248f18e4e43e445ac0cf284122ae2dc92d2911f1c9c1dc888e913f1cac447489787d648aa447c28d0d2e1c841d34791811e) (q (ReplayFast.packedGroup 6 0x1f1684791de842f085c3e24de78d521a9c6074de3868e10d26f0c13b0b4a48a26efc5cf12ad1f060b3816919fd084e0b382128e131c243a442e38c9e246c36d867711c2014417187c09b57119ca4a45059b5a14146d54ddd9bee3c826edc0930f4a3bd41688f049b9b48342484dc7818e3f226e0c0f7016d22c62a284fe890322c429984809b63073402781ca839f015402881ce9b4b1b4c8714da187d61b649104d83822a066a6bfc11503d2066a6bed33f06f51e5e09681750f2e0d926b4d20d092931f69bd8ba898ef1b2417d8551266d16ee36686d30699147628e85bb18ee1aac3528c7098ef16ec63e8c769acb157439f418b8c26062a6b1c6d1272931f632f85bb18f9358633486ab2155356e32e891a9a9b1b4c16083e505f5351e2af87009a8b180c9c14d418dae42a269fc6d904ce373269bc6cd291e242485e93429a631ba473c4d1d8dda47a2614c3ef27dd0ad615a8c289a3311c40dd46b18dd21ac268ac3f30395344e1f782652415340612590ac99e700c400f814099df02442a792c091af235c71f8e21059638e2675cadb025a2e12662c745085928662b990c493f73c4475781631b2d27761f0842e939f07a4a5349ad8e8e10ba0b8ceb1135a39bc0b88d28935b05ac0b28d0c93531c6c39183a893470fb492e499f868610b24ccc2091989265636c86df0b110c1e366862528f61b0a005c3070015229e9bc88a693230d5c4ac498d88ca3a224c2c3f1247525661f3895892ef400c1c28f3e92c318148a1495d8c0a16ac26a949092b3496c8408e37143119a63558668929707ec30e49438da60b04364493f91c2117c499c0350cba0b1c48d4925827e410c47a491b89ee47fa3e0c0b101f643da3d3c0352142117ca48477781f602c2055c605015611c429644eb87ce48420c0c3232589039e1f68430813b012490440078a6a039c28281810f4e44f43e0877709d6001c04e48d791ae40241678fd091af0b441668fca8a470c5c385834c87630fa41d8451d8a3a235c2918c0a81d31bdc2a886c8800703a400148fb8da21e0247ac35128a123c62898588916312a445a4833860214cc253867f116220cc8ae916d23cd23ae36982fc91c7041c47147798f420612000c0010ef102fe29d80bf227a23d2343c6870d1e1c92342c685283d0d6e1ad811f2551238e18b916e8503007c03f4013870a19fc25785b9228a004c14048d58e861c5a197c305065d23462fe85ae865f1bf419748cb8aaa1262463c72f0bc122e608e908a84fb10fc952400f801e09f245ac0ed00e922c607986ff0acd1dfe33f877e8017021c9e140018002002c896432b8656085e20881d9042d1f863f08de2915706d415848a79f2a226e6a6816b1dc51f2e0b5817102e6399215bc3e5056d1e963d282cf059637ca3d2cdef059a3bda0c5c5fb03151e6630385288c573e346c844258e4e0e7e374934e856f43940f983d6846f3bc47ce8f7c83af0cfc125817e833f186c2f980dc82a30404a23403b80761b340a881d7033d05462a4873b21f2054430a937103ea52620ebc03b03ae176c01d81d7260e392438c81dd2252184c31c85770e4e478c394871b0e8e1b342d490b50d861b2438592950e8e16a42d580570e820dcc11b94b705c21d34a3c423786320acc3a385a90b560dcc70a8127216e0aac12583e7046e2d641b487ed0f962aac583942905ad08de5d2823714364f545b58b4f151e05241028eec846f0da43f687cb046e0adc23f8a5927a6441a15bcad9165e3c64615423798262aec78c8b1c83bb1b34a0386ed0e21075e38d85490c2a18749b881f528b1067e3a492210bfa185201dc6cd033e1d24387803b0e761c7437581d70bea38dc30f41d78d9a067c01d873b0e3a1c3c3758e370c39067e72486cd0e1e1bac7f1871700761cec98392c30e521c7438d87470c9644fc30a861d03ea17c435f83de8077176c36685c300761c3c37587170c12187430a81fb03ea17dc2c892210be21afc5fd8a3b033e1cf438e83de833f0c942128bbd041e0774315410d825a344a01dc6cd0e2e0adc01d80ff008b013403f403b9c921b3438786eb1fc61c5c37491e3008a043415b839f258600ec0eb84af094e355c11b81f51a8216842d287491a2a05840cf918708fe0f9c4fd42378d9a1c3c37491e30e2e04341cf86eb1fc639247d0403b846e1b3438786e923c6011401d84af094e34ca01dc2370d9a1c3c37491e3008a00ec2548d38846f1b3438b870f0dd2478c086839f0dd63f8c72481f9046e03720ebce490d9a1c3c38b86e923c60114086839f007612a40eb8da7069643320ebc6cd0e1e1ba48f18045007612a438b81d7070a35e414c8d9c83af1b3438786e923c6011401d84a91b3a3924366870f0dd63f8c38b86e923c60114086839f258600ec2548d5d03ae03c4299834b0532433c6bc81f51a8e0c2c042886f08fe21e201dce490d9a1c3c3758fe30e2e1ba48f1810d073e4b0c6e78fb501d241143cc90cf219a07e40fa905d1e763dac0b387a5053e3f6c01d91388f4b1c5c1c282991ffd1e663668ff4846f4ec411b861c856f1b3438786e923c6011415b891f0f0a41bc2518dce8f0b12a424e8db2856f1b3438b870f0dd2478c02282a5056e411424e9032856f12842539030821b50d43a040459c921b3438786eb1fc61c5c0868527073e01147d041518bb6) (ReplayFast.packedGroup 6 0x1a84036806701c6137c3e4517780da019c9e34235846a22f244dc13d0e9d18fe16f834c854f18dc8c54235846a27a444d82a700d2019c31f88a71faf176440b463f854e034c06880c300d601a411685d90c7e0e0c20689b71b37239c78949b78b9e266a31fc94701a2030c03482a7045a17640ff806b074a18fc1fa928f1fae113c23589b70b9e515c4c749b7a492254244dc2a701a2030c0348067113608b411285d9027a05c244dc2a7046a254406a80d100d2019c453880d269a176409e89bf041e3b8c44d89970b7218746cd489b80d226fc1078ee300ce229c2e1934d00d635b494c925d0e6a21cc4218935119216e488c42a7846a2544035806900ce00244b59177089e0a9c930928d136e4b5c1028d6d1dc6226c935892f25330e14924526193e20a9c11a896b23134b5c930812700d2019c8c488a6854f45dc227823512d600244a880d1018607fc96b8225251a27c46ef82a6a51b04f41f8949124eb1c8c1bd526b80d601a492ed3b7074945de4a8823524ba49ac0ff896b25ae01a403583a507ea00248bb8956a4d74984034806725ae229c2d2862b80d2019c315526180d2019c935525d846a25ac4a8806900ce334c92e85c30b4a49840ff926ba6ee4b5a930c2a70e9e27c2153c73510d61fa4035806706c60a9c705525d8012255c497925d02924b5a92ec23512d601a478985cf25ad49662ef8816846b4a344a880d301a2030c035806900ce103472490c3137e251c45e822d041e35b411a83851dc548ee036806b24571c9c8f0522980d601b40f2521980da01ac95b47fb8bfa1fea90bc06b00d23fa2908c5d9137d482e2358f9ca4131a6c33152078bfa2082902c7231e6647ee16383dca123015c9a0507d8da61d223c2c59121450f561ea87248a7b14f46e79453210514f629e87851b7d067e2b5857b033d010e36d80429e6b18142d84dc98e321c6c2ee9258800741dc6e4909120fa3ec40018f34980b023460251f19c8e06947cc4131894204c27c3d073210e127484a4f5781e63d5a704c083011238227abc0f11f0138fe7c38e3f03423d5a8f6c3e507ad47a636c82f6a3cf17642fe85b09f8342842d74fb78e4a3cce2cc8597006937ee32a87249bef1c7c7db4ddd9bee37746fd85091e65286636f8a189efb3f047d686811ef9477e32581ef0c85468e2be84dca30f250c2a8921ca2fb175c2e58a4ea2f31b4c32e82bf0d893ef60b58fbca2df18d42c2516987ca0b048b442f185e2074202fc16300bd457e0cc915d8b320492425c08f109545460429150913b038444e5153818a03642c65145a1ee4c7c91b514387c20f5a8a0c6cd0e2144fe32d84fd0d9544ee6408c830d3631ea89cd25f250d44b69f8943689e7116c279510d820e1632883c7170a5603e40a6510585823a7a87fc7230b2616549c98984a1e71c743908692829b14ac0a6852889db1d142764de98d3e37a2876c5d9115216c42ca8140a01b16548064bfda9461c7c5fe47ff8ffe1052382c55f0e09439600c9484a1b742d436150cf8aa213fa682c1691a0943163a3854721e542b60148140a15719140f58de4a153147482441b9810a14ec0dc508b84b2099c01a4de59bca0894322507f95a21aa456d4fb7824a0dda675cceb14e13e26750944b1de11bee37d8f830dfa3eda37dc6ff0df63e22827c7ef0ec2210c0bd84c10c6140360568140a0132b142d74aa594be28ac10489fc930331ac4c08ada952f2a5c1078aa49fff0c6414883211d3d3b1e7638e829feb05f49304aa995522b3a441c6ad11053f4635586ad18a93a3e0828e8e856b09b415a4785894e1e120eac3e503a93f3e0f792049d8f17d47634ccd8d9a333265dc3ed1975148e08385229f97180c9ce4fc98dae45f21a1c0eb293907261a181c89f4300dca444021805a00827c5c6d91f150d162fb83449aff06c46bf4f9d8d9e47f27cac6cd291d380e0418e029db703ec76d413387e204ca7c6c3e7282d027e072809e9d4b1814752495f8036257a6acc1651ab1008600c802089e717e42794f8b87d64ffa277c5f909dd20be1ac9140888b10ec22285ae8aab1b0c3648555105d22ae1f092aa845f22ac15740f781ee08ba7bac05522191e3e0a080570681003e3c7916d001e485a7b9c055006a050413b846301e93dae029843d0a3211da478c54511e13d8e20d87488c7f1c6c31f4f5f8bfa176c3214d698e321c846b4485b827604d41bb4703887644ea371c73710d6212497d885b0cc50c9e19386e30e053d1e3018e969e4318243da4f198db252da785c3ed068e087421a4cad8e4e32b414a93449e0b160477dc4e7239613924c8c59113213be61f692209def07bc8d84ef58bb60564089811f0c4d3bb630083ed2346268a76bd2af0e653b4e30091049d631c9c3268cad240e469274cc60129853a5e36f924a9d1f152c0c04e898b9e4efa743c3251c153a162ff8f72842f03bc10b499f87d6267a741cde50b12190a6c7ce6506320f5a11ac2351b1d017e041805f01c24eb273ec3e726a135f63a383bf1af939ce327941908cf119c8004e718d921b0c18ec31d0ded376ea1f87168f4b376c3d28df09cdf05241c64e6b82921e5a733c2c7049135b67ba8efb02ce35b2732c31f0521393e2ed87409c730a4c38847ff8ffe0e22710c6cf0ced381e12892989be7246c38f94589bdf303c5fd85c717e1)))) (q (q (ReplayFast.packedGroup 6 0x26fc11388a71ada4d342d282b50c5610dc41a82071dc6383c0bd8631029200dc24048358c2e00041a4832511be23646b786e10d02499446e47a5800201a403381710856345a3b9c27705591d96136800106921dcc3b2879d93861dce34e86a713b11d96000834904da271a34cd4610559185e30b881700da019c34c806b05561d94271846b004a185ca2e80010edf17f46d247658c2e3f5c34cc61700d6019c155824b12d627c42b38fbe8c7f1fa4978462f84964e0230bc00100d6019c1dd82ae8acf159c2eb85cb1141159e6ef88988ac70fb48ab45018a06142472d432792e20dfa16cc13d130a1c8ca4842838292377211ac8bb1dae22da116c14503ce4b8a105c6d30d89051e0a3837e8403203c45641bf81320b620b2c7cb1a0a05920bbc8450f55051e391862681db04f4a4840bd8bee49c205dcd4b1dc205ac7c2409b8422387c0b587a480eb43e42ed871b0c4d00064868075027a000203ac1bf00bb3f5c7244001921a0f9c4438001116624f41a8893906fd000672481bf0bb20002005c3e726fd000602e8951137e083c06880c3045a00044868e4901aa205c005895d013602ec2c8807480bb25444df820f01a2030c1168001127a24340df85c3102e002c04d924d10e6210c05d85b900ba18ba05dc06d00ce4e646a9405d927a26fc4a8820f102e2434005809b249a21d44038001028e0344061822d00ba00240338533082e527ca45944b1d41026e02e8001127a06fc2e1823512a20ecc94c893480eb185c2dc8c8680bb0004486895101a2030c0358067013626fc116820f1a92058c746800b827a205a000c06b00d2000472481bf01a2030c0058edf0bb208b2005c9511c9203b40df400192a239240df80ed000202ec05e800b110e017449e872f121a06fc2e18235001205dc439876102ea00e403a8765226e0a0c1c183c325c60fc41a883f5274226920bbc93d248206fa000c00b00ba24f400480d1018601b40348001013626fc1168ee90d3242cc8bf8950813739242ec81be8003254449e81bf0b860024105820101360002005c05d127a221c0df85c300da01a40338d2f064e263c39a887510d21e7441b81770b7a049c29f800a864f24f40df85c302f21e7497b400b80d2019c0368d2f00ba2434004895101a6030c0ff820f041608044df800d001618041858301061a34946958d271a760f14384863f243d01760df8e4912a20174076c20f2421026e39a8875100e0c2c180841280bb24f40df85c312a21cd443a880710e61d84438875f121a067400480d1018601b4034805d002e05d40bc8039128e3ba411691670c6e18847948f2d01da14d445a85630eca1d9c3b785010ee620d42b386a10f86026c1938df922a203dc76c49478cfe06fc72480d1018601a42ec822d1de124f67248887037e08d44a880d1018601b40358069127a251c45d85d91fae26fc11689970766083c9ac8944928f39240df8947046924f64a389da9273092c13691711159243606880c3044a392444381bf0b8608d4004895100da01ac03480670bba17647eb89bf0766243449e88b3131e276c0a4820f1dbe347c7748e0b21d2182c34c490d837e39242ec89bf1fae177406880c3044a08d4036806b00d20ecc48689451176265c4a79358921b06fc7248fd7046a0ecc4a885d9137e0344061822500d22434125826d22e2262445689390292083c657490d917a06fc2e189511c9217644df806b00ce083c48649718e4616ba4adc0b5038d221e036806b110e256c915896a92b708d444381bf13d2251e1df9258910f266c004888712e1243674382aa910f06fc486895b07ea4d2c2e189510e6a21cc3b080d501a2030c036806b00d222f4443894702920fe42ec89bf045a187410781791dbe3ba477787531c15256e0df85c30e6a21a43f988bd12b61e6c4a3495b846a0ecc7eb490d837e170c035806d0d2a1b840d189510e6a21c43af80d301a248a432a941b081a279499e922f121906fe4ad81bf247627a411a923b01a601b4035869501aa458c39583c313ca274c4db88bc93a71cac03488bd128e266c0a48f3f0d4e274c4efc26d0e9906fe0df89de9dfb1b4ca5b495b837e48a44ef40138a7e004a0dfc235001206fc4ad897122ee0efc40b495b92b6274c45e80d30cf2035437b8f7b00d601a490c8efd1fe23c0c3408f449fe316dc4cd4efd80da01ac03480671b7e05ac77e4f7b8d3627920dfc1bf13d1059603480670f96347c0b28d0692b701b403393091c911db68318ff10cfe415a0dfc23500124aa40df92af0d421ccc43a88070eda4b5c4b1874d053e09a4479895100d2019c1948d670f851db64a892a9037e4abc350873310e21d7c036806709ca156484f876d12921c0437092190b9e26224a4c06d00ce4c223b6c8ad27ba22320dfd2a9001206fc95292d712c640044a4871f251d06fe95481bf25ae11ac45641bf92a20344061806d037e45dc4df822d0baa083c95b876c837f08d4004938b12c6252494889570b9e256c93b81bf046a01a40338023002e345c1b994190281252600480d1018601b403589bf129208b42ea8f7b256f3ea433f8fbaa55f0024036806712ce4c244e352a99d7221ac424869d0012198c22792a50682256a952c06d00ce138a935c6d3288949860e58805038d270e35089c2a4bb038c4e3518b87e602bc36f82fc89bf) (ReplayFast.packedGroup 6 0x1bda22cc329013209443ec406997e611642c88069090312041e9945880d311640fd806917f630345f585850abe2fec5f9861d147613ec9758aab2362081c66144818da213dc48d86c70caa473a22cc06917f630345f981cf17d616142af82f199ce17dc23d83451d7a065c5f890d302b233742dc8cb2839f48dc38f845880d301a45f989750bea073c2c885db250616a402b82f1056a10f42f883d107a610fc89f8727239d0bc6367864f24621d2480c8809078a3a7a0e7cbf30bea01a42c885db05e101a60348c0f00db2fc42e78a3a80d3303c1fa8c0d17e6073c5fd806d16b201a42fb84811556159c60186cf191248c45de456797e617dc2c88c0f1bce1b8a240cbf317f618242c8819128b24c8c5f5406d981a2fcc1f180690c1201b42b38bf080d3073c5fd8c0d17e6164491b8beb0b0a157c03441398bf604e20e7cc0f039e16f45ac848117e64bec09382a7854e49da2decbf3039e2fc43048c0d07c6159c036c06d1805159e5f989250b220d441f18c0f12ea379c9b48731049621a486b9311106e05c42de8a3b0e4a05241c98b928a0b4d8409e82a689bf024c1599238839f303c5f981cf16b21ed4240caab288228ea0e7cbf30bea3af44ba81391556073c2c8847b068a249491b84fb09fa0de45f5917909222c1c05c809903e22fc46538c9f0b72323a0e7c00117e617d475e89750646164423d8345124a065c1e984fb0d6a1aec1bc80dd01d248c441793cc827300041f18191039e496c09c920488b317e427b891b07a617ba21cc43928e214e49684429858e0de60008f33234e00d20e7c8f506a20f8c0c88885039e498c97c42f1a46e3b1a15ac00108ee51640cc8932846b1b4c92542018e4a05c6000908e82cb00049dc40d58002096c9c9865b1f6d034e99e825110b9034604c8c9a81871b44918406d8d9e4882035c149196901a62f08ce480cf1614672405d9cda4a0423d403783d206c4112402588be1d8a011d1af1b29005e45c81588023141467b400987d24cfc1bc4001800200241e080090e822224004c0090002004406a80d1002e008c9468fd7102e0d0430f8e988047005c004800100da019c1dd8fd709c5005e00880090002185c19d806d00d2019c227846b002e0eec215841f076a0a7c7eb84e5102e156474c80231176272c4a289971252052476e4023800200441f680d501a201b4035802303464e8430f40238c2e00041a4802324ba2762011c61700020d24192879d0f91005e004846508d6185c000833b00d6019c00b80250ee6185c000833b002e030c05a80110c0a0fb41a480d500da01ac0348067027a0ec41c0926703a250740d18423137e4b3c01189fb1282278c30b806b00d21d947f44023917600dc90b88928013000400883ed0186181401182210e92034c02e8009027a4a3417883808013034c02e80010022008c110896b0012462448a40d38ace25aa02ec001077627c4004896b0c2e0cec47980110c0a0fb401187490442005c02e4023802218144b5800107da185c19d8017137e008c1dd842b2406002496b88f313e2175402ecfc525f6258c09386db05da0742011c9bf12d6185c0008349064a008c45b88991f721ab42e8873e8047002430b80d500020d2488689bf00221814035806712ce008c2118f63269220342af813d12aa4d8c1564023937e25ac2ea806900d60e9449785e100d601a46cd401180d2059400b802300220504069806700ba05c2069c0d30022185c000833b069222dc4468891102e4b5c10085c312924bcc456416581a6005c01180110282205c30b80010676059444682010b8649dc451420191224b5c00b802302823f14100416581a6000430b842b002e008c008814102ca205a0c1c5cf2881059603480670306233c48b9441025a05920c1c0090b9e1e940c185d91199060e2e794411fae27c2069c017004600440a088170186185c000833b016201a445d890711ca265c491812d191a02644bd85ff01a608d41da896b1b5625144e58182846b22ec30b800100d601a40338171101a170c0ff8423074a39ac4a240d38c2e000414f936308522032008c00107761d3c00083bb0c2e0d2406a80d30022464c94286f713d21d948268011000201ac0348e510776185c8c98423250a1d9400b80c30c2e000419d80b1117a019c15a8009269a391c11a8d9c856b01ac03480671ad908d6186889c806f185c0008349116e0eec03580670d4e0ab413688ac8023005c00083bb0186185c19d80b100da01a40338009002222ec48388e5132e25144b581491e1e34a46fa80371f4202643b3897b0f721194786843708b1004600083bb0c2e0d2419280110b86159c15a88b7129222b426f86a711663b5411a42b58ace170c30b8001069201ac03480670b9e229c49a8993084625244c486a71fd10046004801700020eec0618617067602c439a887110d221cc3af87f30ec2210c0088893125e23244778935056a176479c8e450ae6026449842b581a2030c03489bf044e4464440934c8023002400083bb0c2e0d24192806d00d6120445b8cd90b4a0ad44568cd5199e334c6b79369086e0042240c12700020eec1f48617090218ac004800100d607fc21181750292255c2ec88e68c570004004806900ce229c21785d907ea1e6c4ab44818012005c09380010776030c30b833b01620344035806900ce)) (q (ReplayFast.packedGroup 6 0x4ce42a6878092e33c6c6d181671f3525ae0f8863a92cf08244b2c09919251e5e102879692c72b140004957a146066c6c1900892ab181491f495187ea25924a7c2070b9239aa4a4c2f10b55251ea49878e864f049468c803484e30fbc2d783270b2a164c138825f006925161948e3e9283031c90a493f86620cf406e493d9b1a10446ae493981920364112433383120cca281c1710d9500460088cfd0a06142467d4935841a448a499cd671f0924c651c85d517ed24be864834492530c948c5492381fe01fa48bc1f3255922461a38890922b088c325490d84460372483c0f9016d23ce1258664800300047e0484b8002212a477c0011809239e0008f3291cb00046fb48e380023dd246fc00121fd2376000908a91b3000489648cf800244e22aac0010aa9216e000885a919b000474748c980023bb245ec0011bb522ee0008f72917300047b347c580021f1245bc0011bc122d60008c2891670004677437780020dda456c0011a3922ae000914a84fb000413e48a38002440a450c00111c5060600081808f4f00043d3431580020c5244ec00117d9226600094ca91270004927489180024682446c00128d503d600080f49113000496a433380020cca443c001288522160008f8c82670004099488180024fe242ec0011ced215e00091ee908b00049f6483580024fd22bcc0010af120a600093f0902f00049c9480d8002497a3dcc00125551e9600091908f3b0004734477980023a921fdc00107f50c6e000831a8ee70004958433580020cd23b1c00123e51b96000924488e7000489443c7800243321d4c0012359037600080dc861f00048534035800200d2178c0012141077e300923e83ab0524778419f83e20ea2085c0010f8e238c2b140d187da181c8df4069800225bc4ba897317e601a436681d50c9e067c5f585910bee0bc406881910332065c555810b09f613f42f3925f006a08c416384911d3e347406f81df23da2c1c2b38099194e325c64e8c9f03ce0c2429f913283bf01a45f983c701a1042e00081990bee193c366859105e24564163942f00690346000806903aa1b345f98975033e17dc918864f0b220bc45f5847b0be208d427e8b0724be042c1ef8e9f07ba20241f3912d1556159c068410b80022fcc4ba806903aa067c2fb85910be213ec27e864f0d9a0bc42488235160e2fac37c82c70d7e1d8c7c680351556159c0858099192232ac64e8c9f0a820c3c37281df0ef2215a0cfc0010c9e13dc8ff82c7033e3ccc2398f9c833f000427b864f23fe0b1ca2c83d5033e0f342398461299507560348bf312ea16440ea8767833e1b8e22f85b788e20ad20eac06917e617dc3669231177a16446018beb0ece05f40c88aab0ee6075486485c30b6e24243b88c0916b21b8c60785db24962fec51d8b07025a20a484646e38d3a1b8a2dbcbf30ece01a42fb86cd079a1d220eac0010ece1dcc5f98191155606645f585f70b22300c0348975068a075458380990f3a0f8c1e68b590f8a094482185b719291e765f980690bee48f23b9cbf300d20f1e2fb86cd078e1d223b3c06917e617dc2c88c0308f617c486485c30ece18ec5ac879d07b60f943b9479d80d2300c1608773960e3f1401d8c0e8ecf170c5f985f70b2217c427d847b00d21b349188c030ec61d9493183dd160e0f8c5ac8fc5181e176c4a547658e420d5c40486c48ec717dc1e2923c833f0004a2c8197246e13dc2fc86cd1f9243dc2bd819f1a3a0b1436343d5800251640cc923709ee1b341e987c50d8e43342bd80a305dd05de16091151285024e04c82511ea101a65f980690b2217dc04986cf0c9e0bc41ea817708de0b8a0bbc00117e601a42c885f701261b3c32782f107aa2aac606897312ea25bc5f5817703aa2c1c05c8099193a1d8c27d84fd0bce497c4558c9107be2ef40ef8491058e0b1435f8329193e00d46558c9902161504187834d030a037c89a4763800216442fb86cf0c9e0bc41ea91590c4a17c416382c5079a486c2ab8199006a1bdc344846308990f5600083e703224bac27e92aa82ef2fac5f985910bee024c367864f05e201a460689751d7a17ac3da837909f613f4555835d058e05dc8a18e9f160e02e45de80990652326496590be85e311d499285ae82ef000460394cc81272fcc2c8806912ea300c17884f7246e5164975817d033207545558b070852024c0bb83d502e2013c68c4429800224fc23888e085e300045f985f700d230344ba8beb08522fec2c2855f05e21d8c1f3819125d64e8427d84fd2192497c8da8db08ec72fac5f985f70b2201a40ea8aab160e0264651873f817216de987804f0b5d0bc6214858517d630345fd855f05e22fca214c00117d62fcc2fb859100d225d4214861317e218ac0ea8aab160e026439f85db25063bd486485a90be2474498780570332329464780350b6e10ec64f473f97d62fcc03484290c562aac0ea8b070132300c2fb8591181a303c6f3817702fa18ec2f88b5921920944a5a4177981a379c5f985f70b221cfc2e192770b52049c22781ad02ee198a39fcde7181e4da4398824b04a221ac5ac87a921a223d2315c3e70c2f06449758e7d0b7b1ae41ed442997e617dc2c8806912ea3af42f587b521922aac2e185db1476303ca208b590ee22494214456781724c3c0288e2087ab516427b91ff1ac60b141ea85570e4e) (q (ReplayFast.packedGroup 6 0x141da834928ca2f3493f8323119a101c527843486c30d84905811e86c3047c36a86f928320d844638c9106fa28cca338a432822279451d896f15562fec4b981ae93cb1a945378ad913ca31a21bed089000a0ecc1a7826d0ce20df432889dc94bb2a74102820914b9324636a83b50692519438b854b229e2762647c59b0e4932269b8911298533b3c17c4c01800a19dc33884751125231e08f86d5118e15ea5dec8a714b115ee237928b294513be277861c8ad715ec2b580dc94872f843528bbc93f70d2493f4361823e1b54002872b10264c5c3268059285e0a3e14791a4823f047c1b0800518521eb62be87fb240e1b3445e47a193f2290c04c8a0a8ef74c3c02384e68acb1a9403445358d5630021d5c81522110d863d68c6706c21a943d68c89023e1be45ee89d513a229ac0d78ad307560fd40058c58835f175439a8875100e21cc421886b0f52083c88c86311c16105429a80f303ce0c0c3ed85650ef6026484687a1035e043c0c24991867e05fa1b0c7ad06c231d23d6cc8906c21a745378c6917c2083c4c88b8307661eb44fd499186c21a746348a6f0baa510456c899118b5323622e88449913047c643c3e107fe4e6a527c349000a1d14a31926d0a96293a5e6c005076a0d245f78bcd0866152c082857d0436037419093c898731b3438b4c2986c2300e6118c030d4a31d2611c69d0d563022606c27f0749301e6d880b529012fde2d584d50b5d2fbe6628710979b518c216461b818a032430d4b93818a4caa147c28f16d92dce3b485af0bee18525b6c2f111392d9e2b7858101b92d263428714957f0af417a4aa98e8a1c4252dc409081603723cec9150f39277609f89dc94af18740fa85f0949f160c06e495f8dae3d5248ad4490b55238e00286d70aee21f66f588bd133521e63a18710905f238c2d7478f80b24ba2305c33f23d10ebe1d78c3f0baa294a1d7c5c7273d0eae52d8c66874f151c6e64361823e0cb6395828d073d094e22e8034823f0ebc353811f02f71a7463f4143861e245406e411f875e1aac034817b02860674146872b075e1a9c305811f0f1e2db208fc34f07660e9c1d581f702b2044c08f876882f71e340a18361033a1cac30583af0d4e1aac0bd8bef0f1e30d20bdc3af0d5601a41d786a70c16050c1b0819d0e5605ec2e7878f14ad05ee1d786a70c16050c1b0819d0e561e3c43c8143075e1a9c355873510e621d43b0880714ae04b41028ea31c1610540bd825304a20c0c19641438f1a0ebc0a186938d4e31320a1c60b075e1a9c0a18aa90d26257c54646938d4e1cac1b0878f157d050e30583af0d5601a435380052722050c2e185cf105e295a0a1d391051a1a9c0028c070d262d245e685d9000a301c395873510d221d441b880710fa07fc20a83f5028652fc13f862690fb2fdc204840b061e19249d883c690db1aac034460b875e1a743538c7f075e1aac03483af0d4e222c43e860b18761e343538a5f0d562f54852820510e621d47058761100e10541fa830310da0ecc5b9812d1d4605ec12982510659182e1d7887d0c161e343538a4f040e222c0ce822928822d9c1d98cbe8c171e3443e828d075e1a9c445819d070608a4305895f170d182e353869d0c1621e6a208a2a8c17082439a8e0b21d221ac43988750c1a182c3d48843100e489c318910b01e60c0c43c8cbc96931814391882908da4942349c605051a1cac0028d730d261c7c42d85ab099a524243ec3af0d4e2b743c683af0d4e21f2445c88b1876173c52f488b8baa171c527487da7221cac0028c6d189a29cc5f285c70e6a21d4403887d18be0fd42c88b93111604d447143af875e31e24eec13700690ebe35083af18e927661ff89dc875f1e3462286ad00d227644af83af10072a6c5a48183144d0ebe4ec895f075e16fe2e78a6a875f200c2ec9391051a1cac002873510d221d441b8807181a0fd40a18627115211b44148c23075d050e395871f0e46506c1d78479028616fa606c41515a60814535478f8bb249dc3c78c058caa045a4eccc0513b231e2603c5d9180e11741a04c0598f21ab46028068980f17644174c05a722200c00285d918b220be2c88b93105e04ec4224bf786ae52e489248039006319a5f8c28f28352fb60c7915c97271644a48846d08ba2dc632a889c9007200c63c49f1826a00d2445d24d10e61d849c8828d000a083c7058325055601bc03d81791052050ca5f486d851a0e9439583a727c200149c8882902b201ec06b80c511160ab446e834c900727c440183ff0d421e345b848038d4231d45ee828d13e20d5c5358b93041e1054401886d249a31125c9c3f5224a07c4a5f4b718016314a52dd3a914d6083c92449f193e231943508c6312be296a3c6c3ff076a1e3252dcb7114b630e4561944114b527c64f88c7893f708a465f495f8766257a4f8cad30d4227c41d9895f18e927c65be89e9a8aa29aa4afd0d704d6344c1f18357000a1cac14683ab12be05941bb920d28352796096904f06c9278e356806893b7205c8c949d98d4231d24e9c8290e49272e1f29234938f088c6f149c389fa250a4dfc127292108b6116912a854f0a9c3da49b78dd249b24d2c6d7196d266e2bb85ff0c95265e27e86c291bf218446f4993827a218446f8626931f237c2d540e78442039a464c22125da232474c49898de61bd406e497b8de6) (ReplayFast.packedGroup 6 0x59441a8171089a1c9434683a1198a1b0a4e3c1fb055e096c13583e905e6059441a848f21a613e427a89c71bed123e32a844d06a21a1a0fdc1fb07d2096c1358091106a13e486984f5068e16246fb41fb868e0cdc149916104b609ac00483e914a236ac1798165106a196c0fd835127d107ee32d844d07d2359424780dd1c121d0c2d485e1043607ec3234e098f020d446f14dab9da20ffc52fc1f1074929463688e0080130fa40048e4f0e7a4c14a5d8e1f1b5609ac12d85850e361c649838a51106a04dc52f90d309fa0e1c5f94a5f889a478c1bc8bf30b0a3172520ce0914be157452049fda1a627f26d5c3e90e7a36ac3a04e1f87d21cf43a0871d0b4a0dea705ca33209137be53886a914d128ce5198dee9b571c742d1837a906b20d46d54e098ab615845224a51a4ea16ba519ca3314a116b693a85ac9c03180c29649c78b0a271c2c44d7ba08a40cc2848e469ae33cec79385091c010e461c88d710cf635ea6fec98905161e0427c80dc8a0716242a588ab019e140a6b2c58928de21542a5869493fb4afc36549f593fa27fc6b289f49bc7378c95f40e981d21b124b5d15b12d537e636286c7012205c26fbc38700d137d686e83809bd73eec6e981671e7d36be839906d098236ba004c3bd00111a3634692be9bcf42ec8aa4de3a33e1a2490643918cfa0e426f0cf1d1799377e06380d7044d14f61578e6508590e1e1c3853c920723e44814db98a9219126c8d3a51b3935be1ba85af088a1c6c38f8495052a469262ecd6f18ba13042598d9098bb367425a903298af31743548c56987b012c03f813f07012f365e68db88573169422f82b894a330f42e985c514a130f653085cd1879376e23785849b8f4f0429385850a3e47226dccd9d208a12a481d46578e42195c32c8dab93ba0dea6d4c6a314c9367e53a8c6f040e2b7a6cdc55b1859365606484969ae743846c24d1d979a34726b7d0451b2e12ec8184a4d8bfa15f49d791a323be447a4d9ca130b9e2c722dfc5bf1889233e2eb85cb149922769518377113922e644288cf006922d68b58ff513651c4e45c871284bf097c45a4abf81923c1251ec033067e237436c83e5157d0ae615c837a93ef28f42e58a3093e727dc2e589f2931f18144c74afb840e2bea48bc20513f1224e09d81351125233e0c68917119d1d8e2b08b0c8627371c3b1427586260a42099c6d504ea04ca4adc15d2502385406281eb12b5339e9da80ec97a30f0c66d40ed91be03b24d3cf61134d2a7e0ad815d023a4fea4fcca9f041e2b1a4ddc9f91d4e26ec5e842b98e46339a014c029057130ee4308c3a827337f409c45058a0a1ed20bbc3e502ed35b60828fce98ef02147044ac38b263f2a45bc59d116d2a6e63b86c4862b022c18a4073846601ca44cc4af28e50cae36d91fc81df03bc195400783c2001a214ce6308511e0e3c18898875b1b4ca6341e383c60eb2444d2a711112a2ea37815c88a3114433149f9953627e41078ac2934f269c5454d498aba427a69fc7c315d134a69af87309a3b40cc81d849d208925b61f28d1c86ab38540ad835524cd029e36f80a712d914be0e2852e9a4f113438d86969a3b0adc807487d8aee1b5c73f887c9a2733944544b49844e03f40828b49055d33ee67d806899fb096c1358375129133ee2e585d714a533de13580570701263e430898e99df277440b838099cf0d4c4ee8d19106905961dd83e90e4616542c9816499cb11b422e89dd05e21da215ec287057933768dc8e88973b171c5ce417b82f631e24c9c5d913250ba6174929e99ab1f1c26a8e9899a7056c70a85950c4d311e621869d188d2b5656a86a1292d0af615e8248835705f40d54ad595aa1a74567457b8db615ea5d8c06d175a1a745d84ab78b8e2ada667c0050e364c741784cb788ca14ba65ac46d00aa16c2655c141006a1174000447d878611f2653d2fb16dd32961f980a91a7d32760508d3e992f065c2f8445b8aea116a15cc3e50062006c44487b90572064c06e4c919c6e4a1a61dc3bb1875323e9d48c6687571b5c2ba860308ca0eac3dd4bef86be457a18fc34905620abc0da8321063e2fba0fdc1fb085d263e09e898e987704f41f8928d06f611b422e88349853184c45c445b88b6122c270477b8c661dea443d371110d300636b8ef885eb30a417a4bfb8b96174461d491f8956367a1c3c387123e36a42598db8979b4fdc6cb84af20692aae81b84af1b31296e40481810c8d293e3558a438d5a31e24f2c81711e9278e2d680010bfa17824b9c66b191d25be49c8648919b03241a648c78a4e01a20aac64d268a10ec8d2411f88c60552036c11f2416278c036456585e216a2036c11f1f3a11ac2b2806d023e00147ce86cf285e42240aa8c7e905f165420c482391ce17aa20cc26f04ba00d21bec0c701b6162a1b0c4190e910556326847516d901b608f86d506c2208c08f941906c21b5403687170e1e231c1a581550bfa03642ab8ea882ab1b542fe837d285e001484480350e2e0d2c7f180dd0e9a055452d942486fb006c23a882f180101b608f86d5285e0d8400285830ae24224a13837d05e220a401a9431119a1d34125866b03ba03740aa8193024a049ca088ea300da1a94a0a48cd8daa4224a178005284e00d441485710b0617f4337931300021c640898a5b287120bea1780050cde1c7c38c882e918f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc4ee82f1004a11741a08a29018a03643e741bda1ae09ac12d80790bba0d441bd81370b3a16942d181bd09a60a5c179874913ba05c439281fb0e5906f61a8837b0b4616942ce813702ca01e42ee90d704b60bcc4ee91bf088e196c27080ff889a151427e858b018a28a203cca35104a0ae461e810100f206f206ac5cd0bae2c6c6258c110a222ae203cc825187a04040b2933b00f2031406080ff057228d42fe85db10f60d4486b874f250e092c12d826d13ba04dc2ce85a5033610a432d923d01aa13f41bc80690e5a113430484790d06276c66d8b6596ca37ba4edc9db177b0a0c6188ddd144e1aa437d8bdb040a2b42513cbb50292312a141c6ab0d5a30845d682831885276e4ed8d7b1861276e2e1873110d621a442488370cca0d4a412c8250e8228d42ed8825946a17f491e874f026e0bcc86b825b06a228d42fe8bbd04d60bc42d489dd08760094093826d0496217c0b289db00d2289c49c88250a4d14462ae8510981b15744f94a2780d2113c2fe88c70ab251bc9438a2902fa24bc30894770b124f345138be99422291c28889fe944f27cc6b093eb144d27ce89089f70a2227ca4edd0d704d60bcc12d82f1177a1d3c4ee802506a2059451a85fd0b5210ec4ed88a7127220944634bbd946a17f491e80690e9e169451a8bbd0c6a31725dec74f0b4a04dc17990d704b617f4135835102ca2ef468e8be906f228a25f4d1bf28dd2ef63a7813705e6435c12d89dd06a2217c0b28443241a0d14396868f145228c41574b658d5a1aac5334a3585e628d25a4c7270bc1233606d88cc946b28d41a8885e946b28d43668b4921ae09ac12d88352392196c01882f104da05941a887250bc21cb47ca86e92192110c79e937114512d263a487410b4635f251ad0d704b609ac41a865b00620bc40b283510e9e1c9451a8c3d018a2e4c51485f706f128d601882f1146a17dc27e8c9706f2187483d8553120601a251ac031045228a406b8a31146a1c9c1174a358062056c2f08bbc9463035c062834c9453066c94349dba50247041ec497594ba28a20bdcbe902f50eee4c4869483830d243db4165838248b412d82f3001217f4672816525e907061dd874f027a07021f4d13f239e0de21aac65b1bf2435437b41c183820bcc1ff816507d207041ff82f3026e48b4135825b0776168c6d5829306a90fa609b922d07d200241dd897513b611742d487dd25920a4c60649758182032c113897516c9278e27a91fe85cf01b463041c187d20eec173925713c6070491e49e387d20eec1738fe724ae07b41a4922d05e60dbc135825b00120bc41138ddf169201f4117441d8cb61b2a173cc3b05e648b41b7825b07760fa40b2813719de0b9c20e92951461107617380090bba1cb409b82f3245a05941b7826b04010b9e09b83e905e648b412d83bb19de002422e816504d64c141bb848b089a0b9c20e463b9a4e2cd2173d22d05e604dc1f4825b077633bc31d82e70012122c0b2845d04d60ddc226826d09fa317c3538c588c770024245845d04d6138c26e807d052e278a20ec4fd18c10d56219863b1dee0de2173c5a3026e0fa4179922d04b60eec67780090916059422e826b06ee11341aa8a3506de13e427e863b0806100442b8d8305ce01f435c841d19ed18ee31d84329a4f2b7c6cf8965186130ee61d800899ef2964613cd9d1f32059c78b4a35a45a0bcc51a83bb07d2096c135883497f3317c62d869b18b12fa635086a718e928d691682a105e60dbc004816508ba28d494a8a39888e138a51ad22d04d600242ee82f3068e0a4c0b2845d06de0a8422384e113c628c6396865b0e49111e245844727d1278e01883770d2a349c2a584f50b15261e36880e892ef1b4496f817092eb0a4c2194903870e169429344bda0363c247ef893305c9043e2a48588800f043c00344b99f1205b473d44b7897225d426184b7097a36b247cd3c111f2261c481453d8a7a34e22b1d3351ce112e64ba8563097212c46e745639b6612fc83743bd8a5245241c3424d9f4609346d942b996fe37d2004c00905720ef470f928c857325dc00483e90776178411092ed0c02158c09e928d03a233dca1682b905d9271e79b8f251a6925de4c780088f8337fc3e08e1892eb36bc4ba84b3096a374a4bacdcb09764252426cc0b17d2157c5fc4009877600223c0d44b1a7118ee6bf863a8d1b41844bb884c8d0b28e4518855f146914f679d84b51e4d0ec669c83851af10d4e2e18a6b188a17045d7427d8e46164c4ee837e83f7349c35a8694805b0bc44f1400987d2002461e834701fa10d2004c3e900121b346a290d906924a44870914f0e2d002686b82f307d200b412d835303f60abc1368cf70012059441a865b087609f429e83510e9e1a142d385a50f021b2c66283d30be201a41a783a19fa2315a1a7cd91209109f601883e9069e0e8413e435399ee024421e883483f70d1c19b829304b60fa40168cf7001207ec1798835006210ec22f835306a20e06396827c86a70fa40d18d6506f6169446341fb852636aa016c3e9005a464c613838105620ab4179872306a601a409f8337068e20d4148848f21a613e427a8589070d00b61f4826b04b607ec15789c70a7a0ec41a7802d026e02440b881650e4a0e861d0842c805b0abc346802d01160304067849514a216241c389748d1b0ec409b834f07d2) (ReplayFast.packedGroup 6 0x51c63d81e301aa00f20f1cb6520fe3ecc354880a828f111c06ac0d514e900b6034802d028e45f42eb8c0d13ed051e527803da0063cfc7dd90270822078a016c353088e1aac467401193ba19542b2844d08f21a0c008806918f630c422a802d1ae252cc49940118b8601a4008802d977a2d92008c73510d220dc01e849f0a02304c52485c11735000e00180110a2e1804935400382ca01e41df8011131e170c28b88df07e218040a39247005a113c1a8850511ea25ac12d826b053e0a5445c82d50d2a2b0c21e86f50de64d1c3728189243e2f5c30f948d00d214f41258d610742290c0014147827a004201cc107241e4cc41a6402d81da004628b8079002200e476d802d04ca0fbc369802705f60bf40e282bb057e0a64083814719423592016c0390022145c2fe807902ca0bcc1f1835123b200b447a829519fa1a540e286d10d6e08ae62e83d6805b01e41a8896b07c60bcc0b283bf005a01a400880391db61564227812706ea04dc2d2822b07b20f5c0be82c5058e3284a378be91452035449787d70752325a115c07906ea0f8c1798165279a31749078ca1050e0aaa01cc28300d201e428b835105e625ac1f180110bfa00b41df8165091e23d4115826b053e0a542cd82d50d2a1bcc12680388a7b14f462b80028a7b315c386424da79a4e3c4048181016207cc23d824d18ae12e2126cb650499123e09f85a50b3e0b5429340118caa145c2fe807902ca0bcc1f18351050600441a185b119fa15941d8c2871ccd0d0e2fe81c50c6a1b4462e946f07b20f5c3c286b90b5e17ac6c1428386a20bcc32a826502fe4874160833d056e2622008c02d0a2e01a403c896b06a20f8c32a85fd077e059425b83871ade434c9e286890d1e23ec36582ab120e0b148608a7518623774008893302ce15749ae424d93fe29c45168945142108ae2fe86270f02149c38d8723052a3734862837e805b145c12685fd02ca01e41df82f307c60d4447a8cfd04b609ac14a82f1005a0b5434a8343038a18d4a5d822b0d6a0d14141434380f223d414a86950bfa0bcc1a883e302ca123c01cca3507ad000e25c8fab143e000c0f39077076202247658039068644c418583031fc10e861d0870c891f1bcc2fe93cd14b50936126807902ca01a42d2836d027e167c16a85271db60dd46a6848f0532148c34a448f80f20dd40b2824d077e01a42d2836d027e167c16a85271db635341798559026e056c03086550e4a113c28b85fd06e6049c33c82ab050e1a2c42e8ca118ba51bc1ec8de502fa1f5c3e0835313e6397c7dd9027210e3f7484d81d908220c0c2a090de86a741842e5884c85ab10ec869868311f611da126c07906da059409b813f06e601a4179824d050e2794178848f0d0e13d427e8387050751bc514424d85e601e41b68165026e056c28b85fd06e60dd432a83bf0556399c4f28565049a041c0e294bb257a07ea126c32500d20e1c6f190d3243a095c20e912f05660b1486086470c1209341418b64849b0e1c23c85c30e6a21a441b853d06a61cd443587d11ff60b54a348ab313ea115412647c196ca1ab435585d70f822caa513c0ad006924ce5138a70901708145f1452f8bfe1b4429747c18f82202c1688932994309f401289dc93e7175c4f94c9790161f0449982d1166931769e68a390b11129625280688f0316ac38d93a28a2f059403c83bf18ba0a8c1f1835111ea012403f80c5250e04f408a80c5033648842f08b93068224bc28b8344897312e43c08d1a98bb01e41df85e107c601e41df8c4318ba474456289e5087628cc6e3806893cb0bcc4ee89e498bb161425b806898870f8ca5d4c3da57e3a743874713915a1c4a61dc04b0542160c38b4c21a3be08943254c1b827e0ae21aac65d06a93046a03834c8acb04fc2b2407987c601e21aac17106aa023c6fc4bdba41a43549b94bd7a79a4e3c05a8ca080f3226c03c4b1b832217ec2cb84fd0be128e606d8e8a946b1adc3a449dba7c646d246ac67d0cf63faa359c0c701921bda1aac1710d7a1acc06683548873338c21c8cde90670c5c1a644dd89ba152c419484da0aa4b4c82c48338b1601f427148258a460aba264c6a50d5631d224fc4c9203a1cc2098c13120ca127c83784a520d504c60988f86896323e40344131826241b42539066893f12c424f90828f9f13f422644b3896601a2386cda720ba12a482a46578dd23c7a13ac2b104ea0ab22d6cc1b109914462fa8ebc88b7317c9b48c58888f418480d8fed20b620cc828417b82f644ea1bdc6fb198d0dbe103820517ad06f634d8a7080f301e486b825b04d606f417982b985e2344a01fc71f007e0bc20ded0d704d6096c03c81bd05721d0422382a106de0dec09b82f313ba0bc422e85a9075621e21b7c72306de16b42d584d711a9111e1a8837b05e62774178845d14710ae603c81bd21ae09ac12d85dd05e60d443a782f1026e0ae426d82a10e2a0eae0b886e927d10ae63a790d704b60bcc4ee8079037a099415c874f0b46169486b826b04b60bcc17889dd06a2059403c85dd037a09947a6844709c21c341578d8f0cae113427e822928ce305c560896516410ae622d83aa837b059486b826b04b601e40de82b900fa0d441bd813705e62774178802508ba0d0451480d90e82162c0b884dd0e4a122c39642b9837a435c135825b00f205941a8837b026e)) (q (ReplayFast.packedGroup 6 0x4fc66d41e38e3e50ea0e8cbad0d422eaa0a7c44f00ed04fe1d9800281ab1b3435580d48273081453e41338abe053a076c20f040a2b2206acf1f00d100461b780ff041e2b22001c1e306a20bcc00180d5002209b4099401181aa00440b2807907c60d441798003077e1b3409c93e50c0a261409e80ed131e4ae4125825b04d622e422785c3031a1e9c22e8c610e6a21ac424813f22e219a4604413f8e6a21cc4218069184a319c53593df17b903564ef822b06a20f8c00181650dda027435e80d5027e000c36683e3252208ac0b283510dda027435e82c7002201e417983bf05760744114828311e903560b283e306a20274163801105e601e41df80d511ea074613581d0827f00440fd8069027e1324a57413f827e08aa0fdc2bb02ca01e400186cd07c64a44114822b00220d440fd89bb00d2132409f837505463d3425c87a11c3504fe0b283e306a2000c376809d058e0bcc03c83bf11ea4c4413e813f07550aee00186cd07c64722141d4b10c7508ae141807905e6000c115837504b609ac14f88790e2a0bc45fb422b850623d406ac01102ca01e41df80d504550a0e00186cd02ca01e41f1835103f60bcc141837504b609ac14f88790e2a0aec00082f1216a1b0c36383070cb605c41628327032615aa15dc26b05e62fbc40b8171132d0a0e03c83bf00061b3400883e306a20bcc47a9311027e37e40b882c70d8627743968f4284cb1254258424da292478c1a2402d87ba00b46c140ff945a0dbc5504011800601e41df81650d9a24247ca86e91a620b140088f1f271a093447a8265045203fc09f80b10d6218ea132c07900063e543748909058a00441268351130909361a883e305e60a7c14a88790e2a1a542ba8b67091622c471b8ebd102d03fe00186e9002201e40b286cd1e3e3e542748909058e34c417988f501fe2774358848b0d2a0a6414e871509c615642e1873510d621cc413884328ce18c45948c1d0a1a2b2a008c07900060f8c3748f9520ea0a6443c923c8007277c001816505e60d44008899301da261422e846d04b6220209cc35107c60644648813883c70d440b28265058205fc198896c8023004400181e301ab05941f1835103f60bcc06a88f5017a2fbc22e881681ab1644492835105e601e41df813701a9078e0b2807905e6004400183bf045623d412d826b0572078a115c35107c60bcc09b813f145205c401682c703a107ee940928703ee0f620f1c22902f6519c66341d185e24fa20e2c1c502e605a469541c59a9e05ac77241098d4e317a008c1090022000c0b282f311ea096c135899301da117444041098506000c0088c430cf2059403c83bf05e60f8c1a888f50496096c13582a3053e0a547a6896b05e20ae411481090dea1a0c04e86b70d7e48840e285c308b631820e2c49b09c6113c21c8c6111164ad464741098caa0d4447a825b05e609ac17887250d2a122c246881728662fbc0c984ff0e961b0c162874301ba2fdc0844131820e304204ec3d7081a00b61eb81f307b9004609e807906e60db41ba86550006004403e829d026e00b426c809d0b461a543a481fb0d6e09244f2402d800601e41ba836d00220a741b994bb026e0bcc01680ff1836279424584dd0d29004603c836d06ea000c1798011005a03fe22e89dc805b19541d840118006004403c837306da0a0c179837502ca00b401c82ab050e306a016c00300221764273401185060bcc03c837306da0dd432a800302ca004401c82ab050e00b427181370b3a2774a5d80fe805b0bcc24589dc80230bcc32a84e109ce122c2ce89dd0d0e399a001c517002218041f88079077e000c0b2802d248e04c447a825b04d60dac45c872d087d04c60768010805b04f4008c079002200b415188f4805b01e41df8003002200b428b88f504d604c403c836b04b6000c28b83bf05e607145628380838b0bcc1b885ff0da2071467e4131826223d20a3c5ff237d04c69e580690a4e0dc41b5872d087e52eca50402d80d2004403c80030a2e059401683e306a23a741a188f8805b0e1c47a85fd1add004603c83bf00060dd41b68373002201240a8807f01820324034802d0b3e4c4406ac17127d100b624b8131262205c439693c4802301e41b9836d06ea000c28b8165005a0a6418c8011009e035403480b101721ddc35985ff0da20ef47b586c681ab1b4ca624011863201a40088057262216949e5852701aa47446c740d58da2144c1aa86c880230c6400880b30456240a059c319007b35a44fe402d80f20dd400182ab005a022c897804f05be0cc405989870cb619744ee402d80f20efc001837505560dcc1b6851702ca00f4369848505f601a415f802d00ae4c444ee835510ba10ec3618e710a96240a016c6d305f60afc0348011005a07141c39311027e1cb45ed403d80d200f402b94bb08ee10ec01c8902807b0044016803d1206071408392150b7500f66ca914910660d3406d8311083a124a016c8f9096e151ca3a40118bfe1b44297852d229223e2001c51700f2000c151829d002218041f8933b027a07441bf92470432087c4c490f28023059403c83bf0a2e000c15282a3053a4cec00883ef11d5004647a933b00de012486e836d06e6054403f80c1018a4f340ab81270caa19e43108e67250e05f46c181150bfa27743c28379085213f43048011089e0b542d2802d00d2) (q (ReplayFast.packedGroup 6 0x16ea1dfc5fd20d2049c03b844f077d1af60a7800316c5053e001814f0d5601a435385d90dde097c35e46ef8d4e2e1a1dfc5b1017a170c1df4223927e05fa0a7c0030e1a01a41119069024e053c8f340b98e961a7435580b918560dcc5f540b98d5602e41b9806881731a743ac899101721bba3acc00317051d2e4c8874b000616ec5b1474fa5de2c2a3a5c9910e9615f428b807719521424674474b80d21c3622a80768df71b3474046618ba219821f7c251261a4dba0e8c06d03a106060c0874d07de319c56993a90e9a000c5be86f1a88229aa377cad90dca2cba1f7c181075e0fba372c25123291af656e8b3318be094404c8341261e325235cd2ef16510fbe1f786a70d3a190c35c8add288229ca35cc6cd136e29bca208ad88c87000c5c386b717050fbe0c0864300061cdc97d9273024e113c05e83ee8cc311549cb43bf877e2ab2321c00303022dd45b18a8f0c862e1c2c782071435163e2c7881e8c87000c5b786cd244518ee0018b7c875b1a9c9dd42c3858609220c0c181076a01b466d4181800606043a683ad091616fc31d87348c4f31040c18a6489171dbc35580690bb21dec66986a7091629cc2e78c4c891729cc6178c4d15ba2edc5998149013237fa1d6c74d075a000c31d8732875b0eb43b792ef150626cca208a12875b000c111c73324e62d8c227845516de0d042ec806883934bbc5b741818e9a0d240c086cd05ee1b94936418183921af40e4945b0dde1bc41a486b9075a15f417b94630e86122c31385c324d21dec11184210636060480589108c4f516c1a481c90de21bbc35c83ad0afa518c24585d9240e108482443ad8e9a000c67d873110d61fa432183ac89171984245843083930d2431381c91f16182c18c93848de716ac48a94790b511ae63a683490d721b3417b87110dcb1ba460146bd8dd24f3a35ccda10c4e1ade374945a8d6b17f494946b18cba399a1c2c02b14790af632c82bc801f0e14007468f8cb6278a012c59300491a2e6e4911a8cd317f4876432795860c9a32bc8510ccd120609a88b683c3000c8e341b983c206e215ec35d05790f562078a5c879f0f3c3b2410ba5da042a1bcc52f06f1073e1ea8481039d003e185800e862b03e418a46278e9a195c334800301721a143138c8e8d0b2a0c5748b2928aa284a313c6271aa91a0e2fb894724ed19a632b83490f6e33ea32bc74d0e6221ac3f48003075a02e432b86278c4e32a2321c6430caf284c54192f115d1190e7038b6e8c6721243218e070c65190e5b18b831bd201a2319cb2f0c662c1a31dc86b0fd20eb2319cde91621189e7038578875b29ac56992f116f90cce369817f1a9a32ec04580a90666215c8c3872102e20634931425f85820eb41d983530036007c05e86110e42097c93146119286461c27f4333858205dc1c789cb0aa20cca2e5c6d30582487415b898901d117061fa86e1139516ee9778b108b3b11540344579951e02645b145658682293229ec323086114be04680910bdd145e48386331871143642e882284ff09fc8c186448a0b0aac1ca82b08a03184427d834489cf36e432544dd850a399a13ec5d904f9132638f88932921043e769810f1d3112c62fe83e107fe3b44218821b0f0a189c48a8e4c893f088430083ed180d043e083810e891f0b1c3c1448d884e1d22245c21b12191216163888088b706349a3444796c635245ac443f825a34a221cc6411f3110a611188ac883b2d642ae8b6287e32fec498413382661cda1f7cac116de3144a2a8a5887d3152c2ab8642877f2d6ca208a3e877b0f941608a9a87670eb40298d4c876307d406e43ab858e0f340928034875317d42f643738d9a195a1b8c0c526b50d461c384e100d10bee301898d25be0bc2135c26b164d0bce36a82f684e33704319864a84bf0adc0cd413d90c204f4138846d08ba097c01a42e980a20ba216ac585208104ce103813285731c844724283826e1fea13ec30f0c9509b62fe940a84d709ac2ea85c7140d09ae50485cf162901e60838586800701e41f1835100060ecc395828d1faa4444089921284b71774990424d8af2432a016c2c1005901e6621807883f7503c60741658bc2382a09fc3251d7501e603c813f113504de5818efa8183030403f40ff979a01a2076c07d154d01e61d483e30bee48f41d485f7027e435c13582f304b6239c1f1883509fa17c43a7813706f2460c1a88e3703f6217c1d8816500f23d3413e877105f60a5c149824d04520dcc5c9907b01fe0dc40768c2710961bea126c3a9027e435c12d826b0e9e04dc17983e3106a0ec413681710572093428e82d50b4a0a0c824437195b630b41b88b30875304fc1d483aa87630bcc09b82f102e2406400143ab83f631821d4d37b00f10e8616a803486e708a41b943819cea4daa1b9c37314590dfe10280991bda33b4708816b0b4a38621b9ca11148e27fc4b38a6081ff08a407f43719302259205ccf4d120e1d6405b80b90556031c1b7c01d052103fe57e8aa1178203fc4b2436d88da02f21b5c6c50d8e196c27f4353875a013c6a643439a163a446a581631dc10c465208684860f386471e8cff1c4e37fc6848e4a85fb3a0c06c8de485f7297c1ec42df915a1b1216ac8e70f9d078e0f18838857700d427e87c48507338403484ad191509f61e983e88273083c09c422b8eee14a20fdc00300da) (ReplayFast.packedGroup 6 0xc3618683159dfa02da186c0b7062a039c353888b045b039c35383ad170d034606880b681cf02dc06880e68403224421841c985e208020a2d3d710ad043e2ae806881cf039c1d7810f016e1cdc435884911e60cca087c34501ce103c05b822d07ea10a4087873310e221a4439875f0fe6210c0e492ef0712242c599890f1622284c1c58d470abe1c142ea81450a6e0c3449a863083932d8c50d8b870abe17540e48f210c5108b61a280e7016e0fb420784290e6621c4439875f1086043c30b81c925de242c599890f1622284c6a3855f0e0a175418285370c5208b431841c983922ba2087c6b916e9042e276888481cf1dbc05b92ed04420fb407390fd0bb21ad423e8ed3276215b49e8849e81cf02dc976834501ce0d1c19b810f093e170c0c6818901ba1cc4435846908ae107c1e9810b0aae153c36586550c65042e3e3810b1156140c365813b0e3e234222bc0b701ce0d1c1a2810f08d2127c97683370312037403489a3054a0a6422b87c70aa60e1a234c5a525b2507222bc5c30e6221ac05b818910aa0eec31940e7816e4bb41f680e7080643f422b80c908fa187c05b84691d3111f6153819116364bac09d880d106111a62e180b701ce0fd43da873110d21fcc4358b6f1c0e2bd458e879b1425115e05b80e70802100c976834510ae127c0c683d308ae1f1c2ab854f0d96195476986330b8626f222bc54b1156140c365801d02761c7c32a8e650f1e2342214c457167d0d1605b831587da181491e40b7800602da084ce290d023962061d0550d023fba05bc0b70186042405b86ab00d204cc169d2890bb20d12061c13301861ba432a8d311212257c6b182b3062a15d438a832516de0b4c342431590da02da061c0b70d3a00140618133062a316c2ba86d10bf213dc0e784f321ee14ac0a68469018e4f3407c880d28c6123c04e4315984602da0ebcac30b2202f468c82b4816f075c06181330852459412580b701170f94160817f1a9a1a3c04580ad101a222451c831488532e1c4968b4f085211f457444298e6621c43af886b10921b440e4909f0bf213dc2ac92530a51075e214848b16de075c8b245099a9a02e4056880c89171424214848b0265142609984290bfe451a277c2c1013910a6099842909de02dc57444ef8c06197c0e485f30b220d143b344ed858e2222214c133085204cc73f85770cbe13b40e48b2089db164437190f6891717e42f981ce88fb073c5b740c38266180c061414787c2051a22bd2ef15e910a6232814e839f13dc4a181770e3e073a1a2c4f70da21644232834528b207d427743f9858239e437a809c8267000c09943f7843610a20a7c5d90ac904ce099814f00c6092c1d78fbe829f018c099824b215e1aac0348fbf0b8617f465a83630fda20ec333844f0cd104ce0a7840f02660fdc3a586ee87ef04cc3538063049645c45c3806307ee1d620a7c133029e018c1fc845708fa2f64a2a8a2e88fb1a745f086a707ee2f9222bc3f902661a7435380630496115c23e888b1f7d11f635b86cd2446316a22bc1330d56122c229c1c100d10fe609986ab0d3a1a9c1fc8b4d16962d041b9874a87f304cc34e86a70c850fde37d83731f2a1ba41499074835f16bc0c2c055030747340a04181a3a251720a7c1330d4e1a745518ad90d6e2b72099d4af00c7000c031412b86ba1ac2031c12b0266053c0c1874d00c629aa0a7c74d00c63112099c74d00c62df2095c0630e9a2b4a04bc803178d018e001809700c601b423e40b9a45e3fcc0bf40978006018c0368181012e018c036825f016f01dc2279069024e02f49778b20812f2a3c5a78077089e11540348b6f0e6617dc2c88341017a21ac43988a90b86049c3d48843116a2dd2031c0b9000602dc03180970d4e30645af8aaf28aa291204bc063017202dc001809725de04ac834812700ee113c099814f19ea0c9405e817f0e9d053e5578a7902fe0c94a2685c10eb904ce09380bd182904ae0c0807720d2113c09380bd177d025e0c08b4316ba2d7c54482090e6621d440384170f860c940bf8ae080c702e405b800300c61a9c35580690dde04ac04b813328aa097c50741338d4e097c54040978d4e3f1404b8ab682571a9c563809704be2c9204bcfc50b860b243bd86e480c7060405c80b7000601dc857844f08ae114c0a7873310d21fcc031813325de41a41278127035e13b404b80bd04be29ea04bc73310ea201c439884310e21d7c43587e90f5204ac67a8209244e442c3ab87550ea20fe41fb87e3227a061491280970f7a14243be8d470a8618b2276d2ef017a097c58f41af817a097c57c413383021cbc09982290786269c65f4133969a2d145a38a870682170c0998a14829f02dc0c080b900ee113c00181af029e1c34834414f80062cf459d8a850412053c2c741af966e41a409380bd171502de0c080b9016e13b43558bc30df23074559897d12fe06bc52444ed816e000c23ec5bb16c502de35e86ab03021b3405c80030e5e1d2c03487650dd24e3405b8685067e13b423e40b785923d2c05b87f10dca21d4565924d15751d9634e876513222cba3b2c18100061cbc12883c319951d2e355874b0df2000c5ba892b151e249c0d78a1a8e97000c5a7470d824e02f45d246bd800606041dfc72f17a1053e2e38b38817302e40a783bf0d4e30ba1dfc14f00060efc35e45bb84be)))) (q (q (ReplayFast.packedGroup 6 0x432239c79f2139112e32a8f9521a614c21d4c5b30b723cfa060c01901810de66788e31095238d20cac0910daa0654225837909fe032406c830c873f11ac0344379873e0de42f1821f04f61b5422580911d7a10621cfc1951f8e1aec80f43798daa193c33886d5089602441d4874706f20e7a221c57915d10f56548809915dd0ea636a9220873f17b42cc841886f3179c3a686d5032a1c3c35d86bf0122400421e8059047320341ef421f832a024436a927f0e1e3f8c2a886bb200219c499a8059047217d42f3821f0c8d08e661483a904ba239a0cac0910a8a193c7ce874d073e4cd421e82390b06077423d88ab032a106211cc64f289e08e2131cfed1b46414482f90610ea6406a11fc1dd16cd08e67ce874d0a8a4cd41cf864f012216442fb847b047e098c11c879d06f22d247ff437989e61782131c64f1f3a1d342a293350b220e7c23d823f06f21ca4a0c847b0bee16442f0879d04c61a0a1bccf9d087a1514327874d266a16441cf847b047e12440f28587020e04042fb83790e5a097411787390f3908fe392823f0242228a1cfc0910c9e0e7c83d81dd08e50e7e2a28f9d266a193c309944f26e10c6e54e83d5040e2f4a073c9f9040e245c5ea40d58286001403686ab0caa24247ca86e901aa0e7c34882410886039c1008d3681cf01a42c8845301ea00d407384cd026a2dca06ac1430dd2035438d871d12b2050c37480d5000a1b34397806d0962080409a813b0e3a1c6c7ca89090c0a42f434a8241006a217427c8961271a37f44848d3107ce062405a912506360732258c1430dd2035438d800500da03447ca89090d56524421e848508a601a2245c24b0911050e19680030285122603690ae88cf193c233448182d205ac6ae44338daa13aa1f5c3eb094212ec6a94431a1a63a749e58528885b0f943279105058231cc3478889101a0c8c277442984a2199a211c573196d101e19487d881d703ac1808898880b345c3e584051ab205bc68f44058f96341468341c5838a25c21ffca2114950e9e6e683a70b810fae7cf84af1aa10ebe8f184971d3a25ba1d2d3e31b090de606391f6868b3a6c6ab81631dd50cde54b8207040a2eea140c497092a032414042d585be1252144ca3b14de11fc529427d83e2071a129d32126f6178210dd37b0bc228cc66c419f833e156c2ae8b24833f1d8c58741658a961bda06ec0dd241603741db83b5033e01b40f38164833f03740cf81e78bfa163a0cfc3b7076a17845198565190e0ebc16a40dd876a017c10d85d90bfa23240cf81e701ba24540a0802f02260e94202840704fa108c154876f06f1079e1da821b00be176446481e7053612c20f3c05f04360a341da85d91192067c67991c508da050408a8ed0833f17f43b491e70e36165423683451955017e02f83b504a60ed410d805f00fa067c0f383ff076a10cc14481b11da10a261da8433139e3b420cfc3b5033e094e14d8daa83cf01ec07b828501ba122a0cfc86325b503de178800109b216aa02fc78d076a36ac0cf805f050a086c76883ff01ee06240f340f7876a03da0f3c13b01ea169409a8035066e0d1c1da8891224e1224a118481115613820cfc05f050a086c1da8ed107fe0f840cf871b01ee0634a48845304a503de768919913b1037638d842880bf0ffc1da82af076a10cc02f81e91da1017e10d84dd07d60ed4216942313520a241428cc508660ac4133805f01ee087409a80dd0862435207bd0e119e6379c77d849922f5017e26e83b508661f7421689a90562099c4cf83b70b5616bc22e84cd08ca2374414812501ee079c5f6861517f2017a0f3cef702f6017e81690171b3a40ec8258e471e2e3acc181853f03ce017a26ec3b5085a26a414287dd0a060ac2216c1f11da1086e1ff821a84ef00bc00d82768437086c1da89d88437185c10d85fd076a268c21688911da2051c26e442d876a0f842164617876e28cc2f083b50f1a321c85445c18aa6191a264c46b099219ba13ec5fd04f916ee23588a88b5b205474e93cb0f31163e36792308ad31cac409828d02a90cae237832a8acb00945fe882f29450b3e16790048aaf35a49e5866e8a6f36a451b43d9840a2ad20cfc357033e0f62281c27728ba40e2279c72908ea166c23189d2805b196c4e1802c861b1b341864445a8ce18c2205d1f90b090b7e6798444814b0d5c19f86d922d248bc93182c1014a102c16f84ed8cb606340b888dd0152353226ec50112ad123e6798ac2891716ac26c85ae88d31d1421a44578c0a04ec848949088a704ec2369490886313e422e937c829b1b4406484f10ad205321b6c13b06d910a638f8723212d0e8605e813b026a05c41d0441f8afa481c45e93ae88032e1434d8b80877f0d5c917405180a21dda1d7c5ad18d6366c60543ad870a00d2115c603045638021c4d2371ac6246ca2c8b9303ea212a0fdc1fb19010de602a827686b30d5c26e405b8152099c03d846d0276016a1a2c02f06b20a1490940f5991a03d2116c5d9000611943fb898d201a286210fc10311dd086610c821f04590cce1f38021101a121404e430d915a1c3a116c6d103864c0404884f10e2508067f280b682870efc068c00301a1039e2fd886706f10346186876f061a039c3558453016e039c355830d01a20884300800507da01a411685c31d323b4c2a4857f093e07d40a184010401) (ReplayFast.packedGroup 6 0x36432491cb0dee42dc1c844619a6a3bfc267867f1e5503b62ec85fd19a603b469a41bd837a29b453286a71901112e6af8fbd1de504e609c89ef14060824504413982722bec53b41639dce35440b18e94887701640f042198b9220f20d9c219036624e2212c0a501e90a0e17b857d21864ecc2ef82a505050fde036873287d74404a54421b8772096c10d41558c9a05521e4c7270e72155c5e643c79d9a10a20fec3eb03f90c36374830c84c34c2c130421983d2086217cc3f305f105362ff814c86b319741ac413d8c0a04f21e2c65917e10e160178384857b096415e43ab901a0eaa1e1c08f09090bee17d91d684ff044c13f43bd8a5e14321d9c6d307790d5632a835480fb01f455f43a987063372198c85306610e8e2ed92948663193c9858943114610b4a64431387ca13ba186c727084a1b3479143038e4e1b3c4bd861e82ab1c9c0aa867285e71b54264941881f71b4487a80fb11c1098613083b285cf19041d242e587e641f216cc4932796194480042bb88aa1aac03b42638e4e1cf48dd86d5102632b4266843b1d61091e1238a991599091e34f86a3159d04260848e60843f1a8c034421983660c4a0fecfad1f46128c6ae40a5814a177453a40a5814a07f453940a592aa0294905806d016e29aa052c0a5043229aa052c5dd014a03440018bd0814b170c10f80a51a02018a052c5c30e6e21ac06a88c114de038c857844f04960b6450d8e07014a284a10fc7bb09ee296210cc64f289d07f60fe86f90b8629bc6da86a110d621d44248807241629ac332824b0006286c7038a13037205fc51783250662104c1fa855083fb000c90585c303fa1cc4438875f0caa1be42ec8a1b14d64bbc509921d07ca1b8438094bb092907f6353920b14d507d639390f883db1ba422541d391c2164405e81b728b106e625d80d0836b11ac2fe880f0bb2015408c4111a16e012c33b40eba6f606d2072cd5302c234ba070d4050ce101c600183c2807f12f46c5400f801e15dc93f833f007e040c00785ff0c9e15dc8df930b20024b8480f821908c20c3435881ed03d201c201fc64f001e17fc2bb930b1d0a00fc19f900125c2407c1a58461061a0f1c73981f50d6201c635f8238807f003c2bb927e801f509c15d930b0daa1c4438b8583115a003c1fb824c801f17f400740138746130c2569054801f0aec36a871126161c5c2c188ad03a6193c0ee866f0e9a0bcca018ccd092e197c91e8805043e1b2412382e1078a504c1e483cd007e1c9417381fd26f60c6400787392791003e3978c7705e6197c37c86210e8242ac151801301d601a400784c30ed651f425680e102d60b9482a400f80c2044413183a300e20394181877d037217342da800f1aed0e8e48f8da6837306e460942639b1a12ac6c441b9860603943ed80991575044608884ab0a7e375a088cdbd0a7636da075c069017f02fc72c84ad1a0502fe25584c319f1004e63b8263074602fc6ff80131cb902fe05f85391ba102fe03081b9017e14fc2dc8eff1a6a03ac78440bfa0423cac83c8f650606039408880be837301a40dc902120f217a47b241b99a8612bc6ba8dc51b160c2c0dc41fd8b0622b42b581d3092e1be4310872d03fa46a4320807f00c21a441d483970c36411c81b902b202a40f47ad8f130b7217a618181b981ca06e21d4cc7704c60e8c03683a91ba2397429cd085090d0ea659a8adf186202646ff801399fe395c0098e2687473db481390931cbe400c79f90872132039429c83a910dd07f632281fd0bd20e8c1cc82ae85cf193c91e86d5043e1b243a683c905760bcca018247007e1c94388930b0e2e160c45683cd0ad60b844029413078a19bc31c8635007607e43968aa70d220b9c1cb861b114e412403685ee8d2333ec63042e785ce1a322f7ca4728da27fa2b5c6130bdd0aee10f8f950c4a1b54327874d26160a843858787083e1bac36a864f0cde472c07f424d88064d4a0f1d0231ffa3cbc7d690551a1236fa051c6910dae17e427b81e31be6356c8ff86c70576065c38f86ed115a15ac2f580a304991ac636b91068d2313dc36b85f90e920f342c88f5c8d0b2f9c637820915bd19a670a9367153d190e0f68ddf294e08ba1eac3d5172d18ce4c48e788c530d244d24525839a36c407d85248bd3431c55342738bd2428a130c64f1286098413994c909fa00d2099c063091604ca0dbc04f022a06dc0a0461f8c9a19bc78e8cac88032de4200461b852a391217cc0a905f1185e0f694a6836b06d41908e388c0317fc30080628a4b14944ca927c8c2b295c30a40b180360d7c93180b08beb133486944a7894e01a22f3c4af00d106f60de94c114d106f634e81bc8b8312b403445b3800603740ae4119828204642d444b5896a01a2260c4c100d115e60c7859928b115ce12c9070882f1f9c1b240e781ce2a9218dc31b12e904fe10488070f62105c09f8d3c8acb17ec11a45518da648bc160872101d10aee0cc82ba8a6304b41038d0e8a0f144c85a88f10b0a47445629329250513fe14f8740892b2924539855f14c50a0624d82812796125474e803102b6271a27cce6507bd13ce2798b550d362d4a279c6a90d462dda200c40116f5138600e948689bb1cbc03680d1078512c698584b089770d5c28384b180060372126c2ef049a186a1d9c6dd0c9e21dc1608e21077a246c1d9410d840a)) (q (ReplayFast.packedGroup 6 0x4b40d3823d8f56440497840e384f6000c46280e31186020c04387a3049609443a688da81c709ec07188d3047a000c07180831232267429888a4847b000c11e85fd24950c9651c836a81c7000c1f280e2862b000c49543098bb203d213dc00307ce181413d42f99a3a01a215dd0291f221044809427b847a1d22122c3551285088e11183a313d505168c386d305820512111c133044626ac0018983123222941db8937129e234c11e90fc844704cc4ce413d8112020c7298e248267000c1f080e3847a488203bc3150266005403b80e305762c12071c0e30267005405b8201062a04cc30487b5161504ce05b801504020c5403b8b01161a0f9c2e8860521e248f40cf40e381c61aac33040e380d201de071807701a204cc2e385cf144904ce06880770e6a21a43f980e3016e04cc5c68a2502920e2c1fa862b179504ce05b807701a200540998af9016e0344099886900ee2e2c51180b70e5e03441f3929d00e2181433482c10fe6038c03b801505f20524783838b071a0fd418484c702ee1f3413d87f91e2a18341fe40e381a201dc05b801515ee15945e2407781c6034405b813307ce4a7409e8ba104022e5405b8201057e0b04369860500ee451c5d1413d802a2bb2071c0d1016e04cc00a80e3163e0c9412280b7031a038c0688133027a2dd405b818901a20f9c94e8a550b9e13b47df91870496088a192c0b701c603440998c32848b038c06880b702660f9c94e8201064a0d041228c328683005458f424585820afc17c8425048a46aa071c0b701c603440998201182d038e06880b702660f9c302872f01c601c433493a714b10c96302813b08a61c8c95c42f987ce0f7417c872308a50be61f383db07ba0fd41ae879b084904ce1f3929d0689038e00a80e302662c64353873300062b8c8349273024e113c05e8b128267255405b40e3816e03441f3929d0c0a080436982c10aca0afc03b9147186901de353855f0e661f24439832510860be421285d524a900560dc8015040201b4977807700062dd450d8b4f142e083c39b8875100e1f0c5c380d51706038c227834080ef0054100806d00ee4bbc0018a8e802b04cc4aa8014868b0db458d8191078620341ee4015802a197c397817b068a1cca00ac01501aa0d14926873301aa1a4a1a2c00310d61fa41a286a71e962e1a1a2c8710ebe000c00a92ef16c62e1c382832903722d3a00ac34518d2035463686a725de00521a2cce71fee24b45b7834387ce164458d819112b2115c4064077833a02dc03692ef0686092c0018b75033a02dc0368077089e018c1a0cb6f0b220d042e1873710e6210c8a24343833a0aa624480b683830d240e08c3907c23f9c2019257020a255411341c18976070435b86cd069230e48a0831f1876160c376807f06de0aa200cc01921590a062ed8cd305023caa185d22711890bfe0478091019a033c24140078fc23a4c7c98f971c1e3d240038f9085bf0e041a242bf80661b4c32e82bf05090b7686e85ae850b1b1486786c8840f2dd450d89a7040e2a1a0decdeb090206f2118c7dd0c2e4b6a101c5e5122a39342d541ff818e46120ecccaf02e632120e8cee902e634ba0decd3902e63bc20bcc0990a6105be29393cb096d03de0a4847f0b9a0a047958e151d8103c60018b8681db147c2c2407b85be1242037c6e912120b7455440658d3e01a2030d3872319011e38d928e802f16fc2358cfa802b000c5ba40118bfa481c9d787690bb20fa42c891b6801b00340de8003080204b40938ad5002a004400b8bb10d4e074200bc017008e311c3508c40808f181400b8003080206f400a806d0b9e011c350873510d221cc3f9876110860e340bc827900de1a640388427044246fc631881f183d011e28e8017037a00540368c71008e01c4210862b18a9011e2e7806d23720ea439a886918aa1fcc05e838d099a19fc787401780da46e40de8015000613746584015802e1a9c00a8bb0802f005c0e881491881005e34e86a103a200560a48c468023049c28e81bd00061004036812d15aa005c657800d837a000c200812f025204b428e812703fe05bc0b0816d00222b540368017001a3c4c93b804700c1003628e81ff00da005c00181bd001a02f400a869d0d42315200ac0bd0a3a01b400b8605093606f400289e100c24ddc786807b09a6136c07b8f0f1e2208c403284370a660052030c00309ba314a006c1ff0936133426a84d91a5e34cc9bb853301e213740e8873510d24b8c3f981d9071a19fc185800c802f181410140118a3a07fc00b8c8101da1814008804700c2080e940815d26ce071c68a80c513625242030c1ff190206f428e8bf90b2202f44ae84cd09b234cc0308d2f26ee03c4299867b0cfe01c469d8d23081e0a6418c945f0686349469086ff05fe080c6354047a7563cd49b382848023320428e81ff002e06f400880471e6a0a1669a8f13053a1182023c51d072a1474640804726ee0ed400284cd08ba11b4697867f1a460a1444040118a3a18140ff8003037a00440f881c71a2a0e54023859b08ca4b6406280f902b200bc2818504872b1364023c0bd17f1004630281ff131a00440f881c71a2a011a076cad715a100466408d99076a0e540088d75275619f433f85931baa232c6dd4017800a1da48f3846d0bb21c6c38f859505e203b403682851902118400b918301ae) (q (ReplayFast.packedGroup 6 0x30dc5d28149129e2b041f386050cd23f9462885610df2126c2c28cb280cf1be40018b6f186e296406e80e318a24c845d280670292253c301857b158231641f386690d523cfa071c1f5264230dc62d847f14b203745d281490501019e6288c5f0ac2037424d806681bb29642e68c3681ab000c5b740b9859a0b447e140ab9af236fc3408dd8815315241d840a587da100c0c4824d039607347f292c7071d027630386d109ee0b4c2bc8591015625dc1c4408985821954319814527b50066052898c802f0a8c1ba8cf30032015400984e105e243bc00b864d2389021e225816902e634ea00bc64d05460992009c37508d60a8c33685a70cd6138423785a5002e01540a0811524020064679811700261614043839f0a4e1a2486986c2810f11ac2378585010b05bc03440138cda11ac335846f05460a7c14a82f1246201c4114856911b2183c009819500da17c46304017802e0dd42fe84e10032015417880830b51005e1ba81b5001e17f42d2846f0cda005c31182fc802f01541ba81410cd6003c0da82a308de045c33685a5089e021400b9201010e05bc76d90b90c7215242c4872d0d6601b43628c8105c21a8c2588b31185a2b6c538837f17c5021e1ba81b500d102161ba85fd00aa138400c8cf30c9a2db42c78070802f020c1ba81b5054617f432f84e100320154178920121d633cc08c857b0cda021c9508071010a438c311836124060a5413881bd0d1a476c03480bf002e17ba043c05506ea05040da85fd023219ac08b866d0af60a8c00784e100320bc49008cf305aa021c03888d9072e0a7c009808912721a0c2b140898c72231a009c1bd0d1a078c0348013095a24f45ff408781ba1cb2042c48d00e1020e2d28f9c810307f4034402581c6009443583f701060204071802510d61ccc35389d48103038c012886b0102278475c89d5010704cc207874d1f3a0cc418a890f0e9a092c1b5408193ce04cc698890f062a1ecc4ea800f12aa0fac4e088e90f56489a012c003004a038c1fb8081049602246a6817f004a038c041806301521cd42e18133081e159415f83e5058204f418b809d0e421de44a140838266103c04540818fd202e404080890da6038c1b18083016e24743278261285e1842041c0850111020604180b901121fa4099840f01c6020421680b70445020e05c8089058204cc20780e30e5e020c04380af00e238b205cc0250681022600180d5011200943e880e3017204244828dc3120104260998083010e48e44908251139102e63e880b881ab1f443a6824b000602e60d687e9034d02263d480d5004a000c08480e3017200540a5874d04961fa41b18088829704cc4dc922711b50426071800f0212052c4f0837300d2490c4c5414b8d9a038c04087330d4a107c034410981c60fdc05b40d58d9a10cca09802501c609ec0718eb901aa278205cc13311fe489c461402580060094495408991da04cc0718b75002a0c2c219891c810b159448c40258fd23b0c04480250172038c3e88083010e1d34031808507ce020405e8191163604ec09a880d23f600d2044c0250172209c3e880890106021c227862f0e9a0424408850f11ed042641380890106143c4bc40258fd23b0c05c802508e2388408484f70fa2020c0438084821311c43e88083010e294402780bd010b268440888fc804b02043f4823d0c061b4405c8085006600c42c9802504ae13d432d845f089a072411585290d1213442d640858fd202041b2812702960214178835901c608044ea40858fd204cc0718365024e020430180b9081e1cbc04280890b5e064c1638035021214640f4815300e201b47b4415381020b1c01a851903d204cc0718089265a0f4c0c68153033601b4812905908223ec20f4c133010a02247ac932d07a606340a982ba8213021404181091c0a0f34a5d410981020b1c01a87e90266038c1b28127047a103c3978109064e31dc360835b00e1042604082c7006a0b1430187e901c60d9409385af08ca475c11e808901060f340c6819b00da042439286c11cb5066e099840f01c61cbc038410981c61cbc036872b0c1e0e5c2f089e1010635040a686f70211064e30187e906ca049c2d783251fca020c04480871c6613c43f4813306ca049c8eb86030b5e020411e8f1d0296119415a90b51c0638b40c98171006a066c12481f303d20a647178e0d082238aa0c9c0870106380c6c38df10266103c0c983551c1a089407e837900d10d563f4917311490c9604480870a32334211ec72306ca049c5618d19101902e60998875100e1fa404082c101721a3c761850881731fa407180b90aca3b0c03140b98266038c43a88070fd24e0412580b900c61c8c3908365076626fa0d3c36311d904f6099840f0da60b044e58565064904ce4a980e3037227540d38133000624843a6824b04d20dac48241338266254c07189fb28ca4f743a6823d00da3e7435b90b50c32463c4f0945f0279069e0718953034e0fdc068813306aa26821b5c083010e1e8a1aac0e3034e1ccc356920b00d104ce099895286830fdc071423d834e08f213dc9b9216622ba11ec73301c5088e1b1891c834f254c0d380e301a2275400194ab125506b6041808705ad069e25d895281c7069c11188950006244c071823d034e088c44a80031226020c071812d010a06b20d3c8bf062a038c0428083040a) (ReplayFast.packedGroup 6 0x319c36f860300d21744068815325f63efc093824b1972008c6d08591017a31e47b593751e6103ce0a9876f01a20cec079918b17ea5182079c0690ede1cbc0688c67184a17442ad90f10c1217844978c58804b207440f80f303b600920a9c00901a22df20a5c34f155612ac2618d92828b25542c2413d8ba601a2092c3e704ba1814178940b000249bc22d8418814b088474c8ed3014a465a07cc44f08aa053c03440978bfa451a00cc0030706006405b80968117197401782c706ba03ac48d8eb480cf049c69e401980320e0c05b872f15a6019c612806301162cb47a6809900e2326a045c24b0cf21b4c045800316fa45947df8c03067e0bdc647408b8e5e05ec8b2863a80cf006433c872f011605ec399886b0006019a045c383016e2b4c0018b7d00ce21ac39a87330b86238c4f48c6680cf0e0c05b8b7d00ce1fa41b1824b0115019e0338383016e006433c8b2d01461b443978c7902f60ca439987c91dae21ac2ac86e10fa2019c27b86c709be0bba00cc383016e006407c8125027a31e4356806905a6316209ecf9509ee019a092c383016e006407c8655000a018c092826707ca250c1fc8c5909fa2032092c06304960e0c05b8ad3184a03e459681250fa644041b1863a824b02640df82d706520acc4848c788223326c14f8c9881f30e0c05b800316ee189c5664019870602dc399886b0fd203e48b290690496049c0318111138a2b34978801903ae314a088c38322ca092c03186d123d641a409380b70e6621ac3f48ad325e200640eb8c5881f30e0c00180b716f903ce079820d0c6100a601483ac81ef038c5ba40eb86ba47ea070c26f0e99032ea308062818733cc13640bf862e14f205ac2291925001e003868b007502ae1c880aa812b030c3b640078f2602549ee86d5017e119c07c849b000e02d4397865f0df20a7c150873d0e3240042668d932076121c72040bf812a1e4c14f873d0e32400405f826f0daa02d484485a1028902fe04a86d527ba0d2405a8793053e1cf438c9001017e0a841e48bf2817f148c86d40078daa025405a80070692003c4aa8228816b13fc93d4007800e02541a4937b0d164ef40f980cb0672085451c847906961b54844800f284e50bc178880d006a01fc03481250b4a0cac03c8386800f0254003829f0f25001e04a873d0e323f1c15090010daa03843a0847926f6098c1a5834927ba003c2ee85a522ea02d40ca828926ee07c40ae895b26e22f3419b8006812b1b5438b80bf012a136c0808110812b02fc04a86d50e2e1344388854b23b2204c16c40958daa02547ce80bf0daa1c5c26a800301d61ce4327874d284e2554a418043027903ae15780eb056102fe36a871723761cec38c90010c324f748c787410e224c2c93d826f052a0a8c125929526f642240018559001e0774345814b02a6049c70a88bb022a00c42bd884508f64fcc44393cd14b22dbc1b487ef108602fc183844518b62af40b480f707a905a66098099162902fe2e685d3017e304c58a80991569054e345873b0e32077436a87170e224c2c93d874105464dec007857b24ee29649b8888702ba10120a5c68b00d1051675e83bc82870f040e040c391aa030a085c3e7021504fe35694ac81f30ba407c92d90ced04f623a86d5285e003c4b9829f28562032099c447169d04be36d940c825301b48b24025804a448a08cd37714e9042611488a68177359c05d40e396a22d5a06eca391295016e4508694804730dc0718c5100ce31840118bf30d16037406a8ba500062dbc4da810918be04645908a590292253c2e48ac10c0a0fcc02d866901ea3cfc15e8bf88233019c63080dd00462fcc3458c5900062dbc9c491bb18b504260718c5100062dbc06a8ba512aa2b044a78a5881c7019c630802317e61a2c62c800316de03749d98c5b21f201d438d8127251e0d9422787ed107648242148c5f0c162c8206ec06718c2008c2ee8bf281ab019c630802304b62fca033c0d500462fcc033920b18b1019e0338b21002a4bbc0118bf30d4e1a7462f837318b5019e0118bf300ce01b49ee8c590d4e01dc3058c5e80cf019c9ee8c5880cf008c5f990af0496019c30080dd01c61b7c057842281c7008c5f980670bb226d4857824b01ba016c15f80f481bb08b4031406787ca42bc0338bcf0e6621d412580dd0c0a41f206ec02317e630dc62885c71582018c07186df0032049c09f4067a5360342011c00316de037452c806718c20424560843f00462f3c0338c610d5a1a9462f86b718b504260118bcf00ce31840018b6f01ba0424125874d18b21aac9778737164221ac19d918b2636305a084c06718c2000c5b780dd1f7d008e0338c61000629645b780dd00463144071946101ba1d3462c86ab25de1cdc590886b10ea4c6c4038c1712524bfa071d4411581008e0018b6f00ce318452c80dd0e6a21ac3f4802325e22b02011c06718c2000c06e8b6f136a008c62c82f30e9a317c12586ad1b01008e012800316de29640718129025e019c63080dd0e6a21ac42489af0d56042460b90af1bd21154228824f18b61d440a1885918be1574011919b11060c142a086e682131cd4435800316de381c59083f30dbe4a42071c06718c2000c06e8ca680cf038c6288c3714b2000c5b7806718be4dec5d2894f12aa2b02071c5db01c5019e0018b6f00ce4dec2ed8c5114b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a20c7c7430a4900b61f2802c81a7094406986e1297a0acc23940b9831e02e471882cb1c7502e605c82ce833f000c006418f9f8638741668fcc81633b3c12f400187ca022c04880ad0a3200d400081150161025e16083e50db2025c76441298ab601a204bc003012e0fd40e4824b0252003405287eb0aca05ba0c5c18f0045060e3da80228017002c63d414b8016052a08cc00b023105ce0058a7482df002c342413580163202099c00b03f504a60058c608223002c67540e1801627b206ac00b189503460058b608187002c55840b780162b6a057c00b0d5d029e0058b34814b002c5f340a38016320a041c00b186101b60058c4e80c7002c637405f80162ee202ec00b176900660058ade802b4bc409681a8802717dc011400d9712002e005800d00c6028c009400d80be004c00780af00160034009800f0032005402e893b0f59017e125800b001a005402f801900da2e9c5ce818280db02bc02fcf9d02e60fdc43587e904960d8c2358069001a000c5ba85d102e601b4005872f0bc208a41038fba8027002c053801308de0b8c011401380be029c905801280bf002c031824b014e04a40b94013801a004c053817307ee21c43af806d000604cc5c34013814e05cc052800b0006482c985864f039e1d3407082f100be0cac7a680b70bfa030c50284190026034401185010a2246d4041819917de0e643f040d1814a002c541401382e601b4005872f0b5616a40099048816f029c052920b02e60cac034806d0e5e16140cf826b2949029e05380231cc6002c0d740a78016018c05380af87ee21ac3f4824b000600541b18b7c814f002c03180a51e9a003400a8019016e2a4c5d68af117320ca404c8110814b08d42fb800d00163d1c0318269002a006406a8bae811f07c407d408987e61b7c057918b10fe029c19f840a804b13f4011400b801a0084005802501aa0172005c02500ba0d5c1f385910686002c975819103160a9c28084090ee6434c075813526520e8202fc3570e4900960da800d07ce4a741a28022801b003425d805c801b482c0068955222e0094031824b03a6060a012c00d222e321c02e895500c60d24001860b0bfa3fe42ec8277196a0504008400d87c2000c05280d127b200341cd805e801b029406893d905920054207808f191e1cd443888730ebe210c535800d13a2319c612802518f1003600a80a501a24f64647873510d61fa419d83e100061cbc00286d3058205fc9eb824b01121004006836681a302943b78015191e05bc31d40a589760054052808f00c6092c0c185c301a231620c1c0151f7e18ea068c08f00c6410c001818324ed029630284bb00ba069c2ec80d10149069e30281a70be60d0a0e9c015191d073e1638652834f005462c409d8e4a461c4a1844907ca250c1608fd2811f054c02e40778b22008a00ac08f00ee018c77e801480ef092c03b8005215d01de00a825904ce069c245865f013a0c2403b41cda5462dc20e4cda100450006301943d000106e627b8022811f06e4046808f1be6008a0e2c68f11b906e600a81cf004505a62f58022802b06e400a40fb88f6008a05ec613004500560b4807707ee01b400a9273215e113c1258023017a002c5098b2912a22bfa05ec02300c6238407d9181017905a60b481b581a2008a0b4c65f0046398c0b481af800606ba0b4c5910cbe018c821800302d2060c3b441af891e054c2c885b703a506b6227845500d21dd401141a784960aa20cdc5fb0045065693b8022816f02dc00c8b8e83270fd4085418d805e258a0b5c78f0556166c0f040ef848e01a204dc1c50176026c0778fa91dd205ac6a9418984a20f1a0b9d20b00b9009640e8d470e0a150c1828024821301c40844153800611940e9802282972da40968ab8827f02f4011412583d6071a02ec09d00ba193c8ba813f0329017602e809d031217f40258b7f1f3a040400181250186030420c864b0c8e16947368bef2761017604e819b0bfa163c04e8003024a066c061805d08ea05ca02ec09d0312064c985864f0d9e066c0a5872f00e2054c0c6828500ba2fbc20c418da616193c36785fd031a08ec1788949034e05741d59290834f01a406c946f1bc1063600080bd04760a120a5c1250e5e01c404e80030c9e520c0b986cf00d216940a5818d0aad066e0cd813f82a6000c04e80690bae0fc409f8a1a8337064c0cac1530b0a0624125800300d23efc5c380f70d5a33a20c9c32b0139063624886890a9a1892092c18d013a4c2c0c4800302e611d40c9888d026a04920c9c88f013906369ee809c83131d3404e41818bf2008a051c0a3004505ce7ce809c82a70274397930b0e9a03cc32786d5211250bca1382f1101a4fa2079c6cf1f2a1ba471c9074813b008c04e80b700ee034673183e708fa4882065d03f03c1027604e800300d22ebc00c8b7d0196233c97d8127054e008a065c9d700320d0c011409d81a23164068815301e62fd497d80090bee032c09380bd013a05a41f68191268d02760a980d101e62fd40b78c01013905a62c885f702e503ce0688069119e16442fb80090196054c079816902e7018c0c081ae82d317dc91883e11cc611f2079c5f72462164407990810442064428d949a81e703440b740cb82a60344034876f01e605a4031824b019617448b286ad0a6a1adc632416f8de22b4a0b4c0d10ede) (ReplayFast.packedGroup 6 0x5400284d709aa11b4265802901ea0a1c1e286950e161c1c15790fd00e100a600a846d0996333c22e84d50afa135c002801317ee1adc19681e5050e00d4089810902e5005e08e81f2802b005400b8029013605ea014c003002a005c031800d00520724053803f023e11bca0c8083003205e40b9403f800600340e480a7089e11ac7a9800a8053000c00a800d000a113c014860505e6047c00584d508da01ac0538189024e00fa035c38501e900a600a8003002e0034002844f00d6047c005846d08ba15bc2c08f53014e025c014406b803205bc76d846b08de4f74644808312ca029a01fc07717ed005608680f109aa4a5401f85750ade47d400b8559089e01ac60e800316ea298c7a98b291e32519c56592f1002a1fb40be882b01f6142c00984e90c2901ae01f8955007e000c0ac810d01e2135488d8719252a11b42ba91f5012a0e0c00b86190ab23b6c114946702ca004c5fb84e10282045407d860903ba18b4148883f1926330465e87e90432110c33f806a82cb004c8a34159821a00fc227800316d63d4c58e8f19067e3b6c8b4410d807e025400b8007000629ac5be8c4518ce253c08640f1807e001c04a8383002e000c85b80df01e229ac5be8c45029207a45ee8797021b255456940f180ca31245378b8318d2253c4aa8ad880d73d2c506403f807e005c04d8e23002e025401f815309aa0e0c1b8815d18da313453985c900d5026e2358dda812b00fc04a8bb726f6026c85b80df87820c7a04dc007175e005c04d844f175247d403284d501be08a450f8b9f0b922e444cc8a9481bf3c649d5812701be062457a40df80062cfa04dcbb3012b005c10d403f807e025404d869b26422eca04dc095007e026c2359321175d026e04a803f0df2005c10f858508de4c845d54095807e1be400b85dd043e075c2c2846f04362eaa01fc6f9002e00fc2c2846f03ae087c63a403f87061be400b8619089e054c26a846d08d611741b8837d252a103401f869b1856000c5c18be10df20ccc2a88ad908b22cba01fd2950c7600fc5ee4087810e112c7a081671ba900fe63a81530df20df40b2838306e24a542068c67000a00fc9b28a6b041e02540c98ad2812b043437e8cc8807f025413c87ff041e29aa00bc619089e005c26b84d508da11ac22e803f0136037c31d869b0eb1037e2be80f0813715f42b6817b013601d40938c75082e0e0c03a8e15074631140ac8a6a813701d409383831c2a0e8c00280df0d3631240ce83650fce1fcc537879b0292064c04d8ad903b21e5a0cec69b07462f8206fc075024e0e0c70a83a301be2f7c5e48a2b082e05660a487f31cde026c33f81d11e55037e03a8127070638541d18c4d18fe0624599812706ca1f9c3f985fd000a026c32280bd127e29cc05d81490f3639bc2089356807f005c2be846b09aa00fc990817a807f15f45d98baf0d362eda00bc01723ea176c00185fd007e003c2bb81df0de500fe00b807521f21ca470a81510bb6186401f8c49176629bc055c1e902923cac2f38d34807f005c1d18e4f00ea43e439485db21f617f410f80650156026c01f40ab88de31e201fc4e700ca087c0a885890d6631e401f82010cf6179c6ea403f939a00fa04dc639020a00dc07d403fa31e087c70a81510006188430c84e70b12031c06f81070d664f3401f866d05560a4412084e10172067404d8a0e807f087c002927b21120a5445d80ab012a04540f58f651f52395c01f81a1042d005e002811f08ea118c00b86350d9e422401a819901f5005e08f81f308c611d42fe80050d9e42244228949002e1d3208fc13500ca002a08ece4f0b4a19040b990b726ee07dc09a811f0036007c0ad872b0239047e72780050c82169485b817326ee07dc09a91d90446047c00581d70b3617f40ac857708ee0634220815b113a0e74a0d4159a16e05cc9bb81f104560634a378158823f003c237811f151507de32085a5216e393c0b9937703e247642fe821f00ca002c007847508de0354001926103c20444756411d8c82169485b8e4f02e64ddc0f891d90b36088c08e801b02b2056c0fb889e823b18d43208005006a0474392864d001652840eb8e85045714843f081c7016d088e01783c502b507ce85b81f3044636642f391d9206d088e85b81f303d608048ec8d9283e707cc85b8d9d044641242e091d92075088e85b8d9d045a10e20f9d045044636740f98207209240ec11593ca8447011407e8f9900064cec8228e4f02e6088c81d84a5209208ac2d281351d6607840b0814b04fa3c5a115ce4f0b3616940b98eb3045618d48ee8637208a40ec7cc820702c2367478b804d0182460c43d803116e108ae11d8d9d045608b42fa8f992076190411ec207208908ee2fe90c7216e191a111d1d321a647740648223008a3674115c22b1f3208b672785a502e605b4759422b8c7a166c0b442238192411482481f3008a367210ac747079a074a057c49b015d01a62628068841b12740344207895201a2100c4ab00d107f6250806883f7158403441f3897e01a20f5c4c300d107a62e6806883c311fc03441db8b8a01a20ebc6a900d1008e2f6802283a717c401141cf89f6008a0cbc197004506d62f180228333066401141918322008a0d7c597004506a62cc802280c30dd4030418f8e8a063a013c0270c65069e9ec849e825f180c09740a9811a)) (q (ReplayFast.packedGroup 6 0xd5c93182c107ca414c36982ff006a048c08d81cd01d2500402781b30231013e14d829702fd00d61ab926305820f948298eb70da60bfc0b8824501d209cc0e6402d86ae498c16083e520a61b4c17f8115005a013c01a8171011603a4395809c815f009c1ab92630da60bfc0cc82c11dfa0f94057808b0d1e289a057cefd06ae0efc1c9809d02e2028605080b0804f3bf40004025858247b4012817680030b0436982ff07ca02bc39086c9016e0f6c0138001004b0284012880c804f0b04390820b230e45a485f833d032e009a05bc0af0da60f441e780fa80031b4c00080b0815f0b0436983e5062648bc15b80c7277a0c8c17a91690d8e000627a80008047064401140ab830206e429440a983723e5204dd279001902567f28efd01c2024a048c09103a5024e1f3819100ee115c30283e70322024c07589f125f1024e0d7802503a501c61f3929d0c0a064403b81d301d6115c012888080b306440c740118ede079c00183a3001a051c1d1800b0022029c041825126061fc40d6865680533acc0148eab27963ab42f384a71a1a3abc0808044805312cc0fe8eaf1d3a3ab200bc7d5037d004600b81df002e07041d18173002e003c038800b002215642be8009029601640f480f9005204d408f81e1011f198c40c806880531adc00b4011802e049c00883a302e6002401440718c52005a02cc08f01a1005e0938059074605cc00b8071000600a2047c12d018501c61d185fd283a08841f6933b039607c408c4017802e0e8c0018221005205ca00bc071011e049c00b807711a1005e2fe80710c8e0e8c0938173216e005c25c407180e20ed47364087810e3e9c7da85e71aad021e0438207094e3572043cd5309823eb2038c127074605cc02d863500b217f403888d10e361c8c1d3808705be024c0b184b5041a354a049c16d02c234b41068d2e810f0164093807111a21c8c2fe871b074e1c7c1d1817300b618d400182a3267650740888673010e002c0b081d71e4e3cec1068f2e810f19cc00581d71f6a3e8c1068fac80e3049c1d1817300b2000c038933b283a00a2038c12700b247741d1817300b618d4035c2df0972130425380e480b717f42d8864b0c8a42dca3f840480b3049c03b87688023481c008842b0e2900a6006812d0031006e78881611f2500168fa864d0e4e1c942318475000a203200ac015002e1c9c87c801b000e026a00dc01726f64764014801b00b2181400a800500b61c8432c837710b62fdc0c6852100d605740c5832680df283c0eb8a0a80d70ddc0c381250571016e00b80290036016400a872721f2001434b82430f160c3402d405d8422179c05c405b80ba016c392405d88ba117c2c2405b8c0a00d44228121022e1774173818d0a42071a02cc015002e1c9c00282f123b24c72014c029002a005c26a91ba8053005c00a81ed002e01642d0859b0a0e00a40e94059802e46ec00a4029802e005439390f90052454c3c2850720f60432029c1990f4900fe4dd81d701cd00a600b830d0029006e00b846d002a1c9c87c847103da161200bc015003600a401f846d08e211d402b805328de002c8ec800303ae03545c3817300b209e4146805d002e507473780b70c7e1fd202cc00500b61e3a01fc03f08d600543268463000a0164395828e80b300fc235802903ce005e0148071002d00fe0148015007e10f428994a108ee1c0c02c857f00ee17f4002806b03461a541dd80bd01f61e7435f857280d701dc2fe828b050e0c3c3ce80bd01f5016601f851309d2002c22780590006003404180190126029a02cc03f087a144c0378476807f0164005803f03ae132c00a802900de002c0eb85fd199e2fdc001806a80df132c22e84d5005215fc0a984d7002a001442283c5050e1a54037822107da069c66a80bf015101be038882480b3002c01f81d709960054014845d09aa135c002806f108a4f641e28259050e0162037c0150052002c01f81d7099601bc667876880df00a400185fd0b3e01ae0a0811503a5016603882ac807f006c05140298052006c01f858d0b0a11c4289801523b2333c5c9810c807f132c2368015199e006c0148153259e026c26a84d700160054227801302a6253408680fb0f3a16ac0938003050e0aac12586570fe20d9c0064029802a151c2a58695051a151c06c801b0136002c0b990b7005216940ab803f03ae017405580d4807f117406c802902ae169402b90b702e600542a3854b0d2a032433c8005050e211476d822701e2021c453840f053202ec37e882d065e02bc3fe87e4805342dc0b980150a8e152c34a80d9000a00a401f846d02ba1014870828701e900fe00d801501da1614143847105f500a626a85e0803700a401f809501e6006c026805700b2032406c857102be05cc2f082270809016600a80f323b201ac02c80290df60a6400b405981e611d4005805908e200fc01480150b0e04240378c9c82133b6c00180830032003437280a681e70424014801501e6003c56291d110ba3e52079c10900524dc483d801523b2333c089800b01e64c5a089c65f158a474442e810d802605a2084c0150a263e52078c173045201c445385a5023102561968014807f181401f8471027632940c883e7268d01ae34a870b0f1d00fe0028029002a00fc143806b087a3e52035c2f308ee21142bb85e0807f47640f280148053) (q (ReplayFast.packedGroup 6 0x1460048b4f00a22dd41048075002601b203ac30d001501b6004800b17060144114800716fa2dac8a3806d02a60784032806f85aa3eb2036c00900162e0c5b5805116ea286c2e48229000e2df422185171c3638642ee806480a3002c2ed85fd00da0144006406d8016176c43e400d801a002a033c0750015014600580090bbe4ecc141807d0afa1d0c610403da6f6002a014c73d0015008e0cd80228037002c9828c3d2075002600583c100110016002800a8013002c94a8067001200f476d85dd2676006a004c00b252a019c2d08da50032002c0339295001242dc00a85a10b4a00f42ee83a3081e01440768d730b0a454c96f85b300524aec6ce8f991e2e47c4109405180164dec04a401b8016019c94a85dd260a0142004c00b00da006c9bd8009141e0d2461c4009801600f494a85dd00120e8c0a18af316322c94573894f1501006e005806d252a1774033878b2796169401e800907461be425d806f08de02345099035005200b4863887b003501be00586f900ce113c94a85dd0746170c04c8a0d1416281c504806f03c207ec047409980164a5401e85dd00120e8c04c8b2315ca2bc453f894f162d02660eb809b165101b600583b700161e2c94a80670b4a00f42ee8009074601b40a1809908de00a405080a316ea038c2218e42814704b456581fb208a087c56c40a1970e04b456e409980da002c0a192950bba00243c580670b4a113c01e83a300520264050812d16ea13cc04d40a181de2b2c04dc1fb2089026604c80ef159e0fbc5464099825a2e1a036c06d2022002c033806d08de4a542ee800914361e2c227809907de29aa04cc09914ce0194536409983ae14da048c02f04ee09d2036c00b252a00f41d1809121c246d40058067252a431c01e83a31bbe1e2c036822e812b002c3c580de8123002c94a85dd007a019c3c593cb0b4a0e8c04893550692518a048c31114020a2475f8e55034a3e9a046c091011a0c42048c129021e2c92046caeb15c22c34584894f14f101a6455808a80cf002c1e0806900ce11a496d923080cf002c94a85dd068e019c041d447027d019e09f800b0106106c1db806707821e2c01e92950bba002427085a304ea1d2436781848107002c0348067223a1c6438d878b07820edc01e92950bba002421789ad0e8a16bc33784e1030a09d2034c00b007a0e8c0348ef700db466407d406980164a5401e83a31bbe447438d878b07820edc2ee822f04620b72033c00b0f160f041db803d07460cec94b8643112d00f600583c10079017e7f28144807b3f9400580670c0a017c39e871b0b5e04ec1f68749260a4a542ee8069085e10d449182ed29020f4c01e82f880d3002c302805f0e7a1c6c2d783a300d1019e4aa800b252a18141f687490bba0e8c031c58522a6145483d808a80bf18141f6874900160f0400583a3252a17741db93051e16011418f80ed00a34f2c0288011805a004481d40519b3a364c00a802c806b0f941f3813880334c140054011898240d2007c00b0d16001c2c2400d800e1e24379400b80164f7400880a5001a002c028800f00ee16ec00980950e7e020c05380190146026408783290016004465180350d9e193c09840518026003403b80950e7e004404180a702de006404c80b4804b18740454017811a0242006c00b0db611bc028400b802201b404a8011001605bc00c806301060b2404c809a8017003400b814f012a006403180830022009405380990152002c006806700be113c22e930f080e028c9d7837323ca327a04bd0d301150036001800d0016025c03180830b3a3d4a04bc01100db009405340178022009404a80a700c6005c0334063800602540088025001a02840a9806d00c602a40b781db0f2a210440d809681430044012800302e602540a9860300be00440a6807b014a01b400c81e9040a337c66091b5012d019e00880a480bf025402f80a10022019c05380a5002f000c00c8083014602a40068329002d019e03380a10022002c05280830032029c054809901563d4433387d909d2213c208801300ee02b2055c019014e020c04c8011001603e40b7809b8022004c03b873f0169019e0508011001602ac05280830032029c04c80a90136113c07c806302de1054400813f0f52019a054c0a70152002a04dc00b0cce2144001809a815b1ebc0d581d281570284008800b014a020c00c80a3014e0ca420988010fa206fc054c251033d028602f80a1014e00440a9800b0da2029409980a303ae034c0cf40a182a602a4099405f804a0046008805e80d301dc00981b1043a03ec0e980691165017e04a84bb000600340b9806d00c600644a7805e813b180c03b81b90c2a025e0dc808b80ee0432034c0d7221d01560dc852a80a306e432781810cea02ac29684eb00a1013e0f0821f00d1005e00b8362806b159c64c402d805a179c2538d96805b08f46ce4027841a12d46c94025804e025c3c88efd07ca0b040bb89cb245e0f6c1af802d004a03140e286d9067e0bd2012c9cb0dd61e444568335004a45a2016c2c107ca470c0da8708804f3bf4013835724c600b46a6804f022a015401a404f805a45a46a6829f005a45a416083e5004e414c6a682a106ae1b4c17f804f0232040c2e582932801013e0168d4d004e0d5c9318efd0236099c01a402d9dfa00b405680a0805b3bf4013802d015e) (ReplayFast.packedGroup 6 0x64406940378096181403b8036809701dc009809b006f16a42d580370095026e04b80a08133004c03b8099015600dc2d4409981fa01dc86e80450b5d02464d380a6805b00b400a84b88087010c007408d80ee004c869808b0aa6434c30a406b8156004c26b808c805b01ac01682de811b16a438d80b4811317f404b864a80c30454655403591ae042200dc0ab006a006a027c03d256500de0ca845d005200dc24c861923ca03a406a40378b3e11b4027805100ba03f401b801301f6074c0f7854f236622cc05180bb01a21de438e82c280230184008407d81d60042038d18d0021017614e801080b702c40084057854a004202ac299002101461518010809f012c0a9845d24164c9c08280e1006e03ea025c0570006012c86e802901f60384042404b83623932019c0ad23c100a6056802901ca0282016c02d094e1304688402d9a36081c762402b80ba235a014c0bd017201d408780290c0e46fc36881c3005500a630282e50042024a013c011022202e200dc01509c5006605480f501be0f62008c03d016e02ac00d8019000e0044001887b02ba056c04880d7067e08ba00dc01102ba03640ad8029015a035c37b802f05221c6400d822f01e209d416d82eb0d89006e00880b7015621ea008c09b0032006c0288269000e0154025805b004e00440ff804e804f006c0288269000e02cc24b808f055d00460168cd7004e0044019405b8096006c0288269000e031c064822f092e029407f404b80aa014400d800700964cec080812f00e1014600d80510ce21c6401440518136006c02a80070db601c2027c0a5045d006e04d808d0132006402a80510036083c02781e1022e2ebc0328f99022640ea027cc4500aa026c0278019011a047404c801b0232014410780b70b86313478081fb12d22c7466b805b10ca092c2c289291575013e04c80550136014400d820f0232023462280651e023c5c7cc8ffb1e32028200dc09b011a006c08d8c448037046402a809b00a2023400c80b70b86078453580651e02284c00d8a7300fa07ec4b486030dbe335c027824b086203e4227808901c63e3a00dc6d90035047610f8e228237019466d41198136023404c801900aa000c59f8a1b00a2000c1078b6b022f07840a48f0f1dc6044e06a8496813702ac05b408d816e02ac046801914dd023604c801900aa2ecc6248051041e000c5c180b70292253c7718ad9011a060a04cc0a90132026a027c04f1032482204cd3a7013101c62c2807119ad029608380a480fb02dc05585850622335a02ac097016d011e0238a8c806740bc0228d928057060402a401d80660074015880d005e05c4163807d07ad029e02380a680e301c40284035802612648e585930b5100260048034807f002401f400180120002005c0090635001e003800a81bb002406e41118606002a087c00905cd04360aa800a8213002409c41038a0e002a07cc009074903de0f6800a81eb00241ff40f380123042078c009146100e6004803881df00244dd4037801200da073c00901cd03ae656800a81d33d7c005403b8076002a072d0f90015038e004946681c300246b640df80122882010c0090041036e00493cc81ab00249f140d3801248ca068cf4f0015030e983800a817f002440440bda37a002a05dd0fb001502e68dd800a816f1d0400540b58e76002a058c739001502be394800a815b1c9c00540ab8bba002a054c0091791029e0048a86814b00241a640a380120892050c0090451026e0048a2e813300245c840978bb6002a04ac04105a21efc8b6875b0fbe09540eb87bc811f0024466408d8012276a03ec74501d100c6018819903521ee411c81cf042901c60fd93e680d3036406480db0a9201a2036d1dd012d01460058051000e319c0368065061a31a2036c00b001201440038c6700e2167460e8c3f00062dd45ec8a6300da4dec5d481490f2e35141f38aca80e3002c0018b7500a201b463e800b0012298c61f800718ce2f641f7814916521e5c36c94b715950146001805100df0024038405180122b2c5ec800904520024005804728ce0144036806f025a01f461f92f10fde1d840ba814904a62ea203ec06d00b607ec626894f176e094c005406f94e6298c53781fb0c62211c40387c31426401c53581d7198d01b60368a5303b6298a036c1e900f901460049467008e19e4037805100da0a240f0807d827a30fa036c00928ce19e40378cc080a301b4028406fa1a6125c6b482d5019e032406c87430aa901b633c828903c2313461f81fb00b718c431f883e80a30144539821f1f5901460058f8f1f5a087c6268c6d0772253c5db404780a2286c03e820516d62e1c0478b83008e07a410f81e100b601b4046860300dd01b600580090bb60ebc7d4405b801600245b58b8303c22e1c10f8a1b03d208a449c85db092e421a023c00b0012023c5c18051170e286c03e82050d162df434d805b0452002c3458b7d0bba4dec0368f4f089e011a02dc00b0bba004c5b58a1b040a02545ba805b04fe4dec0ea8b3e811f002c0048b6b00fa286c04785dd27662dd411480958b922662047c00b0012023c0fa8228811f002c0288b87011e10743938a1b00fa081487c85851985023e0288b87011e075c8ce8b7c811f286c03e8205198d02362c280f71f6901f60048b4e80db00245c38b4f0cc6214400088071a7d)))) (q (q (ReplayFast.packedGroup 5 0x224004800d0b12041c005400d8012008c0038089012e01dc94785fd0176139c28f85131ce1002e011800701ca02bc0338e15012e022403b928f002a42dc0de800923b2000400185fd09c2139c2c4894101b60a4414481e28013001c0008003012e17f4011899b0019000600380e50e3a02bc2fe8077012e2454947802309ce1914410845d0002002405f831d0186000c085820307bd00060038023011215fc2fe882101ca1c7405780bb0016000407987450071002e00385fd00462084072871d012e139c322808907ce008471b893f007100269058023000e022404b8077251e42dc072871d015e02ec03385fd0c8a000c90e80090406138400882ab009e13e2004c0e50186054c04940078036005c007800900ae001a004c07702a2040485b81bb0b0d001e007801700a24cec00d849700de007400c800b000e07847ec8e5920460b44084800911d50076007801700a24cec00d8497004600a40158f711f063e9c70b805d003900ae007801700a24cec00d84970046129c7098f6f1f023d5c02082d10dfe01747bb8073060208cc8a6809f21ce3dfc7d286bf1f5d00a60118cc6803b3de41808233012a1dfa003c21f00ca039c00380ee8037005c00780c9008a020a00bc06f00ee02ac00989150b56005c00d80cf000600c40a0401b800602ac05a80af241601bc007801b0002004c03b85ab00a2005c00e8057024e16a4227806b004600a4071837a8053011c63c818916322a045078af3129e2c9200ec0770156004c2d4845d0b56245437b831d019a0c8409582390ee2018200dc05700d630e200bc0770156004c05a80af01ba16ac48a806f0006393407d400f80ee004c00b801b01f6022c0cc8197102a003c055815309c611b405a879d09ca05c40578069047e162c1be80db0039003e00d808b102a03ec0cc806f002600a4016803700e206e401b8003001e06dc011808100f216141a9923d02120f34015400f8a26003c858403780ee16ac2d7804300b6144c0818079247a2aa41e586bb0e4900b600d808b102a008c043806f01c500a600d808b102a01bc01180690095006e03780230036154c034804b015604da00dc06f00ee004c00b802300520f8c01b81d3102a2e4c30e894b03f20274016920b0156138c09b80b5122a16ac22e801b015e08e409386bf037a0c6450d803b001608dc50e403b80463df40779319001100b62c38085007600b2025c0e3010d00a60148037832e1872016c0ab23c6008c8b780871bee0064073800b0b4a00b40f0821f0622420a014c0130e9201dc0e9894b0b79008e03b80290132012c30283e7006e025c05580d500be125c6fb85a50046) (ReplayFast.packedGroup 4 0x1dc004800503760004056919d0c063a5c68c80b5017a000c003848f001e474c06780c9011e2034022868702d5001600080bd00ee002400985af00da01dc0098007000a08d439f4005802608d40098001015a0394008800526724d0c0124015804e0002008c077001216bc00080ad019619b403e400580ee002400985af001e003400080bd015a008c0028ac521ca005432a80870d2e01540084005800e000405680bd01ca008c086800500aa235c02e8109010d005600080ad00ee01341fd800100ba068a008c007000202b407280bd007e00d2006c00d001f01d4000400d8012000405680e5000e02f400180770b0a180c2478d19037603b496f880d1bf5002600080bd000602b405a80070b46002403d800d00ba00ca006c001015a039400380b50b4a008c05e80030b46002403d80e30101002e0038001015a000c07280908013000405680b50b4a002c3a283e5017a000c0038cf30b4603940649447230200248ea854b0a8a102c34a852d00aa4fca005c001015a301400080ad016a168c3a480bd0006001c2d280e502820124005807b06a248f4031400b800e000c0a0804900d2002600080bd015a02d42d280e5011a0d42003c001015a039403740018046001c2fe80970112139c000800900b213aa004c001000e17f4011809709ce)) (q (ReplayFast.packedGroup 2 0xfc1f74005800603640628001017a01fc00f805d092200ca001c001017a003406080770012001468c8001015a000c003848f037620343d2802f007a05740298326801b004403b8009000a06ec00080ad233a180c74b843b001e003400380e5017a008c04380ef001600fc08482511fb63f641038d6a8023) (q (ReplayFast.packedGroup 1 0x4fa002c001017a03dc0028003000202b405a80e5017a454c1a885a1046a00140118001017a02b4072800322a6021c0058351089e001c084801501de) (ReplayFast.packedGroup 0 0x80bd0012000c06c800523a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32641 : (runProg 6 (evenMask 217) (s32641,get4 s32641 0) p32641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s32641 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7627,(R u1 Z4 1)⟩,⟨Z764,(R (R (R Z4750 u63 63) u76 76) u127 127),Z764,Z764⟩,⟨(R u93 Z1581 93),Z5696,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2390 126),(R Z6915 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z194,Z3899,Z7824,Z194⟩,⟨(R Z941 u20 20),Z4934,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R (R Z5868 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z5247,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z6728,Z1924,Z1924⟩,⟨(R (R Z2899 u54 54) u64 64),Z7224,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4590 u45 45) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1340 u122 122),Z5410,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2075,Z6825,Z2075,Z2075⟩,⟨Z3388,Z7437,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3666,Z7714,(R u65 Z24 65)⟩,⟨Z800,(R (R Z4829 u76 76) u107 107),Z800,Z800⟩,⟨Z1638,Z5740,Z1638,Z1638⟩,⟨Z2454,(R Z6957 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z285,(R (R Z4014 u76 76) u107 107),Z285,Z285⟩,⟨(R u84 Z1008 84),Z4989,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1821,(R u61 Z6079 61),Z1821,Z1821⟩,⟨Z2671,(R Z7080 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z6750,Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z7266,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4627 u45 45),Z654,Z654⟩,⟨Z1385,(R Z5481 u45 45),Z1385,Z1385⟩,⟨(R u106 Z2173 106),Z6850,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3443,Z7463,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7759 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4852 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5802 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z6994 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1837,(R u61 Z6323 61),Z1837,Z1837⟩,⟨(R u117 Z2764 117),Z7154,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z487 u76 76),Z4358,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1222,Z5340,Z1222,Z1222⟩,⟨(R u7 Z1996 7),Z6774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7289,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z691,(R (R Z4671 u63 63) u127 127),Z691,Z691⟩,⟨(R u84 Z1438 84),Z5606,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2214 u59 59),Z6868,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3501,(R Z7488 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R Z7792 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4887 u76 76),Z897,Z897⟩,⟨Z1744,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1744,Z1744⟩,⟨Z2576,(R Z7036 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z4111,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1107,Z5197,Z1107,Z1107⟩,⟨(R Z1867 u116 116),(R (R u61 Z6647 61) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,Z7191,Z2825,Z2825⟩⟩,⟨⟨Z547,Z4488,Z547,Z547⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2047,Z6794,Z2047,Z2047⟩,⟨Z3337,Z7377,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4707 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5646 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6889,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3548,(R Z7586 u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7641 u116 116),(R u1 Z12 1)⟩,⟨Z774,(R Z4777 u76 76),Z774,Z774⟩,⟨(R u93 Z1590 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3974 u76 76),Z7829,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z4941,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1792,(R u61 Z6003 61),Z1792,Z1792⟩,⟨Z2656,Z7064,Z2656,Z2656⟩⟩,⟨⟨Z386,Z4248,Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z5259 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6735,Z1937,Z1937⟩,⟨Z2908,Z7244,Z2908,Z2908⟩⟩,⟨⟨(R u93 Z628 93),(R Z4598 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5417 u63 63) u127 127),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2079,Z6832,Z2079,Z2079⟩,⟨Z3415,Z7443,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R Z7735 u28 28),(R u65 Z28 65)⟩,⟨(R Z807 u76 76),(R Z4833 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1646,Z5745,Z1646,Z1646⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6969 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R Z4022 u76 76),Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),Z4999,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,(R (R u61 Z6095 61) u116 116),Z1825,Z1825⟩,⟨Z2678,(R Z7126 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z443,(R (R Z4310 u63 63) u127 127),Z443,Z443⟩,⟨Z1197,(R (R Z5297 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1971,(R Z6754 u28 28),Z1971,Z1971⟩,⟨(R u121 Z3048 121),Z7273,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4640 u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1390,(R (R Z5493 u63 63) u127 127),Z1390,Z1390⟩,⟨(R (R u106 Z2183 106) u122 122),Z6856,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3452,Z7470,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R (R Z7764 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z859,(R (R (R Z4858 u63 63) u76 76) u127 127),Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z7002,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4062,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z1843,(R u61 Z6347 61),Z1843,Z1843⟩,⟨(R (R u117 Z2770 117) u125 125),Z7163,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨(R u84 Z1226 84),Z5346,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2012 71),Z6780,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R Z7297 u28 28),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z700,Z4683,Z700,Z700⟩,⟨(R u93 Z1478 93),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2249,(R Z6872 u116 116),Z2249,Z2249⟩,⟨Z3519,Z7509,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7800,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),(R Z4892 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1751,(R (R Z5846 u63 63) u127 127),Z1751,Z1751⟩,⟨(R (R Z2586 u54 54) u58 58),Z7040,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4119 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R (R Z5207 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1871,(R (R u61 Z6683 61) u116 116),Z1871,Z1871⟩,⟨(R u117 Z2852 117),Z7195,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z553,Z4503,Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5388 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6803,Z2058,Z2058⟩,⟨Z3353,(R Z7386 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4730 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),Z5661,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2339,Z6897,Z2339,Z2339⟩,⟨Z3564,(R (R Z7595 u28 28) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7671 u116 116),(R u1 Z16 1)⟩,⟨Z778,(R Z4782 u76 76),Z778,Z778⟩,⟨Z1614,(R Z5723 u107 107),Z1614,Z1614⟩,⟨Z2429,Z6938,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3986 u76 76),(R Z7835 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,Z4959,Z969,Z969⟩,⟨(R Z1813 u107 107),(R u61 Z6039 61),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2660 u116 116),Z7071,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4252 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6741,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7252 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4604 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1373,(R (R Z5442 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6840 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3427,(R Z7447 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7743 u28 28),(R u65 Z32 65)⟩,⟨Z811,(R Z4838 u76 76),Z811,Z811⟩,⟨(R Z1656 u128 128),(R (R Z5752 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6975,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z294,(R Z4028 u76 76),Z294,Z294⟩,⟨(R (R u84 Z1022 84) u116 116),Z5010,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1829,(R u61 (R Z6195 u28 28) 61),Z1829,Z1829⟩,⟨(R Z2692 u20 20),(R Z7133 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z462 u42 42),Z4326,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),Z5310,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1981 7),Z6758,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7277,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z679,(R (R (R Z4646 u45 45) u63 63) u127 127),Z679,Z679⟩,⟨Z1421,Z5500,Z1421,Z1421⟩,⟨(R (R u106 Z2188 106) u122 122),Z6860,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3458,(R Z7477 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,Z7778,(R u65 Z67 65)⟩,⟨Z882,(R (R Z4874 u76 76) u107 107),Z882,Z882⟩,⟨Z1715,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1715,Z1715⟩,⟨(R u121 Z2541 121),(R Z7014 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4088 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨Z1849,(R u61 Z6471 61),Z1849,Z1849⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7172 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z518,(R (R Z4466 u63 63) u127 127),Z518,Z518⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5352,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u71 Z2019 71),Z6785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨Z704,(R (R Z4689 u63 63) u127 127),Z704,Z704⟩,⟨(R u93 Z1485 93),Z5632,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2259,Z6878,Z2259,Z2259⟩,⟨Z3528,(R Z7520 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,Z7812,(R Z162 u20 20)⟩,⟨Z907,(R Z4901 u76 76),Z907,Z907⟩,⟨(R u106 Z1756 106),Z5854,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7046,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4196,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨(R u117 Z1900 117),Z6719,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2858,(R Z7200 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z561,(R (R Z4510 u63 63) u127 127),Z561,Z561⟩,⟨Z1325,Z5397,Z1325,Z1325⟩,⟨Z2064,Z6811,Z2064,Z2064⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R Z4735 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2346 u125 125),Z6905,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3570,Z7604,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7698,(R u65 Z20 65)⟩,⟨Z788,(R Z4792 u76 76),Z788,Z788⟩,⟨Z1633,Z5735,Z1633,Z1633⟩,⟨(R (R Z2450 u107 107) u127 127),Z6942,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z267,(R Z4002 u76 76),(R Z7849 u116 116),Z267⟩,⟨(R u84 Z1001 84),(R Z4982 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u107 107),(R u61 Z6059 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u116 116),Z7076,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5282 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z6745,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7258,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4616 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1377,Z5458,Z1377,Z1377⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3434,(R (R Z7451 u28 28) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7751 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z4846 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5796 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z6980 u116 116),Z2489,Z2489⟩⟩,⟨⟨Z298,(R Z4040 u76 76),Z298,Z298⟩,⟨(R u93 Z1051 93),(R Z5027 u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1833,(R u61 Z6267 61),Z1833,Z1833⟩,⟨(R u117 Z2755 117),Z7145,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z483,Z4346,Z483,Z483⟩,⟨(R u84 Z1215 84),(R Z5318 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1990 7),(R Z6762 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z7284,Z3107,Z3107⟩⟩,⟨⟨Z684,Z4651,Z684,Z684⟩,⟨(R u84 Z1429 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2207,Z6864,Z2207,Z2207⟩,⟨Z3489,Z7483,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7785 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R (R (R (R Z4882 u45 45) u63 63) u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u42 42),(R (R (R Z5827 u45 45) u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 Z2548 121),(R Z7020 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4098,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5050 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1859,(R u61 (R Z6555 u28 28) 61),Z1859,Z1859⟩,⟨(R u126 Z2813 126),Z7181,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4480 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5362 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6789,Z2030,Z2030⟩,⟨Z3326,(R Z7356 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),Z4698,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5637 u63 63) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u106 Z2279 106),(R Z6883 u116 116),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3534,(R Z7550 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3868,Z7819,(R u84 Z179 84)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨Z1765,(R (R Z5861 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2613,Z7050,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),(R Z4218 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1126,(R Z5239 u45 45),Z1126,Z1126⟩,⟨(R u117 Z1909 117),Z6724,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,Z7211,Z2878,Z2878⟩⟩,⟨⟨(R Z571 u28 28),Z4531,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1336 u122 122),Z5405,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2071,(R Z6816 u116 116),Z2071,Z2071⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z4745 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1559,Z5691,Z1559,Z1559⟩,⟨(R u126 Z2382 126),Z6910,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,Z7614,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7628 u116 116),(R u1 Z5 1)⟩,⟨Z765,(R Z4771 u76 76),Z765,Z765⟩,⟨(R u93 Z1582 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6920,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3939 u107 107),(R Z7825 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4936 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R (R Z5872 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2651,Z7059,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),Z4234,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5249 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z6729 u116 116),Z1925,Z1925⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7225 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R Z4591 u45 45) u107 107),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1341,(R (R Z5411 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2076,Z6826,Z2076,Z2076⟩,⟨Z3390,Z7439,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7716 u116 116),(R u65 Z25 65)⟩,⟨Z804,(R (R Z4830 u45 45) u76 76),Z804,Z804⟩,⟨Z1640,Z5741,Z1640,Z1640⟩,⟨Z2461,Z6964,Z2461,Z2461⟩⟩,⟨⟨Z286,(R (R Z4018 u45 45) u76 76),Z286,Z286⟩,⟨(R u84 Z1010 84),(R (R Z4990 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R u61 Z6083 61),Z1822,Z1822⟩,⟨Z2672,Z7100,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z5292,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1965,Z6751,Z1965,Z1965⟩,⟨(R u121 Z2963 121),Z7267,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4628 u45 45),Z657,Z657⟩,⟨Z1387,(R Z5485 u45 45),Z1387,Z1387⟩,⟨(R u106 Z2175 106),Z6852,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3445,(R Z7466 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7760 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5804 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),(R Z6996 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1062 117),Z5036,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1838,(R u61 Z6331 61),Z1838,Z1838⟩,⟨(R (R u117 Z2766 117) u125 125),Z7155,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z493,Z4360,Z493,Z493⟩,⟨Z1223,Z5341,Z1223,Z1223⟩,⟨(R u7 Z1997 7),Z6775,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3207 126),(R Z7290 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z692,Z4674,Z692,Z692⟩,⟨(R Z1443 u76 76),(R (R Z5607 u63 63) u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2242,Z6869,Z2242,Z2242⟩,⟨Z3503,Z7505,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R Z7796 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,(R (R (R Z4888 u63 63) u76 76) u127 127),Z899,Z899⟩,⟨(R u106 Z1746 106),Z5838,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z7037,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z4112,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5199 u107 107),Z1108,Z1108⟩,⟨(R Z1868 u116 116),(R u61 Z6659 61),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2832,(R Z7192 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5372 u63 63) u127 127),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2052,Z6795,Z2052,Z2052⟩,⟨Z3339,Z7378,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),Z4722,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5650,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2330,(R Z6891 u28 28),Z2330,Z2330⟩,⟨Z3550,(R Z7592 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R (R Z7650 u28 28) u116 116),(R u1 Z13 1)⟩,⟨Z775,(R Z4778 u76 76),Z775,Z775⟩,⟨(R u93 Z1591 93),Z5705,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2406,Z6928,Z2406,Z2406⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3976 u76 76),(R Z7830 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),Z4945,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R (R u61 Z6023 61) u116 116),Z1794,Z1794⟩,⟨Z2657,(R Z7066 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z387,(R (R Z4249 u63 63) u127 127),Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5260 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6737,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2914,(R Z7248 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z629,(R Z4599 u107 107),Z629,Z629⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5435 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2080,Z6835,Z2080,Z2080⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7737 u28 28),(R u65 Z29 65)⟩,⟨Z808,(R Z4835 u76 76),Z808,Z808⟩,⟨Z1649,(R (R Z5746 u63 63) u127 127),Z1649,Z1649⟩,⟨(R (R Z2477 u46 46) u64 64),Z6971,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z291,(R Z4024 u76 76),Z291,Z291⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5001 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1826,(R u61 Z6099 61),Z1826,Z1826⟩,⟨Z2680,(R Z7129 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z446,(R (R Z4311 u63 63) u127 127),Z446,Z446⟩,⟨(R Z1203 u20 20),Z5300,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1974,Z6755,Z1974,Z1974⟩,⟨(R u121 Z3059 121),Z7274,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4643 u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R (R u106 Z2185 106) u122 122),Z6857,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3454,Z7471,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3778,(R (R Z7766 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z864,(R (R Z4869 u76 76) u107 107),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5814 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),Z7005,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R (R Z5041 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1845,(R u61 (R Z6363 u28 28) 61),Z1845,Z1845⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7165 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R u84 Z1227 84),Z5347,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2013 71),Z6782,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨Z701,Z4686,Z701,Z701⟩,⟨(R u93 Z1479 93),(R Z5625 u45 45),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2250,Z6874,Z2250,Z2250⟩,⟨Z3521,(R Z7510 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7801 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1752 106),Z5850,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2596,Z7041,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4120 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,Z5211,Z1115,Z1115⟩,⟨(R Z1893 u45 45),Z6714,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2854 117),Z7197,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z555,Z4506,Z555,Z555⟩,⟨Z1316,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1316,Z1316⟩,⟨Z2059,(R Z6804 u116 116),Z2059,Z2059⟩,⟨Z3355,(R Z7390 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4731 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),(R (R Z5662 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),(R Z6899 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3566,Z7598,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7691 u28 28),(R u1 Z17 1)⟩,⟨Z779,(R (R (R Z4783 u63 63) u76 76) u127 127),Z779,Z779⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6939,Z2431,Z2431⟩⟩,⟨⟨Z247,(R Z3990 u76 76),(R Z7838 u116 116),Z247⟩,⟨(R u84 Z997 84),Z4960,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,(R u61 Z6043 61),Z1814,Z1814⟩,⟨(R Z2661 u116 116),(R Z7072 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4263,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5277 u45 45) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,Z6742,Z1951,Z1951⟩,⟨(R Z2928 u128 128),(R Z7253 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4610 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1374,(R (R Z5453 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6841 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3428,(R Z7448 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R (R Z7746 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z4840 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),(R (R Z5789 u45 45) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2482,Z6976,Z2482,Z2482⟩⟩,⟨⟨Z295,(R Z4030 u76 76),Z295,Z295⟩,⟨Z1023,(R (R Z5011 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1830,(R u61 Z6215 61),Z1830,Z1830⟩,⟨(R u117 Z2746 117),(R (R Z7135 u28 28) u116 116),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z472,Z4328,Z472,Z472⟩,⟨Z1210,(R (R Z5311 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u7 Z1984 7),Z6759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7278,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z680,(R (R (R Z4647 u45 45) u63 63) u127 127),Z680,Z680⟩,⟨(R u84 Z1422 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2194,(R Z6861 u116 116),Z2194,Z2194⟩,⟨Z3470,Z7479,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,Z7779,(R u65 Z68 65)⟩,⟨Z884,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z884,Z884⟩,⟨Z1718,(R Z5823 u45 45),Z1718,Z1718⟩,⟨(R u121 Z2542 121),Z7016,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4091 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5046 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1853,(R u61 (R Z6539 u28 28) 61),Z1853,Z1853⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7173,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z519,(R (R Z4467 u63 63) u127 127),Z519,Z519⟩,⟨(R u121 Z1270 121),Z5357,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z6786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z7336,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4690 u63 63) u127 127),Z705,Z705⟩,⟨(R u93 Z1487 93),Z5633,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,(R Z6879 u116 116),Z2260,Z2260⟩,⟨Z3530,Z7541,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R Z7813 u116 116),Z163⟩,⟨Z909,(R (R (R Z4902 u63 63) u76 76) u127 127),Z909,Z909⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R (R Z2610 u116 116) u122 122),Z7047,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1123,Z5219,Z1123,Z1123⟩,⟨Z1902,Z6720,Z1902,Z1902⟩,⟨(R u117 Z2863 117),Z7201,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z564,(R (R Z4511 u63 63) u127 127),Z564,Z564⟩,⟨Z1326,Z5400,Z1326,Z1326⟩,⟨Z2067,Z6813,Z2067,Z2067⟩,⟨Z3373,Z7407,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4739 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6906,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3572,Z7607,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7701,(R u65 Z21 65)⟩,⟨Z794,(R (R (R Z4798 u63 63) u76 76) u127 127),Z794,Z794⟩,⟨Z1634,Z5736,Z1634,Z1634⟩,⟨(R Z2451 u127 127),(R Z6944 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z268,(R Z4004 u76 76),(R Z7851 u116 116),Z268⟩,⟨(R u84 Z1002 84),Z4985,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,(R u61 (R Z6063 u28 28) 61),Z1818,Z1818⟩,⟨Z2667,Z7077,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),(R Z4284 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5283 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1960,(R Z6746 u116 116),Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7261,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,(R (R (R Z4618 u63 63) u107 107) u127 127),Z647,Z647⟩,⟨Z1378,(R (R Z5463 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u106 Z2164 106),(R Z6845 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3437,Z7457,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R (R Z7752 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R Z5799 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6985,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z306 7),(R Z4042 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1834,(R u61 Z6271 61),Z1834,Z1834⟩,⟨(R u117 Z2757 117),(R Z7150 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u106 Z484 106),Z4348,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1219 84),Z5320,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),Z6763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7285 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z686,Z4654,Z686,Z686⟩,⟨(R u84 Z1431 84),Z5591,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6865,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3491,(R Z7484 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7787,Z87⟩,⟨(R u84 Z892 84),(R Z4883 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1739,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7025 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5054,Z1103,Z1103⟩,⟨Z1862,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1862,Z1862⟩,⟨(R u126 Z2815 126),Z7185,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4482 u45 45),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1277 121),(R Z5365 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2041,Z6790,Z2041,Z2041⟩,⟨Z3327,(R Z7358 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5641,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u106 Z2280 106),Z6884,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3545,(R Z7559 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,Z7820,(R u84 Z183 84)⟩,⟨Z928,(R Z4929 u45 45),Z928,Z928⟩,⟨Z1767,(R (R Z5862 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2619,(R Z7051 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),(R Z4220 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨(R u117 Z1911 117),Z6725,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2884,(R Z7217 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R Z572 u28 28),Z4546,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1337 u122 122),Z5406,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2072,Z6817,Z2072,Z2072⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4746 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u29 29),(R (R Z5692 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2384 126),Z6911,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,Z7636,(R u1 Z6 1)⟩,⟨Z770,(R Z4772 u76 76),Z770,Z770⟩,⟨Z1584,Z5699,Z1584,Z1584⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6922 u28 28),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,Z7827,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),Z4937,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R u61 Z5963 61),Z1790,Z1790⟩,⟨Z2652,Z7061,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z369 71),Z4243,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z5251,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z6731,Z1928,Z1928⟩,⟨(R (R Z2904 u54 54) u64 64),Z7227,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4592 u45 45) u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,Z5415,Z1358,Z1358⟩,⟨Z2077,(R Z6827 u116 116),Z2077,Z2077⟩,⟨Z3412,Z7440,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7721 u116 116),(R u65 Z26 65)⟩,⟨(R Z805 u76 76),(R Z4831 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1643,(R (R Z5742 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2463,Z6965,Z2463,Z2463⟩⟩,⟨⟨Z287,(R (R Z4019 u45 45) u76 76),Z287,Z287⟩,⟨(R u84 Z1013 84),Z4995,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,(R u61 Z6087 61),Z1823,Z1823⟩,⟨Z2674,(R Z7105 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨Z1182,Z5295,Z1182,Z1182⟩,⟨Z1966,Z6752,Z1966,Z1966⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7268,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z663,(R Z4630 u45 45),Z663,Z663⟩,⟨Z1388,(R (R (R Z5487 u45 45) u63 63) u127 127),Z1388,Z1388⟩,⟨(R u106 Z2177 106),Z6853,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3446,Z7468,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7761 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4856 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),(R Z6997 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4059,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5037,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1839,(R u61 Z6335 61),Z1839,Z1839⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7156 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1224,(R Z5344 u45 45),Z1224,Z1224⟩,⟨(R u71 Z2007 71),Z6776,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R Z7292 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨(R u93 Z1475 93),(R (R Z5617 u45 45) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2247,Z6870,Z2247,Z2247⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,Z7798,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4889 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1749 106),Z5840,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7038,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1109,Z5202,Z1109,Z1109⟩,⟨(R Z1869 u116 116),(R u61 Z6675 61),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7193,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z550,Z4491,Z550,Z550⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5383 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2053,Z6799,Z2053,Z2053⟩,⟨Z3351,Z7379,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4726 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5651 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2334,Z6894,Z2334,Z2334⟩,⟨Z3551,(R Z7593 u28 28),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7668,(R u1 Z14 1)⟩,⟨Z776,(R Z4779 u76 76),Z776,Z776⟩,⟨(R Z1604 u127 127),(R (R Z5706 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2408,Z6934,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3982 u76 76),(R Z7832 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z4949,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,(R u61 Z6031 61),Z1797,Z1797⟩,⟨Z2658,Z7069,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4250 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5261,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6738 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2920,(R Z7249 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u93 Z631 93),(R Z4600 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5436,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2081,(R Z6837 u116 116),Z2081,Z2081⟩,⟨Z3424,(R Z7445 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7739 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R Z809 u76 76),(R Z4836 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1654 u128 128),Z5750,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6972 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z292,(R Z4026 u76 76),Z292,Z292⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5004 u45 45),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1827,(R u61 Z6143 61),Z1827,Z1827⟩,⟨Z2683,(R Z7130 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z452,(R (R Z4312 u63 63) u127 127),Z452,Z452⟩,⟨(R Z1205 u20 20),(R (R Z5302 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1975,Z6756,Z1975,Z1975⟩,⟨(R (R Z3069 u107 107) u127 127),Z7275,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4644 u45 45),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1392,Z5496,Z1392,Z1392⟩,⟨(R (R u106 Z2186 106) u122 122),Z6858,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3455,(R Z7472 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R (R Z7768 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z869,(R (R Z4870 u76 76) u107 107),Z869,Z869⟩,⟨Z1706,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z7009,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4074,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z5042,Z1079,Z1079⟩,⟨Z1846,(R u61 Z6379 61),Z1846,Z1846⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7168 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z514,Z4450,Z514,Z514⟩,⟨Z1232,Z5349,Z1232,Z1232⟩,⟨(R u71 Z2016 71),(R Z6783 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩,⟨⟨Z702,Z4687,Z702,Z702⟩,⟨(R u93 Z1481 93),(R Z5629 u45 45),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2251,Z6875,Z2251,Z2251⟩,⟨Z3522,Z7515,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z7808,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),(R Z4895 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1753 106),(R (R Z5851 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2605,Z7042,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R Z5214 u45 45),Z1118,Z1118⟩,⟨(R (R Z1897 u45 45) u53 53),Z6716,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u117 Z2855 117),Z7198,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z557,Z4507,Z557,Z557⟩,⟨Z1317,(R Z5394 u45 45),Z1317,Z1317⟩,⟨Z2061,(R Z6808 u28 28),Z2061,Z2061⟩,⟨Z3357,(R Z7393 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4732 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),(R Z5673 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),Z6902,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3568,Z7601,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7693 u28 28),(R u1 Z18 1)⟩,⟨Z780,(R Z4786 u76 76),Z780,Z780⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5725 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6940,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨Z261,(R Z3999 u76 76),(R Z7844 u116 116),Z261⟩,⟨(R u84 Z998 84),(R (R Z4965 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1815 u107 107),(R u61 Z6047 61),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2662 u116 116),Z7074,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4266,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R Z5278 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,Z6743,Z1953,Z1953⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7254 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4612 u107 107),Z638,Z638⟩,⟨Z1375,(R Z5456 u45 45),Z1375,Z1375⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6842 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3430,(R Z7449 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7749 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z4842 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u128 128),(R (R Z5793 u45 45) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2485,Z6977,Z2485,Z2485⟩⟩,⟨⟨Z296,(R Z4032 u76 76),Z296,Z296⟩,⟨(R Z1044 u29 29),(R Z5022 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1831,(R u61 Z6219 61),Z1831,Z1831⟩,⟨(R u117 Z2748 117),Z7138,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4334 u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1212,(R (R Z5312 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u7 Z1986 7),Z6760,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7281 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z681,(R (R (R Z4648 u45 45) u63 63) u127 127),Z681,Z681⟩,⟨(R u84 Z1425 84),Z5506,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2196,Z6862,Z2196,Z2196⟩,⟨Z3471,(R Z7481 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R Z7780 u116 116),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z4876 u45 45) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1724,(R Z5825 u45 45),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7017,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4092 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5048,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1855,(R u61 (R Z6543 u28 28) 61),Z1855,Z1855⟩,⟨(R u126 Z2809 126),(R Z7178 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z531,Z4470,Z531,Z531⟩,⟨(R u121 Z1271 121),Z5358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z6787,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7337,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4691 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1490 93),Z5635,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2261,Z6880,Z2261,Z2261⟩,⟨Z3531,Z7547,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z7815 u116 116),(R Z164 u20 20)⟩,⟨Z910,(R (R (R Z4903 u63 63) u76 76) u127 127),Z910,Z910⟩,⟨(R u106 Z1758 106),(R (R Z5856 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2611 u122 122),Z7048,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z4207,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1124,(R (R Z5221 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z6721 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7203,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4512 u63 63) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1328,(R (R Z5402 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2068,Z6814,Z2068,Z2068⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4740 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6907 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3574,(R Z7610 u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7707,(R u65 Z22 65)⟩,⟨Z798,(R Z4808 u76 76),Z798,Z798⟩,⟨Z1635,(R (R Z5737 u63 63) u127 127),Z1635,Z1635⟩,⟨(R (R Z2452 u107 107) u127 127),Z6952,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z269,(R Z4006 u76 76),Z269,Z269⟩,⟨(R u84 Z1004 84),Z4986,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R u61 Z6067 61),Z1819,Z1819⟩,⟨Z2668,Z7078,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z4291,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,Z6748,Z1961,Z1961⟩,⟨(R u121 Z2957 121),Z7262,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,(R Z4623 u45 45),Z652,Z652⟩,⟨Z1381,(R Z5475 u107 107),Z1381,Z1381⟩,⟨(R u106 Z2166 106),(R (R Z6846 u28 28) u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3439,(R Z7459 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R Z7755 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R Z4850 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5800 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6988,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1054 93),(R Z5029 u45 45),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1835,(R u61 Z6299 61),Z1835,Z1835⟩,⟨(R u117 Z2758 117),Z7152,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u106 Z485 106),Z4350,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1220 84),Z5324,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1993 7),(R Z6769 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7287,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z689,Z4666,Z689,Z689⟩,⟨Z1433,(R (R Z5597 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R Z2212 u41 41) u59 59),Z6866,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3498,Z7485,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R Z7789 u116 116),Z88⟩,⟨(R u84 Z894 84),(R Z4884 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1740 106),(R Z5835 u45 45),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7031,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4102,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1104,(R (R Z5055 u63 63) u127 127),Z1104,Z1104⟩,⟨(R Z1865 u116 116),(R u61 Z6635 61),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u126 Z2816 126),Z7188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4484 u45 45),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5366,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2042,(R Z6791 u116 116),Z2042,Z2042⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5642 u63 63) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u106 Z2282 106),Z6885,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3546,(R Z7562 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3881,(R Z7821 u116 116),(R u84 Z186 84)⟩,⟨(R Z938 u20 20),Z4930,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨Z2620,Z7053,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),(R Z4223 u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,Z5245,Z1128,Z1128⟩,⟨(R u117 Z1914 117),Z6726,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2885,Z7220,Z2885,Z2885⟩⟩,⟨⟨Z599,(R (R Z4549 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1338 u122 122),(R (R Z5407 u63 63) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2073,Z6818,Z2073,Z2073⟩,⟨Z3385,(R Z7421 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z754,(R Z4748 u76 76),Z754,Z754⟩,⟨(R (R Z1577 u29 29) u63 63),Z5693,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6912,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3613,(R Z7616 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7639,(R u1 Z7 1)⟩,⟨Z771,(R (R Z4775 u76 76) u107 107),Z771,Z771⟩,⟨Z1585,Z5700,Z1585,Z1585⟩,⟨(R u126 Z2394 126),Z6925,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3971 u63 63) u127 127),(R Z7828 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z4939,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R u61 Z5971 61),Z1791,Z1791⟩,⟨Z2655,Z7062,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z370 71),Z4246,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z6733,Z1931,Z1931⟩,⟨Z2907,(R Z7228 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z626,(R Z4594 u107 107),Z626,Z626⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5416 u63 63) u127 127),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2078,Z6831,Z2078,Z2078⟩,⟨Z3413,(R Z7442 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7728 u116 116),(R u65 Z27 65)⟩,⟨(R Z806 u76 76),(R Z4832 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1644,Z5744,Z1644,Z1644⟩,⟨Z2472,Z6967,Z2472,Z2472⟩⟩,⟨⟨Z289,(R (R Z4020 u45 45) u76 76),Z289,Z289⟩,⟨(R u84 Z1017 84),Z4997,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,(R u61 Z6091 61),Z1824,Z1824⟩,⟨Z2677,Z7121,Z2677,Z2677⟩⟩,⟨⟨Z440,(R (R Z4309 u63 63) u127 127),Z440,Z440⟩,⟨Z1191,Z5296,Z1191,Z1191⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,⟨(R u121 Z3046 121),(R Z7270 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4639 u45 45),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R u106 Z2180 106),(R Z6854 u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3449,Z7469,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R Z7763 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4857 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5808 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),(R (R Z6999 u28 28) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5039,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1842,(R (R u61 Z6343 61) u116 116),Z1842,Z1842⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7161 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z500,(R (R Z4366 u63 63) u127 127),Z500,Z500⟩,⟨(R u84 Z1225 84),Z5345,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2010 71),(R Z6777 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3209 126),Z7295,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z699,Z4682,Z699,Z699⟩,⟨(R u93 Z1476 93),(R Z5619 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2248,Z6871,Z2248,Z2248⟩,⟨Z3517,Z7508,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7799,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4891 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,(R (R Z5842 u63 63) u127 127),Z1750,Z1750⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7039,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4118 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,Z5205,Z1110,Z1110⟩,⟨(R Z1870 u116 116),(R u61 Z6679 61),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7194,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z551,Z4502,Z551,Z551⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5387 u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2055,Z6802,Z2055,Z2055⟩,⟨Z3352,(R Z7381 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4727 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5652 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,⟨Z3563,(R Z7594 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7669,(R u1 Z15 1)⟩,⟨Z777,(R Z4781 u76 76),Z777,Z777⟩,⟨Z1606,(R (R Z5707 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2426 u63 63),(R Z6936 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3984 u76 76),Z7834,(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z4951 u63 63) u127 127),Z958,Z958⟩,⟨Z1803,(R u61 Z6035 61),Z1803,Z1803⟩,⟨Z2659,Z7070,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4251 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6740,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7250 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z632,(R Z4602 u107 107),Z632,Z632⟩,⟨Z1372,Z5437,Z1372,Z1372⟩,⟨Z2082,(R Z6839 u28 28),Z2082,Z2082⟩,⟨Z3425,(R Z7446 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7741 u28 28),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4837 u63 63) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1655 u128 128),(R (R Z5751 u63 63) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2479 u64 64),Z6973,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z293,(R Z4027 u76 76),Z293,Z293⟩,⟨(R (R u84 Z1021 84) u116 116),Z5009,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1828,(R u61 Z6175 61),Z1828,Z1828⟩,⟨(R Z2691 u20 20),(R Z7132 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z454,Z4322,Z454,Z454⟩,⟨(R Z1207 u20 20),(R (R Z5306 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1976,Z6757,Z1976,Z1976⟩,⟨Z3071,(R Z7276 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4645 u45 45) u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1393,(R (R Z5498 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R u106 Z2187 106) u122 122),Z6859,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3456,Z7473,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,Z7777,(R u65 Z66 65)⟩,⟨Z873,(R (R Z4873 u76 76) u107 107),Z873,Z873⟩,⟨Z1712,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7011,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4086 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨Z1848,(R u61 (R Z6411 u28 28) 61),Z1848,Z1848⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7170 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z515,Z4462,Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R Z5351 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),Z6784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3320,Z7313,Z3320,Z3320⟩⟩,⟨⟨Z703,Z4688,Z703,Z703⟩,⟨(R u93 Z1484 93),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2252,(R Z6876 u116 116),Z2252,Z2252⟩,⟨Z3524,Z7518,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7810 u116 116),Z141⟩,⟨(R u84 Z906 84),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1755 106),(R (R Z5852 u63 63) u127 127),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7043 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4194,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5215,Z1119,Z1119⟩,⟨Z1899,Z6717,Z1899,Z1899⟩,⟨Z2857,Z7199,Z2857,Z2857⟩⟩,⟨⟨Z559,(R (R Z4509 u63 63) u127 127),Z559,Z559⟩,⟨Z1322,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1322,Z1322⟩,⟨Z2062,Z6810,Z2062,Z2062⟩,⟨Z3359,Z7404,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z740 71),(R Z4734 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),(R Z5677 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),Z6903,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3569,(R Z7603 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7695 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z782,(R (R Z4790 u76 76) u107 107),Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5731 u45 45) u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6941,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z262,(R Z4000 u76 76),(R Z7846 u116 116),Z262⟩,⟨(R u84 Z999 84),Z4979,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1816 u107 107),(R u61 Z6055 61),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2663 u116 116),Z7075,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4278 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1956,Z6744,Z1956,Z1956⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7255 u28 28) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4614 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1376,Z5457,Z1376,Z1376⟩,⟨(R u121 Z2126 121),(R Z6843 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3433,(R Z7450 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z7750 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4843 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5795 u45 45) u63 63) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6978,Z2487,Z2487⟩⟩,⟨⟨Z297,(R Z4038 u76 76),Z297,Z297⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5026 u107 107),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1832,(R u61 Z6247 61),Z1832,Z1832⟩,⟨(R u117 Z2749 117),(R Z7143 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4339 u45 45),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1213 84),Z5314,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),Z6761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7283,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4650,Z683,Z683⟩,⟨Z1427,(R (R Z5507 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2198,Z6863,Z2198,Z2198⟩,⟨Z3472,Z7482,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,Z7781,(R u65 Z70 65)⟩,⟨(R Z888 u20 20),(R (R Z4880 u45 45) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1731,(R Z5826 u45 45),Z1731,Z1731⟩,⟨(R u121 Z2547 121),Z7018,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5049,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,(R u61 (R Z6551 u28 28) 61),Z1857,Z1857⟩,⟨(R u126 Z2812 126),Z7179,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4478 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5360,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u71 Z2023 71),Z6788,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7351 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4692 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5636,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2262,(R Z6881 u116 116),Z2262,Z2262⟩,⟨Z3533,Z7548,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,Z7818,(R Z166 u20 20)⟩,⟨Z915,Z4924,Z915,Z915⟩,⟨Z1761,Z5860,Z1761,Z1761⟩,⟨(R (R Z2612 u116 116) u122 122),Z7049,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4211,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1125,(R Z5238 u107 107),Z1125,Z1125⟩,⟨(R u117 Z1905 117),Z6723,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2876 u127 127),Z7204,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4520 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨Z2070,Z6815,Z2070,Z2070⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4742 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,Z5690,Z1558,Z1558⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6909,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3579,Z7613,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7713,(R u65 Z23 65)⟩,⟨Z799,(R (R (R Z4812 u63 63) u76 76) u127 127),Z799,Z799⟩,⟨Z1637,Z5738,Z1637,Z1637⟩,⟨(R (R Z2453 u107 107) u127 127),Z6955,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z270,(R Z4008 u76 76),Z270,Z270⟩,⟨(R u84 Z1007 84),Z4988,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1820,(R u61 Z6075 61),Z1820,Z1820⟩,⟨Z2669,Z7079,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),Z4294,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5285 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1962,Z6749,Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z7265,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R Z4624 u45 45),Z653,Z653⟩,⟨Z1384,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1384,Z1384⟩,⟨(R u106 Z2171 106),Z6849,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3441,Z7461,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7757 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z4851 u45 45) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,(R Z6990 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R Z5033 u45 45),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1836,(R u61 (R Z6311 u28 28) 61),Z1836,Z1836⟩,⟨(R u117 Z2761 117),Z7153,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u106 Z486 106),Z4352,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1221 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1995 7),Z6772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7288 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z690,(R (R Z4670 u63 63) u127 127),Z690,Z690⟩,⟨(R u84 Z1435 84),(R Z5600 u45 45),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6867 u116 116),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3500,(R Z7486 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,Z7791,(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R Z4886 u76 76),Z895,Z895⟩,⟨(R u106 Z1743 106),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2560,(R Z7032 u116 116),Z2560,Z2560⟩⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,⟨Z1105,(R (R Z5056 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1866,(R u61 Z6639 61),Z1866,Z1866⟩,⟨(R u126 Z2818 126),Z7189,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4486,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5370,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2044,Z6792,Z2044,Z2044⟩,⟨Z3335,Z7370,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4706 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5644,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2285,Z6886,Z2285,Z2285⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3895 u76 76),Z7823,(R Z189 u76 76)⟩,⟨(R Z940 u20 20),Z4931,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R (R Z5867 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2623,Z7056,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,Z6727,Z1919,Z1919⟩,⟨Z2897,Z7223,Z2897,Z2897⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4551 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1339 u122 122),Z5409,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2074,Z6822,Z2074,Z2074⟩,⟨Z3386,Z7427,Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4749 u76 76),Z758,Z758⟩,⟨(R u93 Z1580 93),Z5695,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2388 126),Z6913,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,(R Z7625 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32641 ok32641)
