import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s31610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564442800139) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 1053958873117524020) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 14497022040) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690218) (lf 8781623039076013375510) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 1116998268757803072) (lf 12148056197) (lf 12148056197)) (node (lf 8634004080183119200394) (lf 6125012661583527231496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17249018041) (lf 7674728331454972461094) (lf 17249018041) (lf 17249018041))) (node (node (lf 7674638256168252833928) (lf 954846689523990552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693858444) (lf 1080992567657365588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080978823360118928) (lf 7453376393276635529224) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277083)) (node (node (lf 18143619751945) (lf 1026906483659112476) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 12349243412) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 7674584206371291693076) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342687))) (node (node (node (lf 1204359) (lf 1116991672963498036) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 12885491776) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 1103503967784779846) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503521126143398363182) (lf 828752502127362080) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 1080989262411497483) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 8855464081656258527296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 8191075019440519381000) (lf 130305886871749) (lf 130305886871749)) (node (lf 15973728446) (lf 7305766433879904206896) (lf 15973728446) (lf 15973728446))) (node (node (lf 29139004497941) (lf 9150539907251877609496) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 16443113520) (lf 12819226791) (lf 12819226791)) (node (lf 186922882998292) (lf 7969669056758351577100) (lf 186922882998292) (lf 186922882998292)) (lf 3244331)) (node (node (lf 119307817394325) (lf 11543511084) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953526455) (lf 1103500666028621846) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738332016672) (lf 7305766418486741418004) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 1916935) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745649816) (lf 116561923440716) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 56630151028807) (lf 828739306377019400) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723713584) (lf 7674728328156437577760) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695889) (lf 774702703623634968) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 15704260680) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 909835988728627270) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235077) (lf 1053941279320604700) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054535) (lf 828755799320117260) (lf 14967054535) (lf 14967054535)) (lf 3277119)) (node (node (lf 981871590655615114) (lf 954857685445673004) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9150449853405433594008) (lf 12349374500) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195719848296484) (lf 828750302432985110) (lf 195719848296484) (lf 195719848296484)) (lf 3383707))) (node (node (node (lf 73735) (lf 14630838344) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 16107913328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 7453151213295266594824) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 112160387203096) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1053967670821290060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 909828288926007304) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856673923078) (lf 918820090991411228) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 20669964308) (lf 1103469879031496716) (lf 20669964308) (lf 20669964308)) (node (lf 66526963769417) (lf 7969930265536739541004) (lf 66526963769417) (lf 66526963769417)) (lf 3244363)) (node (node (lf 87971467575444) (lf 15704948788) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926223028256) (lf 1103512761730449446) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 882806692101259286) (lf 131407143526599) (lf 131407143526599)) (lf 83572212629528)))) (node (node (node (node (lf 155659) (lf 1080958476085461003) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 128657491656756) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1103490773510832196) (lf 14161584323) (lf 14161584323)) (node (lf 16175177963) (lf 7305631313796454940698) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155211) (lf 15705260043) (lf 1155211) (lf 1155211)) (node (lf 125906229502117) (lf 954868680561950784) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 7674539163777948139528) (lf 1679437) (lf 1679437)) (node (lf 2105589) (lf 7969885243834116915238) (lf 2105589) (lf 2105589))) (node (node (lf 10134659219) (lf 1080947480969412632) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 15705260128) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 7674755336560062316552) (lf 1745107) (lf 1745107)) (lf 3178785)) (node (node (lf 10330573011789929414664) (lf 1053967667600064540) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841239) (lf 108861583835156) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 8781397857995132813332) (lf 14967070927) (lf 14967070927)) (lf 3490145))) (node (node (node (lf 1335435) (lf 589831) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 12885688384) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1103503968053215306) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192090799) (lf 6494001599448057430048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6346382602072256233604) (lf 131957099913328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589991) (lf 112156629106760) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 7231862342004387381256) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018049) (lf 7969885249331675054128) (lf 17249018049) (lf 17249018049))) (node (node (lf 83418980732527781374738436) (lf 1026904284635856920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 16443490398) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 6051252709085342334988) (lf 119311307530437) (lf 119311307530437)) (lf 3522861)) (node (node (lf 119309428072601) (lf 136350985551916) (lf 119309428072601) (lf 119309428072601)) (node (lf 16711622839) (lf 1103472079396962336) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 7453376399873705295892) (lf 15369789635) (lf 15369789635)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 15705145420) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 7453115184498247565320) (lf 13893165251) (lf 13893165251)) (node (lf 16175194321) (lf 8191246169420499304480) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302663) (lf 8855211858086892765208) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 1117024657037197384) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7305676339897124077576) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 1071965575314260038) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174817457) (lf 1103490769484300296) (lf 16174817457) (lf 16174817457)) (node (lf 122060287918278) (lf 7969786150348663422988) (lf 122060287918278) (lf 122060287918278)) (lf 3440961)) (node (node (lf 18143888236565) (lf 1026940573351444524) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 1103492970386636836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15906676933) (lf 8781370837496880168982) (lf 15906676933) (lf 15906676933)) (lf 9060483083))) (node (node (node (lf 1122439) (lf 131948912115723) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 16107044960) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663051) (lf 5682272789415183171592) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510409228) (lf 9150666036628746534988) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750395977) (lf 1071957875511640072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227925) (lf 7969930297422576746566) (lf 3227925) (lf 3227925))) (node (node (lf 12282175639) (lf 1080949679992668188) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 1103478675124649996) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 7305586274501646270484) (lf 16711885013) (lf 16711885013)) (lf 3440973)) (node (node (lf 1302559) (lf 981890283963154484) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1103490772168654896) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 999900282413105174) (lf 1892581) (lf 1892581)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 98960878764043) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 118760409858116) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 891813891624452122) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 125351037239307) (lf 1155085) (lf 1155085)) (node (lf 30239724199971) (lf 1026940574693621824) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 6493974564656153624584) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936159) (lf 936849888971980842) (lf 17248936159) (lf 17248936159))) (node (node (lf 10403111059) (lf 8412634115505134338072) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 136355147104376) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 8191327221019652587528) (lf 1794259) (lf 1794259)) (lf 3227941)) (node (node (lf 101715094462613) (lf 7822230229749414133804) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552530070) (lf 118757188632596) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967070879) (lf 7305703368091958116372) (lf 14967070879) (lf 14967070879)) (lf 3424613))) (node (node (node (lf 1597603) (lf 13690830855) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 13690830920) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 1103503968455868496) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943823) (lf 7674638256163890004000) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046286980775231620) (lf 85772107743256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589989) (lf 116554675683400) (lf 12416589989) (lf 12416589989)) (node (lf 936861435992506508) (lf 7969732104954111623176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 1053967667331629080) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 1103464381204840456) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109380) (lf 7231844329804901122060) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309873)) (node (node (lf 7969822190145161576584) (lf 8855301941074556616748) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184565) (lf 1103489671583268896) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 8781541973183208931348) (lf 15504007331) (lf 15504007331)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 954868683179196480) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 14227865684) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 5534689829625983565832) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177905) (lf 7969741127546529169444) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695903) (lf 7822230218754297856024) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 8855392030659290234956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 7231916385199915925512) (lf 14966989007) (lf 14966989007)) (node (lf 3178765) (lf 999913478834339920) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957885309074) (lf 15704752156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 114358336749576) (lf 12282405043) (lf 12282405043)) (node (lf 122059885166742) (lf 936849886958714892) (lf 122059885166742) (lf 122059885166742)) (lf 3162439)) (node (node (lf 1279039888305635340) (lf 8855464070661142249516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575599) (lf 1103503965503078436) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231)) (lf 10201686040))) (node (node (node (lf 1122313) (lf 128656551280651) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 131956697071716) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 6272568599774962565128) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 7969786164642314584102) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 7822284261949826400280) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1080983771564343380) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 7674701293364533772296) (lf 53331750363153) (lf 53331750363153)) (lf 3227927)) (node (node (lf 6715326495144419672198) (lf 1053954473460334620) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 1103490769752735756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006204568) (lf 828747003763834900) (lf 136354006204568) (lf 136354006204568)) (lf 3244369)) (node (node (lf 6375612447) (lf 98962489540660) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1103500667773452336) (lf 141300197630113) (lf 141300197630113)) (node (lf 2040037) (lf 7969876227838769135638) (lf 2040037) (lf 2040037)) (lf 128653329661963)))) (node (node (node (node (lf 1138821) (lf 128654940471307) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 12214599734) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1103496271203270726) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7674737332057157451802) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 131950455947360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 128655746138176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 7305631303900850290696) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17181819102) (lf 882806693846089776) (lf 17181819102) (lf 17181819102))) (node (node (lf 14161240211) (lf 954846690329395224) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1117024657037197408) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7674512144379207122956) (lf 14698569875) (lf 14698569875)) (lf 3227943)) (node (node (lf 119307280507017) (lf 11543314476) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 1103489670912180246) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332689952801) (lf 909828289731313684) (lf 53332689952801) (lf 53332689952801)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 1785867) (lf 1409359877) (lf 1409359877)) (node (lf 106113677893777) (lf 15301640264) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 5534653800828964536328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855513644349823500462) (lf 936849888300892192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187979) (lf 1053928084912439320) (lf 1187979) (lf 1187979)) (node (lf 1515697) (lf 15705260104) (lf 1515697) (lf 1515697)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 3326211) (lf 909834889216999492) (lf 3326211) (lf 3326211))) (node (node (lf 86321931657349) (lf 9150359765465805717532) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 1103472077786349576) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 828752500785184780) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3506485)) (node (node (lf 120407060603027) (lf 1116987273641525292) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 1103500666699710496) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 6125012669280108625942) (lf 1876069) (lf 1876069)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 128655745875979) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 6493920521460625080328) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174948529) (lf 7969786163542802956324) (lf 16174948529) (lf 16174948529))) (node (node (lf 1140957193) (lf 1053941279052169240) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 1080983771027472460) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 8412580074508629049372) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1103512759717183496) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 7453376395475658784780) (lf 53332287332377) (lf 53332287332377)) (lf 3457353)) (node (node (lf 88521223397517) (lf 116560312827956) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 1103490771497566246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007335) (lf 7969741119849947774998) (lf 15504007335) (lf 15504007335)) (lf 918817895927611416))) (node (node (node (lf 9740205138888510980100) (lf 116557293027412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 16644915320) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509461699) (lf 7305586267904576503816) (lf 129206509461699) (lf 129206509461699)) (node (lf 3080313) (lf 936849888703545382) (lf 3080313) (lf 3080313))) (node (node (lf 14026940553) (lf 1053947876122034200) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 1117009263874277460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 7674728314962298044424) (lf 132505178595533) (lf 132505178595533)) (lf 3490073)) (node (node (lf 48929945346069) (lf 1053958871506911260) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 87970862596116) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 7674566191972782178324) (lf 122060489244874) (lf 122060489244874)) (lf 3539285)) (node (node (lf 4228112407) (lf 8855355988668131672116) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231053472) (lf 13289062470) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407411962059) (lf 7969885235038023893014) (lf 131407411962059) (lf 131407411962059)) (lf 918828891043889196))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 8855392017465150701620) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1103489673596534846) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458493610) (lf 6051252716781923729434) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 221195) (lf 14630838368) (lf 221195) (lf 221195)) (node (lf 15369412773) (lf 981896881838325824) (lf 15369412773) (lf 15369412773)) (node (lf 8634058124478226456714) (lf 828747002958528520) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 141303956054201) (lf 7969876236634862157862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 83569326751768) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 1117021364676395092) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 7674737322161552801800) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293467)) (node (node (lf 48929945329673) (lf 128653330219036) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 1103486372243030036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 828753600833699860) (lf 1826911) (lf 1826911)) (lf 3408225))) (node (node (node (lf 1335431) (lf 100064618610742) (lf 1335431) (lf 1335431)) (node (lf 53330676293649) (lf 112163071557696) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 1103512763877933126) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503521126143398363182) (lf 7010501426313609642016) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 1080989264223535204) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879637157) (lf 1080992566315188288) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105593) (lf 7674728336952530599984) (lf 2105593) (lf 2105593))) (node (node (lf 46731190542357) (lf 119856968761368) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 2007224) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 828747003226963980) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3391789)) (node (node (lf 119307280490633) (lf 125355869110316) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 1103489671180615706) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401054597152) (lf 7674701299961603538964) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3441009))) (node (node (node (lf 2483200005) (lf 1916939) (lf 2483200005) (lf 2483200005)) (node (lf 864779649745649808) (lf 14631403596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12027628456416746422278) (lf 7010393326728413020168) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 202317723467824) (lf 7969876233336327274528) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302667) (lf 7822194189957278826520) (lf 1302667) (lf 1302667)) (node (lf 10994466657705893576714) (lf 131948912312392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 8781397851398063046664) (lf 6375989323) (lf 6375989323)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567))) (node (node (lf 117110136316053) (lf 8855247889082935050268) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607917) (lf 12349145096) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967054487) (lf 828759097855049740) (lf 14967054487) (lf 14967054487)) (lf 3309887)) (node (node (lf 981870491076804746) (lf 8855392013067104190508) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1564735) (lf 1103486373316771876) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 7305631311597431685142) (lf 15369789637) (lf 15369789637)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 9060483144) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 16644784248) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 7674512142180183867400) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 7305766427282834440228) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 8855464088253328293964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535523156041) (lf 936849886690279432) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326223) (lf 8191246189211708604484) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856606773254) (lf 954848888547246108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 87970325725196) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287234073) (lf 8781623033578455236620) (lf 53332287234073) (lf 53332287234073)) (lf 3293515)) (node (node (lf 87971467575436) (lf 131953475846196) (lf 87971467575436) (lf 87971467575436)) (node (lf 1441187619047604256) (lf 12349423658) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127008828350631) (lf 891813891356016662) (lf 127008828350631) (lf 127008828350631)) (lf 1026904286984699928)))) (node (node (node (node (lf 286731) (lf 1116987274648551468) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 1080983769416859700) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1103496271069052996) (lf 15235326147) (lf 15235326147)) (node (lf 15906726117) (lf 8781370839695903424538) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269899) (lf 131956025982987) (lf 1269899) (lf 1269899)) (node (lf 125905692565637) (lf 1053958873922830400) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 7969687068957837836296) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105581) (lf 7969930279830390702118) (lf 2105581) (lf 2105581))) (node (node (lf 10403094675) (lf 1116976278525247512) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 131956025983072) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 7969903241739952013320) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 10330573015638421454856) (lf 8855464061865049227292) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 100617327796375) (lf 1103496267847827476) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 7305676346494193844244) (lf 1827035) (lf 1827035)) (lf 3514795))) (node (node (node (lf 1597579) (lf 1105992) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 125357211287616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 1103512764146368586) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175194319) (lf 7305658338692754096160) (lf 16175194319) (lf 16175194319))) (node (node (lf 7526974222789667537028) (lf 131957099724811) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450151) (lf 1080976068271767624) (lf 1450151) (lf 1450151)) (node (lf 130306155323533) (lf 7305649318299359805448) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248952513) (lf 7969903263730184568880) (lf 17248952513) (lf 17248952513))) (node (node (lf 83418980840614172431630340) (lf 128653061783576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681342992) (lf 1103458883646619656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 6125039685380314759180) (lf 119311307530389) (lf 119311307530389)) (lf 3178801)) (node (node (lf 6789122479188201341064) (lf 981890283426283564) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297241) (lf 90170691190816) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 7674737328758622568468) (lf 15369789603) (lf 15369789603)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 131955086458956) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 7674476113383164837896) (lf 15503777987) (lf 15503777987)) (node (lf 16175194289) (lf 7674755349754201849888) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433735) (lf 9150359763266782461976) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 981901280690208844) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 7453250292487068925960) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 936859785516154954) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 14631010332) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686353) (lf 108860778528776) (lf 16174686353) (lf 16174686353)) (node (lf 122060287918230) (lf 882806691430170636) (lf 122060287918230) (lf 122060287918230)) (lf 3506497)) (node (node (lf 18143888236557) (lf 128657491591212) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 1103496268921569316) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 828752501456273430) (lf 15369543845) (lf 15369543845)) (lf 131950455947275))) (node (node (node (lf 1237127) (lf 112159246516300) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 16643981408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175202411205714526218) (lf 5903633718300100444168) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 134155586912434) (lf 7969930278730879074340) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5436219409) (lf 15704719384) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 119860995293268) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 7231979435594699227144) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293461) (lf 8191327255104513048646) (lf 3293461) (lf 3293461))) (node (node (lf 100615985488019) (lf 7822338307344378200092) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 12349177868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 7674521155976508391444) (lf 14564368537) (lf 14564368537)) (lf 3490125)) (node (node (lf 2214846491) (lf 8412580087702768582708) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 1103492971191943216) (lf 141300197744801) (lf 141300197744801)) (node (lf 1974503) (lf 7305766419586253045782) (lf 1974503) (lf 1974503)) (lf 10469212171)))) (node (node (node (node (lf 548899) (lf 918833285130780683) (lf 548899) (lf 548899)) (node (lf 8191210140627843104918) (lf 12214403126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1103503967650562116) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 936849887898239002) (lf 16175177933) (lf 16175177933))) (node (node (lf 42334217805837) (lf 125353654517856) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 128657491755072) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 828750301493461000) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17248936127) (lf 972878685991010346) (lf 17248936127) (lf 17248936127))) (node (node (lf 12013723795) (lf 1053954473191899160) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 128658162090080) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 8781623031379431981064) (lf 1728707) (lf 1728707)) (lf 3309861)) (node (node (lf 119307280507029) (lf 981883686356418604) (lf 119307280507029) (lf 119307280507029)) (node (lf 828762948696850582) (lf 1103472078725873686) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827023) (lf 7674638249566820237332) (lf 1827023) (lf 1827023)) (lf 3457381))) (node (node (node (lf 7158066364012550996100) (lf 13690830859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 14227767368) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964839618) (lf 122059750096976) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040943791) (lf 7969786161343779700768) (lf 16040943791) (lf 16040943791))) (node (node (lf 385055) (lf 7822122132363240767512) (lf 385055) (lf 385055)) (node (lf 1450149) (lf 128657088217160) (lf 1450149) (lf 1450149)) (node (lf 1062963875027697804) (lf 6494001586253917896712) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3227907) (lf 936853188446388286) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 8855464059666025971736) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 82472499068936) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109332) (lf 7305631306099873546252) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3391797)) (node (node (lf 10404098780955983101962) (lf 9150449846254446313516) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416622745) (lf 1103490771094913056) (lf 12416622745) (lf 12416622745)) (node (lf 15772442819) (lf 7969930269934786052116) (lf 15772442819) (lf 15772442819)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 105562176749632) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 5903624711100845686792) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057660081) (lf 828755800930730020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695919) (lf 981883685014241304) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438154) (lf 9150539935839179931724) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 1071975470918910040) (lf 3195149) (lf 3195149))) (node (node (lf 7822230218758660702340) (lf 131951865233436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 1103500665089097736) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 972878683977744396) (lf 1777753) (lf 1777753)) (lf 3227975)) (node (node (lf 1279038238836817932) (lf 105565196386356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 1103512761596231716) (lf 12953575583) (lf 12953575583)) (node (lf 196819964190790) (lf 7231871356900223533078) (lf 196819964190790) (lf 196819964190790)) (lf 864774700399067160))) (node (node (node (lf 40133852274697) (lf 1080976069815566412) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056227) (lf 136354743648356) (lf 12148056227) (lf 12148056227)) (node (lf 129206375243971) (lf 6493929528659879837704) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007221) (lf 882806693175001126) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 981890282084106264) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577765) (lf 1026937269984690260) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843385361) (lf 7969849198544423469064) (lf 62127843385361) (lf 62127843385361)) (lf 3277079)) (node (node (lf 1253401) (lf 8855355975473992138780) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 1103500665357533196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066955) (lf 7305604288900155785236) (lf 122610245066955) (lf 122610245066955)) (lf 3342673)) (node (node (lf 2080595991) (lf 1080962874132201524) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 1103512762401538096) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040049) (lf 8781532967083465801750) (lf 2040049) (lf 2040049)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 1080962875676033076) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 114362497499206) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 7969885237237047148570) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 136348502524000) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 1080969471202164800) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 7453205256490795139080) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181819070) (lf 891813893100847152) (lf 17181819070) (lf 17181819070))) (node (node (lf 7748434236364146507923) (lf 8412670144302153367576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1080992568731107428) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 828744804203675660) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 119309428007063) (lf 112161729380396) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639157) (lf 1103490770423824406) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315920) (lf 936849887495585812) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 1785995) (lf 2483101701) (lf 2483101701)) (node (lf 106113677861009) (lf 1917000) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 5903588682303826657288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 972878685319921696) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 8855139800492854706200) (lf 1187975) (lf 1187975)) (node (lf 1450121) (lf 131956025983048) (lf 1450121) (lf 1450121)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 99516339658901) (lf 98966515908636) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 1103473177297993736) (lf 12953460909) (lf 12953460909)) (node (lf 14967054547) (lf 828753600296828940) (lf 14967054547) (lf 14967054547)) (lf 3522869)) (node (node (lf 120407194820755) (lf 981896880496148524) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 118757993938976) (lf 16711688377) (lf 16711688377)) (node (lf 23891583044) (lf 7305604289999667413014) (lf 23891583044) (lf 23891583044)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1080969472745799744) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 1785952) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 828743704423596040) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419117745) (lf 882806693040783396) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731789) (lf 8855247886883911794712) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 1026932871938179148) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 855785093397463048) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7969885257028256448574) (lf 3211535) (lf 3211535))) (node (node (lf 30238650343447) (lf 1053947876390469660) (lf 30238650343447) (lf 30238650343447)) (node (lf 819754100241744018) (lf 130851011411976) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426865737) (lf 7674737324360576057356) (lf 66526426865737) (lf 66526426865737)) (lf 3490121)) (node (node (lf 86322065875085) (lf 14631206964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1103496269055787046) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7305703369191469744150) (lf 16040911047) (lf 16040911047)) (lf 954846692946640920))) (node (node (node (lf 10268778629) (lf 116554675683339) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 136355548954736) (lf 12148121765) (lf 12148121765)) (node (lf 129207314800843) (lf 7674521149379438624776) (lf 129207314800843) (lf 129207314800843)) (node (lf 25233924184) (lf 972878685722574886) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879587985) (lf 8855301930079440338968) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693907620) (lf 1053967671358160980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579089) (lf 7969876220142187741192) (lf 132505178579089) (lf 132505178579089)) (lf 3522841)) (node (node (lf 18143619768329) (lf 8855392004271011168284) (lf 18143619768329) (lf 18143619768329)) (node (lf 170428463505430) (lf 1103472078591655956) (lf 170428463505430) (lf 170428463505430)) (node (lf 122060489244826) (lf 7969714097152671875092) (lf 122060489244826) (lf 122060489244826)) (lf 3162463)) (node (node (lf 6375596055) (lf 981901279079596084) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 134704134553680) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407411765419) (lf 8191246163922941165590) (lf 131407411765419) (lf 131407411765419)) (lf 918828887084204043))))) (node (node (node (node (node (lf 286725) (lf 1026915282369413164) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 119858847809588) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1103490773108179006) (lf 13356277955) (lf 13356277955)) (node (lf 1062978719843958954) (lf 6125039693076896153626) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 352267) (lf 14630518795) (lf 352267) (lf 352267)) (node (lf 15369281669) (lf 1053954475876253760) (lf 15369281669) (lf 15369281669)) (node (lf 8634058123378647646346) (lf 7231817306008113594376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16711884985) (lf 7453376409769309945894) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 1026904284635660312) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9150666041026793046100) (lf 3288719403) (lf 3288719403)) (node (lf 131955422773392) (lf 7969885227341442498568) (lf 131955422773392) (lf 131955422773392)) (lf 3391773)) (node (node (lf 48930482233353) (lf 1080949679992864796) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 1103489670777962516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576312652513787934) (lf 7305658332095684329492) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3440993))) (node (node (node (lf 1597575) (lf 1080963975187660854) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 116561118134336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 1103496271471706186) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194347) (lf 7231862355198526914592) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 1117018060974129252) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 954875276826345544) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 828752500516749320) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105585) (lf 7969876242132420296752) (lf 2105585) (lf 2105585))) (node (node (lf 46732801155093) (lf 1026940572009267224) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 16443375696) (lf 16040583343) (lf 16040583343)) (node (lf 186922681532436) (lf 7305604284502109274124) (lf 186922681532436) (lf 186922681532436)) (lf 3440941)) (node (node (lf 119309428007061) (lf 15704883244) (lf 119309428007061) (lf 119309428007061)) (node (lf 136902151184567) (lf 1103492969715548186) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 7305793440084505690132) (lf 15504023779) (lf 15504023779)) (lf 3457393))) (node (node (node (lf 4630683653) (lf 1917067) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 13690994764) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 98531217785703672605851654) (lf 7231754255613330292744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 7674737335355692335136) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433739) (lf 774702705234247704) (lf 1433739) (lf 1433739)) (node (lf 1342097980609806346) (lf 136347495694408) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731147) (lf 6494019600652427411464) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 10469572636) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 1103486371437723656) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564253847) (lf 7305703363693911605260) (lf 14564253847) (lf 14564253847)) (lf 3350935)) (node (node (lf 981871590588432522) (lf 9150539918246993887276) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 1103489671851704356) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789605) (lf 7674566193072293806102) (lf 15369789605) (lf 15369789605)) (lf 100064618266635))) (node (node (node (lf 319495) (lf 9328918600) (lf 319495) (lf 319495)) (node (lf 55528894275619) (lf 15301640288) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039095364) (lf 7969660047360073564168) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 14630977560) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 9150611993433217990732) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412361) (lf 972878683709308936) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178773) (lf 7969930296323065118788) (lf 3178773) (lf 3178773))) (node (node (lf 100615582834835) (lf 1026906483658915868) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 1103472078054785036) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 828744804740546580) (lf 66526963769369) (lf 66526963769369)) (lf 3342667)) (node (node (lf 86321998758028) (lf 136351522422836) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926222913568) (lf 1103486374122078256) (lf 175926222913568) (lf 175926222913568)) (node (lf 1071983720075411622) (lf 936849887629803542) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035911486239457304)))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 1026919677798645812) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 114362363281476) (lf 13624729795) (lf 13624729795)) (node (lf 15906726093) (lf 7305658335394219212826) (lf 15906726093) (lf 15906726093))) (node (node (lf 1400971) (lf 131956026204272) (lf 1400971) (lf 1400971)) (node (lf 125906229436549) (lf 9150539929242110165056) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 6051252706886319079432) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007277) (lf 828759099868315690) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 7822338305145354944536) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 128658163056740) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8781559980984648679432) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 10330573015638421438472) (lf 1117021360918298652) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642742935) (lf 114359142055956) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 7674611227969055965204) (lf 14967070879) (lf 14967070879)) (lf 3539297))) (node (node (node (lf 1335443) (lf 589835) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972785569808) (lf 15705047104) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289221) (lf 1103500669920936016) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194287) (lf 7674593220167616217120) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046280383705464964) (lf 136355146457208) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515687) (lf 1117004865827602504) (lf 1515687) (lf 1515687)) (node (lf 130305886822541) (lf 7453223270889304653832) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 7969930285327948841008) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 1080947480969609240) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 1103463281693196296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 6493974566855176880140) (lf 117112149942421) (lf 117112149942421)) (lf 3211569)) (node (node (lf 7969714099905612644488) (lf 8412580083304722071596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526453) (lf 1103478676466827296) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 7969885233938512265236) (lf 15772475619) (lf 15772475619)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 7969624018563054534664) (lf 15503843527) (lf 15503843527)) (node (lf 132507191877809) (lf 7969930276531855818784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 98966247473176) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 954875277631717452) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 828759097586614280) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 972888582535184458) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 10469769244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 1103492968507588616) (lf 132504104607889) (lf 132504104607889)) (node (lf 118761350283414) (lf 891813890684928012) (lf 118761350283414) (lf 118761350283414)) (lf 3522881)) (node (node (lf 15944730714125) (lf 1026915279752134700) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 114360215797796) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 7305649325995941199894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 774702707851493400))) (node (node (node (lf 1368199) (lf 1026932871938015243) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 126459138850916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 6051207670890045292552) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 8781623046772594769956) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 131951596797976) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 1026940576035799124) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 7305766411889671651336) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162391) (lf 8781623065464292442182) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 918820092333621276) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 1103486371706159116) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711884953) (lf 7969669061156398088212) (lf 16711884953) (lf 16711884953)) (lf 3539277)) (node (node (lf 2214846487) (lf 918833285130944564) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1103496269726875696) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040039) (lf 7305793441184017317910) (lf 2040039) (lf 2040039)) (lf 85770967449628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833289358835764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 1103512763743715396) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 7305793443383040573466) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 126452897726560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 1080983770222166080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 7010483398720960593928) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17248805055) (lf 7674737340853250474026) (lf 17248805055) (lf 17248805055))) (node (node (lf 14161207443) (lf 8855355973274968883224) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 1080989262411497568) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 828743704692031500) (lf 1728659) (lf 1728659)) (lf 3162407)) (node (node (lf 88520954929289) (lf 8412526040109193527340) (lf 88520954929289) (lf 88520954929289)) (node (lf 855785096552431766) (lf 1103478675795738646) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1826975) (lf 882806691967041556) (lf 1826975) (lf 1826975)) (lf 3506533))) (node (node (node (lf 1089541) (lf 14227767307) (lf 1089541) (lf 1089541)) (node (lf 88521223381137) (lf 1785928) (lf 88521223381137) (lf 88521223381137)) (node (lf 954875284410613892) (lf 1103512765085892696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911055) (lf 882806692772347936) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 981870490874511384) (lf 647199) (lf 647199)) (node (lf 1515685) (lf 1080980466318344264) (lf 1515685) (lf 1515685)) (node (lf 1062962225558880396) (lf 828753600028393480) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 1103469878763061256) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 7453205258689818394636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3424565)) (node (node (lf 87421711769747) (lf 954857684640268332) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 108862389141536) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 8191291198819703324692) (lf 15772442787) (lf 15772442787)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1026926277485690944) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 15705210964) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 6051198663690790535176) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952529) (lf 7305676355290286866468) (lf 17248952529) (lf 17248952529))) (node (node (lf 7600842271574581133446) (lf 810731502253277208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1053936882281627786) (lf 119860458422348) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 136349911810076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 118756383326216) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 1071957875780075532) (lf 53332287332425) (lf 53332287332425)) (lf 3260743)) (node (node (lf 1279039888305586188) (lf 12080185396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292335) (lf 12349390886) (lf 12819292335) (lf 12819292335)) (node (lf 16040911075) (lf 7305658333195195957270) (lf 16040911075) (lf 16040911075)) (lf 83571943997464))) (node (node (node (lf 9739988966106397196292) (lf 1117004867103031372) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 136354877866086) (lf 15369281699) (lf 15369281699)) (node (lf 129207314784459) (lf 828744803935240200) (lf 129207314784459) (lf 129207314784459)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 864774697781821464) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 128657088315476) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 7305793433487435923464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463)) (node (node (lf 18143619768341) (lf 981901277468983324) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 118756651761676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245066907) (lf 828750302298767380) (lf 122610245066907) (lf 122610245066907)) (lf 3391829)) (node (node (lf 4228112411) (lf 981896881033019444) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231119024) (lf 134703329247300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136355549855972) (lf 7453376400973216923670) (lf 136355549855972) (lf 136355549855972)) (lf 810742494416699403)))) (node (node (node (node (lf 1335429) (lf 1080962874132037643) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 15704965174) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1103500669249847366) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855504637150434525356) (lf 6125057710773940551712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479126669) (lf 128658162089995) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282355879) (lf 1116998268757999680) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323595) (lf 7674566185375712411656) (lf 130306155323595) (lf 130306155323595)) (node (lf 17181687998) (lf 936849889374634032) (lf 17181687998) (lf 17181687998))) (node (node (lf 1220629) (lf 1053958871238475800) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150666049822886068324) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 7305586270103599759372) (lf 48933972254741) (lf 48933972254741)) (lf 3162411)) (node (node (lf 88520954912905) (lf 116559775957036) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 1103492969447112726) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457315872) (lf 972878684514615316) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1138784) (lf 4630585349) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 16107044936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026937276964839556) (lf 6124949611188743929864) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856716849) (lf 999900283084193824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 9150287705672744402968) (lf 1302673) (lf 1302673)) (node (lf 1515657) (lf 136354072559688) (lf 1515657) (lf 1515657)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (node (lf 3449251) (lf 972885284000301124) (lf 3449251) (lf 3449251))) (node (node (lf 117108525703317) (lf 981883685282676764) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 1103475376321282056) (lf 11879686289) (lf 11879686289)) (node (lf 14564352199) (lf 7305658327697637818380) (lf 14564352199) (lf 14564352199)) (lf 3359031)) (node (node (lf 711654513434574986) (lf 1053954474534076460) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 136902151184537) (lf 1103473179177041956) (lf 136902151184537) (lf 136902151184537)) (node (lf 23891583012) (lf 8781343815899115896854) (lf 23891583012) (lf 23891583012)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1116998269764829248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 15302606948) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 7231790284410349322248) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445818464107209818288) (lf 891813892295540772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473613) (lf 105563317338136) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 128656551444556) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 882806691161735176) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 7969930293024530235454) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 8855301932278463594524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 81373255860236) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 7969885229540465754124) (lf 48933972287513) (lf 48933972287513)) (lf 3162443)) (node (node (lf 88521223348365) (lf 12080382004) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 1103500667102363686) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 7674638250666331865110) (lf 16040911015) (lf 16040911015)) (lf 119856969080856))) (node (node (node (lf 684626317392527492) (lf 128657088217099) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185285) (lf 954868679756546112) (lf 11611185285) (lf 11611185285)) (node (lf 129207314768067) (lf 7969669054559328321544) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924184) (lf 7305766428382346068006) (lf 25233924184) (lf 25233924184))) (node (node (lf 14027071633) (lf 9150449835259330035736) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907596) (lf 8855464092651374805076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422773452) (lf 8191237149027105013768) (lf 131955422773452) (lf 131955422773452)) (lf 3162395)) (node (node (lf 48930482233367) (lf 1026940572277702684) (lf 48930482233367) (lf 48930482233367)) (node (lf 170427993604118) (lf 1103473178103300116) (lf 170427993604118) (lf 170427993604118)) (node (lf 122060489179290) (lf 828752501322055700) (lf 122060489179290) (lf 122060489179290)) (lf 3277151)) (node (node (lf 6375858207) (lf 954862083492184116) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 13960151120) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 7674755344256643710998) (lf 129207851638955) (lf 129207851638955)) (lf 119858311290924))))) (node (node (node (node (node (lf 548869) (lf 128654403534859) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 1026940573888315444) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1103496270666399806) (lf 13624713411) (lf 13624713411)) (node (lf 1071985919098699946) (lf 828750302701420570) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 125358956118027) (lf 614411) (lf 614411)) (node (lf 99517413499013) (lf 981901279884902464) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058124478159274122) (lf 7305604282303086018568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153058410180837560) (lf 7674737338654227218470) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1812127763) (lf 128653061586968) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 125358956118112) (lf 3288719399) (lf 3288719399)) (node (lf 131955422757008) (lf 8781541966586139164680) (lf 131955422757008) (lf 131955422757008)) (lf 3440925)) (node (node (lf 10330573015638421454868) (lf 1116978477548699676) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841255) (lf 1103490770289606676) (lf 105015642841255) (lf 105015642841255)) (node (lf 192420910841886) (lf 7674593213570546450452) (lf 192420910841886) (lf 192420910841886)) (lf 3473761))) (node (node (node (lf 1204363) (lf 12885426187) (lf 1204363) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 14631305280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 1103500669518282826) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192090831) (lf 7674584212968361459744) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112711552966797) (lf 1117019160485757030) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368229) (lf 119860458258504) (lf 1368229) (lf 1368229)) (node (lf 130306155323589) (lf 7010501413119470108680) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105537) (lf 7674737344151785357360) (lf 2105537) (lf 2105537))) (node (node (lf 46732801187861) (lf 128657491427352) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16443441240) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 7453178237092054122508) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506477)) (node (node (lf 119307817394313) (lf 131952938975276) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416639129) (lf 1103500666297057306) (lf 12416639129) (lf 12416639129)) (node (lf 15772459235) (lf 7674728321559367811092) (lf 15772459235) (lf 15772459235)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 16107044875) (lf 4630814725) (lf 4630814725)) (node (lf 864779649611399312) (lf 125358016593996) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12027736546106338197510) (lf 7305541231908302716936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17248952559) (lf 7969885240535582031904) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695883) (lf 8412490000317058220056) (lf 1695883) (lf 1695883)) (node (lf 96218878664867) (lf 131957099724872) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 828755799051681800) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 999907981276201030) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 112160655638556) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460881) (lf 1103489669972656136) (lf 12953460881) (lf 12953460881)) (node (lf 14966907031) (lf 7674638245168773726220) (lf 14966907031) (lf 14966907031)) (lf 3408193)) (node (node (lf 1286173) (lf 119858310938668) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 1103490771363348516) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 7969714098252183502870) (lf 125909316706469) (lf 125909316706469)) (lf 112159246352395))) (node (node (node (lf 581639) (lf 15704064011) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 1917024) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460473106039078920) (lf 8781316786604770230280) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 10201333784) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 1117021364139524172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 999900281473581064) (lf 62127843434569) (lf 62127843434569)) (node (lf 3195157) (lf 8781623064364780814404) (lf 3195157) (lf 3195157))) (node (node (lf 10268893331) (lf 128653330022428) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740181) (lf 1103473177566429196) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 7231799298206673846292) (lf 66526426767385) (lf 66526426767385)) (lf 3391821)) (node (node (lf 87971467526284) (lf 7527136372163099492404) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389089) (lf 1103489672657010736) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175128805) (lf 972878684648833046) (lf 16175128805) (lf 16175128805)) (lf 1080947482513244184)))) (node (node (node (node (lf 286739) (lf 12080021515) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 8486529193584326639668) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1103500669115629636) (lf 14161600707) (lf 14161600707)) (node (lf 15906726061) (lf 7305703371390492999706) (lf 15906726061) (lf 15906726061))) (node (node (lf 1663115) (lf 125353386082400) (lf 1663115) (lf 1663115)) (node (lf 8412526040113556504708) (lf 119859653115968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 6125039683181291503624) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181868268) (lf 891813892698193962) (lf 17181868268) (lf 17181868268))) (node (node (lf 14161191059) (lf 918817893310365720) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1080989269525135460) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7969930263337716285448) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 88520954929301) (lf 98967589650476) (lf 88520954929301) (lf 88520954929301)) (node (lf 855785096552530086) (lf 1103500665894404116) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967070927) (lf 828759098391920660) (lf 14967070927) (lf 14967070927)) (lf 3391845))) (node (node (node (lf 1597587) (lf 1138760) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 136352327729216) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311429) (lf 118761215164496) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943847) (lf 828759099197227040) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980976582794) (lf 1117024658043895920) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1368201) (lf 119860995194952) (lf 1368201) (lf 1368201)) (node (lf 1062963875027697860) (lf 7674584199774221926408) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3187075) (lf 8781623053369664536624) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190675) (lf 1116976278525444120) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678096) (lf 81372987424776) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 828750301761896460) (lf 119311307415701) (lf 119311307415701)) (lf 3244337)) (node (node (lf 7969822186296669536392) (lf 1053947877464211500) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 12349341728) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 8191246162823429537812) (lf 15504007363) (lf 15504007363)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 105562176553024) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 14631469140) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 8781280757807751200776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177937) (lf 7305658340891777351716) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433759) (lf 810731500642664472) (lf 1433759) (lf 1433759)) (node (lf 783720904639398026) (lf 1053958874728136780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 7010555456314998652936) (lf 14027448519) (lf 14027448519)) (node (lf 3326217) (lf 972891881070067792) (lf 3326217) (lf 3326217))) (node (node (lf 7822122132367603810436) (lf 125354795368476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 1103496267042521096) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060287819926) (lf 909828289194442764) (lf 122060287819926) (lf 122060287819926)) (lf 3547567)) (node (node (lf 18143888187405) (lf 1116987273641721900) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 1103500666968145956) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 7674584207470803320854) (lf 1892455) (lf 1892455)) (lf 819738704125280280))) (node (node (node (lf 1630343) (lf 1026932874555457612) (lf 1630343) (lf 1630343)) (node (lf 10773348927598900822020) (lf 15705342052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509478091) (lf 6124994647185017716744) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 7305703377987562766374) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 136349643374616) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 128657491918932) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 7453340364479616499720) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211543) (lf 8781623070961850581072) (lf 3211543) (lf 3211543))) (node (node (lf 12282224791) (lf 8412634117704157593628) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319124) (lf 1103489670241091596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762026649) (lf 8191029990041315360788) (lf 136903762026649) (lf 136903762026649)) (lf 3178833)) (node (node (lf 4228128799) (lf 954862082686779444) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695649) (lf 114361021104176) (lf 141300197695649) (lf 141300197695649)) (node (lf 1974501) (lf 7674728322658879438870) (lf 1974501) (lf 1974501)) (lf 1026906486007955484)))) (node (node (node (node (lf 1106053) (lf 1026919677798285323) (lf 1106053) (lf 1106053)) (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (node (lf 8338874188302428700867) (lf 1103492972668338246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 7453376403172240179226) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 15704260619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 1026926274868412480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 7231844327605877866504) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040845503) (lf 7969885246033140170794) (lf 16040845503) (lf 16040845503))) (node (node (lf 12013756563) (lf 981901277200547864) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 131957099724896) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (lf 3211559)) (node (node (lf 119307817394327) (lf 981884785868062764) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 134702523662358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690018337) (lf 891813891221798932) (lf 53332690018337) (lf 53332690018337)) (lf 3539301))) (node (node (node (lf 872488965) (lf 14228217940) (lf 872488965) (lf 872488965)) (node (lf 106113677893785) (lf 786504) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026932878448541828) (lf 5460866824533992112136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 891813892027105312) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 8412417942723020161048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 1117009263874179144) (lf 1351817) (lf 1351817)) (node (lf 1062963875027648652) (lf 7010510420318724866056) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 8412490002516081475612) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 87970057289736) (lf 16174686383) (lf 16174686383)) (node (lf 1098995421161226388) (lf 7674566187574735667212) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3473717)) (node (node (lf 120407194837147) (lf 94564443029548) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 114359947362336) (lf 136901614280857) (lf 136901614280857)) (node (lf 8634112179769926238370) (lf 8781587009179482718228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 128655745875975) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 6124985639985762959368) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952497) (lf 7305703376888051138596) (lf 17248952497) (lf 17248952497))) (node (node (lf 1187857) (lf 8412526029114077249560) (lf 1187857) (lf 1187857)) (node (lf 1053937981793255562) (lf 128657491853388) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 7674638242969750470664) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 7674728344649111994430) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957885309060) (lf 981890282352541724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 1103503963624030216) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7674728317161321299980) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 88521223397525) (lf 112162266251316) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 1103489671985922086) (lf 12819292319) (lf 12819292319)) (node (lf 15504007367) (lf 7674593214670058078230) (lf 15504007367) (lf 15504007367)) (lf 83572212432920))) (node (node (node (lf 79791760533807327459983364) (lf 119860995612756) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 16108044400) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 7231799291609604079624) (lf 120410416439491) (lf 120410416439491)) (node (lf 25233924184) (lf 909828290939273254) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456905) (lf 8412580072309605793816) (lf 11879456905) (lf 11879456905)) (node (lf 130303739076749) (lf 1080980466318442580) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 7453367386077380771848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3424537)) (node (node (lf 13745439023113) (lf 8412670146501176623132) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 1103464382010146836) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 7305631310497920057364) (lf 122610245001371) (lf 122610245001371)) (lf 3490133)) (node (node (lf 6375596059) (lf 8412634130898297126964) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119008) (lf 134703463465030) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407546245323) (lf 7674737329858134196246) (lf 131407546245323) (lf 131407546245323)) (lf 11543085067)))) (node (node (node (node (lf 1597573) (lf 1116991672695062580) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 1026940574022533174) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505183301) (lf 118760544075846) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 6493992592248802672672) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1080989263955099748) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503646887) (lf 1053967670015983680) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 7969714090555602108424) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753462083774) (lf 972878686393663536) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 46732801122323) (lf 8855392002071987912728) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 16442785800) (lf 16040452267) (lf 16040452267)) (node (lf 186922882998340) (lf 7674521151578461880332) (lf 186922882998340) (lf 186922882998340)) (lf 3195179)) (node (node (lf 101715631349909) (lf 14631141420) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297269) (lf 1103496267982045206) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457250336) (lf 1071957876316946452) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 725166411895472272) (lf 16643981384) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56629748359235) (lf 6493884492663606050824) (lf 56629748359235) (lf 56629748359235)) (node (lf 202317723713616) (lf 7305793446681575456800) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (node (lf 828759099600830600) (lf 125351037239368) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 3482023) (lf 1071964475802632260) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190661) (lf 8412526031313100505116) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686381) (lf 1103478674856214536) (lf 16174686381) (lf 16174686381)) (node (lf 14564352151) (lf 7969741114352389636108) (lf 14564352151) (lf 14564352151)) (lf 3522871)) (node (node (lf 8043492070650799079562) (lf 981901278542725164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 1103478676735262756) (lf 16711622809) (lf 16711622809)) (node (lf 195719848296484) (lf 6125039690877872898070) (lf 195719848296484) (lf 195719848296484)) (lf 3416479))) (node (node (node (lf 1105927) (lf 116557292929096) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 1917146) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 7305577260705321746440) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 10201137176) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 1117004865827766348) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 20669964324) (lf 1103464381473275916) (lf 20669964324) (lf 20669964324)) (node (lf 66526426865689) (lf 8191246158425383026700) (lf 66526426865689) (lf 66526426865689)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 125356405981236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 118758396592166) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 7969786155846221561878) (lf 15503777959) (lf 15503777959)) (lf 83571944194072))) (node (node (node (lf 1138699) (lf 1080980467862077524) (lf 1138699) (lf 1138699)) (node (lf 15369347237) (lf 105559559307328) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 5903651732698609958920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018073) (lf 7305793449980110340134) (lf 17249018073) (lf 17249018073))) (node (node (lf 14027202705) (lf 918817891968155672) (lf 14027202705) (lf 14027202705)) (node (lf 1062944631225090188) (lf 9150611997831264501844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912791199888) (lf 8781532959386884407304) (lf 114912791199888) (lf 114912791199888)) (lf 3244315)) (node (node (lf 48929945346057) (lf 128657491460124) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091763) (lf 1103478675661520916) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 7305649324896429572116) (lf 120410617757850) (lf 120410617757850)) (lf 3318163)) (node (node (lf 10805829787) (lf 8412670159695316156468) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 134704671424600) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690250) (lf 7969930271034297679894) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 94567060471852))))))
set_option maxRecDepth 524288 in
private def p31610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dae3c5876a8eb71e2c3ad47818f4e1e623acc7a70eb11dfe3d387928e8b1d143c047738e8a1dca3bec77f0f3d1c4e3bf87128e1f1e743be470d8f3a1c32358c7bd0d611ae63de870e802b1ae400a46b38d660052358c6b100291ab635680149f2f03840308f969e7f023479f4f41811a3d0279bc0571e6d3f6607e8f1088ff023c23f40b1811202c2056c08901590dc6339837086e719cc1b94481811e1202242c08f09090a8603682a085af023416b42cf811a0b3a168c08d05a10b4e04682d29dfb023477e42d5811a0b52299c6710a65113e037844e82e301ac0b8407d80d201f2055c089015502a604480a8815f022405745cd8cde173229cc6710a7114d633885348a6319c429845378ce214da1b7c67306dd0dd6339837486db19cc1b641bf811606fa0dec08b0379070e04581c29f5b06447d64fd7809e3c62778c06d1de13f5630b868e9f2f3e5c03a4f6f840201ac0c78f6e9fa716cc0194f9981c63e627e1c3ef0d1e185c1d6828e8edf03bc11f471d8c360bea162c71d05891b667e184bd0b321b643dd87090ede08ac19484f69fa3081411f4fcf8a2216027e6c5110afd3f2e30782fc9f931894352869e8e871dfc3a147658e8a1d9237ec6d10f761bf27e3c08101ba0b8402080949f8b040c0ba815c9dff023477f472b809e3c2205bc0b70c7a1caa14bc065052d3f0e07584bd016d1b7e36f80b69f8303fc26780d49f7f03fc26880d49f7300547dc86d48e2b1c5404c4337866e03527dec7510d893cc60308f3085330a6405b475f8f7a1d7a7c8c08d062a0352241c08f09050d161a280d4890f023c243475383ea020c3a94f6d86f23db23a9c10706f21ad236ec0b70dba1eac3a98f909ec700dc04c47218d921c82798c32f1e623d8a7ddc4fb01a91b8e37180b69f731eac3594fb780c205ec0af4f678db202da395c72b065d1c6e7b382968daf1b5c38d4fb380c23eca7dac6c90e5d3ece01d80749f1f01847be4f8387ba0cba7b6c0611f061dfc38d8295001e00147b64f8380c21b3437a8f8e85333e0c14c47418f3a1d0237fcf870dfd3dde00a80b71eee1ac27bcc08d1ef13ec606985049f5f094417e4fad82120e1238ac715016d1b6e36d80b69f571d241f24f979f3e0892500c6c90da90b0e04282c292833e1c38546d78efe1b5a178c08901e20bc47cb47498f621d22357c6af0ee523667d488d91402048c4a04fa99f52048409289789f53247409388b88d831b043bb4fa78a0e16723d8c7b30f611b8637080b68eeb1efc3ba4f2f89ba154238ec71d1e5e0caa7d2c2a3071d3e8e26980d48d6f03b435b438580d608341c281709f43084406a47198f561c627cfc70b0d931eac3644f9980ca3e6235ac0630d693e7607e82449f370d7c378cf5b0cf11ad605b86dd0d6a1bc40b1419d809606727ccc03900e91b4e3de86d29e673ccc1964f9780a602a238fc7bd0e3d3e0e7c187188e2b1b643dd86d08d770374170832c8d6f022402480a88d5f02dc35d86e2800f1c5438d86af0d6e1b143ab80069f2b1b7405b4007800e01e27c9c7ab0ea53e462e88403088d3e3e03a800302b93e3604a832b1f171b4c3de872c9f13023c26680d49f0b3e1405b4f819f0202da7c3c7ab0de13e163788f838f561b727c0c6df0de60572398c6b70e61001e00384448ddb1eec3764f7380c63dca7bfc063007603840bd8f7d80ea1e9605b87a50d891c063ce87009ed73dac38a4f7b8f761c527bcc25105ad1d463dd87509eef1ef436d4f7581ce089405b87a50e11070604581c09ee7041c7b8c0b70dba1ad4378815e9edf04240b84f6d82ba01d43768f6b8f761b12373c7bd0dcd3d860738f609ecb02347b24f698d6e1c6a7b3c71b016e1adc3704f65863a0b4a7b1c24d05293d861958f33816e1cae39587a58f761b6235fc6bf0f491cfe1418f32838b022c0e246c38d861cfa343c6710ad21a1a12dc25904b619aa360c6c10f6d3d7e0b483929ebb027425b4f5b8f5e1cce3df87329eaf19cc7ab46bd8f621af43a483de9eb30c9c1ef4f5786a20dba7aacf2300651f0633685090ad21f027a9c22107c11f060a485328e7b1f0439e4f518eea1efc3c14f4f843a0f827a6c6710a1215ac09e85329e971aa433683bb0d0d3d2627d865c9e8f045c33546f98d821be2383c7070e6b1ecc39a4339869a0ce406a4f458c8a1a3a7a1c02d005e16da7a0c31d059d3cfe18d82d09e7b183423a84ae9e7719dc2cd85078f621ecc3c244fd89fa03042834f39803600bc21a4f3786d204340a64f0d881a3c3279ac08f09aa10342434f338ce60eb41b64f318e2a3cbe3dd872a9e5b1a9c3474f2b8182034411f419d80d203d40ce807c8de71e743794f29889e3c9e2eb866a9e4b031c06680329e47094c12a866a9e431a1478fc1a90ae13c7626f80d49e3719942a54f1981ea01a40d3807c9e2f06842b8477b89ee16143b787bb0ef53c56084814e848f02ec06482428483091c05e82409e2719b43434f1189a21412787c0cf04853c3604784d508fd3c1e04784071e0d3c2e0378405089d3c2603480f900f93c1e24d84cd08fd3c1628985150cd219841b68f03851a09e40194f018cc21a3a77fc31f05a53bf612b82ce9df719e477cc5bd0f5e1e3e3df878e9def186c3474ef58a1a143c0194ef38652190a778c25706360a82171c32905c52b7e27584ef15bd) (ReplayFast.packedGroup 6 0x1aa42b78f12a28f44a441d514587861a6a6a0c2e11a81450e3548686a283023c045857ca27f1924282464f8c9e141280fc609203d44f621185baa2771ddc28f4d718846147a68acd751ae2072c68a51398abe049489a5137824e44d61b0873b22671ee433d51318efe1cda897c12106c144b6311877d0dc144a6047808b22511de61b0873b0ef144ae044808b03c544a6285857ea24f1a9c34e45d58baa19aa892c56d22471a8c85551218c2a0bf288fc5a50cd5447604680892239407e047808d203d447619d82fc8d8709ec17f437b86f619ec36187b8a23719cc3475119a10a148288bc50509653f36047808b1f994456312865c9df33be433b51138ada44463548f12a21f023c0458fcd1075443602a80aca21705a428485310a96153426d8f0aa213097412f866aa20f019412586aca20b131420185d1088d440e04384c30f15440618781fd1f2943fe06e80e7187509ae125826aa1fb04fc1ba50fb841206f287cc0fb21ef081406a50f59d7a117c76750f39b36117c6ca50f184a20b3a877c203062e0fa41ec50ed87da0f9c750404d809a01f2871c06b21c5417e284905ea1d7016c80450e98d7e1ed2873c6070c1a11fa872c1770306377a871c06f0a9d438626e86989b130c1c1858d888bc3150420886990bc2113a86fc05702a5328e15a8ca2a1bb0c5c1ec4fdb9fb61b5232dc0d9006e415c27f81c70cb5436e046831d01a9436679a8f0d21af183430050d581c601d2869c1170b160712868c1170389433e35886c6a19b00e403a4f7180c63dc2161c24d0585432e2d7866aa19318f4197443d89aa10f26b7cd6d1ade15046b44f8583da3e140b050c784120c741ec50c5814e079a861c2150b3943063c785bca17f09ec1b650bd82860ebc1b750bb8d521a3a0abc10b037905460ab801b02a142e62858530a16f15a485450b58c121a3a21ec40d089d10ce219801f087942ce07980aca16301542518407086942be39d835ea15b199c2e650ab877e3c4a854c50b0a65429e20c8496a14b1e3c2dd50a38846125a850c50b0a6d427e1448372a13b0ebc1ba509b885614da84cc1690aa1425e1418374a12b1424299509386a20dc2848c42b0b99423e0b48390a11b169c2ff508b88ea15e2844c1690ad6152a843c5a30a0f141c33d50858eee1edc33d50838d560d241fd50818f5e19ea7eac66f1fa941fe355868ea0fb08842d1507b883216ea83cc1470a6d41de2d585a9006541d62ab85210a3e047420c81e7096e085427085a2a0e7142c2bc50718a2215ea1a2c333068941be31680d4a0db19ec835c74907c141a60a48372a0cf04f429942e586520b920e9c12703a541962c5869ca0c3021c0409060a0c70cec1fa506189da12520e8c083010208740e8505f829214ca005c0650eae3e4c7b48f9500160a5a82ec087098a1e2a82dc08901de035282cc0550155415e07e82429a8f039406c80e31a8d11162228fbd9f7a01e282ac1cf0129414e18483c987ba0f22828c5ad0bfd413e3a183c89d4b115422d8ea4a09b012405545898b12412e2888578a093081c08881bca08f186c25a5045832205c2821c3dd03de3e5a820c1f906f20572802c60b200940fe0de81c1023215e281ec203048940ee05381e29fa716d47e950398b6e19aa81bc411081e19aa81ac2b91a9d40ce7c18434a0630fc4347502f899e113a816c5090a6140ae31586989ed7092c7d98f6b052940a61a8836ca04f083c0b850258c1a1812811c6310d314086304901f8c4a180a32dc489012d194e32d86530d1d407606c803700e9406e06984fea0331a9c34d50178cb2141280ac21107b1404e3428570a02307d40d9500f8c2a0bfa7dfc31704223efa78ec2111e3940360a78157021a0db2805c5ad0c0940267c18438a00f0e243354f1d864a3c72802c5a70c091ba637486d49f3f3e7c11350038922025a800cfff01de14127ffc6550c9e1a3a7fec031086d25064a0815e9ff700b41474ff9826609cc0194ff7838e055237fc15f0dfe06ca7fac2d901591c8639082c29fe73c8c1474ff18d9201e27f7c4dd1e153fb6339866d07813fae1ec83250d313fa630782fa9fcf08347f2c10902e13f8e306868e9fc307cc0af4fdf805a044c1b7828e9fbb172c21c4fdb8d9201d27e2c0f3095202b27e0c40508713ede03a87bd8d8a1bb43cd42c585ba0c1404287bd000a0b127c6cf8702bd3e0e20584090cd50bde02982f7095a02b27bfc6a31e253d9e0cf876e9ec70c1c798c0dd00820b843de4f2981fa13fa3b7c1dd0edd1efe38c82948db303ac36c42c5860a0b123dec0811f191c5604087148e37019438d429980ca0a623ddc06f1e511ece1838f30800f019c00347ab83da3dfa3d3c3091f051d4e18787528f3f07b47e2479d80de3f023cdc1ed1f6d1e660408f6280f3018403c407580c201d203bc06100ed0a5603282948133020404c41b3810606ca222c0670889025604080948887019c221444780ce111a0b1c06302c5057e031815e82c3018c0b0415d80c60572235c08708d5025e04080968f2713b424946f78f661bda3c8c7b30f211d9e3df87668e471efc39147058f7e1c12359c7ab0d651c463d587108dd31eac374478b8f763d9a356c7bb0d591d763dd879a8e9f1eec3ae474d8e9e1d3239dc74f0e751ca63a787288df71d3c37d47898f161e223bbc78b0eed)) (q (ReplayFast.packedGroup 6 0x13a427786ff10e6462445784570cfa1ee43a6845108b2139427882170ad61f2c036806b00d2017c63e8cc119f610ac44f83b907660ae415a83a70026206c66c8cb1104a099c18383791e6607b41f04217a31213bc37f88af08ae19f43db86f909d221cc3e5845108b2139427880c9017601b403487d5042e216c6608cfb085617d415c82b50b9e3364658830704961c6c0fc81ed19e6327c1f3824490b746243e588af0cfa1edc37c885b042f01b4035806918de31dc0c5842b042e17d415c82b50b9e31cc8ee8c6c90b74624457867d0f6e1e2433886f90f9601b403491d1031a07b4110885b165e32e465491e98c2e3cb2654c5f505720ad42e78cd11952477612586fc965f01a47d38b2ea25b147c43f4fa7834a14bc2b846ff8d4a1bfa7b9c1a904891d867d3867c8dff114422c84e509d213c42779189019201a401091dd19ba33f437f876123d201a40358c7700da32e402f808303e61d4c675869719fe0c442e8912c8ec301a45a38cfd0a161d842bf868f019a00948e5476180d22d1c0368cb90aee33dc201846b0ec23e4c8828f4519fd1bfe034845100d6116463b845719f615c47908173034a325c62e81ed0206057c377875f1ee61bfc642857719ee100c2354f7380d201ac63b81ed00da32e406480211ee647a60e28c849ee7020c3a98f7319d60c4434b8cfea3cf07cc7b951e58cd215428f1c025002e47828eec025002e47748f0c5ef0871477e34b82b90cb947768e991cc914b202c40f82671149476e3d791d98e660d7a8ebc3791f0147560348b2ea39b19c434750c388a2116433884e900d2337429787c7239a430c355868f23a7009400b86130b9210da861c45908a201a466e852f00d631d462d855309de4624457867d0f6e1e2486187d523a305d42ce50c380d601a486181aaa39b01a40358c7518b6040c0368cb50aa6139427884ef2312017c8e791cd115e004c3f3867d03561ee410a874d07c207e41bc830f1f0147368e7806d00d232d432591cca39f032405d8173048a46c28e6c06900d631d462d8103019202ec2b591c7048a07b464946e9812e1ba409451cb8c26182424047c780d2020404387c71882128c67051c79ee215ac3e1464b86220c1c674864b1999462688881850d0a20ac2b4806f00d2009400b91c719be46248de51c780d2009400b845908a2471a8dfd1bd19bd11168df88228027214c277885a800b004c00284449153184c30688a8a3930d0c1fd51c7a31233728e2c7df0faa13a430987d8a38701a466e51c188be05dc6f04c5d80de317422c845f1b493176037806918be114462e51b180d601a48d851bf89de20928dec45908be3ada8dcc025002e172421c485f8c321a3a0c2d12310be44440c28f7f077646e28ddc06f00d2344422c8eeaa373032405d824500de01a401280170be617c43ea884f1a0a114467d91b7a35e10e2427c06f00d611646fc817b1c8d1f563ef84ef0fcd0616891885f019202ec03580690042005c3ea818507760ed4122884f1b8e327c0bb8d7b235e054a149cfb30d8a0a4c3c5485fa246217a8c6c06f00da01a422b8463197544468c683bf222146d685785bca33b01bc0348d130ba23412777c06f00d637fc77483790ba23b7434b8eeea2234674888918d019a032405d806f00da01ac034824505720ad42f685f30a0a217c6878dff1d163ba47358e4d1d5a05ec42783070f861f9422087aa90bf46d48d7885ea36b1f7c3ea91af0aaa1f6a8d7c06f00d6218e284854c90bf217c2ae855910c5217e43c856310bd44461dd918c830b032405d806b02e646bc8da817f030a44446e051b5a35e05cc06480bb00d6379c0bd91111c7546be0b980c9017646bc888d111048946be8d7806b00d233940be8c74a36346b48d88c5b00d601a48d9c17518e946c603591ad235f01a464951ada35a05ec0c08d64a35b35d40bb8dc0a35731ec0ba8c62a353182c24051a782ee37928d2c17b1c79193e06680bb0c9d468e05d80cd23433ffc282519fa3361a3a8cec6852319466e00b80230c2e186c147484f90c61f54110884ea333040c7b8519782f606046b5519586c2464e39a8784a32301bc03580691bc6337c0bd8e36a31f186414490ada15a0db28c6c5f3019a02ec2828bfca31701ac0348de519c605ec71c51898be210e289fc0cd017644fa829c1ef20a5400e183800a8dfb0c1c38d4007800e0a5a0fbc117021a07820d9c0df03ee073480186fd0365461e1258311052d3fc629881528ee33fc43b85185809203b403e51839e4a113a8c0c4dd089d45fe2d68606a0571a94815517d894645ee203847e8efb03ec1f48242836704140e681b28aeb15d40e2476388d618843be8762a2f3018c0fd86e0a2ef03bc0ec80a8a2eb144c20a866aa2e7076c0ab517188da162237fc1f3020e07240ba86fea2df10c402b85cca2db078c0f3810b038945ae26c85f9082a12028b4d0a50f5d459e284866aa2cb05a48b05163873a3d5a893c3cf224d45862888579087a15427adc41f0b751cde39b877f0b790d8e7ad83628e6f1cdc1b150db8406436a8afc421214945760f181e100a202b28adc475096945663b58794a2af1a2c23784b2a2ab0d5409b8372a2a7186c05382fca2a30154058500b811e0234805514f9d7e33a422a8ec8a15f42bc3cb514d8112023430c828905fd452e13d8374a293) (ReplayFast.packedGroup 6 0x3dca405c06d1b0e462406480bb0b7210ac2e58d810076092c40582d904da1c4435c872f0d8e0ae46c980e3060e0cac03a83db044205cc1228d78901702ec00b80ad1a32202c1708e978572364a405cf3b1015363622d84551c0a468c6d98da700da361c0358d6b2312009400b80230ae23c8421c8d6f02e635e42dc8d8101c207b401d8fb304961b1436386ed0d720ae40b0826d1b260de416c82db1b463d046c64e05804a005c338866f08722e126ccc1ed1c09360e01b8f7c8efb0dfc06680bb00de01b43be8d9b1b2e360c28284ff08aa18ec2448d95093644fc6cc8d9f0982100c18885d10ec51df61bf877d1d2e068470d4e9786fe033405d806f00da3a5c73d8ec51d9e115428284ff227e3af431d84891da6126c26483110ba23b3420187629d2f01bc1bf80cd0176116c7618bf71a4b14143278d249c37462403785710a5e19c48d18d388efb4624035877d02e6158c8c884551c3615c42978e499bc205ec71a4e1b9bce05ec71d477d86fe462406680bb00de01b403580690efa06c43f485611d8a379c73d8ecf1c7611540f6850509fe038475e86490cb2126c7698e9f1d9a13242e884031c13400c223477d86fe46242a9877d1b873cec3f44daf891201bc036806b00be115401e8e751bc638dc74d831101c207b403a86c50d8e1b3482e86d30e623b04197849f043a025c6a64d399d861f8e22a8eba8efb0dfc036806b004a008400b80230ad613c422a87e317f63b4473c8de51c723aec29d80e103da10e46b785b90b86397c3be866a8fc7115406680bb0a0a13fc32787e31a7135be01280171fb934e606680bb0a0a1154012801723c2033405d850500da01ac02f8e731bc238d489f865901c207b475f8e9900ea132418885d10d923e54699d003001a111a3f1c03700761f8c5fa8d258caa1a3a3f1c025002e10e425485cb1a7113c60378ec309cb033405d850500de2fdc7ff437fa31201bc036806b00d200940108017004613c4009837f17ee337c73a8de31d8e118c8de8ec509ca365c29785711e2e10e40b9853b1c6e16e42e185cb03da19ac72e877d80763ecc12586c50d8e1bb435c816104de0ddc1ae835a89cb0dfc037801300d2337c2318ec5237a01ac6f1806d1cea139427484f109de4624064811d02ee040c69286c50d8e1b3437686d30dce1cc48208eb11a6635346b787e303561df40ec8fe11c211f8e009806900de0dfc66f806b1bc605dc08e87e29adf01ac0378de3020601a466f803902ee04740368e750176017c00b8e9b060e0cb416c80ad0152128c0e38ec10252021c28d878b0ae207cc0d581d91c2134ce034806f19be00e40648023012e1e640e381cf05b238dc7a0877d1d1e0b7474d4d2580d201bc66f803900d6378c0bb8074909f0c4482e46e9839e1ba23f3c7e71c12073469947e7839e072469246ff8bde10da1bfc6ff08be118c00984e509d213c4277918900de01ac1bf81731ade1f9c4278fa71bda05ec71f47e7a312032405d806f00da01ac0128017047e09140eb83ef07ce21cc3f386710d1e22a421b8ded1cfe1d4e76a87531c2921ce337868f0c2e18444394d6f86fe05cc37f845f08c6004c2779189019202ec037806b1ade370c12283ef1b5e05dc5cd8df91bda15c42948e1a9b5f004c37f837f00d6118c6b78dc3019205cc05d824507de13bc8c4806f18ba36bc5c38dad0a7615c470dce1b1c5717243474d6f830205ec6b74dc380de01ac6e181771aed386e33880c90176009400b824507de14dc6c5c68f115210da40dd1690cf91f9e0378025002e15c421c8ee086ff1bfc22f84630026139427484f109de01bc0358025002e1f9c3f1886306fe10e440d486380de01ac2b5886286ff0dfc22f846300de01ac40dcee118ba37b40d4803902063edc71f437f88c616e4037806d00d6172c40d81a906fe37547158d8500722d2e0818fb686ff06a42e585c30cde16e4037806b0042008c5978d6f1b8637ec6e680390a76092c7d9866b0d8e1b3435c873104de0d745a58deb06fe0d6a5a5c06f00d61e9c15c8dda965f19bc2dc806f165e2d2c16c8d8b00de1b1436386ed0d72057c001800f020609b46bf4b4b80de2d2c3628d8b9f6643346bf4b4b80de017c01186ed02be0584004810306f21e2c6d0830d1e82362a597c1a9019201bc0f981ed1c12392429d90d30cd5206e037806d00d601a400b8df91d1236b40d68e690072040c1258fb30d8a1b1c37686d30d72057c820826d03e63b6c16c8e1b07ce45dc1238d5d038e025a3f1c45f08c6004c27284e909e2462403787e90fb219f43d787b70f1e1e242ce85bb0fc6227c2b8881b1dc1227e284909a904b11d42ff47e78dfe117c231801309ca13c42779189104a1fa43f391c50cfa1ebc3db87750f1216743e1811d09c201bc036806b00be149c3ed91af0a5e3b8c6f68e7f10b63b5435291de90b70de41878f84904b01bc0128017034a067c7708e47236e206e035806f1bf207b40368e89004616e42e58e6900763ecc12586c50d8e1bb435c879b02c209b4004837905b21eac76d830d1e823a5a3e5c6a50d1d1ad6036806f00d232ec0358c79169205240ed868f190e1aac3238083020e0f04683837706221ad237fc06f002601a45a542178c36029c25b401389de462422b84510dfe22bc33e87af0eea44b422c845700d2004c8618ce48027))) (q (q (ReplayFast.packedGroup 6 0x31e466f889b0f92033405d8505113217d468184f309ce173c15a82b90cfa32ac66987b704961bf437c81ed0319319e03780691136337c2a980cd017617bc28288991a0619f43da8781057217a466988950c7a174a0cfc59f10c635ac63384e12312226c69287c900de01ac0348025002e21e421c855b0c2e36045c48d051d8a3bac6fc82b5165e17bc15c88991d52139c183863d0f563bb47238691033e306a6c0c025002e10e43e4806f00da01ac034805f1f4e3c5c66f91911cea378c71b80e503da35bc72e8fb30d8a17bc2f486ed113222540b084e7052535ae2cf8863004a005c6c08439019a02ec8c48d6b1b0f17bc2824d8198ce218a232c4650eb21e126b5c89b00de3b0c7d38ee90ab646bc43c4d25804a005c21a8c678a5e46ba5c4c06f00da3a248c68e86965f39a42318e6690c7167c0378025002e2e246338dab18ba218c435843709d63492431cb8900de01a462f8c671b56365c62e8b8700d635a40368d850b3e032405d88630fbe05ec6bb82b5057208fc1228d7f1b22071c1ed83ef1ec61a3c2568d1690c7167c5c4806f18ce36ac6cb886302e601bc0348c5f08c636b40728c5d00d635a40368d85004a005c6b784390b862cbc2738d258bde2262689c7af0eea149a633c59f1712138406680bb2312226c28285ef111e319c2a9855b212a21e2633d189113619dc3da875908ca1064210887918b3142429b4b89a3aa115422c859f18b22e246da4c599c0a468a5c4c45b08b2032405d806d00d635ac6cd8d871b662e243ef817b1af209141f383a11b460de44114b899b020ee415c8db71b25207e2f484388fe746e4347477d80d201b462b83070def0ae462c46dd8832170c2dd888e8b3f01a41bf877d23121bdc2cf8c6318b6319436e81a918a605cc0348c630eab01ac0348c5103da033405d850500da315c0378c5f00be196489f8c5918ce362407384c90ba21d54223800d00223dc23aac7551f261bcc7ca800902bd1b7606680bb09fe193c282806900da315c0358c51165a01bc62f805f0ae214246c6853718a6126c25481ed18c230dc04384c101b6196489f8c5918ce362436e459f8efa0dfc06680bb00de01a42cf8d03169246823c2c7b50ced1bde8c485531d81167e1bf918900d601a437b85530ac215542b1859f11021fa410a813d03620ee43f946f78dee1e141bf877d103e033405d80691a2614145c44d1380d2229c5c4c2b5195d229e32786551a251bde3c2918906fe1df437b80cd017601b4035806919c632d463a8ce50a0a07b42b8852f227e196466e8ce9199a0ffc26485d101ce38223c2d18906fe1df406680bb00da01a43c28ce3196a141489f8b8919d11e160d2881f0efa01a415a8cb08def01a42d087850f621bdc0c68f730cf61fa240fc77d23120dfc453859f0b421e1437b818d0f6201a440f867d0fd206947ee481f8efa46241bf88a70b3e033405d80691a1e2d4c692459f8ac215542b187e91102050c40f91950b3d3dce7b98ce51fbb06846494f73834a067c64f4ed180da01a46608cb51f4e32e25a8c6650a99229e06680bb0efa229c28291890cb22d447b9826300da01a415f4b51819a02ec3be88a70a0a19543278b511a273a5c60dc021002e446c0a94b51819a02ec3be88a70a0a44fc1bf918916a2306c2b085551101306e03680691a2633045c4c5d10bd62e225a8c06b00d208540d8837f231204f41dc902d08321fcc2b0875b8cfa119c3ad87b68fe71fcc10e885c914f0dfc405c06916a11df61bf918900da01ac3be880b114e3e9c0d285711da2306c22a8f7d01c23f747408def049605ec7d987c30d8a0ae47bd8ea3060e1eac22082969fbb19c48d14f7da31206942b886711f4e3df47ff8d57834a032405d806d1aad3df60d280cd019202ec03685051aaf390474082b91a3208fc0ee8ea307b6071c7b18d56983746240d285710aa6033406480bb00de01b460d8f7d0a0a3a1c72282b91a3208fc0ee8ea707b6071c7c2cf631ab53df68c481a50ae219c40378f7d1c8a34646c683ef07ce191434d4f7da3123dce0d285711d2f19c47ff4c1b8ce23a5c7ff806f18353a5e8c480cd017601bc03585051d2e37da768c80b114e1df41bf8ed108aa0ad4773d189034a15c433880cd017601bc8d08e669da3202c45391890efa06942b88fa706fe3b4415a877c9da319c406680bb23423992453c37f1da2116c79d88a697bf0c3c7b648a79da2116c405877d06fe033405d806d114e438c2828e8b056a39ac01d824b05723ab4071830717be01d47b586c51dde3dec14b4bdf80da3a2c183806b1bfe032405d817302f6393411f8245038e07741ed8f311ac1229e768845b08aa0dfc8c48025002e17ac4538bdf1dc617bc8db4ee39dca44fc7734bdf88b617440368bde9da346247688ec18ac215547604ed186fe033405d806f1dd230748d04ecd8bd61412760d1af11013afe83f82449d2f05ec6e14d8da0fe34625c4cf3b114d202e405806f1711229624f8d1690171df41bf8025002e115422d8e052346369c6c6880b086e22946c0c2b51b01229674b806d1b0e00ec6d98db500d646241838db71d7e3cec1d688a49d7f0f6c07182d90c360cac347872f07de1b246bc919700e936de0368d87060e038c125806b1ad634646bc919703da3ecc7b686c51b463dec34b82970ba236da68cc0c90176) (ReplayFast.packedGroup 6 0x167c22c800900d21df467e8685031201ac62881fb00da315c24484c70db21b8c31d84f30bea173c15a800b18aa111c125800d0e351b8e034806b18a207ec37e889923a6363462980e90ef51b6667e8025002e10e4004859f00d211640c480c90176166427788a918a606a4122868387de47322cfc0090dfa33f40c480c9017601bc01280170b3e0f246d586830b3213bc2748d77035209141f788731b151a0e037806918be1d7c342806b1ad207ec25e80e500da361402f8025002e1b643418f950dc61b2438887190ee61d1421b848909ee18ec2fa85cf056a0a5c1258d7e8e8b16e42e58d7f0076092c7d9826f0f560a540b9835d1aee0ddc1bc83c107ce368236cc06f00d2317c3af84bd00d635a401280170f3635dc36c84370b961f243d58d7e8db301bc0358d6900d2317c0bd875f03f603942c1805f09121b6468b84a31b5215e4881850b0d8a35bc7d98d7e8db301bc0358d6900d2317c0bd875f03f612f4072805f010200dc38a86d90e891e6e037806918be1d7c0358d6903f612f4072805f0f3616162c286e28fbb092c14a479b817601bc00b8081010e020c68b8da91ae6076425180aa8ebf01b40378d85060e1d1615c8d908d0703340378081010e345c8be8da8879300241e48cfc8b3f21ac03780090dfa33f40c48583019a02ec035850509fe126c1e48d691b5207ec261859f0a5215e42b5806f00d635a40348c5f1b1a35dc0bd87dc8b3f01bc06680bb09fe0f242548d170d0a01a40378c5f010201ac6b4806d1b0a033405d850500be15c40b980030cb236421e4c1a51f4e1a0c2cf42938ebe11aa004c00902c31bf48d1400999fa01bc03480090a5e004662d8d9708b2366a004c06919fa0624036806b00be0f2426387451b36338c6f28e7903f635bc6838e5f231638e401d80e100ea1b143a886ed02c21e6c00480110526111a3a2c3c908b201a45a145858e8a16121e4ccfd031201bc6cb8ec31a0e38dc2cc83c89a0f06842cf867f0ae10f26034806f19be46441e48e3699ff33fc66f84611d6d33fe22d845319b91b06360851e99fb0624655c58321c5000e07183070f163dc4362800300e91d06037874118cf319c22d8ca988b23b3a633cec51837118c7614b5b983a118460448af9832117c604488f84ce0d9489885c090ff1bf460746ff8dfe1402435c0cd0176129c8e9850090a321442ad85f110d52146428832910fd21ae457832910b9218e071806f00da393c69e803b10170b847ed87988fdb07e47b6474180de01a466f8ce508ae338a220c30704960b8438a809908821b5438c82968de31bc41b046fd804a005c338866f0871179e7ff85008b3f14bc60d852f237113c601080170ce619c40a943c9804a005c21c85b901c201bc036806b004211646f18e7503da35bc72e803b04963ecc36386cb0d721c34137822706ba3fda0cfce3908b238da0c6ce3f08b239020c4c8630b3e462444d819f09e2154c33b87af0eea062422c8455031a386c2a9856b0df906360358fa7034a15c43ef8671056a468c6f78e6502f6355a0c4c59f2312226c2f3889509e2154c33b87b70df2067c43180cd017601b403487ed1f4e06942b887df0ce206240c683c908a21d048d08cbe8e8311442e8874100d22d6a3a0d13f10150f260f691891136225433b87b50eb211043e4806900be3b4467e84670ba203a467f82b919a20c1c36f8741060e07b434b8ceb06f20f223f6c59f2312226c2f3889509e2154c33b87af0eea067c431806d00d232d42e88ce9227e338c2288cdd0a5e1bf629388788bcf13c42a9819f0b3e46243e48863019a02ec037806d00d601a402f8025002e1bf43f684191f4e14bc7688ce718ea3c5c2b88439192605cc2f385c30a0a22642f28ce309e612ec42d869719b51fb62cf8863033e13c437e80cd017601a43f68cdd08a23b3467147ed8b3e218c0cf84f10dfa154c8c4889b0f9201ac03481a50fbe1fb47688c77103e33e425d85eb113213cc33e87b70df206340f685e91951207e06680bb1d991fb627888630b3e067c37e85eb019a02ec282845110151bf601280170dfa14bc40f46fd88aa116406680bb00de01ac2f585051a7237bc0d287df02f63df415a8e6489e346bc0cf859f2312226c06680bb00da01a443c855b09e233043f68cfb08a2108468786fd111d1fb62cf9189113621e42ad8419043d1bf6282913f0bce467444a44f18b3e462444d88790ab6067c22a8879043f344c33e419f8b3e462444d8863019a02ec0378069033e087c43c855b09e23414770845f08423ba46c3888e89e3462403780690ae2069466f91bd09e1087e10f8863235e19c40cf859f0ad61bf444785ef0fbe1fb42a991891136033405d8505113219f43da86bf18ce226406680bb0a0a1f7c064806f00d6117c2758ded10d605ec30b8e3f096e077411f46fd8fbe1fb42a991891136033405d86fd0a0a226433e87af0f6a1e3c35f8c6708be16ea633c0c9017601bc036806b1bee3a1c321817b056a3914773823f048a071c0ee83db1f091fb603791bd1c351bf68c48553113619dc3d7878f1eb621ac35ac6130f95087e43191af0aa619c40cf859f231201bc035806919be31e467a81a50fbe319c447841f10d61bf43098d8d20fe326442981ed043e3ffc34782191a0612dc32387ed1a0e12fc35a46fd80de01a40368cbb00d6)) (q (ReplayFast.packedGroup 6 0x3634282430d8ce23c845ad42c38586118c2308ede85873b8422f8ee8845b07e45ef40b5816a01bc5da40b58012058c01c806f00da01ac070818105860c34374859f016602d40f681ef1bc637546fb8ddb08be118c37b8f991bda37e436286c70d961b3c3428f7b0dce1ae43868773045a13dc28d8129001e0a541bd889a89ef01ac037806d1baa009400b8d6f086a10e46e684890b72092c27b832904d9167e0b18009030201bc036806b0b3e3a1c6fb8ea702061d4a2cfc1630012060407080390dee167a3afc51b02511d560f68f968e43038401c8fb68e3f040c3de430d8586058c004818101c202ec037806d00d6005c0e381cf03921c7c7438df71ab638640f680a905b21d5417882ed1cce3a547d9824b061a1c823aac02100d601bc6fb806d1d0e1d147b690fb1db11c7e01081c7019200240b1845f037a1c7a3a9c7bd1f311ba615c86e88e8b01bc0108307061e43ec750471f8392071c0c080e100de02ec036806b00be005c3f38e0d1c2236ec70a80ab03da128c70b82b9010e12e47078f99060e1e92374c2c302c600240c0811d00de01ac0348ec30356147637b87de85870b0c0f6806b00de2e6c8d142c382c600240c080e10072033405d84ff0a0a1224161851d0dd23ffa38dca011f311ba608e806f00d619bc37e8b9b18122dc40f38103039e1ba421087ee8a3b033405d850509fe0604037806b00be127c7ff8b9b182e021c32c864917d2308c26280028587033405d850500de01b45ec8ffe82c701a4037806b18f2002466f8163193207b4081817502be3e1c385851d1a0603a437b8227038e073c1618c468def16641bf42c381d201a4037806b18f207b4081817502be1bd439886f300da32ec05d805f002e02a416c82c319921bdc17684ef09ce334c3e483070dbd0b0e034806f00d631e40f6810302ea057c377871f00da32ec18682c28a3b033405d851d0a091bde05d801701520b64036806f00d232ec1768cd3060e039c196436b839e0daa291c0bb002e0bbc054451d80d201bc5a48ffe849b021412686b089e300fc1b5c0db012d058e037806906d634140358c79020634641ed806900de01ac63c83e719da07e40368cbb07da334c183837902c6413c37a436b80d201bc1b5851b0aaa147467a84f10a4601a4037806b18f205e42a9811d035a1f7a291d1b900d201bc5a4868f07de091a278c36b0a3601bc034851d19ea46e42ad855500d631e40bc810309e2148c08e81e68a47154c034806f16921a3c1f780c901760914891889a89e3009400b843500da01bc0348cbb00d631e485884a9014e3404681808709720ae4669830701d63dc40f681f3193245dc643436b823a0dac2a9909510ed0dae2a990a92312075e43c8561110106ce02281b2801b199429b400999fa002400681d709e2193c03486850a460dac629875502e61b8e62c857089e3033405d81d70a0a00340348b411ffd075e006800900de01a40eb8cdf19ba114467141d78012003427881d68db301bc03486af992e32742288c988bcf114465f44f399a2114466b44e5a1f6320a0c4c3070311131e035806918ee114463d41d780d231746314189861a3312006ccfd00de01b400681d708be062473a8d8506d63a1a0c4c4c709e600340048cfd03121394037852306d635da291c0cd0176141432a81a91e42148c780853689cb00342724189819a131c05d85050c7613fc0eb803d001a33f40c4806f00be085407081f10bce464489f865900ea3b246d786c509960c443e4878a8bcf07c407080cd017613fc037806b00be0dac6b4817b0ebe44fc6d884cb00ea1b14881878b1b52020445244c783ae117c0068cfd0312160c037806b1d8636ac0d28685098d167e7cf807489e7075c22f800d09e613c4037864f1b5513ce0eb845f001201bc3278d3889e333f434281a50312160c037806b098f15c4295855087930b8404c41d7801a002467e818900de3adc6d283c900de3b7c25e80e5034a01ac6f681d7031a16640bd87de83af01bc0368e7f00d637b406480bb048a08fc1f381d70ea50f260378009001a3adc67e8da506d70694291400d898e05cc006845908aa002467e806b09e60f241b5817b0a4637ba1b5c4f1019202ec2918d571c82399412283ef06d6467a291c0cd0176229c28244f380de34e45fa91a2898f116422a8189098e002467e80cd017601bc036806900be13cc0fd85231a7239cc282913f0cb2453c74c85d101c634cc001452399fa002422a84590a4606941e44523831233f4004845508b213cc0fd84c70a461f0c036805f0792229c740800305723a8a291c00908aa116406680bb0a0a369c22a818919fa160c2a9806f00d6154429586850a4642143f444f3819a02ec0358de11bde359c27985048a4706942a985230fb513ce0d2806b00da374c3248df30ba2207c3f2400d88b211540048cfd019a02ec03783c9001a069427f8d38879338148d18da6801b116422a8009181a13c406680bb0bcd002600b8025001233f421a85290312160c037806b0aa1002e0368069197e03a464740098792002437e91a3171900260c4859f098e002467e806908b2002c215800d0b323c84629400d80d21b643be806b18a207ec244805f001a13cc07586f689e71abc27b400d89e6003236cc081010e30dc2518c60801b01a43be806b18a207ec02f85848017) (q (ReplayFast.packedGroup 6 0x31d4081806d196a01bc8208cdb02c6339c00991891136174e34b8ce90ba222542f286dd0a471dfc3c244e580e601a41f18ce3001e12ec004806b18ea040c08e81ab19261f0c0f680e90dee3e3427244e780860acc65244e580d201ac63a81ed00da32d402f80210e163e54113830f038e07242728cda87c701a40398b412345057601f8081020607b41b580db0daa1b447c386b30f160a440ae42c383da0dac0b0cf8d0da902d606680bb095213fa039c0b501c2038c06c800f08b211540b08e9d1d32350c0398e2e82c3033405d9017001e11645fd81610ca2195c347416180de003c22c8d39016a03646a8800900d6379408180e1033e01b473c8bfb0072032c05d82b31cbe092c08284ad20620d3c0538246820b02ec0128017086e02b427185b905b21bac389826c816b002401c80750d8a1bb4363800f08b20024036806b016a04140b08de51cf2040c8208eb305860024007845900d6379408186fd0dce1b4c01c8025002e139c21a84370a3617241f1812889cf122425084a31aa2025c1f1c1c7048e0dfe1f5868e85870024007845900d63794081806d1cf21b1c37386c50072017c01280171d96021c2019107049a397c7488d6f0b96146c21b81290256071c1ae8523233612ca0b0c16101690416082800900d61b14376800f08b238e46f281ed03eb040c0af410580d2002408e806b03561b1c369800f08b200e422d80cd017613fc3ef8489095207d408285832222370a0facdc106d6346a082c0090d8a1bb408181051c7a058e0fd815e820b1c7c00440b5801e11540368e7308b23aec362875d019a02ec03780690a0a44fc31d8659229e3a6426485d106161882007c0cd017601bc0b1800f17ee02d48de91a11d8502d60b1800f00de002401c80b500d6378c0bb81f51d860394081806d1cea01a402f8023020a3b1c0fd84bd05860dfc74d83071f321b143c5808501023a3c6a682bf05de3d021bfc00f02c60024035806f1bc605dc0818039016a07d476180e5020a3b1c0fd84bd0586032405d83e90486071c0af8163001e01bc0048039016a01ac6f1817703ea3b0c07281030dde1bcc37386cb02523ecc28d8d6f1cb90b0e035806f1bc601b473a805f072a3ac418783790f8a3e02082c00f00de058c0048039016a01ac6f18177020a07d4761855300da39d42c1918906fe226c16183e307860de41ca882287c701bc74d82151d620fa442983e30e9219f2161c163001201ac037800f1bc605dc01c80b5020a07d4761858306fe1f7c0368069064e0afc2b58d6e83eb01bc06680c9017601cc282913f1a9a18ec32c8ec901b201d474d830b0d8e1b343698731065e0f6c32d410582c601bc0078bf72346319a007c0b502c6002406680bb00de01ac012801705720b0c007810521ca3aa42318ea70dfe01bc0398d4501b200e424481f50d8e01d20fac0d900de01ac6ed806d1cde00e401086d3012e0ad40e381cd1cae383c3a28f6b21f60de47504105801e0b0c37e80b50012058c01c806f004a005c071810502ee040c0fa807317120c1c7cc86c50d8e1b347bd86e70d721cc415a8b2f04960a5c2e784e3095a139c21c85b904da1a3c1f785ef10a2307a273c4e3019202ec00b851b085604a40e380a905b20cac19683db0c7608f41df85f489c702ec0128017015610d40e3875e852b009400b849b1e0e09ae854843483eb04140bb80e3007201bc0fa8b891f321b1436386ed0da61ae415a8b2f04d6356c2318d5c84d7092c012801704d60b84244826d0b7210da0fac0cd0176009400b86ff093612240bb80e30dfa00e403a86c50d8e1bb436982b510c60c1c13581f51ffe3f62135c06f004602641e482d905ba1ba47a08e5483eb01bc02f8d5f1ab207ec881410581c600e4037806b1bf2118c0c18df700ea1b1c36686d30e6201cc68e81050912026417082b51b990416035806f00da375418380cd0176009400b8501086e18ec2e5832d05c23732039c6fd019a4002007c2c30dfa00240b180b5057201bc03581a909ee1a1415a800f02ee01cc6fb8ddb1b9a174c6f5826b1a3a1b3c0fa81d9020a36ea135c06b00de01b40bb8dd5035200e405d805f01020b8414a81c702423f441358dfb0e2212f4880429585c2092c1838f31012a0f6c36a87110e3209ac14a835d06ee0f020fac06b00de01b46ea83070dfa13dc6fb81a90176017c00b86cf03b2138c6dd87030e02020c0fa87310dbe139c25c832d1bea0b6425180ac8d9f032405d823e89c701ac03781c703b240446dd4465895a10da04ac2e10129003e0b18009016a0ae403782c30d0a06a42a9803900d6119407280750d8a1bb4271800f1bb6040c82090ed1a31138e03782b5057200e40368e6f00d601bc0368dd501ca06a43e1805f00ea1b142e98e7d061207e43c584e309721f6443184a31d09174e1f38d18801f03943f48215060e3e6436286cd0dda3dec39882b5001e0ddc33b87b50f721e043a686cf0dd2092c14b870d0ba60f84864470d9ef60c1c12582970f86017c2e990c9097e0f1c3c546e980de01ac6e68e6302064102367c0cb01920f9c1ec400f80de01ac3e78f6b052a0e846e6800f0fa641048364465816a0b0c34281a90fd2154c20c8464861b0c1c07187ec858702d40b18009023a01bc18682c318b23c822cfc32907c90c36037830d234513de06680bb0c9e) (ReplayFast.packedGroup 6 0x21c06680bb00d2075c24f84ab169a1a3c32a8504835b020406680bb00d22cac8d041898c4a1a9434c41058dde057a065c00f016601a40c284f3002600040d486d901ce07b40b980090206032c08286f7128208aa082c10503521b6407381730206062482083790dea1d0c829418980d206a436c817319e207b4081894103120892065c0690166061400784f3002600040d486d907ba039c0f681730012008406584510dee33ac0d68227038e072487d8c84835b07b40818940819706a436c83dd00d2032c678418980d200840e381c921f63222065c3db019603241d383d8830b0ae4000410580da01a42f38cb88167004c00081a9001e11540828185016602d45d891a28167061408280090072004c00081a902e601b40598d2b056a075c06c8e1d09120ae44058e288167000415c8185020a004c00081a9001e00240c480b301b2038c69640b383ae126c24481a902e606b405941d7819a02ec27f40b38072040c69680b3056a387a0d6c03902063e6436281ad1a6a0ad40438403220e34a20d6c1031f321b1437690410d8e1b4c01c80210166025c0e381cd056a388c87d8e02831306140078455001200e40098001035205cc0818d3101660ad47124185801205cc0c24105801e00240098001035205cc0c2845508b200e4081806f00da063471681051a6e0ad40598e26820b041415a8e26820b01b4716803900be092c08284a30572392c71880870806433c7cc40b38496020406c8fb30d8a1bb47bd910702be10fc0598296830b040c39040139956003c0c481850026116c004817708b2040c000811d00da01ac03491890fd206b410a85a10f1a1d340eb8e8b0772217415c8ead1f321b14376904107c1075e22d845510fe468a0c2c1851135062606680bb0312141431d8009002605dc007845908aa116c036865903ae3a947418ee31f320c1c26485d10d8a1d7431141d7819a02ec0c485050012047484a91e2831300240098177001e116422a845b000201bc0358ee50a9e160c8d78f3b0fbe01b47458025002e10e41d385e910463bbc44a4013801204740098099a12a46240eb85550ab6226a009c0090206003c08e806b00d2004c04c8c9f035a07b40c484bb0982343c0af8d0b235e1bbc14a87db0da633ec20e80450fb20dac24f8c4c8313004c0348009023a01ac04c81ad0f86327c00081ed00da01a4660810305723364183816381ce3dc204cc001001e026412380090206004c0348d0f0976058c06480bb0486062416e8f71019201a400480010206004c00780991a1e12ec2288cfb05ee33cc0b180bb048609145a981fb23761a547a687f2848f01b40348cc1060e091a16ec06905b90bde03480c90176058c121818900da330402f830f06f207e47c082dd81d6091e15c8cd8831302040418c4d03b2322a0b1c06d00d2330402f83ed07ce3364679830701d60de40fc8f810f860e8c3e24099819a02ec282864f00d22d4c3e5407387ca168c3c4874a802701a45a98001001e002406480bb02e605d464f801319f61144687824507de193c347401380d200240ba8c9f02e62d4c0368cc10002047406480bb0026343c12283ef07ce33cc1bc868f00da01ac8dc91d30a6611143348396802701a45a9886b019a032405d81628003002408e8001236205cc034800f00d6004c63a8b9708b206248d34013801200040bb801300d22d0400791c308a2468c67140138002002408e91cf00da01a4000800902ee32d40b9811d23622d040c48ce300e632941258099004a005c12384370b92004a123c001001205dc24487c7020604748d88173001e032405d806900be08fc0e38013095a12846208ce101be025c2018fb88313033406480bb0c9e058e75f850480e70004004811d239e005c0128001001205dc2e58437091201a40398c4101be003c25d806d196a032c01183db0026186c30684a105a233841598cc70312100c1498ccd05ba1cb4195401380d200040048177168241fc0368069000200240bb8cb5168204748d8806b0d1e0fac009407380da01a4000800902ee32d45a0811d236205cc06480bb00d601ca04cc06d00d200040048177196a2d0408e91b102e6032405d806b007e01140218c4119ba3294039c0b505ee1a3c671824507d61aac009c39519b60de42224001801e0024035806900e631d408183e30e82338c22884bb19ba004c0fd85d3199a139c1238489000201a4039800900d631d408183e30e82338c00784bb08a2337400981fb0ba633340b186ef0dce1b4c272806d196a2d0406580bb00be138c8dc8d6f194a092c358840319c2128c8188c4101be02647b882d90c960d3a271c06900d631d408180c90176146c09481c70ad608fa123c06900e600240358c7502060f8c3a08ce3001e12ec2288cdd002607ec2e98ccd02c61bbc37384e51682009400b8435086e146c2e485cb206232940218129038e091a000c1630dde1b9c0398069001e0f8c671845119ba00240358c750206020400087c71882122427145d380d201ac63a806d196a009400b830701d63dc48e387c7091210d2009c07300d2003c1f18ce308a233743a0855300da32d4037806b19ce004c2e98823072a1a5c67483930ba2199c2f288948ba7462444d806919ce01ac63a806d196a01bc1bc85d319b5058e0398069001e0f8c671845119ba1d042a9800900d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9400b809500be2cc46378c6b035213dc0658d19047e00841ed83ed038e31cc15a8c6d0d1e3d8c2e484651871017e03580cd0176009400b845508b2017c04b84ff0042371421b80cb1c55025e22a805f019a02ec8d0845508b2025c02f806b0042371425680cb0d1d025e22a805f019a02ec8d0845900d6032405d806d1bae371468f81a9056a346411f82b91b9e0f6c0e38f631bb90256035800b0002003c004806d012e00e422a84590302017c04a84890166468c6eb8d1f05720dac38d8ddc8167025422a805f019a02ec8d0848903021164035806d0042375c25182b91bfa377426084031f32058436240958302038422c803900d6033405d806d004a005c27f80211bae10dc2dc85cb0572373c6ee824b1f661b1c36986b9012a09b47fa8d1e812f01a4005806b166502560e7809480bf01ac37e8b98807f1b54388826c804301ac263845508b237ba00ac6710cda15c2009c1d90155002e00a800b002600040049013023a316200ac00b0026154c000800908320084342801502ea1fa43ad801501c2002401c817516950056004800f0002004c005802100be00543428553007d017e00080130d0a008400585530012017c0bb803e80bf0004009802100161bf427b82b500d232bc0368cbf019202ec01280170196346411f868f05720f6c0e385c919ae3d8c21b84ad189500fe3f486770f6e1e242a985a30fbd005606680bb00da01a402f8177191e327405a82b91876324401f90ff09fe122400a40458d8219ea011c7750a3d00860058009004205d428e4021801e12ec22c801300020084011800f08b201a459b40238dfa009400b8d190196008c715843680470f9c1f686fd00da01a434791d3095a128430b8c3d187e310c62486850bea03ac18381f906f2021c2e782988043003c00580130012000401f802101be12ec22c86fd019202ec036806900be009400b8023008a346411f80cb07da071c34791d3238a172421b84890c36025c7e186d51f261a142fa85cf0742111c222840302b632f466a84411959011622c8025002e011421b85c90165011603484591936123404884e10966474c15c8129192100860098009001e0004005803f0dfa011406d848901be116434780cb05720ad40348c9100da323c048805f191a0c04010412988b201a40368c8f01be017c3ea8015802a0a5206dc0450026003c00084590dfa1a3c05980cb87de3462059c017004a10dc04880690b960ae4646830119220b843ff84e90ff101160668025002e12848d4843680430b843e6801584960c1c1e484410daa056c3df400b801e002400080130166011406580db097613840d4806d00d200540058c8f197a1bdc0438021057232ca010c06900da06a464781ed02e6040c010815f1ee23e1c184870b196e089c0e381c921f6320200ac00f0012000400980b3008a032c06d84bb035205cc2a9810300be15ac2b6801503da03a437b815f0f92226c7c3885b1ee21c2c183822b020b1af433e4015804a005c21a84890976040c034805f1936021c2018d6f191a010c12580150eca11aa06dc1a902e6040c036806900be009400b8105010200fc0c28d09197e3274260840303da073c06d815d091210d428d812923321b9437686ad05221e7a0c2c105035205cc03481d70912057459b41618e9e11aa0aec03f02060b0a082c1a902e6040c0368069020a02d46248c3b187a021c26082b902ba30fa082c1a900d2327408282b919ad04160348d090982021c0368cbf02e6040c0ae40cb808a004c0128017019615ac21a40cb830a01142518013019602cc00081a900d204140408c4b18761bdc3e44105808a128c2448013019602cc00081a9001e002408e80c900d200840828c9d192230ec25d80eb02c207ec0f98ca118fe15dc0f381be82c300fc034806d191e0c1c02f871505c20a52082c0450946122406580b302e60024081800f00da01a40828c4b187a30fc25d815d860e058a082c1ed02e6002408181048197126c0eb40458166004c00081a902e60024081800f019a02ec0348185019606b4112824703da13fc244849f008a3114082c1cf02c213c2022c0cd017613fc24f848903da040c03483ff008a057426481050da60dac89f8c4e82bb033405d84ff093e07b4036806902ba30f461f830701ce46620aec0cd017613fc24481ed00da01a402f80db02ba4664659830b227e330a126c6610aa1091e0348b352345089600780130166032c0d68185000206a40b98009020601b4034805f044a091c2608403049a32e464b8cd119d60c1c0f680e723ad0936081806d00d2017c022824d191e325482086ef0d62092c14ac2b519190936022810300da01a402f824d199e32cc82086ef0d62092c651424d808a040c0368069049a32dc1848162849b039c0f6810300d2017c1838f951f021acc1bc824b056a329a123c06d00d2017c64d8cbd19aa33bc0f680e7060e0de47c084c9227e3432112c00f002602cc06581ad030a00040d481730012040c036806900be008c1128c9b197a33dc66a81ed07fe011407381050da61ac4126824b199632b47a082d905de4154624416383da058a112c00f0002004c05980cb035a06140d481730012040c06680bb00d2141412381ed052a08940738b3f1ffd0a5603680691ffe2cec1838b3e848f01a459a8ffe844b13047b841ad835a) (ReplayFast.packedGroup 6 0x2ee2d780ba966f109429b474b8d561d2a599cf830a6d2cbe139828100652b1e1dc90829587144c8654abf8b261a6255bc5830c3e1a82555c41f00112aa6211842115552a962118421155129f6092836093e315a484a47a18ada42aa3c6c32910a11bee77990c10f4101ce11080728317062c2d186fb0f1927b635181d71283137c34e49218442231a485c61d0d1d22a60f081e300a2054a453c4ed20f922962b18ab69137034427f48998aba27c244ac31f2031140e07e824501a2140a444c4d709052216289866a910308842ce487f95a213bc55247a98f121ea243dc4ed09d22ad243cc82310ef01540f2487386521902435c68b07f521a6288866a90c7135c240485d89c2160c2cd485b874e3d7a429c5830d39214611083e4904707840f280ef0159207e00e80310869206621385cc9017202c3ff48138aae156c2af8902898f185c05184c69023185c00f80a3085e1c02405c5590aba2b12404ca890ac229f23ffc92f1216155449047f98112023c05c80c7222d1fce07e8f5c8fdf16ac13a85cc8fdb158446747e989da13bc4f647e789ae13643df47e5840607823efc2b503551f6e05c80c3048a44aa3ecc08b01120792375cf3509061bac2a847d589de3bca3e9c1e103ca03bc12247018e0212d23e7c41700651f36345869a8f9713b42748aba8f9313b42748ac68f8f08e41fc4765827a1d923e1c5090f8509b6093836083ab09b40ea47c58c3e19023e1c5690a611efe35186988f7b14dc298811d0aa644d23d9c1710aa11ec610e859c8f4f047485b47a58ade42aa3cfc5b10cd51e6e02880f101511e66338861320fd1e46274859a8f0b154c81647818a1614c485484070efb016421b477b823a0d823bcc419023a14da3b9c50b00b61db602b853686970c9c1a54769a2761e523b2c23703cd1d8e09285208ebf1554210851e8ebb016c21c475b8846429238dc71b0f291d4e1338efa8e9f0f0c7ac474b86920fd23a4c0cf04791d1613386568e8714440b4854a8e8302440ea434b842a0f9219bc34b066d1cd613391b48e5b099c85785be8e5345642df472780a602c2392c26706bd1c8602980aa8e3f03cc055471b8eee149a20ac4150b6d1c56131835e8e27133426c865c8ca30d8432887388e1b103426a84808e1708342a84707899a1412381c21d043224a21b1c3630cf51c0624384cd096d12ae25589588dff1bfc55f856712511bfe2b0856512091bf610e88b88def10b483c46f5843a13bc2d146f38d461a72375c0d102e11ba6016802f05ae034c24346bd819e034435e46e5805e007c0a946dd814e1b6636686788daf144c01946d59f5619da368c41909c2085a367c22f01a91b363d787b70eea1e2483a46cb8d4e1a62292c5250d831ddc3ca46bd85ae00c424346b38aae156c56046b18aae156c56141bf840e04440df46ad81fa141232dc2630caf476c33e46558f5e19e2328c7770a49193e3428c928c9713bc31f44bb867612ea311c5150cd51886093897e8c231a9432e45e78a2a05b42a845d38e9219e22bad0f519c91476352869c86830d0418044f78cda42ea279c0cf048913c619d830089cf155c89b44e5885e138e14585cc898f10bc25b44bb84fe0c02255c21b11ed0c6e12b831b05ad12860858154892b049c235c7790a4d119619e8300888b13143b1444185023fe221fc1091fbd0fb6032910087d715ac88542c581ba0b121f1c0e30f650f2602083c8877b19c48b3437981ce1e9a1b5c6ab23910d961de91488657081482b42f7875a425a16ec0d90f31058635381608587182c84640df8416037a14cc13b22c508961de911283af1a8c34d41a986363bf20c2c2250c12075c30588a1030a06a40408087010a183c404826705ce1c9c3b58497083e21a214ac5eb089d093e24184810a16101c29b40058ba20012112c1d7030a06a40438081010a22ac1278611113a099c17387250e4e1cd43b5849711121064211887d0a160892148c4df063e0352136c70706c1093e4558615100d091e276859a84571a2c34c41d7830a06a40eb90610eda1ca4115860f108508ae421860b0102021441f87f7044f099c17341d78352021c0408085112e183c30588011122099c17387250e4e1cd43b584970832108c43d81d7044b14dc08e836483af142c44241ad8f6219e20d4c1a90c16185c43841a9835221b4306889c835306b40d4860f0c3621c20d6c0850102099c17387250e6a0d7a0d4c7fb0c1a201a0c2c1ad1022061440e81a9102e107c043808109d612543b487910b7506b6409860d103106a63058818830b182440c4161879e1a6a0afd0e70c0102be07980ae800f136418f85fb0c710016002800682bb14442c585488253162c838410780ae055206fc1190ae9036e076904c819b142c2bd40cb8416055a064c66b1f0602ee2d88032816b1aac32e40b38bb6460204cc2571e7d025e0888384812b18342d984730bfd01b601c90d480d3023c035838b04b619ac20a803280bf04241c19044804b093c1504021846e1a9c1fb401780aa02a2007c083020e07cc7bb400b809e01f2004d1690cf1000606680bb00da01ac004800f0002002c00b802108b600e422a84591bb237c46ff80b5057234846ef80d909fe44fc2448e010ba20ad46e883c90dae461a010c06b00d2047404c8c7c802f01ac034800b0002003c06480bb00da)) (q (ReplayFast.packedGroup 6 0x128c21d4e8389524162740c2a1057d39fe0fc81f49cfb03ec1804e6f9cde30245fa845b057a2d1a737c45308c22fdc15e8b489ccf164c8154e658d121a62642c6710cda31f464241c9874e0722731c66f0ce23f0272ec5570abe24b272bc171005a0a8205bc0eb016d39568c085509ca7183c2d686009c9f449c6a281609c9716b431786009c7f026c1804e3d8d4e0f3c8314e318afe032c2bc4e2587be187c8a24e239c46156c7124c5d98ba3b92291c5230b8138b600e8ffc9c57038c7d94e2981ea08fa713c42b0a61389629889189a4334840194d4589be3512711c55b0a12246270fc62f0f7d38762ca869c9c3714442094c7980c231e270cc0e301ce03ac64e4c7980c6019c63c42298b3208a270bc6851f4d38561ee83091e61383e2848e0d82d21532432c7bf1f7e075a024c04910c9382628490889c03016429841c982d206ba0d6ce01035a0722703c49f00a242ca702c10b021e15ea701c39b2051356e046831f1ab538060e781c8800b13240024941928218e2691c31f05ad213e3538ab30d39072669781c91a450b160e682c4835b07347034041835a190a01fc04105c200fc06e4709909e1c226ffc02d029937f601584369bf731bc0a64df9a2120b3a6fbd1091e8137ce00d8df29beb082c0de40b7861602da6f9c02f086d37c6018802f06b63e0a6f6c0f5040209126f5c7d3040207826f4c04b02a5379e07a82449bc3132c25f859a9b53182c6d4437d80c601941be4ddfa30a0afa6eec61505f5376e23a857e9bb305a40d84dd782860dd2563c237158d13d625c84f49bab016c1474dd3994200cc097836e9ba3048c293416782ce15326e7c1491ead373634c8dc78b16370e26b847e9b8319a42a54dbb829242a24e2c9c5139e15644654db78c1a13da389cef50a61189e38986270bfd36d627d8fa09b6311f42bc4daf8a2a15326d6c399205136ae1a186ab07f11bbe2c5904a8dcf07fc0de44438bbe3c2a095c6ef0dce04aa201c4c10806110a12fc2d3059e097c2ff4da98b4e18026d3c74f0cb9369631286008adf15bc7bf4da38786214a6d0c0eb07c9364e6f491a519cd36462fd84809b1b15946ab4d8b8ac21d826c4c5570ec1220e441806b80de01ac6c3c5110b1615426c2c6670725360665a85d119bd35fe352869a9af7186400685cc9aef029c82344e58c3613921e4c6172121037606e83c89ae718348ad4d6b8d4635aa6b7c08323cd35b602c8f39029d35ae34c83250d3935a6025807c8f4718dc34d41ad835a1e8a6b3c0590869357e1aa836e9ab703f47d14d59a0d619e26abc121226918ae315906e9a8b0c6487c4ab387a60f4406a46b38d662acc2b08af49a83367467281771bcd0d0604d83409a7b18040d485e49a733a7c7308d531ec639ea69bc089011e12d269ac08b011e15fa699c43d205e12ba698c16d1a5b1534662854a9a5705b41c94c618116022405c80c318c134a60b283929a4b19a41c84d21992a188a68fc09d0965219607680ac8fc33c640f347d78fc215842b287d68fc31f842b388649a3b0a6c13045898af215fc2c4820b01a9319e2188c669a37142c28781c49a331f6409e87da89e702fc2794d1783fe0712689c1e703c6042c86f4d0d80b2054a684c1b9025a0792683c4f922ad3406289841699fb0bfc180833305ad32de1468cb68c5318a4669865c99ef46b464991b318b533be214850d0a6d336e7468d411ca5335e0e281e2995f023c6574cd58276091262ac1b918a929fe53f854899a70c5418c860099a30c541674207817a226a088c207022205c2667c3f7199708240e24caf880e00ca63ecc7d146e156c5284c7d8aae32ba632cc7d1af631940bd8d6c99930d0c1804c7d999231f40c08dc6999305d40bb8c9e998f0c7416b4413882611fa662c4db089d06d60da81e10402046a661c5530a9d32fe0cf8c92997b14640dc8cbd10c7218c2bf4cbd8af215ec24081b91e4932ee0db857a996f3c0c6508cb6997332543354cb782660dba03bc03900ed32ce2028ca0995f15845194cad822a19aa655c6050c520b3a653c1330065328e4db8557136932861a983550065319e2148c66992b0d5c64a4c9b80aa3f124dcc9b9139e15544e24c978a7e19aa64ac3590065324626884fe956332444808565156132462af85571205000e032800298cf05246474af98442202a452cc670fa5202e27485a28fff202c3ff88a515f1323e8aa837306a600ca646c14906e9322628a83590cd5321e77a8033026a14ca642ca6b14b2155451f4c81814e12ca546c16907292a0609d837494ff42642b8480990122a04546855515392026404855b0aae29fa63fceb518f73a7c1ee8e3a98ef016421a815306a23e0a637c10d021e19aa636cf4703c931ae06080d104891b3e11a86ce98cf08140f04c6383c606840f24c61848a077a62fc1130a9931763428eba98a713a46294c578136078a62ac5190af527e60b7855093e727e427489f2954f13bc3e58aa698a710742aa8ee4989f026c17e4c4b8c1e3cb2624c505096d311e3378f2c988b23442b389ee9887310c2ad855f1181310e4da856711852e360138b8c987f12743474c3d8a9a409c2a44c3b8a463d6a61bcf6f0a992f7e14d8392976b2cbc1b64b97883200225c6c01902a61f625c4c2a707252d6e1d883f68dd7222437543398d560ce41fd4b4b8cd6) (ReplayFast.packedGroup 6 0x41cc824855122c218bc38651218c4a2802870c6630cd23df27aac7cb17f93b862c990e09dbf18bc0af4eb789de13ac56a4eb382620504019419182120642741c4711d65189e3048626997b00b465e464d81fe193271ec6ab209d35a630d911a8347068c6b44e0f87663ada6f6c3a11c7937761a18ddc832b06546f64da58ad6383a682c6091b49332630a8cc8815707740554d0381e63a0a63bcf3918ed16262888588995718246554cfd8c2a33f2007c063001d32f600d8cbc912b0f4444a443f803610fa314c6090c5133ee1ab879e881f10142078536802703bc0094cf580ae3d52370c06303f21b82230c2511e81117602a8407094610da229c45d19f6116c22b845319f111766828cf508c211746814cf59dbe118c67a4d059a0a3b824add1bf1d8523e60a3813501751bf637e821b0442256a37ec6fd11f1445e21185571035444e0a18fc2a2231e3c7ad510b8b160574883c70d20e5440e19384e10c8544062b4805f0d0d43fe1d0908ca1ef0d1c11c83faa11b1a9c846502b8b1e40aa87ac6ab239943b63428e38a1cf186c8e650e582e6430a774c1232231217e337885e8d831b042dd4d059a0a3ba27efc6ab1fbd3bf602d8efd051d438e30b8471084e12d26c1c08100c203646c1464d89a6193286ac4750d16181430186650d2215e2869c5910afa0824350503f81aa163c81f857ca19f433406a8591109d43362c786310d9543262c4847b01aa32ee2c68cbaa18f044c1ad50c38a5e41e2763c0591d8d42ee07d8244a16f3afc81b50b38a9a042461e50b182ba28047c090b8a15f3dfc2a186f2a1570afc84dc321054142461cf90289f4b0f3c7d2508d99661a7202fc509212a14c402c8437081610142a4854d041e017c1de47438b161d0a7c9c23b211926d63058f92918342444da88c10aae26e2460c5591182154c89150998b16425e288908a936b26d4848c5530aaa158c2b089b92246230a69cc26721810eae1d5856d1e2531fe63f8d3895532aa455a841f15a142361a383fa8f9f051c29787ce8eab05ec3aa50898a1611d471885368153169c7d186171f2635cc128805305de02a283fcab30ee218aa5adc6a916b541f631a869899671a9c1fb83f51a8a1a6a037c06f196541e602c86e5087141d600e802d029d41be19090148e9302fc3a4506b8c4a058282ecfeb0d3906460c88fad1c3a05c282bca370442288282ac4cd08fd3ef60f1805103c1100e7de8402a0a702e406182428daf0a6c7af410f821e1b5a827c6152399413683b82891f711c7e028871e815703bc02880aaa09719cc650866a954f18946bf47cb954e1f2c56c50478c0a0bfc26c917c904b183441242d580620b3c16a831f0129411623a9020a083333474e845f1d3140c61d98a80a02f13b431f501399420dca808c42d0a6d403e1a8839d027e0dc2801c509212a383c29881410262112c64a80c8a0030d441ce8f5e9ffb09ec7014fa586a236b41cc8fa507e93fe62ca89f89fef00bc00f814c92873fdc091812512853fde4bd812114053fd649e8975024227ea49ec123024a24f27f0c08f09ae43da6b2c68b07e935066f28d9b02ee338a63acd250aa1060e10581c482f335040bc8d65030631d20bcc17f02f2316a798c30b1e613f7e1a183f49a0b33ec22f8d049fbb16b42d385f49fb716cc4424fcb81fe3c427e2c5091c4d3f0e2b590949f7f0d54099909e9f7318642e64fb78d56446a7d5c61f1b513e8e23a9024850f0a1c0a58372815302a405f80f31e7a0b427d0c0331dea2cda7cfc0f30151028e051842d0969320630d8c809f3301546574d9d8ffe36727cac4a322193dc61828f7081cb00f422f80e49f27169c2e64f8d8bb63c2c05986390bea104430585cc9f0f03f47c2c64909a614127c0c40501651c3e30783008dbf1b2c86345878dbe1c3c2c345e38bc619aa326c64d0a093df688482d69ee740dc2274325864a02cc26e802b01a91d5e0f783090f150ffe1ff85d10eae3da48c34f7185b60cb2223c0eb0622116400243ff8ba20ffc26484469edb026c0f34f6b8d4a0354315902b09a2197267dcf6b19f611647724f6b88a2115468747ff8ffe2ac655888130ace158448c4e238ac2388a7acc36d1eae015c0a74e558a12395268ac55f0aca2bca0d6c1ad1a29392629e866a938b310c4e247718d4a387227ace4919b90396072877109e910ee02a866f0ce210ea0aac05902a910ee203843a89eb122c27a4bc197820bfa731c0551cc53cfe08b81bc9e6b03e46b44f19803a3bf601884389ddf05243ec4eed82761f62773c4ed0b45350e30b8d428d87022404686c29a8710ac69b44bb8c3212ea66dc089011a403a5e0c01900523b9a16fccdb17820b6c16f8d429dd702240468fca9dcf0cfc1474ee3811e02348bf449981261262768c089011a4482766c089011608dc0f14ec98c2e1fe2763c52f08713b0621e902f09653afe018802f06b53ade13d8a80801b10ac00683c89d6700bc28b8df58afe37d42bc4eb1811a023c80244e38c3210c42714ea785fe03c40554ea58b5609dc1e44ea384f60bea500c58b0d310b7650082dc9d4311645e34e9b88de17fa74ac29f0be93a462f285f49d1f3cbc34c4e8d81ca038c5f64e8b9f6a0cba394c7290931140624f80f3099a1402744c66f0cda17d2743c12111c50a5e1258307052d3a1615a8b408877))) (q (q (ReplayFast.packedGroup 6 0x20b43a18173073a284c1db867b0daa41b43db83c5078e1e241d9859d0b462ebc60084bd01d606840d3878b17022d0c3628076876f154c63e814321510e763a1874713aa0e741db4743928a08741cf8a3f07b628ec51a88df048215945dd8571213244b21dbc74713aa0d444a2821d07b62ebc12083b707c20f0c84743b7873e28fc51a874d2266154c3a1439f873e1d1c4ea83b70f8315b47bf439f8d461d1c4ea83db146a237c82b87c104822ebc1cf91588f83368c51987470f8227526d1ca370d461d1c4ea8673147647cc6d1506784c60a0c77c8a389b4f168c3d48ef28f4b28e428d87a49b4728e428d8a3b216a1a3c30687a59462148c27e8433084630323a3c7a5146628dc6d38a3f0d461d1c46f8d1f824a156446883608e8f369c51f87470e660d7c68f82670be228e268fc6a30cda419c51d4747946e369c51f86a3147628d441787470f06368c2a990b10b06163c2c887b10b3625142708d1f03ae0f0c1ef83272246182432e5123946e369c51f86a30cda28f429183291dee266268fc00109c218cc31280d50a4611d43068d1ea163369c51f86a30cda28ec37987bf078618941ef8a3d0652419e4cc8fc98c1e1a3a6d1cda7224628fa3d3c58b0a951e966d38a3f0d461e9c3d288de8f4f1e9c51b8da7147e1a8c51a8da30aa642c23d3c733146a369c51f87a706c1369e51a906714663f2428588df146e159489991350cf61d3408e87af0a6e1d9c20c858b1b4d419e51d8a350a3628dc63e84e70cae19ec4a282630f5e1dd428f8419136a28e42118745146226640538d729f9328d4519850b1f9244d42a9906722913f268d38a329b4f28d42858a3b20e6422c234847d08f628c424984e10a461a9431291cb1b4e3f22115c5ad0c5e08ac30052079a2e079a902c4250a61329e0008145194d480e0168d16a4031cfc2fa51ff85660db28e1c311238547f614483008ca3049432851fb8c2647328f6c23720d31a9c1fd4ce7848e405c2c1861f0d950dee8f6837283fb05248f690688367316c6418c4119ba06cc673415b82b607f41bd51f98c263eda8fbc4551c890ba604982e8a3eb19bc8f9c60b0d1d47c63348532a3df052429b51ed8cd214da8f5c6192399168611085a0a3cf184c88d51e3814e478630d830090c30f0c7e4406b829214dc334836e800300040358860a3bf185488d50bd8b5a18bc2f24c578472315a43bc05910ed3e4e559908c91070ee47c948498bfe181418f8df88e530c74870453581a647521d7d0bd0cd2050c1d785348a47148c51884ed1479148e27484ef14950ebe1d781432296050c84e805b221e42f41aa91df0a461ca4415c033000220aa394d0bd06aa19a420384291e9a37d452e45238286427402d84191106443c85e836504c60d5433491df0a4626a44248033147e2cdc7a68a4d12aa13a404987288a47050c84e852323c2154c8548a34905720ac01951e1828642741318ef88a47106413185610a45220e0a1910f217a0d9484e826306aa477c4418a6b23c2106402d80330852299429185532152296a8f0c143217a19a429ac56b0a69477e1a990bca34b46942a6477187ae1dc283fd07f156635fa8eec2f90e1e0c6a05bc4bf016d476e26a8e1aa3af2c643588af6a3ab1b2c1ec4d278102021c69345738ae6135c20951d38a9a2d443348d20a3a33bd429b4d21910a34828e7ceb30a69382e33585178a32145c0194dbf8aa6160c1234107820e05542e64db98b4e46ba6ccc21b12a907ae6cc81eb03e636fa6cccd991b71372630785b5059618026dece0b1b9207ac6de4e0b83e607b470551c982ee360a6c8c4d91b21471e28c811a8523023414851c584123cfa8e1c0d9000946fe05e80d10a0946262d985b51d65217679e885d21153c6e8c48f1aa377156c2ab89b6a3730e3484d48db928622ec09388daa36f08340b84d458d36351434e4cb382e2080471c40ff81fe1412460c8c113810e6689383cf073232ca8dac39b1ead46ce334850d0a1e2cbc83440df88461c6c89e40cb81be032c29951b18966005c2574701814e186c38051af84fe3ee268ec2cb0b6a34728d6c2cb04c127f61ea87a293df16d413048d18e66368a44cc8d113de22644fe48d1919e23542aa88d093df158c2ac89ee837f070c0e081bf023200bc068844f0aa146a610581c0a34f04747e151a5880a468e770844e9f1713b432146bb81ba3e2c35d51a18a123f0c2b58da51d661014298519f8d3a1e242c187b0a33b18bc828519b840638728ccca050aae27ea7a9cc95006616d41de4dfd803237f26d1c7830e8e08846d18f52a10b42143af4da39b4616728cac3c3154d464626c847ea31b022417c518b82da046a8c4ccc516a13fd602d85cb1f81161604184c30b09245e138827d0065234e79c815491633fd448b812711a5048e09188b11199048e090812313b1461e7e1811d0de145fe506893f043a27aa743c22104322532458ce87129204944584e87824e3a1a4a9c95314ad45f68be89e092a7254c09389e2a2fb25448b1c12714a94526288858b2291456e529826d129d45662c581290d3a082482e51579be614da37ec6fd1532260c10c892a91f724b447d821d1175453e2889149a0e241242a5514581b60afa89fcef105420c8c6d4513ba262458258ec98b14222bf489b8b1ca263150c8249070a25b14442c58a010252) (ReplayFast.packedGroup 6 0x48866f2817b19c5487e7008532919f157c2ad88ce9fe7142c7f9521d8422035290dd12709be05821cfc3a3073d486609b882a9a530d6469451c78372471a31bc6370c6a035290bc6f7026a20aa7f9c6710ee63fca90ac1350001484e1208baea01f0a0480752118a262d2a907c0a1086d3ba62af8ee8a41b0d844f0520b8b5a0ef2838d0710a22481a904c47d0bfd41fe777907ea40f15c4088854aa21b0cec6ef84f09a9f44340538d4e9e93049c3784a358d4a18943048a35154d0d361a68f48a3eb324434c439d8c4a19c42848aa70d9637dc1ce4a35946a0e728f9c3b920c5474e81182f8a3a3250434d51cf91063e4a8e5c509169546ce10c859e9c17162c70551a786620cf406a4f0f817e3c3a8d0c62f0d4108f606080d104793b2e1c382be9d73164c06a4d4fa15214cc287916089231a9c1f48d44891f0404559448d891e1244246848b1a95124675c84911a9d123e6a88ecb091e3aea8c4d10f156545be83e80d515661e8a83ec59320f9458690381e48bef1bbc2fb8a00a21b42a429985390a1e143421b910d00aa481a8accccb07f1440e8818216a2770d7c1b08263224704741a551219be210da86dc6a30f7e35ac86d905ca21b21dc21b4b4388ea2d0a1a5d0c50696478a87fc6390d4143e607b807ca1d302f48864deb822237aa3f2c2090fc9436e0688638a1a741d41b947c78d4e1f1c82bce6720ad000600091d08523000414850cf8002474a7c9c0011f25145e00085169a43000469050c98002473a858c0012311423600091a09ea700047a94cf5800233d283fc001236535160008d44922f000448b4eb380023aca47cc00111f141de00090c8a0cf0004867505b8002423219bc001066d1f3e00087cea007000480150138002404a826c00120993f860008fe0821f000408740bb800202ea5a5c0011695412e000904aa0af000483f432580020c927c4c0011f113e660008f989f4300047d04f6b80023daa65cc0011971411600090769c9f0004727484f8002213a432c00110c91c4e00087129ab700046ad4ab380022aca6e9c0011ba518ae000862a8d9f0004367458980021622657c001195d32de0008cb6990f00046434ca180023282633c00118cd323e0008c8e992b000464a433980020ce2597c001165d032600080c8a07f000486d4f9180023e42815c00121f10d160008344a047000482d44418002110278ec0011e393c0e0008f029e0b000478240d58002035277ac0011de93f4e159865c9f7708742cf4fab884623fa4b0c42312c136ee2c58dba8a47000430986a50c4a407c23a90450a463b4486982c9068a3d2481f4ed18c26189423a904504be0c7618e8aa69c0f000435286250c12407c85a865f20562a9c36585ff156615dc1a6823903c2315c0f18e070cb9387e38685808a47000406980c101a2148a705d13b229136ee11285110de60f4c89387bf18aa1bbc27b81710bee1c342a84db58c363cb26d8c61b09ed368e2c591269a0b098c08e90928c4f000480f86250c261a9432f833f154e1a6468286270cba084418e8fba98671a9419f91e322a609446198d3d85ae348c18e869a986700043528ef7067e3b448a9865f0c2618945538627059219746da8698976b16b469e4b438c1a467251fc001079e43fa51ec263206128e630d80a705fd28d618e825f082637da1ced021073a34121ccc001073128c63ad90808827104c2b990229443083482e4a138c621efa4eac5ad0c5e181a4ccc62f0f9a46724a2c43122de14da058c0b122a2014c4da47a78a221e9a46fc6a5224120be09f85708067000428b8db1006517e628586710f7e1bcc06690730bf24714335482d8b8619aa414c66b0f4b00047e9478b8ad642a23a3c58b22c11d0e0008bb48b2f00041398b2f0b66382a291c47b207d0e762d98dc286cb0b047d54077946e28ec1b28a3500ee2884353912086cb28ec51a9099147a01dc51086a7146a28c41b28523147e0e742cb8743225a31f22cbc07720322882291ca35076f162c3794365946a162c03b8a210a4613f45188a3d076e1a9c51a8c330b2e0d9451f8a010e87187c33b90e9202d0d9603b8a210e860d9451985f10f491d0e51d8e1f00ee28841e783d3076e28d446f821b128a31540b89160876f01dc51086a7147628d41db8a3f0e861d1c3798a37105213f4291878b07ce2ff2414c60d1e02422a3c5c4fd0a462eda3a3c58b14691d0e1db85f3147d0ede03b8a210d4e28ec51a839d0b1628048a491310c5e45821cec07714421a9c51d839d23ea28e21cec07714420e744ea86a7147619e477d87530f5e098c4cc878f0c1e473419d8a3323c644f4518439f879e00821ceca35073a19dc2a98dbb18f90e7651d807714421a9c88d860b1472183451887af0f1e43042dd913d04c610640fe8a3280ef28ec3a389d50ce60e7c51f874300ee1a3c85a860f147a26642e9859e80ef1d0c3a389d500ee0e7c51f8a350d161a9451b839d0aa60edc6dd87fe8e8701dc1cf8a3f0e8e27541ed8a3520ae237c81883b720cd01de03b8a368b3b154c8a44077928a0e7c51f874713aa28d410e80770d161a941ce8565076e237a1cec001147a0e7c51f874713aa28ec51a882f0cf61b543db832706521e244cc859d0b4609ec751858309c2148c18082cb21163cf402a851680ef251410e839f147e1d1c4ea8a351052)) (q (ReplayFast.packedGroup 6 0x23ac3c68a6690a3295489c88ea886b19d465b8435196e2574516885304f619dc3dc874d114e478c19388eb10a2299a453c6770f6e1e2448e90d312622c6c58988a715c1247648e8b01159e229c57a4cb78cea0f044ae8675152715c4600495d92ba09e465b495d8a1228b433b87b90e9a1ebc3998675078227841af836104c604746f5853708324a2430c85e908622574193833d07ca01f410a8cf711d526be2b890b292873d0c3354853928626bc33b87b90e9a1edc3c486fd07c20f0c4a88a670f621a9442949438bde19dc3d7878f12862a4c53791e721a62952549c27914de41ec54b49af928607f48268a929287250c33b87b70f121ebc39989e106c204744d7920711d629f452a522f8e4a29ba903c9a50e4a29bc4758a671476227c110880b149126be4f089af0e4a2a7e2f78a9ea3df48fc0a748b992ce22e44c18af912e1250e8278942a1a728c45244cb7952e10640048a6e928719dc3d787330cea27841af82630bd6434a46dc8db1286247a21ac6190d860a0c13c8571086a0ae48568ca306da101493844359f7e18643618279050647f48f180a1196e207c21a840524e5479e35291e6a37715c45ff50d38782411a83bc15d087a1bba827c6a523bd1b5608e86d4a09b1d1c0888128a09713bc56d4eb98b2a3ae2823c33f0c2a2572801c41d0a3d377e15c91e28e931d248114a97a0fe47ba13cc28304f12616352904e92bb0bec1808ef11bbd22de1e48d43249a0032381c95d04422612143d155196e3ee43338286895722dc38184ab152d375e2b38dd68bc33b842f047bb8cd24a4a2d2c5a524850d36309834c8bef1a2c2fb422981d208a213cc7bb1dde09e27d2c6a71f4932f60178cbc9a4f020c6934b378a1a2cda3e7c52b0f9d3e3633890029eb3411c3004e3189ba3e32711c3511eb1375e2a98e229b4f144483b47578a2238c2073c0e70ead00161888004845307c411449b9938226e265bd14d2099328e65b926e916f256445b82211301319e2758ef29383328c8dd8561138110fe21f839296a3016480647bb9dde319a0fecda703fa17a41d9827b1bae4a3238ec61b013e119216bc5110b16481c09442a9a2322bba0fecda71ffa09ec3398675245e186c36181fd25520aa415c91e30e3a0c0486982d71a46029406780d325460dcc7f2814f021e00bc82587bb0ae22d42951c66725463282954c61b04f6452c85f83532552403405292a786024a9c17f52a99472478c953c33105ad07f66d3922f0c361b0c13d91550a124a9c0fe8c590296472c9498e8314bd4a5e3348367252d48be2f48077252219f43d7878f14de3d6c52444d7a45e1204068815709ad2436210841f12194a9e8aa8673084a10b465092a6855309ec18d82a90e394a9e647852d0191369e2f48da69acf19ac7c1852d1acd369e2f58da6a3af19d48eb52a58b261d026d3cda714ed4a8e22585e4a5433f342888b4aa53f0d441cd829f072619cc0b68ac3165d4a76339806f1695471e8e38b2ea53714142585299850201641ba5297966e4a4a712c7b90e9a1ed435f83291c4a21ca889c6a720fa1d026d3cda722264a3603b86b32519369e6d383ad221e416c353907d23120d1c1fd823924ea04a452f5295a4322cbc1ba4da79b4e01dc33a87ff251b29bc52a908514cd369e03b9291251a4a444d28a2d12a223ac533821909de369a946c50902924a3429b529386a648648088ca0a52315842b388e69ba70ecc6508dd2a51f254452a8ee911d54a3620c9288a5170eb4334850f0a1a1d0a944c67d0f5e1e3c2dd8a6ea50f40648e7c5931565374e6e9802d0e851d0635391ce851b1a2c17d4279829207f429b828d04f11b5633d86d50f5e0c9c382874106014276140813f2139317e28a8c5f0cd54a1610d85a2a507134426991d4a5030874773527f8cca199c08d927d841e083434e527b8b2a1a6293cca0d0aae27fa19cce6720ae02f411c8338837714642c881bb0b0149de2ab8a52a49748cc2c5905c95f72bec58984e7131148e6332924b2089345668a9238a4eb4714104815706dd49b6937828104e649b23d9d2330a2231543d95273a06249c41b98145021e42ca938c66906aa30f2937c36d06ea0514650526d994e32841b750d386a6434a390c72105f5340e6818300a4d703bc17e427984f23bd2934d22f2151499e1419030a4cb10a41a99218a39719c48e552258ad6489279fc5090af215fc916858d1e7d3c0e28a8f02a4c7156c03b526188963282923c429190d171e33785c7248d497e060834ea4bb36a4802863108fd496e637814e822b04541c8525980a6015c0f346cf8d9e079a92bc58b0e8e401c34e52558dde45ac50052538b16297a316c3d50c5a35fa928c2831c05397672e8af70aca247a927c28504ea20aa8fec61923f949362d485ab2431475e2b091d6a49704d429b52498cde169c64452478a5219aa390c72105f949162b58fc4a48716a478d44f989f613e406a5241a05e12c2121c0c101a2090a91fcf4318dd48f61a88f5924773d0c64452399252155c48d523786a2179c7ac52358a12154226bc0cd09ae48ba919c511197548c611883f684bf097c301522f8a1638c2109c16f042548b6338850b0cd548ae90f882aa4530f5406a522780a20c021c5c6690716154290cc14b2431489691185330a62109475952238a1a3bd4759842d0a71) (q (ReplayFast.packedGroup 6 0xb146384311852a15c428486ab075a0fd4339831104b639d2188c3ad0d560fd493a82950ae20fec1018af50252357c284823f01723cac79490230c760f6c33982bf00ee0a04791827b15160e7424287e30a8240dc1b481b3062239cc73b4311806e2ff482090f3060e470419741b383662ff214ac6ab075a0fd41fd8203047e02e41cc86ab075a0fd41fd8203047e02e46af829525320c44881836e862335b4284813721664a748d242958d560eb41fa83fb04062bd46af8f2b1e52408c81687ff1f6e01dc22986450bd60a54018802f003e426c0a783109abf3dbc6af8170880739647558ea919da00ec2014cd7895246fc66b46eb8a82441a242c6eb005e121275ecfa70ae24a5c1b94ead8a5e35b2374cf27216517f625182fd0bfa1ba2675c6730cd622147814ca999d632a422a845f1db133ae76b8ceb08b23b52745c5ad1cf7188c908882a83eb10f48c082c28257040c09581f49c4f00bc21c4cf1a546112c34b9234920f3bbc0a4890699db336475684591d512b1630b911a955b0274282490989ba1b2a481cac9155a13b456248ff921223fc2768902995333b42288cf095834a640478407151524b62ee82be816f07cc05b4915958232a2487c915125a13ac4874cb59c4e32d273cc4591b1e05dc6f14e758bd6426a739ce731cf2039465a4e6b8fc601da6cfcaf507e52a2e6508a8a922b13a427789149b1f365c6c784471b3d33fe2198439080e183404a85b319be181250bccff142d314e35485ed12b52c164da8caf20092ba656f8ae9160a314c58c4ca99d8a32a46724e279cea116473c4cdf863e0b3a66ec6010c06023c3d243b187621aa41fd4cdb996239ac22c8e689837016421c431182f20d2431d83db06212c0e1e88f6a865f038c1978fb500e92b9e581841d15cd2f8e017801f029d2d46806837495eb02fc067823e947b185c21390ac8073133c07f4037807200dc5ae495ba1560fd23f1c95b147a1f8c6714acf8a5e241e21289068f774a2c2988533084a04dc3dd874295832b04671845719bd2b0622d8c1a95474a2c17b8a150a612a6621584fc81f71aa41d88b5b0de60fd407d8fd08b5f199c2d785b1151748641b74a17942e3af2542c4e915d10c467698ce51d3e39ec6a9831101c63a2c80e4a3da37a114466e4a3b86da0dbc02b8f1494330c6431c4a1799ca115476245359e2214147c38534942b172c932836c93073cac356497996a20dd238dc71b0b75193e3278c9e8d631ac48eb8ab492cf411447acc950779215e6a1842b247121062858863080e15fa05dd0cb017632e2368d1e314720c547be46cd8dde04a423881b91055157e47a85650abe2a22169c2d31439161e2ad9136886b098c173432386461a6a1e2ca171432286c88b8a1485a70f1433c82d3078f28b43da86bf134a299c2f78a771de613bc51d42db884201da169c3c7145a0f1421a858714de19e43dc874d0f5e43044d2895114ce08741f283b305b62ebc5f18f0f05a5161e5378435078e19e43d78a3d21810f1e1e289e10cf21ebc399922f13490f1636886cd086a28b4560895114ce19e43dc874d0f6e1e243d78705043a07441f28d59078e0f1452a88410aae168c6c480eb097a161a368c9e10de210d4368885712ce458c366895092cf389c2a986f120f6195a42bc6cd086a215c4f086f122c626244bc86790f5e457c4b34857a30e2782368ca49086a1b3451686d11582254433c87b70f122954533821d0aae3b9c8278a768da31b344f08a2d0cf21ee43a687b50d7e1ebc39986d110ae260c1368af515de3d3c2c583c30d421a7430f86a5202e2c024c1c983151625e242bc97104da2b3a368ca2d0cf21b343db8789086a336c03b8b0915ae25fc10e856110151b3621a86cd0cf21ebc3dc87330e9a215c542913b13c2206486282150f6e1e243d78a9914de299c54f86d121492a7e2ab85a295333d3452a4a85949210d47a68a9915ea2a142a98c8f16112a6621a8f4d14aa2a2e2ab8a858cf21ebc3ba851f10b3107403b4857823a04ec90646cd886a3d345458a9f1546216442b81c702e62a642ab86770f6a1edc35f87891bc22a1430d86cc9bc313b480b8ee7048e190c6f0830b03e23dd2809c00d08563a941458000953f10d47a68a8b0c2a2a642ab8677153e2a14366c0a70d992a7e21a8f4d15162a642ab8a31153d38fe046808905fd2066144861b06e638fc33388189c7f0a248a683732026199c27246d588321b52677c56b20592f0630a808d01122f0417e4cdb8ad6442a647c6ef0e1a05721a2ccdb068a38fc06a47299a461ca434d437b99de0dec2188c8ea27310648504e279a863a949118e26850f45341448287213e33bc2188ca09583050c495c3b322951b5613186d4920f1eec1b748638a16218c0664435958210d44958561120d2b0621a85650ace2b0247ac8f10aae23d2881c06f24e1434e20c8c58a0f7098c08e800ca09b08643814cb788962c6e2b88c3c962701ac777842919452b8652084ed14a124762148ca09173051c09a9044914f00341e48147026a350c8224853842e32bc64046d5a206478a21ac853145a229c21a928f123a09ec21a8a2d0cee1edc3c486fd15c2186445b8287229a10a421888b90daa404a570c853123a07f44aec6750be9247621a867507821bf49094435945a214c21a88a78cee1ee43a68a77134a) (ReplayFast.packedGroup 6 0x33c05e834e88830d3c74044178c622afa1d8c667056632821d6cef914b90ce623e8df485ef19a4108870a856711cc81242898b66181a0d9c3f103c503ee026807d00960dd2012c3ad004900e617c83010c1e3df2012c025056e00941ba819d057641a2012cfa5004a0eb401c81b301f62c4c1448fbf0c32463c8a68f05150249bc20284f7163506ce35591de81f7443c01c80251c1e00e401283ad24da09ec19d8031005e144c6468484807300e42f8910f004a0eb401c8ca300623c1458980fb046e06cc15982830d4e256a159c025075a00e4589910f046e15c41188d5f04720cd439f80d51b82136c93840fb875a41a401c82f7221e00941d68039194600c466885a9003e00bc589813b0ae203ec19a834705661cfc51e927100de1c342e685890d16333c8ae41b3805e32da07dcb0506d233aa01cc3ad004a00e48878338807300941d6803906de05140a4813306da03ec887867303661aa41d883f5201208c411c81dd0a6a13dc220851322ea19ac25885b30c3906ce33985f5242249b201cc0fb004a0eb48f6844906aa19a407d910f004a0eb493680390d520ec41fa82310472357c20b806f0365105e35486670cd23e4c3f38ee1082d121662982bf1636177c2fa444986a60d548878025075a05240358ac1120e01bc43c8111246a082c37781c481f70acc07d439995e6107456d40fb86920eb4012910f24de0d1c07d84491f250a5620f8421159903ee1d6802506da443c6468a8124de0dd409980fb068e19a42488b5b1fce06ce8e7855081f719a401ccb1b089617d2012c3ad00721aa41128687004a36b41a881b2804b00e42f984851c1600e42f883ad00721aa43438225004a36c407d929912f209cc67f8a5e81f70eb401c8485044a009407d83d107a6146c1d883991306408c258843d0529146e88782250d520d1c15980d506ea0db42c98ee11fca4792242c5ed00710ebe10d894a873b238c10d89488623402c74540399f4a00e2162c089011e02e4063929a82bf18343fc87a4807300e48fc80248073057c01c82c5221e0c441d6844b073a0dd41b78355165d0e761888039075a19cc178805706d209cc2eb8e7a85e3177c15f4039862200941d68039221e0e741ba836f05e20d5403784b1081a2cba1cec02502be0c44887839d087a0cd419d879b075e0a0c1408fc1096246fc3ce43af887a0eb41b683af00de49021cec311089a03fc188844d075a0cd41a3833b01aa1e6c8ff80250622112c0af83ad0ce619a4333806f194237e4258909d0ae2176c28d90d8862300948fc815f221e0e7401292010cd20d5458d909d1ba60c441d7c3ad147a17d21cec15f075a0e741398281075e0dbc334835522262c6a1d7c67306d2043c5a5812f135d0e761d6837506da19a4242415f82be00948fc8509075e0eb4339910f0f762b3c371813708a60e7467a8369206d114e225845282bf00948fc815f06220e7645b85f482bf00941d6910f0f762b3c28484530b5e3a0c20b847314bd00961d6815f1b5a0d4401286a9044a1a1c0d9ca3b171100960af8025075a49440d985f4818702e4061823e836736b41a8829f253e40041c98a3b241607f4456415f804a057c1ce858d0d520eb478985410a8a1a1c11284fd0ce617c42f682b304f60a0421983b107ea1c9c795844f005e40dc0a791c500ee2ff40d9890f238243ca2c6c6a9075a3c4c2a08687044a0dd4806801f01661b2a1cec3ad02be1aa4343802509fa17c42198295875a39aa0afc025052a057c1ce82b3087a443c1d6837506da01bc2fa89b50eae297a1cec39d02be0a548878025075a0acc2fa837506da3c14242c35516364a940c9c1930aa10e761d6829502be009428483af068e0cd488782b30bea0dd41b68aa3142a052c33389b5194234042428477226203542c6923482bf0a5401283ad073a443c2258453066a0d1c22680d5067613f433982b30bd2175c1558e3106ea0db42198077254619a409f8df90ae21ffc0af81fd15d22b9c772415f82be146e2c6914e88a716bc1de835506a64a521cec025073a13f41d685e907e710cc735439d852a0acc88783ad0b5e0ef41d79271004a13f41ba852f1cd50a560128295073a0b1616282f70be90b161628311850617d2162d10f075a0db415f866906a617d484d83111aca0fcc09f8dd3215a1014162439da21e0a5401284fd075a0e741ba836f05ee0a0421980771942112c3f1439da21e19cc1ce805706d209cc0878b4b025e15c4374439d875a0db415f86690bbe41a4162cf17186d064e0c98548852b00941d6829505ee0b142fa43999e5641a2162c3750502443c153836f075e416c6508355236e33c214ac3af004a0eb414a835306d20afc1628311a136367c15042c5804a0a541d6814b221e328409b8509075e13f42258077187a14bc3f14295826e052c887873f239617d2012c5f3069200920f9cf6f1e2e153a037d29900dd04ae0b48b88804b1aac1d683fb004a08ec05bd10f20ad009635583ad07ea0fec101823f01720e6414a85710a361aac1d683f507f6080c11f80b91e563ca457a902307b619cc6af831125323ab48ef90b51f6e0dd41b7824f00ee43c493a806f0bd631e40128645016e00dc162835d17fa32d46c78e7908b204ac0f98e10858b2ff422c8de2816f349c1628ce917fa320c05b8ccc858b31446398c3918d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac440f8f39021e16ba095c5a70c163ac43398ca3080e102442440ad825617ac05641438ce648f2056c143015a07f46e7828908c107f60fe82730512050c1a880ad0cea19cc1538f5f236a16f408e87ff05510b5620e842112dd0a963d282d510550a6666e808d0f4a48244154289825618240a186730c5a1894352901f154e0f5c0fe8fd309f228c20fec0ad2052050a0b2d27b066d050e095802515be0b4a095c14306a204ac0fe8143015a04ac144855306a23d5c70182730532059401585b707790a66056814302563d5c09b814b06a20eb41de883b0f49059609b814b0ce620ac7c1871282570a9405681430512154c14c80250256400482982af1bb104ae0a180ad06a21b5c0a180ad06a204ac0a1867306a202b4144855302ca403c41590372126043c706416586a204bc0b283708d9b0f5414e838e86730ce459742a58cea1ffc144416582ca34a415281ae8513050c1a8828912ba07f690581fc8817102c2db44619c16297a1d6d12911f90a260a18351015a19cc1b68289053e07f41c785ad08c24a7c5618869018e3b7a144c28902860d44056836d04c60eb2144c14306a202b4144836d04e646d40a28133053219cc29085bd90d2105437745979f9a1b32290c36d004a19cc3ed85968513050c05682890a424202144c289028602b42c58f571c0a388a290c78f0eea29742de8d050a410ebe5308a271c4a267a144c289004a0eba144c2890cfa1ee43a6802514ee269451689511f76299a144c143201e0d443398fdb1f9a374a0a1c0ad004a0b4c0a1895d0353009431785ad1dc606a493685e5006210341448f411331157e0128a9d1475050e4ae802505a618bc2d6867503523b8c0a180ad18fa19dc3dc874d004a19cc60083690ae2144433587bb254506a62d6862f035208ac300906f0f990ebe2e9836994c2267c513894b1f76296a0a1c02505a602b42af81430292323454b8eef06de4a641b44143815a050c1d7478189fa3d5452d43af804a157c0568241175e23941d78a5a8abf44a401282d3015a157c936847d0ddd157e01282d3015a04a42c58e0b24ea4682056c02507360b4c56f839b004a157c056878111e52596948807691e7154c169883b11e614e420c800914b923ce284867306ce04dc54747818aa6417c8a440ad8f02157c1cd802505a619cc4798149152e41fc77780ad0b5a0ad433591551c5a25942c5822b1e824682056c55f11e605243c08a9710f200941d9839b1bd61d1c6f9916100aa02b2479c39b004a0b4c3c0855f076623cc70585ad245a261e094858b12af47148d048f38482261c4ab88f28f03157c012839b05a60ecc3c085530ce6142484a87d7243e0d9c09b88288f030ecc01287810abe00941cd82d30c1a19cc28487f9252e19f47ed866b0f5e16d43c7921921a616ea4c3c67b0f721d34530894b11ca46cc4cf455f804a0e6c16986730abe261c518c6a50c4a237c51845218a42293a51ac6a50c4a28c651a8698930f479c2afc0250766157c68a8781a2661d343c0455f8abe00941cd82d30766261c84c8ae6930f157c012839b05a6261c84c8a60930f0094899874d076619f43d7859d11c62674528878d144916768af80768abf00941d9859d0abe397462183290082204c570459d804a0ecc899874d0b3a1e064748a2b14e229943c689a28b3b00941cd83b30b3a19ec3d787750f02292c6b88a568f0319ec3db878922661d340129169130e28a451291170f01261e1d98a31130e108c773822111c528c64cd8a450f1a23822cecae515fe1674899874d146228ac2558a710b3e268a518cb13146228a45129117144528c65ad8a3111c62674743859e96b7266c4a38a4511c2086c2cf4b13949629a488b8a5695ff2b94574d09905a52b9e52d856511c92b96527894b1dd2239256fc673152b1a9485a4a8f829620a2541cfdb194d255e5418a95151e255c276821b09fa2eda4c3c41908462a5c528495f8ac201da3c0c02514451abe3c09268843308643578221130d16362c68e17195123f63d2922c8d5f23f410c895e831b1abc0c6845f23ed09862d3826116091496211852522792afe2978abe95a710f47f785fe959f183c7514ac188a201da322c645117925963f0805522c1258e7218e4d08be327a497c43d092200c4497496192c625844b2490192023eac4824abf97c6306a389c14b0e252476218891c954704442a180cc904706ac121c2430d591c1e38384b4815b02b48b04535992614d471a436986d209ec3f0c35522c20ec441180ad815a02f40e2404980921f82545c5eb151525e60e28978953b3bb43ed4a8b84f6383c8234a81850626d251ec08f081a49b251dd26d135f16cc16ac2d5056525e60f18cd522c124be2d984848c8f191c7a245d78bae05c487481e6920f01dc481c2b70fc51cfe75382fa8e171c2c39f8afe8f770a0487e479b8c1a409466f85fe8e7f10742108ae48e17107c2108ad28dd3150470f468795be240a2d7c9b50c1632bc4244477966e11246fa8477049d050e0a1856b0b5d086610d82191539110606780bd08811916497821d11f9175e1008d5e8b5f47c41b7458d9dba33cc22c8eda8a6b115471b451b81a6497a289c5451cd503ee33980fb230a03dc05f803889ef17cc2b843b199420b541d84491889e460421e80d304bd12163048cab0bfd11260178338869f) (ReplayFast.packedGroup 6 0x383c3078c8d023a1b0c03785f10d46492c1bc406f828601e464685f506aa19a4540806f163501ae0a180790ce601ac095821f028a04cc27e843300ee04ec1a88e031fb609cc15b91830fc504ee09d86a30286087c012924b00f204ac08e806b06f104ee0a1821f0266051409d8079000a09e42908a6284f301e40a1866903e61bbc69a847d24d9087e03c814306de0dd41a983550502087c3ec858b006504ae0958a8080d7050c03c8dcf029201ac13c8fc30646087c2eb8746859b3ff4545421f86de0dd414082cc83fb13ac82541439c16297c0a1860f03e61a8c88d4143828600143398a310be629e20a1c07903fa0ce42f88f7f088e15b40a1833903fa009410f835c85ef012c17b421f8d46162c10f8a210de50d760fe8a5e867307f40028a7885ef04dc22082bf20ba164c50c90dd0d3507f60fe925100f20bdc0fe92510ce60d447ed80790bea1a8c2238417089e0ce42c59236867301e40fe835124a217d422386a3082e19cc7ed844f0a0210cc03b84fd1206424a141c36f06ea0d5419c41fd80f211840fe828305ef1f042fa428380f2118400282830d46105c17b8be3089e0d746c38501823a01e40fe837886bb3f9c85742f7804a0014230807905061a8c1ae858b0de63fac93a836f05ee10f47e7435d80f21e02141c35d14c507f63398283150207f41ba446180f200147058a63088f15a47bf40ad8d4a18940568aa6880713bc275896c87bb19942d984370a6d0eb630285ff0c6643c21bdd25d080e40121bcca5d1486149452743719d723a3a1b6c70d0f650c8e2849156854314544a1421f8b1614448a4905d0d3a154410486e8823749fc08d854320b907068cb91aa82970b2c39f41378542426c1914079826e0e6c0e0800500f20ed435281910e8e2c4209bc39b076601e40e081371fca3eb40849027019e034487f4137826e001403c83b5076615c43d38b10826f07041b383b5000a19cc09b814b0a1219ac2fa884d2089070610f839b0d4a0ad41d9837306aa07043a3807914bd070681381c0862338b47c185b685133bfc7b2869a843f01e41cd83b3076a087c14482d714bd0c3e2b887ff18c90a1e1ec91d0843f01e41d983b5043e0d7452f421f80f20ad400283b5115a0dec2fa4079857219cc03c8eeb159e0b2c10f828706ce2a0a143c079209e0ed42fa82b506e6199c10f83b506aa0a24187421f85720ad403c870f0c1e087c38f82870c4a1842143c21f07660ae403c8eeb159e0b2c18883b50be9087e03c904f00f2087c1da828707660ed41aec57122910a1e14385f486232a041b88d6c80f319cc5188078861f19a41874079876a01e42fa430f87360ecc1da8a810c162b4c58d42cd8fb21f82144c2790be901e63398a810c16169c56980790b4e0ad43058a811d620e6c1d983b506e60dec1a98355075909be66581c504161a7a130c01f003a18cc31882cf08fe181210fc3b503e7001453141c1870a1a7201fc1c10412082c34e4005804a00147fe827b05a6183c361803f0c5e17ac0f9836d2296087c38e80951942029402c8249a33a11bc624421f800a07cc8a5827b06da00947fe82d30c1e00fc8ce85ad0c5e1b0c33a821f055617947868a3d08a6452441792a2843f001413d80251ffa0b4c307803f0bd21b0c2f5807703e60db48a5862f233a16b4180850108ba0144650840d0bca0abc3f141f383e600140128ffd05a600fc3178dc90c1e1b0c13d867305720ab418080a525460c420f9c005004a3ff4169860f007e18bc7298187a33a16b431782ad0bca3c348ed858b23421b7c2bd410f9056043c084854a81c318c42ff40ada02a1a6201fc005209e19d42fa8005004a3ff4169860f0d8609ec3398a810b4e00fc40c88b7084e10bc6e98ca1217e0ae48f1925a807f001413d80251ffa0b4c2d3860f15022b4c361803f00b202b41b6866906a60d5489f8caf058618c40709267030e469c2ca8192830f09ec8a291fc81c300940028ffd05a62a0413d803f015a0db41aa86690c1e1b0c50a85a715a619d458d40ad804a00147fe82d30b4e2a04339807986ce359a01fc005004a3ff416985a70c1e2a04569867512560a1c84f8f390cd22c6a003c90f11fd001605685e9015a4944056802505a63ac45408289084e10bc6508283116e169c3058ad3083217bc2dc867506ba11846518ac520620dcc15c82ad057a1ffc2b8811d194e04cc33e826104921ed43db82cd0d7e1be484c821f000a027464d81dd03b63e54161861f0c621a4c34880d50a9e07a40ac803f000e336c557403f9c6633640708402800f38640038cc11a1e322c6888cf31a16327c032830f0b321612003c11d007609bc38886b90e5e1b1c7158079030e16341ee83790c962a22002d09915a600140038691096607cc66b4005891217fc24d8447000a00fc7368e511962336c8e18e68800b3abc66c8ea919da39c46a38004888f358c6a48c4d1ac235742238d3e88c302b401282d31d622a041448427085e374c056802505a63ac45408289084e10bc6508283116e169c339925b06e50dc62149218851302b401282d30b4e182c5408ad31d6219d414483b306e2207c79c83ad875a18042ff82cf1636034c70d43ad9e72207c3198631059e401470d8b1a86e319cc48e9166851302b401282d30b4e0a0c5408eb10ce60dd40fe92650a5a19aa0fec0590b4e)) (q (ReplayFast.packedGroup 6 0x10741a94281936a0dcc14089b506e60dec16082f70bde19e420c8041000a0b0c33a86790f721d343da86bf0f5e1dd439186f1023a0c7419c88091372167c17282150122079a18ec6b106390dce4da85a70c1601040b385e915a6162c7a687b282cf26d42d380050cde207c0b342c3940a27d41618a0a86df138c923436d9f7222e46bd436994b60b0c521436783c2079c7b681b9036e02840f98dc903510d7616482fa85871ed435f87af0ece0b0a07bc0f706010d563128da886a713a4405879108ce12640f881811f2d0cc630c830085bb3fdc26b426d8c32311a020c5ef06620b74359833105ba010400284fd06ba27841a983550cfa1ebc3ba826d200625ea136c73304da2c021aec9e106ce01dc1ae84ef15b90d9e03b84eb06bb44d45fe83b91f510d56568913712e50d4e55a913712d10b762f7835306620b74584856115710d4e1a982dd85ba01021a9c33112fe0cc4020800509fa27845848d571eaa0ee4493434593c225c489789128663010417bc60b188d0b76353912c850310a42d3866f05ee459a0a1c14300ed08ce119823b05010b3627e8c2f0f96296a0a1cb55183e1164617404185a6182c2d389b5028617a4569842700821394758866f03861c747ac8287059220ac75c85150aa2044c33541c388ea3e8c165882b0a2e3d1c2bf415d85ba40720a1c14318fa050c33782d30b4e05744da881f000a059e79c835b10d105761698005008226d41bd82cb02861064305866f11a63ce40e1835b2066015433e83010f5e1ee419382b90eea1d3428f8949035a08541f28a26828717a470585e90bde1e04169860b0b4e26d4569804109c610a4758925d059620ac77a80050cea0f042b58166808317a42f78331059a19a4169860b0b4e19bc020884908ea31f40a140418662010419882d3136a3ce430585a715a60b3433484190cea19f43d78775068a0c7427e815d1636162c17a851f00ee2ff456884e915ed0c7618e8af0868b0cc416989b51e720014469860b0b4e2b4c8a882cd0cd2106433a834509fa057458d858b00ee0bd42a88bfd16d62e040cb8403039e2eba1a2c67d0f6a1afc3d787750673147c03b8acb137e319c543433185a60b342d389b508520f2470582f78cde19a42d3860b1092497423f80d31bf10b3616682f718f901062a982d30c1626d42d3867515a61ac44e08809065205740208eb700ed0c7656c900315750b3616982cd2132050a166c2f705a626d420c85a70cde19ac288867d0f5e1edc3ba87890a3e2bac5788acb12ea4a0454342618c1626d42d3881f1e720b343198261059e2c12161c793202e11a416142f78cde0b4c2d3916685eb066c2a842c38c3e0b0a16bc02f005a121430090550c520b3a166cda905860b3c069917a850f0b2c7ac42839f06093a140ceb103e509ee1eb922882d70f5c0b5839684f310f48c0860284e715ac29c424f9e4640e210fc22b234218bc36f4213845637dc8d041a98c1e06a434741f38c6618c406a41a980661a4414c41938dde162c1b641878c2a0d1205ac6090c4a02d20a7d1091a79051635383d10f45050e899874d06d104fe23a8ddb0afa19943488824826f290452b8a51073a3b9a097c7b1043a160c43083e080f301e4810411b8cf21ebc52e878f149e44f4521406f8d4e123c1fc403f912a43c2002c03f0bda00140f98fcd007e0d44339839b053e0e4c561816d0e85001601f867300de07cc2888fcd0b16001409f812f032649845a54005807e01bc1d980052296046c0d48a78823700140f9806f07663f34288828314f101be03781f3023645242b8858b1f9a00fc2298aa32469046e2c58fcd007e49b422587b280df00fc33981f30a223f34037836715861e7c90c82d680df07cc2c5907103e6162c7e68511007e009485490a120e62a8c2038551089a046c037924b252e1a2c12781870455046e01f81f30b1614448548aa30aa21134850907302523f3415a8ebd06e6255c127406fa38e0dca035c055254d00fe03783b5007e00940358a9d24da046c7fe855f21220d442f986731efe01dc3668f83206e0a9c15b83930a861efc31c84d30fc5046e03783b5007e00940358a9d24da007c01780310be619cc7bf86a300ee165c2b6911b1fc6436c2ca8541050e02fc788807d028625e201fc06f076a17c47bf84470ada00fc08d8ffd06a204dc14082a7087e053a09bce03023701bc1da84471efe15b401f85f10d4601ac339811b05023f8c8f7411b80de1a8c0358d6900de0ed47bf856d088e00fc83a86a30be617c4012867302360bdc8f7411b80de0ed47bf856d088e00fc83a86a3026e2f8c2f88abf004a01dc2f9806b0c1a124408d804b08820afc82e8fcb0fc5046e03783b516a100fe03783b51eae01bc01285f3007e494c86d403f828a0a0403783b522963dfc35185f300d60094339860d135e426401f87f9165e0ec428a811b0cd5051603783b506e9050e25687e28277027425a40fb81aa3ae41eb8212815b10bc2e640798d4a0a2418e80ac80df01ac0028a63213229e2035c06b028601e4012813b1ffa09ec85f8e0f059a19a41a9806f0d4603ec09b82bf22360bd419891d107b243bc10481e2827701ac339806f0be217cc351890a826735ac31c412b817201f2037c00514f201ae0a180790ce601ac1668a3080d7050c03c802500d63ff413d90bf2296) (ReplayFast.packedGroup 6 0x52e16a8345087e01ec0d7894f087e01ec378812114ba052c47441af890a10fc03d8441035e07544e68d8d118e1bc408e878b139106be220843f00f606bc255821d0de204743c58b0683ab024c0ea811d0242174c1f0859f07862a9c499878b161d110621f807b035e24dc3788441023a12ac3c5897c8883174c6ac859f07862a9c4c5434580f610fc4ef42d585aa10fc03d8afb13c10b5616a807b035e10fc242834508821bc40938a52888328348bf92790882284216ac07b087e26044bb85570cf61ebc01182d512c10d162478f49068a2bca247ca0d24f219f43db87b90f121d340974485835e01ec21f8a2a8297183c2b58509215242e43ab921f0262052c6574467853e16da230c609222911262d68cb8887f0a5400289d70de204740048419087e251c2738a412142290a21fc11d12da2b5409390a115990ece2c183c323410d1610e91951ab10a56555807684af158461d41af868a0a5403d81af0bd6095a1a2c07b035e382c52e4257877229945388257148d0a5603d81af000a0d1414a8d150aa619e437887af023a1ccc85484490aca24921a2c00513be23a46ab894e835f06bc1a2910f0d4e41f41ba434592ca0d120d7c67500f60ecc1a285f50676154c3538ddd199206bc1dc8ab1091e19c4284814e87670ecc3a98e0b133d0ece0028e0b13b50d16233833b0d4e0d140a283b308c2121421f849887670ee444191f307f60f4c83e83b28933251c6c688e0868b19d403d85f508ce0cec6f680051bba332477880db057e01dc1dc867d0f5e1ccc8888345091f1a9c31280b501e647d2242c43f1489119e2308ef904ce10fc4cd44658e8a2682230c0050cee45a403b841f13ad114e83589e0889324a48978980852b235c2b28a0c84af13b422441af9992036c6ee834906d63f7c14a82bf015617ac12b91b9035d11361858f60889313f45fe44418a0e3b9a21fc2811035104e4678c448807244448d841d12090ed64868900876740fc8e94335868e0cd488780d48763142c22443af84ba1ca20b5c35902d50e8e3388fe2869b1aac1a642b38b660aca1ccc50d24090dee09a87ce86eb0ee43a0436d87724a921b3c7d90d9d0d562b58f8c863b183c7ac4033a28200ca17bc5572109048e0e38122859f115460742cd8b261b2a154c60f06824474833429586d63f7c79580ef207d0a0620f807684c31aac85a41c9852a0e620d4cebf22e901ee2f48040809f164c8d340438c5a1dc406a404180820bdc021804f035234641b6843108523254337807b0a5220b203dcd1906f5013e0d4807b0f0a01ec2a981a90082013c0218f4d035101ee02181a900f617bc17b80410cde19f442281c90726173434583af0a16495a0e4ca5f085210c48948c95197a411491641a980f600140208a5f13c20aa4428407b808219bc75889b50b4e09840d4843108523254335807b1de906a60218261136a19d402081c905ee19bc40f8f3905021ffc2b88c77059a26d4758860b0cde06a41b380a110ee07fc2328244850326d433a80410c16169c56983a7059e0a042a9831c850326d402081c908320a0433e431d82d238342a783b31a490b3e4da860b0761098602081070c1626d433a8041076209820e4c5a70c1619bc352862d06aa18942ff86990ae6217c6fc404f8fae0dea021c041009e382c0838ad70bde013c17b8041020e050c03b824109fa1bf45db84eb0085050e2b58374826f14242b590c8820f3ac44da85a708620c7203dc29b2359013e0278041000a19d409b855300f60e8c0b486190b4a3ee440f88d30286072203dc5530c3219bc75889b50b4e49241d88107050e2b4c3ff8169039201ec867414381b64a9a09bc00502860e8c2f78143009e186402080050cea26d420c867d0f5e1edc3ba878907620b3c09b43b18b4e162c2888ad314fd0b3e293893d116222d20a1c041000a050c0278619008226d42d385ef059e0e9c3c042cf82d2162c2888ad30aa1013e167804f251d0e8e4f08fa90de10b3e027800500821acc0a1c1430553162c8b24143855228243108aee809f19d41d185ef0b4e26d4305804115a6207c79c84fd0ffe15c40a183d5059e013c5824143800a0bdc1d186750bde15c43ff84fd0c1626d42d38ad302a20904058814317762dd45c882af05760af40e78c7e874701041d883a287671a5c2b985fe876326d41ea860b0cde207c1678da90d261a3a1d1c041136a169c3058ad3074e0e8a027c04f02850e8e546908f0716162c130439d882617fa1cdc23707f50e4e33288b90a6d0dee28484291a620de6218842912cd0dd62848e091b4a3314214853086e7006c0a3916085ef17a417b435398de041a17bc35305ee010435383cf02c20c641a4894086df39ec4158669089615421b4c509212a487c7fb8d3102990d4e0208353079e1a9c1fa43538742010219cc5530ffe08dc1d18dd8863b10a447a42c3879e416a160cf4d0fda23520b3c6a72399010e3e48b168083010c020826d05a501060b389b50082010c75885a70c320dcc143836f0a5e138c214882b0cde0b042f48ad31e9a459c6f59235022e2292160c26d00850a061b48a6082cf059c4da85ef083229841b486788087010c1408a5e8087010402182811e9a064a021c00505020b4c1ed89e10cf21bc43d787b50f6e1ccc3b387590f120d7c0218077134a31f452a8a671492))) (q (q (ReplayFast.packedGroup 6 0x4632051c2fb06360afa03cc09f00f230cc05140798146056c03782d300ee3b4403c8f070376375c10f41bb80de0b4c0518ed1000a027c7a681ba843f19f43d7800508810596306842508e612ba0adc06f05a6028c35284610c4a399c80f816482970b2c51c413f8592454a051c005014504e6239882a814704e404f806f02b619d416985b90296087c23a860d239a028c839813f21aa1a440dc82cb0531052e09c809f00de056c3ed80a705a6183433a85b9043e19c40a585ad233a18bc23983731b9220ac77a813518d9087e3ed80a70c1a17d48ce846f08e6087c689875d0d5a085a10fc60d233a11cc23780a723c61c748d385950492087c43b8438840f09c413e9215122d056e160815b00de027c16982cf2252081a160c15b0272027c2a9909500ee1e1408e85670ac21064160888f11890b3e33e84410f5d098631782130a822ed20adc06f0cea04e40ad83c1152504e604f85b90272154c13082cf027a353a167c06f05a6426404f806f05a618340538a4f0db2296a130c09f1e9a04e403782d3213209843a9919884c326fc2ab89c68273027c7a68138840f19c4306850b08ea1bdc6ed81b90f4a212209cc06f05a6183404f86750b721fe410380a70bea18bc725919d1b920254164846f06ce04b409c882a840f01dc03782d3213219f43d7915f090a1d4c4fd406f800a01ba019cc55006502d62848370813b1834069846f04be183423784d3095d01be05a806f0ce236d404e41f784c201f204ec09f00de19c405a86a7221e1ad433a85b903ee08e404e869d1d7205142fa409d813e07dc11c8237046201bc33880b50d4e443c1d185b907a22acc75c8ee1013a48d20fbc0b500de1a9c1d186710d6a07dc1fc90191c3a0c644a08635066907de04f806f016a1a9c1d1816707a607dc03b9291040d0aa633886b50be907de09e876503c212b468d853680df027c05a806f046e2e3411c82310d4e07dc30983490c562c0c34d41f7813e01bc11b8b8d0d4e08e4118916f029716e44ae409d82e2044c1a2406f82960f4c35385b900de0d2419a907d12b901be0a583d30d4e027c05a82a9059e1a34306806f013a12948c48341013e16e41ae88a903ee0d121aec5b9199643441a2d07d05410d0604e910f07a21622037c6a70552443c1e983d103ce078c0858de91a1a07141a0806f093a1bba1a0c46d250612c2167c09f016a052c88786a707f6025c34782cf013a462478082d70d2e3cba16bc6a7250e1a62167c3db038e19d40f381e3021637a40a980350ae22ac45a98ba10eaa2ee20a5c6a70295098607c8f5c82b719d44e287530825052e1fc82b907ed046e1678c1c816b02d408d814b02ce183c4af8a668297027c353833b05522ac208dc5b90296027c05a85530ea609842a98675138a3b341a28c8f0235052e05a82d7087d02d626580b50296059c3078a488297027c35384cb06760aa422680b5013e052c520815b11c10aa61dc839a82b70494521836304c60aa205ac4cb089a02d41a0809f02ce183c33e87af0f6a1afc3d6873d1a721edc3c4876707b6071c50e837d14ee299c1238f8b202e3b9c830815a868302d4226867d0f5e1ed435f87ad0e7a1d6c69c87b70f120f6c04f81c7078a0df41a08b128553183c1ae82a88683294441a8340878b16e41e244cb8cfa1ebc22684cb1a72266a265c0b5089a19f43d78d390f6e1e243da86bf134e339c4d0444d889a059c265860f13c1132e2268167016a16e430e81670bee276a226c67d0f5e275c3ad89d88683091c7738f8b202e056e6f084cb02b6113216bc55304c314245cb8530812f3eb404b81e0816b02d4338809f04c22b1c0a5c19314bd02d605a809f221e052c30a83490d560b5c87b82b506810b5e1e98b02840f19dc3d789e11a72269205ac675013e02d456380770ffe19dc3d7878f13c234e4271414b86921f1a05ac349158e1aac70386090bd6189405a814b040e15c4497901907a228d4304865f23aa0b5c813854c89c73d6c4de44d78ea6267224cc60d03e63a6a21fc9dd0aae276204fc0050a02138c04f82d3087e126484c84d70de219e43db8789024e04740048419149e14e403b85530dea296a26bc09f144d126624c84d714c1140604f82d3087e42644a544e3813e0b4c21f893b13b619e43db8789001210644ee89d321123cf410e89d909c22a7a26bc09f15d210fa24cc43f013e0b4c24c86271529126621f809f05a61a941d1843f013e0b4c29181bb8cea01dc0dd89b9090b19f43d7915f137d06ee3a98009084227ea04fc005087e121430d8167090a126404f917d0de1027e21f8679013e252c52784e714b5027e3d7878f0d4e11d404f8fe30832198432f85c11bea422c4128fa304c606ec38e8290893312144f0843f001210644ed809f8d4e186c23a8fe31ae6447432f809f0c0a0b248334485890a126426b87530de2047400491391395135e21f86a70745126621f84850ce22784247c60d1e59121624287530de224d4093899c890b278421f8009083219e43db89db13b21e244ee84751e7a35cc2ab885d1f3e199400e879a888343044ed83e184ce267a1cec0571ff605321bace2d1ba90d1635382d5882e0dd20eac12100f610fc52341af8d4a11820a5c66507390486002843f00f60b540a581af0de204740ea8121161a1e2c49841d5887e01ec4c441af93c2) (ReplayFast.packedGroup 6 0x1ec33e87af0eea147c53384190152296a1aacd9b0d0a36ca06fc20f14d6037c02f800513ba17a433b87af0e661c543bd800c81bf037c535820f8be2017a06fc55300be28dc41e856711ce4914284807b1f8614c4098848680bf20f453280df14d6139410788e700be31f41a5c35507d5017e00289dd01be29ac89a800514ca277402f80df14d6139410788e70696253408e81271f8629421a5d135023a0e7c51487530cfa26843dc874d0cb60d2a107c00514ca037c5358a3700be27742b3820f14521d4c33e89a10f5e1ee4399874d1df6098c232877b069511966ab894c841f037c5358a370ace14640028a6501be29ac4ee846514ca037c535820f09c9146606f8a6b02e6001453284e500be27743a989a10c360e8477d82631d2a443206fca65000a277402f87350a4d017e29c8a6b148a00144ee8a650a32239c02f8a51058e049406f4539946e29145558a6480bf00144ee85690e6a26847bf85690d02017c8738a4480bf16e4244805e8a3317c45328a37077e00144ee85190a7210842b78a508a7316ec3cb873b0e4a149e29c89a08a3328dc1df85b9148a107c2f98a6909fa13ac75d856f0865139651b80791556291226fc1d90e9113561e4807a839b136c48440118b2e16640e68010898f19bc88f4399873248aa111c2231b42168a10dc041043502a629380a8890f10a49274473843a41b433e83c3233e1eda150c17102260a82230c0510216076c0a643358c5a1a94309865d066a1a6a147c05b086d00a6014808d0032023c147860f0c090ebe018801f051d0e3e05082fc81c3183c070420f868618541e7921b224e18b48358dab040a083c230435d840638a2163c1730aa61ffc2f680770ac6157483b8aea82f7372c652817b1c4109ae203826b1e190b06002814c8513137c06a41218912048211ac0bd017e02e464a91d4845f246410e88b2843709fc03d4217a13245c42c58132837306e428c8dda8343183c1808fe901420d720c7c21b11f504b60bb815c823332541c7404185120104862903b0216063c04580a70cde046413b842721c635dc8ba86bd21a104662f78041218a40ec085818f0232478c18a804120764314085818f0cde14447be4119838a02f406886bd075d010613f80410232063c096813523c617c415c8f170d59063e0c785a709ca3ac413b814b1055063e2138472823317bc36580a703ca07fc0208eb10b4e139433781c322c2434408c866a80831864243822f046a01040c7827f014e07942598a3923c63e442369203254d063e243818f034208d40538619008212cc10b84270c5604b413b8a39098e214c1638fe1045e478c7c884d519861b3a020c5f10c4e0b04020462784fe377a020c4870bde3b243618235014e1864366804123c60aac28b85211ebd010602082d3090e17bc76486c3045e05cc053848905b21b3451c91e3062a1e7415585e914ea356c3138ce902ba3552313cd8102ba189a366c0a70b9609dc68487008d87109c2d491ae8c4f35342e88d3a890f17bc0208ec918d61b0c29c86cb090e189c36687ff0ae2085c2e591e30d9f0ae460046cd808216fa365c0a70c3200c4017801f084e214c3f985168d87320407e83af8a0a320218dc68b013639f47b6428984fe28e2107c6ab063618b41d7921b224e34f41448397041e09446d590231991129628484a50a951b06268921c8a5314a421c45a189c2168235cc01d1bfd1ace00289e088af1acc35c8c9d08ae327a35cc45908b63932359ce451932118c723436d9d9a0db2358ceb1147d1ab63ff8c008d3f20ac64a8bde8d2715c46ce442f8cde47a21d2c42f136a2042145c3a5228504ae00c812a84ef0a2c13b882a8d0f094c863464b806e01d210dc7030436413454d406b80b601aa31ac06f05a518ae044808f0965112633886f7089118a615a8e6a8a4f11d46bb85268c4f029c871850b20263a9490b46218602194c07f4611817e02f41ec40ed81f203b425846038406081437945d785920bfa2afc1e70abe07922e0c01b1c4d16fe63586ac8b7b02fc80d45af9af232740bb8dc48b3f353462084551a9516666418e1308b238422cbcd4d188211646a8458d8c9a21922c2c9ad12422732020c33b04fe478a006c00d008115ee016801b051d15ce15182fc8a0f141c2a8413382661efa2b2d26b0e41157e0ff90ba8a9f245c17c45398cda14e208ac1150cd514e63518ef6868b0d641a2452d856e1732293c6170b4e26d423a83ac845718bc85e90d7045627542258dc68a4b170c1c943b18a16182c2d3922d0762251464a4523851e37543b64521884e10bc64a45178e0e13f2283c53f200d14061ac8d2a89f305bc1028c7489c73fdc59b44d3939e232c10d893884e30d5c13844cb828e21dc29b43cd879a48c2257c35705363c8c88489ee895b0ed4606447388e635da252c16d1ea512761cc8c87085a051c29c44858b361ea431f4461a0460bf2226c2670df502766b9809d155a3cf2220c5b31e3510fe3b485be882701dc360875e878b1a1c58c8a85159109c61388d1c8747163c06a439b80ae0a3a1bec46f04bd0dc61ab86d686bb0b2c01943458a2a462a1a0c08d01120bf219ac3d709f10c660508372859f331c18d838e85830aec15b91e28493006401584391a6d087e159842508e60bbc25a41bb8d4a18942308aa70d32084427c415b811a)) (q (ReplayFast.packedGroup 6 0x87c09c8289011e32bc415840d08f203ec0d9819d1e5218a20d9c0fb043e057c1ab835905120014014808f105610346d2814d0c1e142423e81c50cce19c40f182ef0c0206cc80386970aa106ce0af86670c1e03ec2848289043e0d5c1ac808f1056103423e81c5000a00a46d2814d03c60bbc300809b036605bc0f941b382be199c07d85090512087c1ab8359011e20ac206847d038a00140148da5029a078c09c8caf08f2026c27f91850bae0e0473540fb8a12087c0af8359000a00a41ab8289011e20ac2068da5029a183c8e6847d038a11e433381390516180416481b30706154407d82ed2056078a07dc60f01f506ce0d980fb81f60c020d9c2ed03c606cc27c90ba8517023c30785fb1fd20bfc66980fb8156026c07d428982be199c1ab83590052087c30785090ce21814046882b051214bc2028fc90a92183c33386910bfd0a26144860f02be199c302808d06950a2610f815f06ae0d6430786670c0a02344158d01000a00a408e85091fe21f0c2a9854120e6298c33e87af0e660d844ed41398c1e04e4302808d105648947fb84251aed04e60478138843f00a4307867100b2015c028821f096a12dc2378620843f00a402c87c302be00a402b814706d2261c705402982be0d641ab86670c1e1424014801f202206f410f82891e7e42a485087731f32150417f80cd21f636443504289843e183c0af86670a1200a48088f0d0bfe007c059421f805209f410f42738c024644302421f8052142480881bd03aa27c45318029037a42a48988d86837b006430791cd01420dcc3b9831b0b0e369a014c15f06b20d5c333860f0a1200a471f882b18b232bc20285ff0c0a369416480f7037a473418d858922c20bb40e281e104160a241f7838b057d082e45289f90fa507161ac818313f207120dec15f06ae0d6430780291c7e20ac62c840513e236943338caf0bfe2cdc0ea8477037a090455e8219041506f601481bc8417183c10581d501ee32fc22b868514c5082e3268d0281ef461407b807c837b183c71f8a3e8053057c3338005037a3ac401441bd82be0d5c0de8000837f09cc2b486e2837b183c0af866706ae0d6465781bd0bfe19c43488fc8837b057c1ab83591056087c0de80cd0ce206fc1c18fc90d4a1e020dfc15f06ae0d644158509081e15420dec15f06b20d5c284808b105606f410589f9080a14da0dec15f06ae0d640de81c50b1600ca0afc4a508860a2c15183bd0b66169c2da920b000a183c284853700b60f7484c81b5037e0d144158bc102bd06d62848537014e31848628fa1036a3e7485d852709651296221828b05460ef42d985a72416183c28486711c7e1294414834518b210dc84c81bf218a478c0da90ba894b129415183bd0a1214dc307856900aa145418044a585464252221c3bd02d215ac220428ba4160ef42d3828b0c1e43d42fa42a3877a16cc2da80050886129415185690a2b0cfc7ee42b190561f6c0a642a3800a0ef42da85b30886129430785150bce20ac71f82b1054634647af814c8bcf14247004515800a0ef42da85b308860cec252c5090ce23bac7598829028e0e9a221c6711f92129434a83bd0b66482c30785e7088609e2252c16d07220ab41cb4443811a006c1de85b3094a179c905844f018215a40218fdc874f183c7758ff719ea489c0a6436983aa298a10cc2190c89043e087851502da0d6400281510ce214bc6d78f2706d1043e1d386cd02da1404017801b005a009c6d7810f09b6110a366c02f1d8e19bc2e18c888d971bbc66546c3a1c20bf21cfc39f109e0b5c3198eb88513081414446bd840a38a2357c0bf1f611ab62b184ef25091a06219843900aa4782313c5ad212a482c35c8c6f06b5188e08986228bf3129c27e45d7856a0e52283c2b51369137e28490b287833b847b943b788ae3c2c4b1422f845e23c20c8cf7f0d46425428487c3032246921cfc0c1018e18c416b423d89be076411e421780be23ac14a82170be223a210bc21711c24264472421780ee0edc47685b9042e0a54244841f073e1e1c472841311c617e46df86ae876f17cc14a4217852a17cc1e08295042e0edc46e8dbb11c90ede351866d07b62394377925520ee14441db858b249610f4283421787820a5410b88e4878317b414a4315800a0f0214ac8ef000a233431388e90ea622fc77d82630bae0c5414a88e08cb7095c03b43158fa201e461991e314721c7451f88ed064e0c5446e8eb90cb619de4af805e8cb719f408287b507861afc3e286a08baf3bec13185d703a9010e73380428c4f23bc00285fd919a23942eb807b04c61bc432b811d0aa642a455845d791ca4264475459980b23fdc0a6877d0b8631ba2cbc55b103514a601288cc89bf07fc26f4409881214a22c3c60f0bad08ae2d6822a89f3080c27c44418b5a110210fc61b043d11de28584768adf158c57c453981fa32421b8c3a706e10bd617a85708a4f186c2fe430f82e60c3a143c60f050d0f762d383dc837f46a40df45198f0a1ffa23bc02f08ed0036131811d0bd20032272c0f311363e22243c3a120c511962c38a50873f1dfc7ad4365954e1d3c0dd42e38cf21ebc3da87230d7e0b8c1b2887283873a0c0e1420f8ce2395406fcebf1fb502a60548a7c80bf037c02f820f14d631f4002865713b902a639c87770ec5017e13180df14a2017c1078a6b18fa) (q (ReplayFast.packedGroup 6 0x362c58a81fd0c7d025e35391eb130a0cec0ad8051047208c416b86370be901463538f4d07f20fec04b86711b6a09b43538005002614241fc8319224214dc09a805118ae2acc050c0d30169013e2ca804e80d718541a1856506d5016e7d7830080a3345c8ac404b806200ae30785b5059609ca009c04b056a19c4284802900260144025802b05060ef4055824f08220adc2fa8fff1cd500ae025827d009600ac14f82b50a0100ae015861b002619c48e5862b0682194c3fc402b8a12004c33890cb00963c8c02d8051086e14dc08e806b19ea3c9405c84ff05823bbc01587da80d714240098671219600a4085886314bd016e009805b1b4a142433885e310b5016e7048da509b619c47b9404b80b633bc025405b80b6012c0288e2d1bfa423202dc04b0ad605a4284861b19de14cc216805a809701ac02580510026142433890cb01421a2c30d86150a6e17e421b8055014a0cec24383cb0071029602585090a6e004c03586712196014421b80551bfa0c8c0558029014a079c0f281ff2176053c2a740a58482075410c83c5176d028603580130a1219c4865804b00a202ac0148e3f01420bfc17d80f10176029490785368177004c1de85d90a1219c462c901101920ae428040a583aa416409c40a19c7e01ac00983bd0bb214243388cfb005202ec8e580a105da4a9a050c04b015600a418080550142029485081d5162102ee0b68cc7072d01ae009804b00a202ac01485f50c2a0cfc17d85090ce20ef48848b330b6d016633883110779012e05d80590c3618540288509002619c486584fd0efa01ac1de868b015601dc4fe8ff9009617543f181610572056c01c88f91ece075410c818c8097012c03e9185067a00e205dc05100b202ac30a85f4814740dc12d85e30b6d01ae284801300a2016430d83bd0ce240dc3be85310d16178202cc051002600a42848671077a01ac02c825b08cd016603580590146004c1de802900a216dc28486711e4d028e02c8013077a01ac02880ab0b62113c73385f480b3016400983970ce248d434a868e80d7004c1de80590ce2104491a868f00d61a541cb406b802601641de8411246a00c401480051fee0a7471f92a701363ae202dce3f00261424297854d0a96101466285090ce20ef405d88f9021d016671f805100261424338816d00d601647c184371056442451c800500b501ae0b7816d00a2004c01485090ce2028c29881470a8601ac91692a10af2033420a917322120bfa051c0290146007406740a382da0b02028c0130c320ef42d480a304fe38fc07d816d12ce050c02882b90661050e13f86191c7e03ec0b6837918b104e68508b1081f7004c13f80a300521424338885f055a0ae41cb828d07aa3df2051c013077a16ac30c80290a1209fc05184310a6e033e02892a68147004c28484c7077a16a430c827f1c7e259c280814301ee00a4155861904fe028a055c3a9088d016e087814c8027199c02d91af0026016c3e1401380b6142429b80cf0156004a067c05b19dd02ae01480fb06a20d5c1ac805b019e02aa009c35106ae0d6402d80fb0026199c2848671029a3fc489585450a820dbc4c285f4819f186c69b80cf244a3164415814d081a35da055c0ab0dd6297a07dc05b06b20d5c33380290a1204e407d838307020ae415a91e502b6057c30a85370bea179469182f900a220ac680858b1111057e284838106ae199c014867105f63df469185e50c5a17d209ccda500b6004c1ac835706a2199c01485090c3634dc0678c5910560534680903b08e2071207dcda500b60d641ab83510cce00a4284867101f6185419f8139230a028c8c28bc1122e340473585bd09c904e619f861519fa0bf415b8f7d0b7a39aa07dc05b06ae199c014850909fa17d414f85e51a4604e407d853706ae00a433385f5053e17946918da500b6004c1ac83510a123fc40a6912b03c60dec0e284d92466469c48382f881f7369402d835906a200a400c801f04fa153c15d87e300ba051c16e80fa8273016c27e8da5230a39aa07dc1d51579016e1ac805b06ae32bc377806b8052297a02dc01306ae00a4067805900b60154055856903ce075453c401386ae00a40098019015615ac07d805b00aa01ac3458d3d23360be46a283e9217503ee00980ab0ad215ac07d80510dc503ee00980ab0ad60064284867101f6015c0a3824115ea393c01c40fb802606fc05540cf8a12186c052901100ae4a9a055c509243d004e009919b06ae451c055908d09e6033c01490e118d6408c85d82b505f1033e00980ab019e18541ab9147211a31ac01485090ce203ec1ac83570cce1a6434e8639200e0dba07dc357228e02ac067908d0482185400990e70a0631ac1ac882b0cce00a428482052046379c2c580770906458407d84050a8214c207dc37b1229033e00991cc8157451c51f402b811e022419d83a102b61234131886f0e6e2052009c68b002632541a083f101f5004e34586711e5a0d5c015908d02721a2c01482410156004c0ee815f019e05bc10190e10ae60e52009c3570056423412081390d1600a42848b37081e082c27c801302bf091485d80bf0d8502ae1ab802b211a090434580290a1219c405541398d160d641ab80290a1219c41f780fb1056423415a824101574a9c36880ab047a103c10540fb9a32414a014c00502be199c1ab83590052) (ReplayFast.packedGroup 6 0x28404b807b0bde426444540c98e4602840518081010a200c43682e5110e3b4445040b5816a122406480b984c602e2064c09700f620fa05cc733000a0d7c40740b58ece02e441a40a181421ebc3b380b5019221c4043808110ce107c24b40c9912e025c05183db05a602d400289e10ea6201c06787f109ce0322067c097016a028c77d82630ba6448c37840c9802621f205ac89d01421ebc3b387230e0a028c0408085016a0b94403889703a241843f8804110e102d62f788aa8147028441380a3016a211c41f809700de41ac42140b9810e020485140838e0a020c04080b881871fdc3918081010a10d205ac5ef108d028e4138097014601bc05a826d107d02e60e987ea816f020404282e6816b210c04b806f016a200c3d78767016e1fec8308800816f19bc24740b58f5e02d4391808501020b9c131809700de1d9c03d886d20c2224205ac7af0e46021404082e704c6025c037883f0c1a025c3d785a709aa173420c88350047498c01140a3904e01fc51f40a18cf2025e425866d000a1a8c0c2868e80d701a4015806b0022025c55589b6812f196c035c01100f2266c01580688097143c285850d00960c64415406980f201a45288aa50b2e01da034c07705ee196c03c8a4080b30684164809b0b220e8a019c1a124b200ca008c753002100b631f8ab70b35004600289db000a19dc4f0867d0f5e004484c802d13ce444403b402d80be19dc33e87b50d7e00144f090990f6e1e2401689e30312407c2c185910b1e166c2708337035d00b63f48ef2802319e4002806f02c2187c02f87530022278c3da86bf13c218fc2709017001210644ed8f3d13ad00460378753000a114a005c5f30d56002c0b980a12169002e1a483db0c7605cc2f985ef0bd6002c841802d00d60ddc008874b00b20ce42b881791d3e33941c4838d17aa0afc1f18e9304a20b3a02cc74b06921aac71e91fb18b20dd47658058802301ac0b985f30016420c04b80c30a1200b429b85ef0bd600b4050923b0dce2bd400985091e563c2c27c823f204603f4008861320222cdc259837f023201a434f401186ea21040ea8abd0022263204bc1730be6002c841802d0d2605cc46c406b82e617cc0059083005a17ac2f783490d56028403581790ae21b8c8fd8e3d1c5a0dd44ad406b8e9617ac2f78096805b17ac2f786ab005a1d2c03590f7016d028633885710ffe2ffa035c3490d561ae40a8895b198e47ec035839a805b0284016874a814319c40a88339237500b62f780a106fe18541cd802d04aa094c1de90de8143080c3b78349057e0e1c2f585ef07b6191c7ff80a102a2071c19c85711aa6398474f8f311da5028614d80a10a1219ac2058530814314bc295866b014639aa04bc20d0541002e84181730be603d40ce800b0a321b8c600405b8bd610f2028c4050ef9013e22d8076809b07042d7402b802619c4028860f014a01347a68167009e00ac088805b0abe06f405382ed07ba392c3a3827280b700ac0268f4d00a2183c0b387db0ce2004c05280050a12051c09a8461056233d416582fe805701347a680510c1e059c3ed8671002602940028509099604a402d8135056233d40a5802a80b73d340028096809f01347a680510c1e059c3ed8671002602940028509009e016c2658129009620ac09a80979bd61f4c45287e52342083c350405b80a2183c02681671e9a19c400980a5000a142402d80970a6d016e0a3813508c2016c1584097809e01347a680510c1e059c3ed86710026029400281bd07ba44841de811706b609dc1658fe8809f01347a680510c1e059c3ed867100260294284909923c61bdc0538f23040e321c415852f03ca045c0da866a809b19c40098051014a025c0278eeb017218bc9058dc91056043462c80510172482c04b8013014219c405280b5009e3bac2d6862f1b9220ac31181170252033c002860f20a204340648f0d0c4e15048d082350aa6090418a84a3060206b4131804d19ee233432b88bc819f183c72582c90c5e414485e91e5054e370c38e8eb8819320ac338856b019e04da05cc051009e3bac3388013014a142470580b919de3f0c06f8eb28173382c028804f1dd6025c0098671152a0294050860f000a3f741de8dfb017220ac0898c5915a61a3c8f285930d2217fc23f842b0be902e633880510a12037c62c404f802601443388a950142001428480b90192382c06f8fdd077a0d6c01380510c1e0ef45698113009e479206fcf230b6a0a1a064c0b9012e02d4338801300a20294050860f0c5e392c77190510b5a3724175882b0c4631bc064856b019f48941358c5e81930c5412080f7017733dc10b40b980a202843388a951fba025c002850919de37ec29b40978142014400280130a1219c400e801900360d6c33580972022489428a83a6812f02840288013000a007400d835b2416382c04b8a62816b19c46258050814b001406f405180a2028635190e710be4402028c01314f20b4c35390e700a244b40098a7905a61a9c873805103aa09fc0098a790c6a2c3204bc27d03a901460098a7905a61a9c8738f4d0326025c0098a7905a61a9c8f5898521ce3d340c9816705e602848958050814318d47a686ff0cfa1edc3c4807705a6085411c82310142224c405886e814318d437f867d0f6a1afc03b82d30d4e19c416b861f0c6e0a84050884f0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x10410d802c808300240348a5d18fa017c011867d0f6a1afc01f8041144a2bc403b87d5137d0106011800900de182c2d380410b9a011620c8044808300fc002806f04c63e6c03e402d801201a452e4023801201a4037803f0d4a189455386990422160c2f790dd035e138433c87b70f1206d4020400981ea002435286250d32160c55383c30cf21ee43a687b70f1200fc0118a51144a0f7c19381af09c2257c2cd4023a4c603d400480230d4a189434c85830cf21edc3c4802d09c201062cd805e805b0cfc0d74023801203d42f7800511be031a004c0f50cf21ebc004860d005a01042d3809d023e173420c8022823f002407a802d008200142d3860d04c60eb4082c4750189027652b803f144a294433c87b50d7e26743ea8a32805b002433c87b50d7e0014016816d14ae0614529402d81ea0024002802c80671834318837c805b183402f8557008a106436e809d018d002600281610012098c02f8557005a195c4eb402d82c20014004826300be155c07a911700b2098c33c87b70f121ed435f8005005a195c4f1402d89da091c77390171f1600b42c182150c3e0c9c1ea83d71b5243c412882ef006645b202ccf9b13bd00260b080f500f600fc002805f0aae06843078e3f020a016419381c500123be452341059486445c52e40098aae19e43dc874d0f6e1e243da86bf038a292c51189d71062291c3208223020a0f94378826504d2002420d8643097e0c4c0f7811f029d071633c87b50d7e3e2c88b8a708343017c33c87b50d7e06840d3ca47030f29c40c38f8a834319e43d7878f002244f44cd4187934629c41948a2a82c303d433c87b50d7e1ebc399800514a2293c41b8a5713b229041af8f8b04c60c9c03d816d00b33fa402c870e81eb03d4078c21b01e103d607880f502c105e62ad817882c329bc0b086790f6a1afc0c28a7682c329bc0048a550846292207ac0f507ae14742c88a5e81eb03c40028bc10c2a18b407a818701820cfc7b540f581e200145e0862d1ef20cfc30a8c4f1ed503c607889a5002229ba078c03f078e19e2063c0c513b60f8452e407d80fa278a062cf9b13b501f64f482e3132501be01f82d280733d2c03e85ed0a8217cc27e83bb0c0619b400586a7018a031c19d906307a21a5c166853b204600e415b806e818f002c2f685f3077617c433686a7221e1874063837f23a1031e05f80d31f25031690d81610586031431c407d8f7e1bcc1f38f87224e43bc2f6800b0be604cc26e806f00fa3d2c0d3821680fb1efc37983e71f0e449c87785ed00161a9c0b985f30266031c06084dd00de461415b807d003a006c00f8d3d0a9e02f616f89a480df17c403b866d0d4e00143f18e2d1be20a3c4ad400b801617b400586a70c5e00fc5008a628017002c1dd803f07ce1a9c8328a62801701bc0788005017a002a078c0bd00de1a9c2f98f4b00ee13f42b48417086603c43f180f502560e7a078cf4b000a03c42a0844f224e3afa05ec6a70f4208ec01f839f1f9a298a052ca7304ce2792037ceb100de08cc11d82d680df17c435885ef0b4e182c337803f0d4e0a5403780bf017a0d1c07a823901de03f41e284bb014a12440e289b50fc60eb455e81a11b99071633780050b96166415f8e571a8101be758839e807f01bc353885f007d06b60028687195900fe037842f038a06b4037807b007e19bc002860b0b4e0eb492e86b103510746081814a838b06b452f41c181a212620dfc60b0a5901be0d681bf00de29720dfc6790f6a1afc0b0861f079e06b435383a1147e1d2c1fa83270c8222320dec75d0d01002e2fa800b042d06b62c581ac83671a9c34d834d156506b635381b3037a220c2fb8005224e01bc0d686a7239a345433c87af0eea085c4ef876314a506f68669141109d01fe03f81b5a4ee017a0d9c1ad224e01bc53741ad8d4e368c50086ef085e01ec0d0c66f000a06a426c848122d63644305862f10d209e43438d868327196432483348323149426a41859df61b5400440ad815a01ea0bcc56114a105be1b88d2082db294c26b89d882d319bc1a9416383b20caa0afc65f0cde3a42014c0290dc1039e01480e682b700a47c7414f80523dda0a5c02902c5000e0148002828700a48bc413980520fb209bc0290db504660148f32822f00a43d5410f9d76172c72f410d802615c207dc7e913e503de112852881e31a8c33683c081bf17c450340cf8be22492064c0c30be22c3a061c0b5149e02e603b84210826017a05bc077084216ea051c569014502d62b48f7f0752028e2f681908143249468f8aec812f2bb47a4897c810f3e6c505407389de01ca042c07b074a215c26a40838d120fe47f640818bb617d203fc65713bd01e61108a5080972e3c596817f16ed00a604b8655000a012c01487230146020404287f505ca20743fa8097002217bc40b404b8056020a014c0830e46028404b8081010a00a43fb8227107e169c06184d48053012c04180a123b2098c014883f085626d2014c0830096028404b802900f1012e399835f010620cc05a87f7012e1d9c050807f010e020413181d50096429c3de8096816b1c8c05080970102021411380b7107e098c2d384d4810720d405a80c9017220cc41c80a1010e020423a8005101e020c053903523c5032606480c3019d0326064809700221fda067c7f70102028c391808505ca) (ReplayFast.packedGroup 6 0x18c01781fb18622d5c0728c2880c700ec31d810517da2cfc0728bea805f1a34082803b0bd60564126843d0d12197406e80b307fa007c017807700c603ac5a78b57169a035c24580fd00eb0c1c03a8b3a81fb12f408f40eb8ce219cc22f8c31184a130c0738bdb000605cc0bb815317150376082803b0d121a3432e8159049a02cc00f802f1f02302c5a38be7182612f40fd80dd00062f5c1568bf481bb19c4339817302ee054c5c240d7820a3a340758b3e807701dc58f803b164a03f406b866f0ce2117c22c80dd17ae2f642198e631fea3e042448b67177a2f84185863d0d75037622c845f01ba0ad45fa86711fea2fda06ec0fd060e118c22f80d700760414337866d0ce20afc2fa80dd01322f145e784051cc63e042a0854518362d945e98bd117262dec25f81fb239103762e7830708b2118c22f81051d1a0a5c38b87191ef63da436986c51f6603744578c0f0bb6151460a8541173212fc0a18c1281bb05cc33786710ce610cc2e09079091203740938b8716e230740bb843b1736305c2a183850972308409c8c04824f05cc33886730cde41e47318b5d16e615140bb8b5e81fb041459040e7855a2fea06bc2ad164502667508bca810703d403b40818bf6026201dc1370076160c3448699024e0414337866d0ce219842fa808105ea24b201dc03b16521a5c2a08b230cda0ab40af403b80762c7a03ac2ad1681018633686711e3d00ee09d81371d12173c093813d00c2039c336867109fa15c4187848903560ab4097803b0a0a3c44041403b8076041406b80f300ea1b1436386ed1ef61b4c07e8be51cfe2e5207ec29701ba2d9a073c0fd1fb21414041c4cf0499018633686711e2e0474082866300c2177c1788397025e020a030c10500ee00540b981a5125a018422a8bf680c304140308be9029e3022030c10500c22f945d68bf3172a1324189811680c3018471586c5029e300c5d88c150992039a0a7c66f0ce219cc21985c1095205540e38e2b0d8e1b4c01d8fc716da410c5b0413f820a2fa46028bb31c2a2dc209ec1370cda19c42b881371d12049c082819b125a1a2434d413b826e3a2409381050cde19c45df8bc3061201dc09d8bc708aa2f14219849b09522f245b284c1027a2e4c00a8173032e360c0f78ba8827b04145df83090cde19cc0fc91c91b0643945bd413b820a2efc071866d0ce2177c5de8545172608b40b98570826f321459340d9820a038c06c8b68823f0a4c09b4047823e2d1c0238b38825f05cc08281a503362cb45bf8b7d17060c345bb4127856a2c8a040c66f0cda020208fc03d00762f1208ac423087d041615c8b22818b031403b40f597f6031622c8bf6815b03ec02f400d9f360034378407d866604fa03dc13d06cd01661e4842b050a09d490a924e808344bc8c986ac806700cc33c87af0e6600240028040808b027c7cd893e8067002402280050066016404f807d0cf1016604f89de806700240228005006607541318058806700cc03d409d800a0312019c62d154e407c0dd83d7067e00cc19b407b8cea011403d85f4808b002401f80050cde169c758860b0bde011433c87af0eea026c04e80ad01ea173420c85210a3e05bc40940f5800a00fc00485ef015a169c131827504fe04143cd40ad83aa098c13f8f9b13c6274c171898e813b0024056826303aa169c30585cd084e01147588521013617bc337809d04e2070c415831d0e3a0b240e080d507ae05ac1568114815b00147cd89d8808b31f4004803f000a17bc0228a51144a19ec3db878913b244d44a989490dea28ca022c0450b4e182c04d8009007e001433a85ef02d23ac4337807b136a06fc3f78db9056a01dc1d681a9087a20ac50b87e3035a208c2b8409b850a02b204bc21d20da0ecc3b0407b8bd2002403b807b0cf21edc3c480970d66262401f8005001205e433a846509ce289410e84730b461a9404d409780f601dc0bc803f012e294451280f5023e11cc3528b00823f00242f5897a812f19e42ce87ae80f701dc03d86790f5e025c8af86790f721d343db87890c5e3b8c0bc8009007e2944512825701ea295c3168365025e25aa07ac03f144a294433c87b70f1205e400484ef0b4608744a440978cf21ee43a687b70f1201dc0bc8009007e19d4002811f012e017c8bf893f01ea27aa08fc03f02f2002433a800514a228944bb821d01eb04bc2d1809b89de2c7204bc00900ee05e488c8127129d01fe316836480f701fc004809f00ee05e403d407f800a00fc004809f00ee05e402f917f13fe27ac83683b31b1101f63d7873322b501ee33e87af0e660d7c13181d51686025a02ccefb00b101a67cd89e0808327848be8360805b02340479024804718340f985fb02750026016800900d2010403d803f004601f433d87b500be291c35f818680fb00240348041036900b60048069008206d4004806f0c1e00b407a914100d200fc00280410cf61ebc399807d023e053c319807f04c60bfc04d8da680ff01a403f414f8c1e3154350860119ba19941c78cbb21b9047e3078c550bf60b2416586a105320f6410482031f7901f6037860f228200fc002857d0af206dc332905d0bfe07cc4ef865700fa0d8207ac58b005901f6131811d063501ee004802d213201ba020c02d001201bc84c8009005a086c037860b1d62169c03d83ad08fa493c2c58c54805b)) (q (ReplayFast.packedGroup 6 0x2492006c5f30013000c01b8a63001a00242f78985007600f451a8b0c807b000c35a800c8077298c01b800d00122614002803d007626ac3a989e88077298c01b800d001226142f78005007601dc53186790f5e1e3c7ad87b90e9a014c01b800d001226143a987fd132e272c03f89ba80a7000c0068a63007a0ddc54a82d28097000c05390b500fa341c03d810d000a2f04138849c801b297c531800d000a012c01d803700a6298a025ca6300961d4c01b899f00a700ac004404b94ba0036002803d14c6012c00689e88097298c01b821b000a0024042826300960b8c7cd8992809700dc531808504c6021a01ec03f14c500de01e85f3006d011e0618a90806f017c5318045008e00dc4a58a5d09ce00445278013133d011e2f7803c808b00144ed4037806e00bc04f8a1e807b298401b8a2700be252c10e803d00ee010453185f114b900f6061821d00ee13bc01e8a62808313bc01ec561210d003600680328077264c0088a06806f00fc5318225018600c406780c3000a037c0618077006e17c402085f3161d00de2f8897c8063030c2f88b06805f0ddc04f802f12b200c451280051e9227aa018c6790f5e1ccc018800513d500c6378912f023a3f0c47b402f8cea00bc2e78033055200cc01581d504c60ddc0028031008a0754131800506ee027c33c8f9b0f5e26544fb89e30e460ca4174403183aa00141d7872704c600bc2e78377013e0b4c30486a50c4a0ad47e9807706ea40bc7cd82b7127e26544fb80930b3d00be1bb809f005e29b41bb82d31f36098c0ea809f16862972017c377000a027c49f8a0f05a6017c4af8096805303e47884015860e1aea001cb23057a000a007c0f91f09000e64280031682000c5a980150ce219b401b8b4900ee003c5a38451169e150c598803b0c922d642648105167e0c2c2b8817300c2069459a81d11659003e0018b53002a003c2a18b30801f19bc338843300062d4c01b8b4900ce041459f803b0d121a3400784a900aa10ec32e8b4f0872035c742807516722d3425c8105167e005401d863b005e00c459e8f710d2e1cc40148b44806300c401d831f0c4a0b42017c015007618ec082868d05b21c7417d811903d20a42007c0030cde19c42198489020a2cfc01d863b1656003c5ac830b0d763a1459c400f965619bc33884330912041459f803b0c761a3432484b3080e1d740de8b390d760c1c1828b3b01022cf2001c015020a19bc3388003001e00dc5f88c0f0866398c202854709122dcc60d875d17422e3c0178bce806f150400a400f80060054082800f0a822fc2007c0030076016c00a800300ee117c023803b006e15042a38ba10c9230d41858489007a18ec3388673184e100400783db00a63314197817302ee1b940254053807618ec2e78444801f0054001807708be011c01d80370a82192461a8c27098a100420c868d096a038c2a38ba1061600f45ff82b5055a2f3c5ee811704962ee4007832b03b22e9a023c0150a8230b201bc07708be00542c1866f0cda19c4023400380ee00542c1866f0cda19c4001803708be011e3858f3b039100de03b866f0ce210cc041801500760414336806317ce302429c8649176215c460a854302e60c2c2648b9902962fd408181a51709000e03b8015007618ec08284890006020c01b845f08aa30645f486491846150c1858b9b008e2f1c35d8b71093e305c5fb84c500c2045c5d9404788aa0ad45fb403780ee020c338801500760414336806317ce302407186490ae230542a18173061613245cc8d6f17462e640828be70076192460a830b02e6122400a863b006e011c5e2832f022e1aec1ed8bb102c62dba01bc10517ce00ec3248c15061605cc07180150c7619c4339803716de014c04882d9014e0cb4250872f170a1b24036409180a63e7c8bb81db0fbd00de244866f0d121a34339809102ba12d416c85770af609ba001c489020a19bc33686710ce600dc60e8be9000612a42b88b7102e6057416c82e11dfa2f1a001c10517d2038c338866f0d1a092400a803b0d1219b432e8c190ae2150c0b98b9b013212cc60b84b9018a2f641168003180a07b478e80ef176503161568bf6813319c460c803b020a1a24346865d00ee005433784070876031460d875d16e23c845c380991766040478e81cf027d00de338866f0d1a092403b845901ba005433685710a8600dc5cf807708b2041401d86890d1a197400a81051d1a05cc0738bdb045a1a5c60340378952036424d803b09f60054268866d0ce219bc34682490b8201dc22c80dd0ae205cc2a186890ce619240d98d7f14023ae419081830606318c072832b02aa130401b864b02b61b146de81eb0ea24412072c10517d630ac5ce8ba5061613246b740dd985a00ec3248c35002a1344344866d0ce200cc0d981930d3641bc2f58bdd0ba229d2041ce6f0235005601d80150c923992017c2e1025900560418b41190a020c5a9802f1662066c00a4083805e321401d81050d121a3432e866d0ce2198406e808301d601dc22f80e51f0215c42a440eb802a30b2041c10500761a24346865d005e037464280eb185a15140cd808281d701dc082803b0d121a3432e802f01ba3214330845f01ca3e042a4819b01e90396607854500c503765cf824d00ee3e0422f8b9880c730246058459168d00be01d85eb02b218ec126843d01ba) (q (ReplayFast.packedGroup 6 0x3c6047801301e20e7407a824101222eac04d803e81eb012c89340f1811e04c46778da5080a05040068f53002103be9058010811f27c404740998132124a047c013007e001403985090a6e106439680008113021427e8d5081030224047848d010101ae0358010812700fc04980428187030c20140eb98b601dc6cb402f805e085a073cd511d3a0b8472f40e59bca05d471c40e38192025a03bc45500ed037e22f807681bb13bc03b40d98aaa01da004c57f0011035e2c08008819f11d400440cd88f60022064c5110011031e04e8132818b169c0df40c38b720ed205fd2851ea2374204ec5f3013a0022053ce370d0a391a052c58f0011020e041844e813f020c8c0409d91be0042000c00114e500b6000802c81370004052409180020862046c00109a5021600083c48103000443a407b8002208203ac001145d01ce00089e480db00044e74069800226ca023c0011019010e0008a4c807f00044d44033800229ea013c00114b1005e0008954802b156408a4011800229e2006c84d0003009c2f780010066003401385eb07d50006019800100d2075403b80270c26029c01f80050022138c37f84ab0482010c71d85eb008e10b400a8c9300da067c7858ec10182005a036c0331d2e009a00ac00100d2388409080270c76029c35b90f9055e34bc717801517a9011e0138033000201a40ea803f048217ac00284e300ee184c05386750dc634cc0488f350a69010e000803300d2075400284e3004e184c02180470bd634ca023c001004e010c01f8241002212ac03b82bd008e0632021c001007e0904019806903aa0034013806d011e126c22e82bd05720404021406d804e17ac019800100d20754216803f0482004425586ff00ee009c309800d014e0af40238081236202fc060825f076e10240368df5001101a601385ef014e00cc0028ff30011009e019800d0002009c2f48e0b0011009e0348011004e42645374069814e030a013c00103aa098c0538033000a017c03a809d228e0ec40344001800200440138a6e8097162c004402780660214039803301361094000800d007e19d40138d190892012c2fa402780660034039809b085a009c04f807a804f01cc30680010cf21ed435f803f002202340138855100a18ac66e84e11de61924451409b80e600cc006802b18b214240a381350136183469b807a813700cc33c87af0e66316408e83610d6501ee03d82a4810b142c004400180e600cc00280850c2e10ac7e2826304ea0a142f780010aa60474011836313c101ce019800d018a01cc10d80851d62169c305809b04ea3bd401883ad192a11f400440758cf21ed435f803f0022069a039c0c500661424015867500e6030c2c580750be90316078801114dd030e00280c6814f00cc00680130065021604291290321028e84b8008802300cc0158010800334dc00040a188da002204fc1b90011026623480978af2002204ac0cd0011004600880050cf21ebc3c787330066263c004850b0b761de41b04091896e1adc3f1403d807a171a043c1290011008635383b900420db444183d307a207cc8ea4003800648fa041c003216d0206001864680ff000c61f407d800643aa03dc003095d01d6001821280e7000c518406f8006325a036c003247501ae0018fe280cf000c424406380063922030c0031ded016e0018c8880a7000c44240518006096a023c0031ffd01060018f2c806f000c3474031800619aa017c1231292049449d402d9b32017a006c037005a001400680770ace17f2016c031005a13f40178263000a195c05682b517f900c601b8031005e0014006806f0006138c2158d430b4e0a1413a924f18de000201bc02f001a172c67740319e9a00fc001800d00de169c018802f005a001433a8077062a13f42e58c591bae04d415b87e30aea3924129835a80630034016806f004710ac6a1839300b2059404a82b3237e008a017c06f001a169c26a8032805b17bc006c06b007e28ac50d800d007e00bc0198077005a00ac7a689cd13a21614020402d930a268a006c03f005e00cc7a68217007e19d437f867b0f6e1e2418a82d9006600bc1698077006e0034016909509be3f9c7f28f6f0a8e147475a834f18f500b616c802d0a8606242fa400d862a00c4006403780060b6451887b50d7e00dc56d8c67162900de3dc874d0f6e1e242b7878d15c500c60018509005a18340188fdb092215442c1888100bd00c60018509005a18343338031246a10f442440318a1242642c185950a821bdc30690d10fa601dc297805f03ee16843f1402d800618342848260801b000c28490950a62137c220854b026a1014028802d0cd633141cc825904ba08aa004c0090be200dc006804700110036029848900123d2c2a980770ad200c4274800d09fa016c2dc841f0866317202dc0091e9615a4029807700b610742f88aec80b700340048f4b0ad2014c24483bb00b500c6018800880b717c42198053091201dc27e8ebb09d213ac5854053948600246db8a5e808b1aa47ea403d885210c464a4037808a00dc89280088077158c03b40378012030c01b80a300ee00ec52889230aba02a201dc009018600f401d8924807b00243518d1f0be2294a01bc03b160e00243518037139200ac1d580a0807717c4004403780121a8c1d48f130aa617c400680c9065201dc58380730756) (ReplayFast.packedGroup 6 0x1aa41fb83fb062e082406a80c90142025a011c225000100862a086c11cd5005e5638001001213dc7a54013800a0104009860d13c1004e0008005002617cc05640138082000401083bb0bda17c47a580230a8603dc11286a900260d1c01683f7041a449c8878017073e05c47f38f43004900b60008013064e17cc2f88f4b000a017c0048553042a168c3c187870f1e1afc3218a11016e280a009c021004600041dd886b040217b42f88f4b0a8614fc1128005224e00e400981711b6215ea010c0010776008c0ac80f71e96017c2a9807105760084435821503150086000800501ee0eec1578bd51e96089415b82bb230a17c402f855300120f6c278802d1aa23a740738e5f132226540108f62805b000411291850059008e000802301ee3d2c35483bb006244ac1fd82bb002e009a018c0010776008c0e3822507b600cc8c282b7055e0aec5ea80311aa2397c7b18e9c806700041dd85ed0be2001407b82251e9600c46a090c300ce14f42a0843d012d00c600083bb0d52008c87b85f31f0e0b342824027800243b434292208047000407b83bb00020894002800902a23d2c2a9802319ee461415d886b004e00b639580f90be6145a013c00101ca0d52011c001044a001400481511e96008c6a084f71305008e00082250d520d7435e869c80430b6c05f40178b1a000200ac00109621f9c7c9401380021aa4011895a80230014120818f02a235d2006ca2500f208ba005c5ed0003004c000807500be02740198031007e010c276832900922fbc15c8bfc8003017c018803f000a003402180110d4e002c51f80370042182c14a800101360054013400b813a00cc021805f09da00c401f8011000a002c05780b10e4e026c5e6400b8062005c049801100161a9c0068b63005a0b5414a40318022001402785a70bd236e40268f0b001203240258f39103e00c453f835a809f0004021804f004f0024013404f80be027401984ed227a108c3ca80c900961dac04c404d819a0382023c04f1c8900ae0758d948027012c0518010801300ac00280130a120024291825304aa0ef2009c0b5013a004c02f80dd006500f606e805e8027001401e8053013a004c677849b094e015a009c09d009a011c01e8013016a0c542df8091175d015e3fc9225016a3f0c00890b10c0a09741de404d80a6011c01e804d18b21e648df8157010d013601e8053093614240258096808f014c0238167016a0132023c0b500a6013428480530dee3d3401e80470e5607da023c0131e9a02d418a8009007a00ac04e8295000246fc2df80471c4232940bd81811fca35f2029c03d0093027427e403d800a00f405a800900563f0c08e8cef083203f4000403d816a00f402486a700d501363068010809302d40028013062a397c05a8009000200ac023c03f04ce01ca01ec005008e04740048323016a004c28485371c5a0d6c077803c808f002405a802b000203f400480b501ea000201ec09d0be9002605a8009113e17bc04284fd0026142429b90951f86172c2e18295007a0c540158025230a3f5c15d80e71c7201b41108068807b02d40048fc3052a142429b85c90b8610c484a889f0bde021427e8013007a00ac43c804902220094341804c807b002428485370b9200f402383ef006d011e0048fc3016a004c01e889f0bde13f404282bd052a42540268111008d00f605a80091f860a5428485370b86172c84a889f0bde021427e8013004a46147eb82bb1c7212ec073808c804b366c6a08ce300de06040898cb2801317bc004803d004a3cdc2e283bc804b00946a1803d00ae004c0a4885700b23afc0294025816a01ec04284fd0a1214c40128135029200f400980890102171415b924f00ce3afc0314089856a00f203dc5cb0079009601e85cb007a002479b80b5002613f40428095004a3fdc008920b03ea031415a80668013142401e8057026233bc2148275249e32bc0458008807b17bc05a807b085600f203dc0ab016a01ec0478089002613f404280950ad6012c6e040ab80f6023c04480b5002613f404280ab012b0c5412080911c7101ee05a8095052a0ee405a8095052a33bc2b5808f011203c46e08101033a036c2b580b5019601ea080c089016a025414a856b01e237042848cef085234b40d8823b028a443c75c40f1816a022404a8295015715ac2d283bc812b02d404a852f007902560b98025011e142490f814d0216021a047c0891e9a17bc453808f0c1626d42978167016a0a54009831509fa02146f28ecf02fe05f4671819d1c71023e05a8010811302247a69049010d022608480130222409c04a407b9532021404480171c26072c71c40478a860252011c051057d004e02385f1008e004c35880108027011c009802300ae10c401ec9b50021008e023801308623162009c0470a1201ec00980230a6614dc630803d020e0042011c04700f6004c44f8241012217bc27e8085176d004e009804724920042009c07b008e00140a685ef0026008c0084067811e3aea011c023008d004e02385ef002614240088eb10b4e041c3058f5306f2098c0338507018a103427e8085021e023e67180771d8501ee7048f4d0ad6032c0434047800a02ac047811d000203c409a81470202004400989af0c1a3d4c69b804700f61064447410180260004047811d00860a0407ec073111e00fa07ac2810085)))) (q (q (ReplayFast.packedGroup 5 0x18e405184fc804b001437280370042009201bc06700f6176c2a08056804b027403b8e6b004a00762c9801c804b002c02580a300e1007e02f84fd00da2ff4092801e801f0c1c033804d230a006c1bb87dd0e2e1b4c7e38d4d1a962b041ff8bfd001e3552008c03d0021006e04e8067004201e402685430a8a002400d800b004a05c408985c11cd613f403780a31e850096033803724fa01e200dc07900ce06640888005004a00dc8c2806903be004400d803d17f9006e8df8f090036011a011c0671cd601d4011407b8092468a03cc00b000a03240258057013e1542014c09d0052003c02b407789fa0fca009c12500250046033800500120134008406d800a13f407d8bfc808f01b40b8400d993a011c726400380060032000ca13000101d600185be80e7000c3084071818e0002036c7a1000101ae857800080d3000c0ca40679efe0002032cd6b0001018e4f6800080b31f9c00040578f7e0002029c6f30001013e0eb8000809b15b400040498d460002022c0031449010e0018aa08083000c1ec403f800627aa01dc685000100e600189b0806f19fc00040358006146a00bc01712f500ce1df80008063005c459402d800640f2013c001034617b4060844f00121b92012c109001237a2011c0010aa61a14053864f00ee38d200bc01714a100661d48000802f00140018017144a0874001801902a209040178b7880330004001863b077e03745d7824317f9005e00280030002289404e8a030d461e8446d891f06c200ec46840118006236c008400380020eec00140159582365a001c001044a000c002800902a200bc5c0401385b61c6a001c001000600e46db8015002e08dc009865111d5005e0048a54802b000400182370012001401c8b8d0472005c20c8015230a00647c940218be2000200fc87b10fd005e0018239002e3c44282801d899a038a001c0010d520fec19d800280330734735400380021aa41fd82bb000208940008019002e000c35490f7000a00242f88433005a054c085915c8033000400b800309fa1aa487b85ed07ee0fec18b81c700123d2c1ed801d0032007c01a80230be20aac219802d004a3f9c01884f5004e39ac0108bd501be02cc21e8d9300ca324c6748ce103e208a407487088063002421984fd07b6001c0618cf91c821d546f740258002002400185f108661aa41fd82ab002e13f487b85ed07ee3d2c1e68e6b1e820c9421e85451b0a181c012402d800213f47a5802d0a2633da016c4fd0012001c0618eba804b187402040038002011435490f70bda008c0048005171a0fdc1fd831700063ae40124003800236dc002800903c2000c45440258002) (ReplayFast.packedGroup 4 0x5406e802300e600b4282800c804b017c0048021007e011416d8009008a0084209803e80470124027869d0c3e160c242401f801200c200ec00f01a60344020806280030af4000401b8572000200cc2b50001005601d8000802300cc000400f80320006010800f00123c642198049013a019c0088059014a025c02b80010cd21024691807d00aa018401a80bc8023012c007800908663c6402480610022025c332800b0f3601c2008c00f001210cc02580cf001601c2007c067009a002404e801b002a04740078011004639ac10a84fd0d5e007407f850501e60b1400f8025071a02ea012c09d0036019c029804f0a8614ec2ee82a70722014431c805d06b24774152401f8036007c0358394803f006c280809d001e0044735801d0a0a03cc0118215002a0474002801f0d96077c017401f813a13f4024807e8023019c024801b0bc214f42a0803700b6014c20686cb01ad003e00a80670092027400d812b00522ff40078ee1055e151401b8395081a09ec076801f000d003e15b82bb001e0abc5ea400f80522ff40078ac117f1003e0148bfd013a004472d8e99038e003a00ac01b000a00940148bfd004e00546f482af0a01005600a8d94804f019c0028027170100960338049013a00940158c5b1b2a3b842a0803701be019402b844b17fa)) (q (ReplayFast.packedGroup 3 0x2bf4571812510b211aa006c009002a0084219800b013a000c5548c10800f0024001800b0032006c04e801500420044000891f12660b6c3968495119222ec8f180070019000e00580190036027400a800100060024000802114a602a40088216801b00240108011001d000e0048021002202e40228a5101ba113400682210006230c8f1800f886613f40618ee4801b2eec03a8c2e8017000400580d900bd002e004809d0022002c163891e801700240108a530e6a00240108a530032006c04e801114a20b1c46080dd003e478c21984fd0959000602f8009013a004446680010016003c01288990442007404189e3003a) (q (ReplayFast.packedGroup 1 0x84000800d001e011402182db0e5a018401c400f801e1cd40098009002e478c4e1400f80122bf468f8b14801b002400080070006002c04e8021001a) (ReplayFast.packedGroup 0 0xa002400380030016006400d809d0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31610 : (runProg 6 (evenMask 217) (s31610,get4 s31610 0) p31610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s31610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4227 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R Z5378 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R u61 (R Z6555 u28 28) 61),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2767 u125 125),Z7289,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),(R Z5596 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1920,Z6766,Z1920,Z1920⟩,⟨(R u116 Z3115 116),Z7607,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z386,(R Z4839 u100 100),Z386,Z386⟩,⟨(R Z1128 u94 94),(R Z5783 u53 53),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u100 100),Z6863,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3446⟩,⟨⟨Z557,(R Z5036 u112 112),Z557,Z557⟩,⟨Z1369,(R u61 (R Z6131 u28 28) 61),Z1369,Z1369⟩,⟨(R Z2347 u125 125),Z7090,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,(R (R (R Z5509 u29 29) u93 93) u100 100),Z777,Z777⟩,⟨Z1726,Z6642,Z1726,Z1726⟩,⟨(R Z2848 u53 53),(R Z7401 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z290,Z4683,Z290,Z290⟩,⟨Z969,Z5640,Z969,Z969⟩,⟨Z1956,Z6790,Z1956,Z1956⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7698,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z452,Z4866,Z452,Z452⟩,⟨(R u71 Z1172 71),(R u61 Z5911 61),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6913,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3521⟩,⟨⟨Z585,(R (R (R Z5228 u29 29) u93 93) u112 112),Z585,Z585⟩,⟨(R u84 Z1425 84),Z6218,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2479 u64 64),Z7138,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4405 u29 29) u53 53) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z807 u112 112),(R (R Z5532 u29 29) u93 93),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1771,(R Z6721 u28 28),Z1771,Z1771⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7463,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4772 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R (R (R Z5689 u53 53) u100 100) u112 112),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R Z7748 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z481,(R Z4948 u53 53),Z481,Z481⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,⟨(R u107 Z2220 107),(R Z6972 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3610⟩,⟨⟨(R Z649 u93 93),(R Z5270 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1443,(R u61 (R Z6363 u28 28) 61),Z1443,Z1443⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7192 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4482 u45 45) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R (R (R Z5563 u29 29) u45 45) u93 93),Z859,Z859⟩,⟨Z1833,Z6742,Z1833,Z1833⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4815 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5739 u53 53),Z1088,Z1088⟩,⟨Z2030,(R Z6842 u28 28),Z2030,Z2030⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩,⟨⟨(R Z518 u43 43),(R Z4991 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6042,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2259,Z7027,Z2259,Z2259⟩,Z3665⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5336 u29 29) u53 53) u93 93),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6446,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z7249 u28 28),Z2651,Z2651⟩,(R Z4024 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4243,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R (R Z5393 u45 45) u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2800 126),Z7300,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4635 u45 45) u53 53),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,(R Z5610 u112 112),Z908,Z908⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,⟨(R u126 Z3200 126),Z7614,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4846 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5819 u45 45) u53 53) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6869,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3469⟩,⟨⟨(R Z570 u28 28),(R Z5043 u53 53),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1379,(R u61 Z6143 61),Z1379,Z1379⟩,⟨(R u107 Z2438 107),Z7106,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4373 u29 29) u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z782,(R (R (R Z5514 u29 29) u93 93) u112 112),Z782,Z782⟩,⟨Z1746,Z6662,Z1746,Z1746⟩,⟨Z2855,Z7412,Z2855,Z2855⟩⟩,⟨⟨Z294,(R Z4710 u53 53),Z294,Z294⟩,⟨(R u84 Z1001 84),(R (R Z5656 u100 100) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z6798,Z1963,Z1963⟩,⟨(R u126 Z3303 126),Z7714,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z462,(R Z4883 u112 112),Z462,Z462⟩,⟨Z1197,(R u61 Z5943 61),Z1197,Z1197⟩,⟨Z2164,Z6932,Z2164,Z2164⟩,Z3534⟩,⟨⟨Z591,(R (R Z5233 u29 29) u93 93),Z591,Z591⟩,⟨(R u84 Z1429 84),Z6294,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z7152,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4414 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R (R Z5538 u29 29) u53 53) u93 93),Z811,Z811⟩,⟨(R u107 Z1802 107),Z6725,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2910 116),Z7471,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4781,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R Z5705 u100 100),Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z6822,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z7753 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z485,(R (R Z4969 u29 29) u93 93),Z485,Z485⟩,⟨(R u84 Z1226 84),Z6002,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6988,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,Z3616⟩,⟨⟨Z653,(R Z5286 u45 45),Z653,Z653⟩,⟨(R Z1574 u29 29),Z6378,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2598 116),Z7201,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4503 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R (R (R Z5569 u29 29) u93 93) u112 112),Z884,Z884⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4820 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5750,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2041,(R Z6847 u28 28),Z2041,Z2041⟩,⟨Z3415,Z7823,Z3415,Z3415⟩⟩,⟨⟨(R u107 Z529 107),(R Z4999 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1322,Z6058,Z1322,Z1322⟩,⟨(R u107 Z2271 107),Z7046,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3674⟩,⟨⟨Z705,(R Z5344 u45 45),Z705,Z705⟩,⟨Z1640,Z6506,Z1640,Z1640⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7254 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4267 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R u61 Z6615 61),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R Z7355 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,(R Z4651 u112 112),Z247,Z247⟩,⟨Z928,(R Z5626 u45 45),Z928,Z928⟩,⟨Z1937,Z6782,Z1937,Z1937⟩,⟨(R u127 Z3245 127),(R Z7647 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4853,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R Z5833 u45 45) u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6878,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3491⟩,⟨⟨Z575,Z5198,Z575,Z575⟩,⟨(R Z1390 u123 123),(R u61 Z6155 61),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 Z2443 127),Z7121,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4377 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R (R (R Z5521 u29 29) u93 93) u100 100),Z787,Z787⟩,⟨Z1758,Z6678,Z1758,Z1758⟩,⟨(R u127 Z2865 127),Z7439,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z298,(R (R Z4737 u29 29) u93 93),Z298,Z298⟩,⟨(R u84 Z1007 84),(R (R Z5665 u100 100) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1972 u110 110),Z6802,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z470,(R Z4890 u53 53),Z470,Z470⟩,⟨(R u84 Z1209 84),Z5962,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u110 110),Z6938,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3550⟩,⟨⟨Z597,Z5244,Z597,Z597⟩,⟨Z1433,Z6318,Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z7157,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4430,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5544 u29 29) u93 93) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z6731,Z1819,Z1819⟩,⟨(R u116 Z2917 116),Z7497,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4789,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,Z5714,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z6831,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3372,(R Z7760 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z489,(R (R (R Z4975 u29 29) u53 53) u93 93),Z489,Z489⟩,⟨(R u121 Z1265 121),(R u61 Z6011 61),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6996 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3642⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5300,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),Z6390,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,Z7211,Z2632,Z2632⟩,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4539 u53 53),Z141,Z141⟩,⟨(R u84 Z891 84),(R (R Z5574 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,Z6752,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7584,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4828,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5765 u45 45),Z1114,Z1114⟩,⟨Z2048,Z6851,Z2048,Z2048⟩,Z3425⟩,⟨⟨Z540,(R Z5008 u53 53),Z540,Z540⟩,⟨Z1338,Z6074,Z1338,Z1338⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z7058 u28 28),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R (R Z5356 u100 100) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,Z6518,Z1652,Z1652⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7268,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4107 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4299 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,(R (R (R Z5424 u29 29) u93 93) u112 112),Z770,Z770⟩,⟨Z1712,Z6634,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z7378,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,(R Z4662 u112 112),Z270,Z270⟩,⟨(R Z942 u20 20),(R (R Z5634 u53 53) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6786,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7689 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4861 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5850 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6896,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3501⟩,⟨⟨Z581,(R (R (R Z5223 u29 29) u93 93) u100 100),Z581,Z581⟩,⟨Z1421,Z6202,Z1421,Z1421⟩,⟨Z2463,(R Z7131 u28 28),Z2463,Z2463⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4391 u29 29) u45 45) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z798,(R (R (R Z5526 u29 29) u93 93) u100 100),Z798,Z798⟩,⟨(R Z1762 u100 100),Z6714,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2874,(R Z7448 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z318 71),(R Z4747 u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5683 u45 45) u53 53) u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3327,(R Z7742 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z477,Z4935,Z477,Z477⟩,⟨Z1217,Z5974,Z1217,Z1217⟩,⟨(R Z2188 u110 110),(R Z6949 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3569⟩,⟨⟨Z632,(R Z5256 u100 100),Z632,Z632⟩,⟨(R u84 Z1437 84),Z6334,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2560,Z7175,Z2560,Z2560⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4455 u53 53),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R (R Z5549 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z6737,Z1825,Z1825⟩,⟨(R u116 Z2923 116),Z7518,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u53 53),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5729 u45 45),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨Z493,Z4985,Z493,Z493⟩,⟨(R u121 Z1277 121),Z6026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z7016,Z2255,Z2255⟩,Z3656⟩,⟨⟨Z680,(R (R Z5330 u29 29) u93 93),Z680,Z680⟩,⟨(R Z1600 u93 93),Z6422,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2643 116),Z7223,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4006⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4562 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z899,(R (R (R Z5582 u29 29) u53 53) u93 93),Z899,Z899⟩,⟨Z1909,Z6757,Z1909,Z1909⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z7592 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4834 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1123 u94 94),(R Z5772 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z6858,Z2059,Z2059⟩,Z3437⟩,⟨⟨Z550,(R Z5017 u53 53),Z550,Z550⟩,⟨Z1358,(R u61 Z6111 61),Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),Z7077,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3715⟩,⟨⟨(R u7 Z722 7),Z5370,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1656 u94 94),(R u61 (R Z6543 u28 28) 61),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2757,Z7274,Z2757,Z2757⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z5379,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z6570,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2769 u125 125),Z7293,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4622 u45 45) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z905 84),(R Z5600 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1921,(R Z6769 u28 28),Z1921,Z1921⟩,⟨Z3116,Z7608,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4842 u100 100) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R Z5784 u53 53),Z1129,Z1129⟩,⟨(R Z2080 u112 112),Z6864,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3447⟩,⟨⟨Z561,(R (R Z5038 u53 53) u112 112),Z561,Z561⟩,⟨Z1370,Z6134,Z1370,Z1370⟩,⟨Z2401,(R Z7097 u28 28),Z2401,Z2401⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4342 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,(R (R Z5510 u29 29) u93 93),Z778,Z778⟩,⟨Z1729,Z6650,Z1729,Z1729⟩,⟨(R Z2850 u63 63),Z7402,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z291,Z4684,Z291,Z291⟩,⟨(R u84 Z997 84),(R Z5647 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7707,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z453,(R (R Z4876 u45 45) u112 112),Z453,Z453⟩,⟨(R u71 Z1174 71),(R u61 (R Z5915 u28 28) 61),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z6922 u28 28),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3528⟩,⟨⟨Z587,(R (R Z5229 u29 29) u93 93),Z587,Z587⟩,⟨Z1426,Z6262,Z1426,Z1426⟩,⟨(R (R Z2480 u46 46) u64 64),Z7140,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4407 u29 29) u53 53) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z808 u112 112),(R (R (R Z5534 u29 29) u45 45) u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1787 u43 43),Z6722,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7464,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4774,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1044 u29 29),(R (R Z5690 u100 100) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1992 7),Z6817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3339,(R Z7749 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z482,Z4949,Z482,Z482⟩,⟨Z1223,(R u61 (R Z5991 u28 28) 61),Z1223,Z1223⟩,⟨(R u107 Z2222 107),(R Z6982 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3611⟩,⟨⟨(R Z650 u93 93),Z5274,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1553,Z6366,Z1553,Z1553⟩,⟨(R u116 Z2589 116),Z7195,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4486 u100 100) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R (R (R Z5564 u29 29) u45 45) u93 93),Z864,Z864⟩,⟨Z1836,Z6743,Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z7532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4816 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5740,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2031,(R Z6843 u28 28),Z2031,Z2031⟩,⟨Z3390,Z7800,Z3390,Z3390⟩⟩,⟨⟨(R Z519 u43 43),(R Z4992 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u61 Z6043 61),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2260,Z7033,Z2260,Z2260⟩,Z3668⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5337 u29 29) u93 93),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R u61 (R Z6455 u28 28) 61),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2655,(R Z7250 u28 28),Z2655,Z2655⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4246,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z5394 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2803 126),Z7306,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4639 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,(R Z5613 u53 53),Z909,Z909⟩,⟨Z1925,Z6775,Z1925,Z1925⟩,⟨(R u126 Z3201 126),Z7623,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4847 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R Z5820 u45 45) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6870,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨(R Z571 u28 28),Z5044,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1381,Z6150,Z1381,Z1381⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7111,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z783,(R (R Z5515 u29 29) u93 93),Z783,Z783⟩,⟨Z1755,Z6670,Z1755,Z1755⟩,⟨(R u127 Z2859 127),Z7416,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z295,(R Z4711 u53 53),Z295,Z295⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5660 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1966,Z6799,Z1966,Z1966⟩,⟨(R u126 Z3305 126),Z7719,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z464,(R (R Z4885 u53 53) u112 112),Z464,Z464⟩,⟨(R Z1203 u20 20),Z5954,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2166,Z6933,Z2166,Z2166⟩,Z3545⟩,⟨⟨Z593,(R Z5239 u45 45),Z593,Z593⟩,⟨Z1430,(R u61 Z6295 61),Z1430,Z1430⟩,⟨(R u121 Z2542 121),Z7153,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4415 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R (R Z5539 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),Z6726,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2911 116),Z7474,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R Z5709 u45 45),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R Z7754 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z486,(R (R (R Z4971 u29 29) u45 45) u93 93),Z486,Z486⟩,⟨(R u84 Z1227 84),(R u61 Z6003 61),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z6993 u28 28),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3618⟩,⟨⟨Z654,(R (R Z5288 u45 45) u53 53),Z654,Z654⟩,⟨Z1584,Z6382,Z1584,Z1584⟩,⟨(R u116 Z2602 116),(R Z7205 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4526 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R (R (R Z5570 u29 29) u93 93) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1893 u45 45),Z6749,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7557,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4822 u29 29) u53 53) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,(R (R Z5761 u45 45) u112 112),Z1103,Z1103⟩,⟨Z2042,Z6848,Z2042,Z2042⟩,⟨Z3418,Z7827,Z3418,Z3418⟩⟩,⟨⟨Z531,Z5002,Z531,Z531⟩,⟨Z1328,(R u61 (R Z6063 u28 28) 61),Z1328,Z1328⟩,⟨(R u107 Z2272 107),Z7048,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3677⟩,⟨⟨(R u7 Z707 7),Z5346,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,Z6510,Z1642,Z1642⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7258,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4271,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z754,(R (R (R Z5419 u29 29) u93 93) u100 100),Z754,Z754⟩,⟨(R u65 Z1703 65),Z6618,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z7357 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z267,(R Z4652 u112 112),Z267,Z267⟩,⟨Z935,(R (R Z5628 u45 45) u53 53),Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6783 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z3246 127),(R Z7648 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4855 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5839 u53 53) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6880,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3495⟩,⟨⟨Z576,(R Z5200 u45 45),Z576,Z576⟩,⟨(R Z1391 u123 123),Z6178,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7123,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4379 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z790,(R (R (R Z5522 u29 29) u93 93) u100 100),Z790,Z790⟩,⟨(R Z1759 u100 100),(R u61 Z6679 61),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u127 Z2866 127),Z7440,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4741,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5668 u53 53) u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1974 u110 110),Z6807,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3321,(R Z7736 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z472,Z4891,Z472,Z472⟩,⟨Z1212,(R u61 Z5963 61),Z1212,Z1212⟩,⟨(R Z2185 u110 110),Z6939,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3564⟩,⟨⟨(R Z621 u45 45),Z5245,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1434 84),Z6322,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2550 121),Z7163,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4442 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R Z5545 u29 29) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z6733,Z1820,Z1820⟩,⟨Z2920,(R Z7502 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z332 71),(R Z4791 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1073 u93 93),Z5715,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,(R Z7765 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z490,(R (R Z4976 u29 29) u93 93),Z490,Z490⟩,⟨(R u121 Z1270 121),Z6014,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6997 u28 28),Z2242,Z2242⟩,Z3645⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5327 u29 29) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),Z6398,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7219,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,Z3998⟩⟩,⟨⟨⟨Z159,Z4542,Z159,Z159⟩,⟨(R u84 Z892 84),(R (R Z5575 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1903,Z6753,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4830 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1115,(R Z5768 u112 112),Z1115,Z1115⟩,⟨Z2049,Z6852,Z2049,Z2049⟩,Z3427⟩,⟨⟨Z546,Z5009,Z546,Z546⟩,⟨(R Z1339 u94 94),Z6086,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2332,Z7061,Z2332,Z2332⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R Z5360 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u94 94),Z6530,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7271,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,(R (R Z5425 u29 29) u93 93),Z771,Z771⟩,⟨Z1720,(R u61 Z6635 61),Z1720,Z1720⟩,⟨(R u126 Z2818 126),Z7379,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4666 u112 112),Z287,Z287⟩,⟨(R u84 Z945 84),(R Z5635 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z6787,Z1951,Z1951⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7690 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z436,Z4862,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5857 u53 53),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R Z6907 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨Z582,(R (R Z5224 u29 29) u93 93),Z582,Z582⟩,⟨(R u84 Z1422 84),Z6206,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7132 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4392 u29 29) u45 45) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z801,(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),Z801,Z801⟩,⟨Z1763,Z6716,Z1763,Z1763⟩,⟨Z2878,(R Z7449 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),Z4748,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5684 u45 45) u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3328,(R Z7743 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z478,(R (R Z4938 u29 29) u93 93),Z478,Z478⟩,⟨(R u84 Z1219 84),Z5978,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2216 107),(R Z6961 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3570⟩,⟨⟨Z638,(R Z5260 u45 45),Z638,Z638⟩,⟨(R u84 Z1438 84),(R u61 Z6335 61),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7181,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5559 u29 29) u45 45) u93 93) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z6738 u28 28),Z1827,Z1827⟩,⟨Z2924,(R Z7523 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z336 7),Z4796,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5732 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6839 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7778,Z3384,Z3384⟩⟩,⟨⟨Z499,(R Z4987 u53 53),Z499,Z499⟩,⟨(R Z1282 u93 93),(R u61 Z6027 61),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2256,Z7017,Z2256,Z2256⟩,Z3658⟩,⟨⟨Z683,(R (R (R Z5332 u29 29) u45 45) u93 93),Z683,Z683⟩,⟨Z1606,Z6430,Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z7241,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4010⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4563 u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),(R (R Z5584 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1911,Z6759,Z1911,Z1911⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7593 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4835,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u94 94),(R Z5775 u53 53),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2072,Z6859,Z2072,Z2072⟩,Z3439⟩,⟨⟨Z551,Z5018,Z551,Z551⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6114,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7078,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3750⟩,⟨⟨(R u7 Z723 7),(R Z5374 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),(R Z6550 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2761,Z7275,Z2761,Z2761⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4232,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R (R Z5390 u45 45) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6574,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2770 u125 125),Z7294,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4623 u45 45) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z906 84),(R Z5604 u53 53),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1922,Z6771,Z1922,Z1922⟩,⟨(R u116 Z3117 116),Z7612,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6865,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3452⟩,⟨⟨Z564,(R Z5039 u112 112),Z564,Z564⟩,⟨Z1373,Z6138,Z1373,Z1373⟩,⟨(R (R Z2426 u43 43) u63 63),Z7100,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4358,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,(R (R Z5511 u29 29) u93 93),Z779,Z779⟩,⟨Z1743,Z6654,Z1743,Z1743⟩,⟨(R u127 Z2853 127),Z7403,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z292,Z4686,Z292,Z292⟩,⟨(R u84 Z999 84),(R Z5653 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,(R Z6796 u28 28),Z1960,Z1960⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7708,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z456,(R Z4877 u45 45),Z456,Z456⟩,⟨(R u71 Z1175 71),(R u61 Z5935 61),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6925,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3530⟩,⟨⟨Z588,(R (R (R Z5231 u29 29) u53 53) u93 93),Z588,Z588⟩,⟨Z1427,Z6270,Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z7145,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4408 u29 29) u53 53) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z809 u112 112),(R (R (R Z5535 u29 29) u93 93) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,⟨(R u116 Z2905 116),Z7469,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4777 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5691 u100 100) u112 112),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1993 7),Z6818,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z483,(R (R (R Z4967 u29 29) u93 93) u100 100),Z483,Z483⟩,⟨Z1224,Z5994,Z1224,Z1224⟩,⟨(R u107 Z2224 107),Z6985,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3613⟩,⟨⟨(R Z651 u93 93),Z5275,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1558,Z6370,Z1558,Z1558⟩,⟨(R u116 Z2590 116),Z7197,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4488 u100 100) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,(R (R (R Z5566 u29 29) u93 93) u112 112),Z873,Z873⟩,⟨(R Z1839 u52 52),Z6744,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2961 121),Z7541,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4818 u29 29) u45 45) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5741,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2035,(R Z6844 u28 28),Z2035,Z2035⟩,⟨Z3412,Z7808,Z3412,Z3412⟩⟩,⟨⟨Z522,(R Z4996 u100 100),Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6046,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,(R Z7043 u28 28),Z2261,Z2261⟩,Z3670⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5338 u29 29) u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6498,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u123 123),(R Z7252 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R Z5397 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R u61 Z6611 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2806 126),Z7325,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4640 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,Z5615,Z910,Z910⟩,⟨Z1928,Z6779,Z1928,Z1928⟩,⟨(R u126 Z3204 126),(R Z7633 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4849,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R (R Z5824 u45 45) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6873,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨(R Z572 u28 28),(R Z5052 u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1384,(R u61 Z6151 61),Z1384,Z1384⟩,⟨(R u107 Z2440 107),Z7113,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z784,(R (R (R Z5517 u29 29) u53 53) u93 93),Z784,Z784⟩,⟨Z1756,Z6674,Z1756,Z1756⟩,⟨(R u127 Z2860 127),Z7418,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z296,(R Z4716 u53 53),Z296,Z296⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5661 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1969,Z6800,Z1969,Z1969⟩,⟨Z3317,Z7723,Z3317,Z3317⟩⟩,⟨⟨Z467,(R Z4886 u112 112),Z467,Z467⟩,⟨(R Z1205 u20 20),Z5958,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z6935,Z2171,Z2171⟩,Z3546⟩,⟨⟨Z594,Z5241,Z594,Z594⟩,⟨(R u84 Z1431 84),Z6306,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2544 121),Z7154,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4416 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R (R Z5540 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z6727,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2914,Z7479,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4785 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,(R Z5710 u112 112),Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R Z6829 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,(R Z7755 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z487,(R (R (R Z4972 u29 29) u93 93) u112 112),Z487,Z487⟩,⟨Z1228,Z6006,Z1228,Z1228⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z6994 u28 28),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3619⟩,⟨⟨Z657,(R Z5292 u112 112),Z657,Z657⟩,⟨Z1585,(R u61 Z6383 61),Z1585,Z1585⟩,⟨Z2611,Z7208,Z2611,Z2611⟩,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z5572 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,Z6750,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7563,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4823 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R Z5762 u45 45),Z1105,Z1105⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,⟨Z3422,Z7829,Z3422,Z3422⟩⟩,⟨⟨(R u107 Z535 107),(R Z5005 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1336 u94 94),Z6066,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2278 107),Z7049,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3679⟩,⟨⟨(R u7 Z710 7),(R Z5352 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6514,Z1649,Z1649⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7265,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z5420 u29 29) u93 93),Z758,Z758⟩,⟨(R u65 Z1704 65),Z6626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),Z7370,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z268,(R Z4654 u112 112),Z268,Z268⟩,⟨(R Z938 u20 20),(R Z5629 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6784,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z3247 127),Z7668,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4856,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5840 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3498⟩,⟨⟨Z577,Z5202,Z577,Z577⟩,⟨(R Z1392 u123 123),Z6190,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7129 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R (R Z4383 u29 29) u93 93),Z35,Z35⟩,⟨Z795,(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),Z795,Z795⟩,⟨(R Z1760 u100 100),Z6698,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2868 127),(R Z7445 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4743 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5669 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1975 u110 110),(R Z6808 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3322,(R Z7737 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z473,(R (R Z4923 u29 29) u93 93),Z473,Z473⟩,⟨(R u84 Z1213 84),Z5970,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,Z6940,Z2186,Z2186⟩,Z3566⟩,⟨⟨Z626,(R Z5248 u100 100),Z626,Z626⟩,⟨(R u84 Z1435 84),(R u61 Z6323 61),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2551 121),Z7164,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5547 u29 29) u53 53) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z6734,Z1822,Z1822⟩,⟨(R u116 Z2921 116),Z7505,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4792 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1074 u93 93),(R (R Z5725 u45 45) u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z491,(R (R Z4977 u29 29) u93 93),Z491,Z491⟩,⟨(R u121 Z1271 121),(R u61 Z6015 61),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2253,(R Z7000 u28 28),Z2253,Z2253⟩,Z3647⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5328 u29 29) u93 93) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R u61 (R Z6411 u28 28) 61),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u116 Z2640 116),Z7220,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4548,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R (R Z5579 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1905,(R Z6754 u28 28),Z1905,Z1905⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R Z4831 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,(R (R Z5770 u53 53) u112 112),Z1118,Z1118⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,Z3428⟩,⟨⟨Z547,(R Z5013 u45 45),Z547,Z547⟩,⟨(R Z1340 u94 94),(R u61 Z6087 61),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2334,(R Z7072 u28 28),Z2334,Z2334⟩,Z3708⟩,⟨⟨(R u7 Z719 7),(R Z5365 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u94 94),(R Z6538 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7272,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z774,(R (R (R Z5427 u29 29) u53 53) u93 93),Z774,Z774⟩,⟨Z1723,Z6638,Z1723,Z1723⟩,⟨Z2821,Z7398,Z2821,Z2821⟩⟩,⟨⟨Z288,(R Z4679 u53 53),Z288,Z288⟩,⟨(R u84 Z948 84),(R Z5636 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1953,Z6788,Z1953,Z1953⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7692 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z440,(R Z4864 u53 53),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5860,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6910,Z2151,Z2151⟩,Z3517⟩,⟨⟨Z583,(R (R Z5225 u29 29) u93 93),Z583,Z583⟩,⟨Z1423,Z6210,Z1423,Z1423⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7133 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4396 u29 29) u93 93) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,(R (R (R Z5529 u29 29) u93 93) u100 100),Z805,Z805⟩,⟨(R Z1764 u100 100),Z6718,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2888,(R Z7450 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z4749,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5685 u45 45) u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3333,(R Z7744 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z479,(R Z4944 u45 45),Z479,Z479⟩,⟨(R u84 Z1220 84),Z5982,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2217 107),Z6964,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3572⟩,⟨⟨(R Z646 u93 93),(R Z5264 u53 53),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1439,Z6350,Z1439,Z1439⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7187,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨Z87,Z4462,Z87,Z87⟩,⟨(R u65 Z854 65),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z6740,Z1829,Z1829⟩,⟨Z2928,(R Z7524 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R (R Z5734 u53 53) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z6840 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,Z7787,Z3385,Z3385⟩⟩,⟨⟨Z514,Z4988,Z514,Z514⟩,⟨Z1288,(R u61 Z6031 61),Z1288,Z1288⟩,⟨Z2257,Z7018,Z2257,Z2257⟩,Z3661⟩,⟨⟨Z689,(R (R (R Z5333 u29 29) u93 93) u112 112),Z689,Z689⟩,⟨Z1614,Z6434,Z1614,Z1614⟩,⟨(R u116 Z2646 116),Z7243,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4575 u53 53),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z902 84),(R Z5588 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1914,Z6760,Z1914,Z1914⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7598,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4836,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u94 94),Z5776,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6860,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3441⟩,⟨⟨Z553,(R Z5030 u45 45),Z553,Z553⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6118,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7085 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3754⟩,⟨⟨(R u7 Z725 7),(R Z5375 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R u61 (R Z6551 u28 28) 61),Z1659,Z1659⟩,⟨Z2764,Z7278,Z2764,Z2764⟩,(R Z4224 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4239 u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z5391 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2771 u125 125),(R Z7297 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z907,(R Z5609 u45 45),Z907,Z907⟩,⟨Z1923,Z6772,Z1923,Z1923⟩,⟨(R Z3120 u123 123),Z7613,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4845 u53 53) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z5817 u45 45) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6868,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3454⟩,⟨⟨(R Z569 u28 28),(R Z5040 u112 112),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1378,Z6142,Z1378,Z1378⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z7102,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4371 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z780,(R (R (R Z5513 u29 29) u45 45) u93 93),Z780,Z780⟩,⟨Z1744,Z6658,Z1744,Z1744⟩,⟨Z2854,Z7406,Z2854,Z2854⟩⟩,⟨⟨Z293,Z4702,Z293,Z293⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5655 u45 45) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1962,Z6797,Z1962,Z1962⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7713,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z459,(R (R Z4879 u45 45) u53 53),Z459,Z459⟩,⟨Z1182,(R u61 Z5939 61),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),Z6926,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3533⟩,⟨⟨Z590,(R (R Z5232 u29 29) u93 93),Z590,Z590⟩,⟨(R u84 Z1428 84),Z6278,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2538 121),Z7147,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4411 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z810 u112 112),(R (R Z5536 u29 29) u93 93),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1791 u43 43),Z6724,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2909 116),Z7470,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4778,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1050,(R (R Z5702 u53 53) u100 100),Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R Z6819 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,(R Z7751 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z484,(R (R Z4968 u29 29) u93 93),Z484,Z484⟩,⟨(R u84 Z1225 84),Z5998,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2233 107),Z6987,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3615⟩,⟨⟨Z652,(R (R Z5285 u45 45) u112 112),Z652,Z652⟩,⟨Z1559,Z6374,Z1559,Z1559⟩,⟨Z2596,Z7198,Z2596,Z2596⟩,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4499 u53 53) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R (R (R Z5568 u29 29) u53 53) u93 93) u112 112),Z882,Z882⟩,⟨(R Z1844 u52 52),Z6747,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4819 u29 29) u93 93) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5748 u53 53),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,(R Z6845 u28 28),Z2036,Z2036⟩,⟨Z3413,Z7814,Z3413,Z3413⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4998 u53 53) u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1317,Z6050,Z1317,Z1317⟩,⟨Z2262,Z7045,Z2262,Z2262⟩,Z3672⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5341,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1638,Z6502,Z1638,Z1638⟩,⟨(R u116 Z2693 116),(R Z7253 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4259 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z5403,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6614,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2807 126),Z7346,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4650 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,(R (R Z5625 u45 45) u112 112),Z915,Z915⟩,⟨Z1931,Z6780,Z1931,Z1931⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7645 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4852 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5825 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6874,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨Z573,(R (R Z5194 u29 29) u93 93),Z573,Z573⟩,⟨(R Z1389 u123 123),Z6154,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u127 Z2441 127),(R Z7118 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R (R Z5519 u29 29) u93 93),Z785,Z785⟩,⟨Z1757,(R u61 Z6675 61),Z1757,Z1757⟩,⟨(R u127 Z2862 127),(R Z7434 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z297,Z4722,Z297,Z297⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5664 u45 45) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1971 u110 110),Z6801,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3318,Z7729,Z3318,Z3318⟩⟩,⟨⟨Z469,(R Z4887 u112 112),Z469,Z469⟩,⟨(R Z1207 u20 20),(R u61 Z5959 61),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2177,(R Z6936 u28 28),Z2177,Z2177⟩,Z3547⟩,⟨⟨Z596,(R Z5243 u53 53),Z596,Z596⟩,⟨Z1432,(R u61 (R Z6311 u28 28) 61),Z1432,Z1432⟩,⟨(R u121 Z2547 121),Z7155,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4422 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5543 u29 29) u45 45) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),Z6730,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2916 116),Z7494,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4787 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u93 93),(R Z5713 u53 53),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2010 71),Z6830,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3359,(R Z7759 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z488,(R (R Z4973 u29 29) u93 93),Z488,Z488⟩,⟨Z1232,Z6010,Z1232,Z1232⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z6995 u28 28),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3620⟩,⟨⟨Z663,(R Z5296 u112 112),Z663,Z663⟩,⟨(R u127 Z1586 127),Z6386,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2613,Z7210,Z2613,Z2613⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4532,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z888 u20 20),(R (R (R Z5573 u29 29) u53 53) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1900,Z6751,Z1900,Z1900⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7581,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4824 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R (R Z5764 u45 45) u53 53),Z1108,Z1108⟩,⟨Z2047,Z6850,Z2047,Z2047⟩,⟨Z3424,Z7845,Z3424,Z3424⟩⟩,⟨⟨(R u107 Z538 107),Z5006,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1337 u94 94),Z6070,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2284,Z7050,Z2284,Z2284⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5353 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1651,(R u61 Z6515 61),Z1651,Z1651⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7267,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4291,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z765,(R (R Z5421 u29 29) u93 93),Z765,Z765⟩,⟨Z1706,Z6630,Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z7377,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z269,(R (R Z4659 u53 53) u112 112),Z269,Z269⟩,⟨(R Z940 u20 20),(R Z5632 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6785,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z3257 127),Z7669,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4860 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5847 u53 53) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3500⟩,⟨⟨Z579,(R Z5214 u45 45),Z579,Z579⟩,⟨(R Z1393 u123 123),(R Z6194 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2461,(R Z7130 u28 28),Z2461,Z2461⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4384 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z796,(R (R (R (R Z5525 u29 29) u93 93) u100 100) u112 112),Z796,Z796⟩,⟨(R Z1761 u100 100),Z6713,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2869 127),(R Z7446 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4745,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5670 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1976 u110 110),Z6809,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3326,(R Z7741 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z476,Z4931,Z476,Z476⟩,⟨(R u84 Z1215 84),(R u61 Z5971 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2187 u110 110),Z6941,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3568⟩,⟨⟨Z629,(R (R Z5251 u100 100) u112 112),Z629,Z629⟩,⟨Z1436,(R u61 Z6331 61),Z1436,Z1436⟩,⟨Z2556,Z7166,Z2556,Z2556⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4453 u53 53),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R (R Z5548 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z6735,Z1823,Z1823⟩,⟨(R u116 Z2922 116),Z7515,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z334,Z4793,Z334,Z334⟩,⟨(R Z1075 u93 93),(R (R Z5728 u45 45) u53 53),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),Z6834,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,Z7771,Z3378,Z3378⟩⟩,⟨⟨Z492,(R Z4983 u45 45),Z492,Z492⟩,⟨(R u121 Z1276 121),Z6018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z7011,Z2254,Z2254⟩,Z3649⟩,⟨⟨Z679,(R (R Z5329 u29 29) u93 93),Z679,Z679⟩,⟨(R u127 Z1598 127),Z6418,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u116 Z2642 116),Z7222,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4558 u45 45),Z163,Z163⟩,⟨Z897,(R (R (R Z5581 u29 29) u53 53) u93 93),Z897,Z897⟩,⟨Z1908,Z6756,Z1908,Z1908⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z7591 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4832,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1121,(R Z5771 u112 112),Z1121,Z1121⟩,⟨Z2054,Z6857,Z2054,Z2054⟩,Z3434⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨Z1341,Z6102,Z1341,Z1341⟩,⟨Z2336,Z7075,Z2336,Z2336⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5367,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u94 94),(R Z6542 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2748,Z7273,Z2748,Z2748⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z775,(R Z5482 u45 45),Z775,Z775⟩,⟨Z1724,(R u61 Z6639 61),Z1724,Z1724⟩,⟨Z2825,Z7400,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4682,Z289,Z289⟩,⟨(R u84 Z952 84),(R Z5639 u53 53),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,Z6789,Z1954,Z1954⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7693 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z450,Z4865,Z450,Z450⟩,⟨(R u71 Z1171 71),(R u61 Z5875 61),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6912,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3519⟩,⟨⟨Z584,(R (R (R Z5227 u29 29) u45 45) u93 93),Z584,Z584⟩,⟨Z1424,Z6214,Z1424,Z1424⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7136 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4399 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z806 u112 112),(R (R (R Z5530 u29 29) u93 93) u100 100),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1768,Z6720,Z1768,Z1768⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7461,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4770 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R (R Z5687 u100 100) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3335,(R Z7747 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z480,Z4946,Z480,Z480⟩,⟨(R u84 Z1221 84),Z5986,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2219 107),Z6967,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3579⟩,⟨⟨Z647,(R Z5269 u45 45),Z647,Z647⟩,⟨(R u84 Z1440 84),Z6358,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7189,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3875⟩⟩,⟨⟨⟨Z88,(R Z4474 u100 100),Z88,Z88⟩,⟨(R u65 Z856 65),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z6741,Z1831,Z1831⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5736 u112 112),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩,⟨⟨(R Z515 u43 43),Z4989,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6034,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z7019,Z2258,Z2258⟩,Z3663⟩,⟨⟨(R Z699 u94 94),(R (R Z5334 u29 29) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 Z6435 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z7244,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨Z194,Z4578,Z194,Z194⟩,⟨(R u84 Z903 84),(R (R Z5591 u100 100) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,Z6764,Z1919,Z1919⟩,⟨(R u116 Z3114 116),Z7605,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4838 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u94 94),Z5777,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6862,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3445⟩,⟨⟨Z555,(R (R Z5032 u45 45) u53 53),Z555,Z555⟩,⟨Z1368,Z6126,Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),Z7088,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3756⟩,⟨⟨(R u71 Z733 71),Z5376,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z6554 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2766 u125 125),Z7283,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4226 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31610 ok31610)
