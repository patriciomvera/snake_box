import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 111063023042630) (lf 57349)) (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047094345) (lf 136347898544186) (lf 7047094345) (lf 7047094345)) (node (lf 7181262891) (lf 1130534358286712852) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758505101) (lf 105560632983559) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 7379517383576880857140) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 8412679177889687191624) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 1130500274902138922) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 8264916047727113371672) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 1026920777309962294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967241) (lf 963886875604074580) (lf 8120967241) (lf 8120967241)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 8486457120597125791768) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 1008906380545622070) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214430625952) (lf 1035947768579670106) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178821) (lf 999900282681540634) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 94561892663303) (lf 1044939574134489150) (lf 1335435)) (node (lf 12416508069) (lf 918828889097732140) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 8265096213702441074752) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574823) (lf 1130491477735243802) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647199) (lf 1026937269984591883) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 864790092957876276) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1026930673720262728) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315284712) (lf 1130525564072607792) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 47832447000599) (lf 7084369463003828371480) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 9150449851752004452406) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 1026937270790029396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 7010528436916257636364) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 981868288764755992) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 954868679756480570) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 1117015860944175200) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 765702101304426532) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1613957) (lf 94565516541963) (lf 8191291228506517274698) (lf 1613957)) (node (lf 15637881009) (lf 963864885371519020) (lf 15637881009) (lf 15637881009)) (node (lf 114912724033677) (lf 981890280339488832) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210993) (lf 1130496975696117792) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 123152819290123) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8043744285419708792884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 8265105227498765598796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563640414) (lf 1130534361105285182) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 83569997725720) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 8412634131997808754742) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 9150566962934502342742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244331) (lf 8560199054298754662412) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454609) (lf 9150620972045170425880) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 981896874993221690) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726957799) (lf 126452293828710) (lf 135805726957799) (lf 135805726957799)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 105557411708935) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8486529189186280128556) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 105561572900928) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1130514568150859812) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 7517061131) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1026919678201331764) (lf 12282388643) (lf 12282388643)) (node (lf 6510272597) (lf 1026932872340865100) (lf 6510272597) (lf 6510272597)) (node (lf 3318163) (lf 1130534363923857512) (lf 3318163) (lf 3318163))) (node (node (lf 12684894357) (lf 8265042148516679974936) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372719) (lf 8412679167994082541622) (lf 106115691372719) (lf 106115691372719)) (node (lf 1004422578034032798) (lf 1117010363385987158) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424567) (lf 12348604438) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 8264961094718503436332) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 1035947767908483130) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738633) (lf 137998105100300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424627) (lf 101166881488944) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 774702708119928856) (lf 130854232637510) (lf 155659)) (node (lf 10846928735012479320070) (lf 864785694911365164) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012101) (lf 8265042170506912530496) (lf 15638012101) (lf 15638012101)) (node (lf 876621) (lf 137999849668630) (lf 876621) (lf 876621))) (node (node (lf 112711552835717) (lf 1008916277022687304) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 8486322028001467220020) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 963880279876485192) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800631) (lf 138000118366250) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 774702706307989528) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792315561036808216) (lf 8412697198885266473044) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3227925) (lf 6272586616372495335436) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 954846692342661144) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 1026920779055136822) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 1117012562409291866) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 101165807747104) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 918828891312324652) (lf 8560226103384309628990) (lf 1597603)) (node (lf 1450151) (lf 7896161321232462676012) (lf 1450151) (lf 1450151)) (node (lf 981896882577490058) (lf 9150539929242110165056) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324271) (lf 1130500273828397082) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 116557561708628) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 900818888634728500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1035937872975020104) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410180968632) (lf 16845832262) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84023517546408279848181766) (lf 8043600154838469885976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288703129) (lf 7896107283534492270646) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305051) (lf 1035944470984310868) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 8781415867995595816972) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225552) (lf 8486511163792654336024) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1026926274868150330) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004452) (lf 1035953266137808996) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293521) (lf 936849888569327652) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074183301) (lf 94566456066055) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 1008911877164236864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161873) (lf 1130511269347491872) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436219409) (lf 125351439925259) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 963869283418030132) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 963882477960216652) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 138003608223814) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404369013426501148682) (lf 7822284261949826400280) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1581245) (lf 918834387998048310) (lf 1581245) (lf 1581245)) (node (lf 69825364451407) (lf 1008923971389489238) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 83571340345368) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 112157702848570) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108013067185963174) (lf 136347898544234) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3514795) (lf 8560145025396877279270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 614411) (lf 119856096297018) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1026915281496997932) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8486421118188385828936) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 1130534359360454692) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 9329164394) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 98963563561012) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510272585) (lf 1035940071595622476) (lf 6510272585) (lf 6510272585)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 9150485864056349065240) (lf 12684796045) (lf 12684796045)) (node (lf 105565935550622) (lf 963870384271835190) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 1117010363788755030) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 130854232637462) (lf 3440955) (lf 3440955))) (node (node (lf 12148056227) (lf 819749698637578284) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 123152416636986) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608659657) (lf 1130531059214909452) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375481) (lf 882809992917844030) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 1008889888743620632) (lf 1071971072872398928) (lf 548883)) (node (lf 12282290339) (lf 8486403088396713525292) (lf 12282290339) (lf 12282290339)) (node (lf 58829174300739) (lf 9150485886046581620800) (lf 58829174300739) (lf 58829174300739)) (node (lf 925741) (lf 138001460477974) (lf 925741) (lf 925741))) (node (node (lf 139271) (lf 112157300195339) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 864790088797077556) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 8412724213885960978504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 1130531061228175402) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190661) (lf 7896017195049270280216) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 7822284278442500816950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909905947) (lf 8412724220483030745172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 693631313126834188) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 8486466127796380549144) (lf 12819112095) (lf 12819112095)) (node (lf 7121298999747529801888) (lf 1035927978309894198) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1026943867457142880) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 855771894828744736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 963864887586111532) (lf 1044942872669372484) (lf 2483134469)) (node (lf 1908903) (lf 954857686116761644) (lf 1908903) (lf 1908903)) (node (lf 44535388921869) (lf 8412679173491640680512) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 137999044624410) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433739) (lf 1008926169741606919) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8412634130898297126964) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1117002666804592712) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 138004280049768) (lf 2056381) (lf 2056381))) (node (node (lf 1677910037) (lf 819738702581776408) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 900819988146356278) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 1117009263874408532) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 101164465569804) (lf 3162407) (lf 3162407))) (node (node (lf 106113677910169) (lf 1008889887871205400) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926090784102505085681668) (lf 1116998268757737530) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1117018059967381604) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 828759099599880230) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 98963563118603) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 981879284283686956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1026926275673751616) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 1130525562998865952) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 1117018059967332363) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 981883681927544884) (lf 3959857203) (lf 3959857203)) (node (lf 5839052823) (lf 981896876067078220) (lf 5839052823) (lf 5839052823)) (node (lf 3187075) (lf 1130525565817438282) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 8412580072309605793816) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8486529212276024311894) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 1071957876316946452) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 810742498040643628) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1008922871206674490) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 1130491476795719692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 8781650069469870669862) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1663115) (lf 7516667911) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 94565517049900) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 138001058676774) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618653843) (lf 8456634379) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424759972) (lf 98964503134260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839069209) (lf 112157703094348) (lf 5839069209) (lf 5839069209)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853200020) (lf 8486421091800106762264) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1581121) (lf 981884781439172662) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 1008926170815397978) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277119) (lf 1044939574134423574) (lf 3277119) (lf 3277119))) (node (node (lf 12148121765) (lf 981879282807029804) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 125352782102586) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1130493676355878932) (lf 15638257865) (lf 15638257865)) (node (lf 3539321) (lf 999903583229689918) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 83572212875288) (lf 882809985267433534) (lf 1204357)) (node (lf 15503646887) (lf 900814491930394668) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 918839884214009920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 138002668584982) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 112159515082828) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 98964502691892) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 9150593976835685220424) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 1130511270421233712) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 810731503327019032) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297269) (lf 8412580088802280210486) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765570287405265141786) (lf 9150593983432754987092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 963853891597418520) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 100064014762038) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 1035951067114553440) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 8560226086891635212320) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 1026915282369413164) (lf 1044949469739221062) (lf 4630814725)) (node (lf 1515685) (lf 8043744281021662281772) (lf 1515685) (lf 1515685)) (node (lf 5167947789) (lf 963875881829974080) (lf 5167947789) (lf 5167947789)) (node (lf 131407076245678) (lf 1130531060154433562) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 119855223881739) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 8412670159695316156468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 1117002667207360584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1810621) (lf 1130514569895690302) (lf 1810621) (lf 1810621))) (node (node (lf 101715631349909) (lf 954846689523875864) (lf 101715631349909) (lf 101715631349909)) (node (lf 9150449853405433594008) (lf 7822338321638029361206) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1810645) (lf 8412697199984778100822) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 7453340366678639755276) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 9150611964845915668504) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853827) (lf 1026930672914726970) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391780391) (lf 126451354255462) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490139) (lf 101166210400294) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253521) (lf 100062672109579) (lf 1253521) (lf 1253521)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1035933475868033088) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1130496975964553252) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 126453166194790) (lf 11879587985) (lf 11879587985)) (node (lf 3959840787) (lf 1008905279691817012) (lf 3959840787) (lf 3959840787)) (node (lf 135254830145746) (lf 1008918473831350348) (lf 135254830145746) (lf 135254830145746)) (node (lf 3252619) (lf 1130531063778312272) (lf 3252619) (lf 3252619))) (node (node (lf 10403094669) (lf 864774699795087384) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265145767599913156766) (lf 1035945569153761366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424565) (lf 91264163037206) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 7379517379178834346028) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 117655261069370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 1130500272888872972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 936849888971980842) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017446539126980612) (lf 8456192011) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 94566456623148) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 9150539933640156676168) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 1130517866820010022) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 7379472332187444281368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 954863182198292534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510256153) (lf 112158642667596) (lf 6510256153) (lf 6510256153)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 8486511180285328752694) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 1026940569324912730) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440961) (lf 1071971067906097174) (lf 3440961) (lf 3440961))) (node (node (lf 15369412773) (lf 94565516656684) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 7517061178) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1130507970007253012) (lf 16712016073) (lf 16712016073)) (node (lf 3359103) (lf 936856486981271620) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 114361557975110) (lf 155653)) (node (lf 125906229436549) (lf 8412580083304722071596) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532530700077023300) (lf 7527172407557188288576) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 61030076604459) (lf 137999044263958) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 105560632983563) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 7822239241346715402292) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 963880278534307912) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 138001058709546) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 8412490000317058220056) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 1035927976698921014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510157849) (lf 963886876006727764) (lf 6510157849) (lf 6510157849)) (node (lf 3326223) (lf 765688905285681164) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 954846691000483864) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 8486529194683838267446) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1035947769519194202) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 828753601639006240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 94561892663307) (lf 1071961172301365310) (lf 1597579)) (node (lf 1368229) (lf 918828889500385324) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 8412670166292385923136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574799) (lf 1130493676758532122) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647215) (lf 116555749425163) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 7896107282434980642868) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 9150611991234194735176) (lf 14430150867) (lf 14430150867)) (node (lf 9445854497302812360888) (lf 1130531061630828592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84022336846697872777953286) (lf 7379517368183718068248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 864791192469504054) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 1026937271729553492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 765688907164893196) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293649) (lf 981868289167409176) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 963875879145439290) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 123153758945376) (lf 128108474425541) (lf 128108474425541)) (node (lf 3211601) (lf 7010555471708161441828) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 94567329038380) (lf 8560289163674697580624) (lf 10000375941)) (node (lf 1908913) (lf 963864885774172204) (lf 1908913) (lf 1908913)) (node (lf 990906280989769924) (lf 8412724209487914467392) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856913489) (lf 1130500274231050272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 1117015862219309152) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 8265105214304626065460) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 8412679180088710447180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563640382) (lf 1130534361507938372) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738740763) (lf 83570400378904) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 8486421108292781178934) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 981902374967394390) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 8781559983183671934988) (lf 3260715) (lf 3260715))) (node (node (lf 8265006124671624741008) (lf 83570400772120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747322053) (lf 1008918473160097850) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365787996386) (lf 1117019159881777254) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342687) (lf 1071957877524906022) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106507) (lf 109955995090955) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1116998269160849472) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 1130517866685792292) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 9329049706) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1026919678603984948) (lf 12282388627) (lf 12282388627)) (node (lf 5839167561) (lf 1026932872743518284) (lf 5839167561) (lf 5839167561)) (node (lf 3326211) (lf 666609712141336588) (lf 3326211) (lf 3326211))) (node (node (lf 14832378005) (lf 8412616101106624823320) (lf 14832378005) (lf 14832378005)) (node (lf 106115691372703) (lf 963870382929657910) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 117656200757334) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 114361557975062) (lf 3522871) (lf 3522871))) (node (node (lf 10773132750418740527108) (lf 8412535047308448284716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 119853881704506) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 1130514566540247052) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473779) (lf 936849889374634032) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 900803497686532120) (lf 936859785516154954) (lf 286731)) (node (lf 10847144907794593103878) (lf 7527172396562072010796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638077641) (lf 8412616123096857378880) (lf 15638077641) (lf 15638077641)) (node (lf 876589) (lf 138000118136854) (lf 876589) (lf 876589))) (node (node (lf 13758734477) (lf 1035937874786959432) (lf 13758734477) (lf 13758734477)) (node (lf 3154468903) (lf 819754095341912116) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 8265123239698251857992) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 1130514568553513002) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 9150359763266782461976) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974287311026) (lf 100064014319670) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12691900401952093700120) (lf 8486484175180238897236) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3326229) (lf 6493947545257412608012) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 8043744270026546003992) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1035927976967716918) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 119855224062042) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 936849888300892192) (lf 3211591) (lf 3211591)))) (node (node (node (lf 873787397950750852) (lf 954857684640038923) (lf 8781587032269226901566) (lf 873787397950750852)) (node (lf 15637815463) (lf 8043735273822407524396) (lf 15637815463) (lf 15637815463)) (node (lf 981897982089117834) (lf 954868682575216704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110620845065368920025317422) (lf 138001058578458) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 1008923970718318603) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 900818889037381684) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 9150620998433449492552) (lf 14698602707) (lf 14698602707)) (node (lf 2056411) (lf 138002266783818) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 8264961083723387158552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184565) (lf 8265042165009354391606) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853205) (lf 116555749605460) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 828759097855049740) (lf 3326241) (lf 3326241))) (node (node (lf 87046201075363972919787536) (lf 1008889886529028120) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1017928978064244931) (lf 1035933474257109050) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003056068993060733092) (lf 9150621013826612281444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342673) (lf 1044936279626416164) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 94566456066059) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 8412697176895033917484) (lf 32438747504683) (lf 32438747504683)) (node (lf 990906280989720716) (lf 1008911878103760960) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584161841) (lf 137999447277600) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187981) (lf 125353654567012) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 963869283820683316) (lf 12953460881) (lf 12953460881)) (node (lf 6376054867) (lf 963882478899740748) (lf 6376054867) (lf 6376054867)) (node (lf 17249018049) (lf 138004279394374) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957989897410068490) (lf 7896071238244798824472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 7896161326730020814902) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 1008923971792142422) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 882806691967041556) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 7379508371979579588652) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 112158642372666) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365787996326) (lf 136347898544240) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359079) (lf 8781505954281794551846) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155211) (lf 7114014727) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1035922479409578028) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 918844282260521032) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1130496976098770982) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 136347495825419) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 1116991671688314932) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120967255) (lf 1035940071998275660) (lf 8120967255) (lf 8120967255)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 14832279693) (lf 900803496814116888) (lf 14832279693) (lf 14832279693)) (node (lf 105565935485086) (lf 8265123229802647207990) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510223393) (lf 8412724223781565628506) (lf 6510223393) (lf 6510223393)) (node (lf 3506491) (lf 104458302767126) (lf 3506491) (lf 3506491))) (node (node (lf 15369281699) (lf 864785690750566444) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 123152819290170) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 1130534357749841932) (lf 15638257893) (lf 15638257893)) (node (lf 3408249) (lf 104465953243198) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 83572212711448) (lf 1044957171689521246) (lf 548899)) (node (lf 15503515811) (lf 900814490588217388) (lf 15503515811) (lf 15503515811)) (node (lf 58829979639883) (lf 900825487046672448) (lf 58829979639883) (lf 58829979639883)) (node (lf 827469) (lf 138001863180310) (lf 827469) (lf 827469))) (node (node (lf 253969) (lf 112159515033676) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 900818886352912436) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 8486511190180933402696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 1130534359763107882) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 8264952076524132401176) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719541) (lf 7896071254737473241142) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 8486511196778003169364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7453178237092054122508) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 963853890255241240) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545776) (lf 100063075188790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1026943867859796064) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7674701306558673305632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 981879282806915079) (lf 8560226106682844512324) (lf 4630618117)) (node (lf 12416589989) (lf 954857686519414828) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 963875880487796800) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902830) (lf 1130514567479771162) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 918833287144243252) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 109959619362888) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 138004682702958) (lf 2105589) (lf 2105589))) (node (node (lf 2214797335) (lf 819738703521300504) (lf 2214797335) (lf 2214797335)) (node (lf 16711688377) (lf 900819988549009462) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 116556689178708) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 909828289194442764) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454623) (lf 8486529178191163850776) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 105561572507706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 125352782151780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 8781442903887011250214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 98964502642699) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1026926276613275712) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1130531060557086752) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 125352782102539) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 981883682330198068) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 9150566957436944203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 1130531063375659082) (lf 3195139) (lf 3195139))) (node (node (lf 10805797013) (lf 864774698452910104) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 8486457137089800208438) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195679) (lf 1026938369899003990) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326257) (lf 101165807435798) (lf 3326257) (lf 3326257))) (node (node (lf 12013838499) (lf 810742498443296812) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 116555346772026) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 1130493675819008012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 7010555475006696325162) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1155085) (lf 7516667915) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8412670170690432434248) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1130507971215212582) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 864791188308705334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885273) (lf 1117004865827848268) (lf 8120885273) (lf 8120885273)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853200012) (lf 918817893981454360) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 35738356162593) (lf 981884781841825846) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 9150593986731289870426) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 127550328717334) (lf 3350935) (lf 3350935))) (node (node (lf 11611185285) (lf 1008900880973905964) (lf 11611185285) (lf 11611185285)) (node (lf 4899528773) (lf 126450951569466) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1130496974890811412) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 1044939579503476798) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 810742494416699403) (lf 7674728344649111994430) (lf 1335429)) (node (lf 127005875298467) (lf 8043699245025388494892) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 918839884616663104) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 138003608223766) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 1117004865827602443) (lf 647179) (lf 647179)) (node (lf 16040468655) (lf 7822284277342989189172) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1008916276150272072) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 138000521019440) (lf 2039929) (lf 2039929))) (node (node (lf 14295670933) (lf 9150395792063801491480) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 8486367065097252634678) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 1008922873220038740) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 738667309400621068) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 8265123213309972791320) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1116992771602710582) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258181) (lf 1035951068054077536) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 8560289137286418513952) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155205) (lf 1035922481624170540) (lf 1044957166320730182) (lf 1155205)) (node (lf 15637880997) (lf 8265105209906579554348) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082885) (lf 8265123235300205346880) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 119856096591962) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 91882494649641645491191824) (lf 954862084163272756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 954875278302806092) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058959936684220) (lf 1130517868430622782) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12416393365) (lf 963853888912834584) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 7896125297933001785398) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 8486484176279750525014) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 8781505939988143390732) (lf 3326247) (lf 3326247))) (node (node (lf 15100813457) (lf 1026904286380720152) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 109958679560250) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 909828290939273254) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646737) (lf 100064887128118) (lf 1646737) (lf 1646737)) (node (lf 95669055742090) (lf 1008900882047959084) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 105560633327680) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1130500274499485732) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 126451354222603) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 1008905280094470196) (lf 12282405043) (lf 12282405043)) (node (lf 16510542034) (lf 1008918474234003532) (lf 16510542034) (lf 16510542034)) (node (lf 3260675) (lf 1130534362313244752) (lf 3260675) (lf 3260675))) (node (node (lf 12684845205) (lf 7527172385566955733016) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705567) (lf 954863185017077814) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973726) (lf 1035945569556414550) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3506485) (lf 999892582073188374) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 7822239236948668891180) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 117656200593466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 138001058463756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 8560145027595900534826) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9887797121270329483274) (lf 954868679756480523) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 846773498580123788) (lf 1116987274044571692) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 101553901283135817486237712) (lf 954873080621727816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 7822194189957278826520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 8120868937) (lf 8265105231896812109908) (lf 8120868937) (lf 8120868937)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 8043735262827291246616) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421873) (lf 1008906379203444790) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564941984) (lf 9150612001129799385178) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 1071984262045827094) (lf 3506497) (lf 3506497))) (node (node (lf 15369281669) (lf 94566456180780) (lf 15369281669) (lf 15369281669)) (node (lf 7047028807) (lf 136347495776314) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129425608) (lf 1130514567077117972) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3383707) (lf 999906881764573252) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 122058139484230) (lf 286725)) (node (lf 8412526040113556504708) (lf 864785693569187884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 925803) (lf 137999446966294) (lf 925803) (lf 925803))) (node (node (lf 11610988677) (lf 1116998270033264704) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 7896026217641687826484) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 963880278936961096) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800679) (lf 1130507971483648042) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 8486276976612030644248) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 100062672142390) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967193) (lf 9150548947436481200212) (lf 8120967193) (lf 8120967193)) (node (lf 3178773) (lf 909804095509020684) (lf 3178773) (lf 3178773))) (node (node (lf 4228112411) (lf 954846691403137048) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 1026920777712959542) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 119854284488794) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7010510433512864399392) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 94567328596012) (lf 8560199081786545356862) (lf 1335443)) (node (lf 15637733541) (lf 9150503889449974857772) (lf 15637733541) (lf 15637733541)) (node (lf 927853687049044106) (lf 954868681233039424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324327) (lf 1130494776270176282) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 1117009265149542484) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 8265042163909842763828) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1026930674659786824) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 1130534360165761072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84023517438318590189256710) (lf 7527091320773662916632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136901614297241) (lf 7527172402059630149686) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 1035944469642133588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 7453250294686092181516) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808763408) (lf 981868290106933272) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 981890277923356730) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1117015861346893920) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 792723699068698660) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 8781695136252470034526) (lf 11074117765)) (node (lf 1908921) (lf 9150548925446248644652) (lf 1908921) (lf 1908921)) (node (lf 936861435992506508) (lf 8486511185782886891584) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856913457) (lf 138001058627616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288604689) (lf 123153758814219) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 8412679166894570913844) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 8486466156383682871372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 138002265882694) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404224882845061103626) (lf 83571339903000) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559221) (lf 918834386655871030) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701855) (lf 8412724221582542372950) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 8781650055176219508748) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 83571340296216) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1035940071326974010) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 136347495825514) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 855775193363628070) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 116553870163979) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1026915280557473836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7896125307828606435400) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 1130525563267301412) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 136348770959466) (lf 1812127763) (lf 1812127763)) (node (lf 819754100241744018) (lf 1035926877456089140) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120885333) (lf 9150611993433217990732) (lf 8120885333) (lf 8120885333)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479))) (node (node (lf 12684894349) (lf 900803495471939608) (lf 12684894349) (lf 12684894349)) (node (lf 864796144030826654) (lf 963870383332311094) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338129) (lf 1117010363386036310) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 122058139484182) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923200854310916) (lf 819749697295401004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 119855223881786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 1130517865075179532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506547) (lf 1044936280431722544) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 954846689523597323) (lf 999913478834339920) (lf 548875)) (node (lf 10847144912193109417990) (lf 7822320301741961707564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127557309112516) (lf 900825485704495168) (lf 127557309112516) (lf 127557309112516)) (node (lf 925797) (lf 138000520839190) (lf 925797) (lf 925797))) (node (node (lf 7527046280383705464964) (lf 109960491827272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 819754095744565300) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 981894677446475848) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 1130517867088445482) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 774702707247513624) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685277862) (lf 7379562420672666271798) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900407449786056728) (lf 981901274516242516) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3162391) (lf 828747003226963980) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 8265105198911463276568) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695649) (lf 1035927977370370102) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 1117012562812010586) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 1044936279357980704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 954857688331354156) (lf 8781695118660283990078) (lf 1089541)) (node (lf 1515687) (lf 8412670155297269645356) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 8043744292016778559552) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 1130507970409906202) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 117657073172566) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 9150485879449511854132) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 1035937873914544200) (lf 14430134467) (lf 14430134467)) (node (lf 2105595) (lf 138002669437008) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 8412535036313332006936) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8412616117599299239990) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 1117009263874359380) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 7010555458514021908492) (lf 3195173) (lf 3195173))) (node (node (lf 12953329823) (lf 1008889886931681304) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 105560230330426) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 1035953267077333092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 828755801064947750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 94567329153068) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 8486484153190006341676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 1130514567882424352) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715085) (lf 125351842578443) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 963869284760207412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054855) (lf 8265123241897275113548) (lf 6376054855) (lf 6376054855)) (node (lf 17248821441) (lf 138004682096710) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698143899) (lf 8043645190834743672856) (lf 14698143899) (lf 14698143899)) (node (lf 1548469) (lf 8043735279319965663286) (lf 1548469) (lf 1548469)) (node (lf 105784551419033653416149022) (lf 9150593984532266614870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 101165002440724) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 7527082324569524437036) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 963886874261880890) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 137998104707084) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 999890383050162214) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 7114014731) (lf 1269899) (lf 1269899)) (node (lf 3288703013) (lf 1035922479812231212) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 918844282663174216) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1130500274633703462) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 136348770959472) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 98964503085108) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510272537) (lf 9150621000632472748108) (lf 6510272537) (lf 6510272537)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 846764701211852940) (lf 7896125281440327368728) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 8486511200076538052698) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 936853181466918934) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 918828887084318764) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 123153758814266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 137998641578004) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 909831590682116158) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570400100363) (lf 1071978769453793374) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 900814490990870572) (lf 12282355879) (lf 12282355879)) (node (lf 58829979607107) (lf 8265060184905422045248) (lf 58829979607107) (lf 58829979607107)) (node (lf 827437) (lf 16844898326) (lf 827437) (lf 827437))) (node (node (lf 647185) (lf 112157702848519) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 98963160514612) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 1008916274808094792) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 138001058758704) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136316053) (lf 8412526029114077249560) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1008922871877861460) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 8191048000041778364428) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 963853890657894424) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 1116992771199942710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264549) (lf 1026943868799320160) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490121) (lf 8191210140623480274976) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 981879282806915083) (lf 936859778536783942) (lf 2483200005)) (node (lf 1450149) (lf 9150539918246993887276) (lf 1450149) (lf 1450149)) (node (lf 44535388872717) (lf 963875880890449984) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 1130517866014703642) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 119854284357639) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 918833287546896436) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 1117002666804641864) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 1130511271360757822) (lf 2105565) (lf 2105565))) (node (node (lf 2214797333) (lf 864774695634288664) (lf 2214797333) (lf 2214797333)) (node (lf 136902151184537) (lf 9150485880549023481910) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843421) (lf 1117009264277127252) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 936849886958714892) (lf 3227943) (lf 3227943))) (node (node (lf 12953329817) (lf 1026904285038542872) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943860034904068) (lf 954873077803057210) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 1117018059967430756) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342681) (lf 855785095410728998) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490135173) (lf 900819990360948790) (lf 13490135173) (lf 13490135173)) (node (lf 90068884532267570048622602) (lf 981879285223211052) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1035933474525855808) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1130534359092019232) (lf 2056437) (lf 2056437))) (node (node (lf 1450129) (lf 125353654730852) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 981883683269722164) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145746) (lf 981896877409255500) (lf 135254830145746) (lf 135254830145746)) (node (lf 3219847) (lf 1130534361910591562) (lf 3219847) (lf 3219847))) (node (node (lf 10805797005) (lf 864774698855563288) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956091) (lf 954863183674900534) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162911) (lf 1026938370301657174) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375413) (lf 855771894291628054) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 819749694074175532) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 116556688949306) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273498697) (lf 1130494775330652172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162479) (lf 792726997603581994) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9887652990688889487364) (lf 9329049658) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 94566456573996) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 954873079279550536) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 137999849930790) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 774702702684110872) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002839869819446395028) (lf 900819985864540214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256201) (lf 112158642618444) (lf 6510256201) (lf 6510256201)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 990895282450497676) (lf 918817894384107544) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175926223028272) (lf 981884782781349942) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890896033) (lf 1008926171754922074) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375425) (lf 130849266253846) (lf 3375425) (lf 3375425))) (node (node (lf 15369347237) (lf 1026915279751823404) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 126451354222650) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 1130500273425743892) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 1071961177267748926) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 936853181466984510) (lf 1597573)) (node (lf 1035927981531652258) (lf 8265060173910305767468) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 918839885556187200) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574827) (lf 138004279394326) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253959) (lf 112158642372619) (lf 253959) (lf 253959)) (node (lf 11745452199) (lf 864790091615698996) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 1130514568956166192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117110136283269) (lf 810731504266543128) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 864791191127326774) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 8486529211176512684116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315))) (node (node (lf 53328528793625) (lf 8412697165899917639704) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 900825483422728250) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 123152819372128) (lf 7047258149) (lf 7047258149)) (node (lf 3293515) (lf 828753601907441700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1220741) (lf 94565113888779) (lf 1071978764487606342) (lf 1220741)) (node (lf 1908901) (lf 8412679162496524402732) (lf 1908901) (lf 1908901)) (node (lf 114912724082829) (lf 8412697187890150195264) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 1130493677161185312) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 954862084565925940) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510330671253) (lf 954875278705459276) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227967) (lf 1130525565012131902) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416458905) (lf 981868287690752024) (lf 12416458905) (lf 12416458905)) (node (lf 1414164371814629418) (lf 8043699250522946633782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 981902373625217110) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 909804095509413900) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 1035911484293300248) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 1117002666804314170) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 126452293779558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211615) (lf 936849888703545382) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1646745) (lf 1116992772475125814) (lf 1646745) (lf 1646745)) (node (lf 94569476931722) (lf 9150593961442522431532) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1116998268758081600) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 138001058660388) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 126453166243942) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1008905281033994292) (lf 12148170915) (lf 12148170915)) (node (lf 16510599383) (lf 1008918475173527628) (lf 16510599383) (lf 16510599383)) (node (lf 3285391) (lf 1130531064717836382) (lf 3285391) (lf 3285391))) (node (node (lf 12684845197) (lf 7822320290746845429784) (lf 12684845197) (lf 12684845197)) (node (lf 69823216672815) (lf 8043744286519220420662) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708908190) (lf 1035945570495938646) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 936845484885409814) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 7896026213243641315372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 1008926169741606970) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642341) (lf 1130507969470382092) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 1071950177185087530) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797121270128132100) (lf 963875879145439243) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 846771849111306380) (lf 819754092120686644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901350691461298487312) (lf 8043744296414825070664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 1130531060959739942) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 7895981166252251250712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 981884780365168694) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704851481) (lf 8412679184486756958292) (lf 5704851481) (lf 5704851481)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421857) (lf 1008906379606097974) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 1026940570264436826) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881))) (node (node (lf 99517413499013) (lf 7379562415175108132908) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416069) (lf 8456585274) (lf 5436416069) (lf 5436416069)) (node (lf 7449960523) (lf 1130517865612050452) (lf 7449960523) (lf 7449960523)) (node (lf 3408255) (lf 1044942878038360132) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 774702701744422923) (lf 127555697705030) (lf 548869)) (node (lf 1368103) (lf 864785693971841068) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 7896107289032050409536) (lf 14027399365) (lf 14027399365)) (node (lf 876645) (lf 137999715434518) (lf 876645) (lf 876645))) (node (node (lf 13758472325) (lf 105561572507659) (lf 13758472325) (lf 13758472325)) (node (lf 4228259887) (lf 8412535051706494795828) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 9150548940839411433544) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 1130511270018580522) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295408787) (lf 774702705905336344) (lf 14295408787) (lf 14295408787)) (node (lf 855785096552530086) (lf 100063074795574) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8120770585) (lf 963886876946251860) (lf 8120770585) (lf 8120770585)) (node (lf 3195157) (lf 6125012663782550487052) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744801) (lf 1026920778115612726) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 119855224012890) (lf 6913024067) (lf 6913024067)) (node (lf 3342661) (lf 855785095008075808) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 8191291221909447508030) (lf 1597587)) (node (lf 12416589991) (lf 918828890439909420) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 954868681635692608) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324303) (lf 1130496975293464602) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 116556688949259) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 8412616116499787612212) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1035937872572366920) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933496) (lf 138001461477438) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84023517546404981246148614) (lf 7896026202248525037592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526453) (lf 7822320307239519846454) (lf 12953526453) (lf 12953526453)) (node (lf 9224362949183415074970) (lf 1035944470044786772) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 8191120057635816423436) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164884619280) (lf 8412724187497681911832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 1008911876090232890) (lf 14161633475) (lf 14161633475)) (node (lf 1099005867797004484) (lf 1035953265735155812) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260753) (lf 101166076182564) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432230564) (lf 963864886713696300) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990906280989769868) (lf 1008911876761583680) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856716849) (lf 1130507970812559392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 123154631475296) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 8486466143189543338036) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653250196) (lf 963882477557563468) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884026638398) (lf 138002668585030) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404368998033136959498) (lf 7379562404179991855128) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 918834387058524214) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451415) (lf 8486511197877514797142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 101165002047508) (lf 3326251) (lf 3326251))) (node (node (lf 2617548835) (lf 1116976278525575192) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 112157300195386) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999206) (lf 8456634474) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490145) (lf 7674701309857208188966) (lf 3490145) (lf 3490145)))) (node (node (node (lf 352267) (lf 117653516009483) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 9150611975841031946284) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 8412634141893413404744) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 1130531060825522212) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 8456585227) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1035926877858742324) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 1026932873683042380) (lf 5839167513) (lf 5839167513)) (node (lf 3449251) (lf 5903624713299868942348) (lf 3449251) (lf 3449251))) (node (node (lf 14832377997) (lf 900803495874592792) (lf 14832377997) (lf 14832377997)) (node (lf 105565935550638) (lf 9150548930943806783542) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338081) (lf 117656200806486) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 127555697704982) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 819749697698054188) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1026943867054456890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 1130525561656688652) (lf 136904835916005) (lf 136904835916005)) (node (lf 3252619) (lf 8781695110963702595632) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 981868287690473479) (lf 1044949475108126800) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8412616112101741101100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 900825486107148352) (lf 58829979623499) (lf 58829979623499)) (node (lf 925773) (lf 16845832214) (lf 925773) (lf 925773))) (node (node (lf 139275) (lf 1035940073810214988) (lf 139275) (lf 139275)) (node (lf 7449468971) (lf 819754096684089396) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 981894678385999944) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 7527082313574408159256) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974287311014) (lf 7527136373262611120182) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 981901275455766612) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 7010456379322219577356) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 8412679151501408124952) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 9150620988537844842550) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 8486529217773582450784) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 1071957877122252832) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 963864884028997643) (lf 936856480001867844) (lf 1409392645)) (node (lf 15637880999) (lf 8486457131592242069548) (lf 15637880999) (lf 15637880999)) (node (lf 44535388921925) (lf 8265105220901695832128) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 1130511268944838682) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 117656200593419) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 900818889976905780) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 109958679838792) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 138003608961118) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768341) (lf 819738702179123224) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 8486403093894271664182) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 116556689129556) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 792710504929165324) (lf 3227941) (lf 3227941))) (node (node (lf 15100813471) (lf 9150593950447406153752) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 105560632983610) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867796758692) (lf 125351842627684) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178841) (lf 8781415882289246978086) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 963869285632622644) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 981879283881033772) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1026926275271098432) (lf 5436465227) (lf 5436465227)) (node (lf 62129454063665) (lf 1130517866417356832) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 125353654616164) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 6376054807) (lf 8412697194487219961932) (lf 6376054807) (lf 6376054807)) (node (lf 141303889002688) (lf 1130517869235929162) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14698111123) (lf 8265006119719660945432) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 8265096208204882935862) (lf 1548461) (lf 1548461)) (node (lf 123710025195735) (lf 1008923972731666518) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 936849887495585812) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 981901273039798330) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1130488178260787212) (lf 1908841) (lf 1908841)) (node (lf 3228009) (lf 8560289140584953397286) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1400971) (lf 9329000506) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1035922480751755308) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 7896161336625625464904) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1728691) (lf 134702523793446) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 8456634375) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1116991671688364084) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885321) (lf 1035940072937799756) (lf 8120885321) (lf 8120885321)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 990879889287708812) (lf 8043699234030272217112) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015575691422) (lf 8486484158687564480566) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025212113) (lf 1008926170412744794) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211583) (lf 999903577189629974) (lf 3211583) (lf 3211583))) (node (node (lf 125906229436579) (lf 963864884029112364) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 125351439925306) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1130491477332590612) (lf 16712016103) (lf 16712016103)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 1116976279800709144) (lf 1071984267011932264) (lf 1138821)) (node (lf 15503581351) (lf 9150485875051465343020) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 8412634137495366893632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 630829) (lf 138002265882646) (lf 630829) (lf 630829))) (node (node (lf 253963) (lf 112157702848523) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 98963563167796) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1008916275210747976) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 1130507971886301232) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 810731502924365848) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974297) (lf 8265006136212335362102) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 1008922872280514644) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 8781343810401557757964) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 9150548914451132366872) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 100064014712886) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 1035951066711900256) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 8560145022098342395936) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 1008900883859898412) (lf 999910174259494982) (lf 4630683653)) (node (lf 15637815461) (lf 954857687458938924) (lf 15637815461) (lf 15637815461)) (node (lf 5436448781) (lf 9150548936441364922432) (lf 5436448781) (lf 5436448781)) (node (lf 16040706222) (lf 1130525562596212762) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695903) (lf 119854284357643) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 7896161325630509187124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704818709) (lf 109959619412040) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 138001460543550) (lf 2105533) (lf 2105533))) (node (node (lf 10805780629) (lf 918817891968040984) (lf 10805780629) (lf 10805780629)) (node (lf 16711622809) (lf 900819989488533558) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 8265123247394833252438) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1044936278015803404) (lf 3260711) (lf 3260711))) (node (node (lf 15100813465) (lf 1026904285441196056) (lf 15100813465) (lf 15100813465)) (node (lf 112713432342723) (lf 1008916274136809530) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 125352782200932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 882806693175001126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646725) (lf 954863182198259723) (lf 1646725) (lf 1646725)) (node (lf 90068884532267569981440010) (lf 8412724198492798189612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1035933474928508992) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1130494776941264932) (lf 2007267) (lf 2007267))) (node (node (lf 1712273) (lf 126450951569419) (lf 1712273) (lf 1712273)) (node (lf 3959840803) (lf 8412724202890844700724) (lf 3959840803) (lf 3959840803)) (node (lf 14899929298) (lf 8412724216084984234060) (lf 14899929298) (lf 14899929298)) (node (lf 3227907) (lf 1130525566220091472) (lf 3227907) (lf 3227907))) (node (node (lf 12684894363) (lf 9150449835259330035736) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956087) (lf 954863184077553718) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708973774) (lf 1026938371241181270) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391797) (lf 101166210138134) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 981902372551442490) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642343) (lf 1130496974353940492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244399) (lf 855785095679164458) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9887797105876965343236) (lf 136348770959418) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498580123812) (lf 1116987273641852972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 62128917192777) (lf 954873079682203720) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007253) (lf 1130514568285077542) (lf 2007253) (lf 2007253))) (node (node (lf 46732801155093) (lf 7084324427007554584600) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 918834384642457654) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967253) (lf 1117004865827897420) (lf 8120967253) (lf 8120967253)) (node (lf 3326221) (lf 666609715362562060) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853150860) (lf 918817895323631640) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 175926223028256) (lf 8412724203990356328502) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 1026940568922259546) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 1044949469739221014) (lf 3408193) (lf 3408193))) (node (node (lf 12148056197) (lf 94565114003500) (lf 12148056197) (lf 12148056197)) (node (lf 5436416071) (lf 126452293746746) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 138001058529300) (lf 15638241481) (lf 15638241481)) (node (lf 3416479) (lf 107764488126532) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 819749699509993516) (lf 999903577189695550) (lf 1204363)) (node (lf 11879637157) (lf 8412634126500250615852) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 7896161332227578953792) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 138004682096662) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385055) (lf 963886874261880843) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 864790092018352180) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 1026930673317609544) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185273) (lf 1130517867491098672) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7822230218758660702340) (lf 819738698957897752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136902151184567) (lf 864791191529979958) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 1026937270387376212) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7453232280287582666764) (lf 3277083) (lf 3277083))) (node (node (lf 35736342700049) (lf 8486484142194890063896) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 918839882200645690) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 123153758896224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 7010528450110397169700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1351813) (lf 94567328989228) (lf 1071984262045827142) (lf 1351813)) (node (lf 1515697) (lf 8486466138791496826924) (lf 1515697) (lf 1515697)) (node (lf 112713566560397) (lf 981890279399964736) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211025) (lf 1130494776672829472) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731789) (lf 123154631311456) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 954862085505450036) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 8043744298613848326220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826438225983) (lf 1130531062570352702) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165808427156) (lf 1026904284635545624) (lf 101165808427156) (lf 101165808427156)) (node (lf 1414164371814629402) (lf 8265060179407863906358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 981902374027870294) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8191264172823892541452) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454617) (lf 1035911484695953432) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 109959619084346) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1117019159479058534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109961364504708) (lf 100064014286859) (lf 109961364504708) (lf 109961364504708)) (node (lf 95668988559498) (lf 1008900882987483180) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 105561572851776) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1130507971080994852) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 135254830145746) (lf 8486529206778466173004) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293443) (lf 1130534363252768862) (lf 3293443) (lf 3293443))) (node (node (lf 10805747853) (lf 7896107267041817853976) (lf 10805747853) (lf 10805747853)) (node (lf 96111964126363120197550110) (lf 8265105215404137693238) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 117655261233238) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408183) (lf 104465953177622) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 8043600165833586163756) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1026940568519524410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 1130511268005314572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391859) (lf 855785096081817648) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11611021453) (lf 105560230330379) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580074636) (lf 7084369478396991160372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553901350691461298454544) (lf 8265105225299742343240) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 1130534359494672422) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876947) (lf 8043555118842196099096) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 1008906378532044854) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120868889) (lf 8486466160781729382484) (lf 8120868889) (lf 8120868889)) (node (lf 3260687) (lf 8559955859918876213260) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 8412670144302153367576) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 9150593966940080570422) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564843680) (lf 1035947768177016922) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 936849887898239002) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 7822284272944942678060) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 8456634426) (lf 7047028805) (lf 7047028805)) (node (lf 7181459499) (lf 1130525562193559572) (lf 7181459499) (lf 7181459499)) (node (lf 3441023) (lf 1071964475802632260) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p31489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c86b8a7b06e2436453bc0b905323a9453b8e5507023aca53dc5851d26434486b836b05460d9c04e86690cba387c1868a2506460c8453d84f31219435e333865d0332435a86cd0d121b2436e1bf8eb2a1b30dc42c28e9313f629d41278849013a019c75290d90332064476f8e5514c2031484e50d986e2161474989fb14ea093c4248067013a3a947618edb0d621ab435586670cba0dbc18d839b20c2435e76f8ecd1c3e137c2698a468b0b01bc2c250d3887a109a868d0d1013a1aac70f90d31dbe43641b580b9053e158474984c9144b435c06f80e5144943668698edf1c3e013c868809d0d560dc486c80b905020a6414f8ea51d26019c53b8ec31caa418476d50d9a1a2436283bc07120ed43661b7831b1d65435e027836706d60bec14082a3025639fc38a81cb041243563708738a1a7151c29e841706d2199c32e84df0c0e2902868c6b10d5e1ab435586670cba02bc05b8199032a064476f8e3b0a8e15042898ed5084e137c51d8173087a15f2700c739014a1b843804585853e096a04ec09d0b0a38ea04ed0cf1caa025c049815302aa38046f5802f00ea1bbc36a874b219e39540bc809f012602741b5837107060adc75250cd8396082204ec179013e027435580b101720a8c14f90cd1cfe3a4c76f81cb0ac2157426490d106ce0bec10487370dba1c4c2c28e3b02a2037c0738e1f1c0220e609881268b0b060c70f44178d5616141b38a3d082e02c405a80b905020a8c14c829f1cfe3a94749805100ce20e48668edf0aba43460de8e55219f05f470f50cd8316387a41cc3710d56199432a8a771caa3b0c76d90611dbe298484e80c11bd620e404681b50882017c2fb85a6a13b0adc82ac0a50e921fcc37c4ec381920adc3a486d10df202942288ecc94ef1aac06282b70e921d3c36886dd0df21ca40528a611dbe29a62ae879b8ac606a220bc585147a0d9c35886ad0d56199432a836f015e02dc0bc8199032a064412d8edf1c3e38ec749804f01ca105c76a842b074a169c2d6823b046e0e6a20bce3b1caa298403286b10d5e1aac2898a4f13e2093c0a3817302e21c6c38f8043011a1b5436e842d0df61e6c20b80a50742031c76184411db5298622e8ecc947b02a4055836e942f0e6c1b548398cca195401f80410b591616356865d0caa161441c8a3d0d423b8450b83fb1d9928f62c285f514e616144fa4a258dd638ea41cc8390be629cc4fac60514ed20e635686ab0cca197432a85a70d420f141dd8a7314a6211c5128429081e3b523e5c1f921191bae35586e780da05422c2c8390cce199432e83511c3e161477085c509b61b9c2688ecc8dcf28fc2eb8a428b0b387c333865d0b9e17fc53a86e7143217a453785850cfe1a743f486eb0f9616f426884db148d1b9e28384ef09f6243452390a7146d17fe33e905486d30d4453483690bfe299c33e86c30ff21bac3f486e710730c1475946e794d219f4332865d0d3a173c2e28a610bae29922ffca6906a20da42ff86c70ff21bac3ba86ad0cba195485986a514060c941bb89030266387a2ffc6ab149629a4333865d0a7a151c26c8a3c86d317fc53383670d5a197432a909c86cf0da405a83668bff29a44f1868913ea1aac5258a6310720d4436187fd0dca1f7c2ff80b50dce0da22ffc2d504b60dbc7498199032a3b7c71d85110bfd1b9e4f18a6906a21a2436189f505aa1ffc37387611d660e0419883031caa04cc48150cb854e18ec05b836a8ec719dc1e18537097d1ba63748762a147428c3b250c98cee1a92863c6730bda1a82040c0810895431633e86c4a137426c3b250c385d643063f590bf8fee1d5a85dc679217542f63f686e70ef20dd285dc2db05e542e60cc836b216f02e42af50b581e60baa859c6930ce61b2c18f86a4a1631fe4375875505d507560ea802aa15f1bac3ba50ad8d121b12855c1a106ed42a63ba875d8ff61d72853c677094614e408784c08eb31d641bb86e70ef142963fc90a38ff61d52850c2cf05d5427e0908302a13b0ccc35247e18fc2194284dc7fb0fd142660de8580a12f1b9c3b08302a12b1fbc3ac50598cca195c82c509386921aea24cc29d04b1123e24780ad0931424633a85a6a11f1a241ab83008ae311443278570a11b19e4193834505e1422e8458ceda11a17442ee8ceca11b33dc2e98ceaa117339467185d719bd1aa636486a8a1131cc43f98748a10f02a4056855ca10b0d1c35d508381a604dc02f5081800e000c000845107ee13441f2812520ff1e3c83ec7d90e2541ee0c9855ca0f302cc01541d583a60754338507788d210aa83ac6910aad41ce23680baa0e311940c985588ae3001c00083f907ca15c423d506f8d961aa2836c68f0d4d11f6227847ca0d715042b650698a66112a833c6730d5141962b9906388ca125a82ec4790ae31e2426ec7f30f41135e26e866109ad15be2b8856f0d75156e03883a520b9155e2ad80b70aad41860c9857308ca157282fc0d7080e017a82ec43b08c6108a0f7c20303de00aa2ffc6830bfe194282dc53b069e1aea82cc34920af14ec35d448d890a123405d50558d3a1b0c3f490538ff61fe2828d0511a2e13946a5505189d613dc681504f894e12a4015504d85aa0d4c19e504b83ae0a7410e45158a7e128428a5049a09213ac2778c08a093301c2808c2ea08f411c594850116bd411e27584ef1655) (ReplayFast.packedGroup 6 0x1ac04e8225012239b41498051038202d40bc81951c52019405286fd0db21cd474a82451d4616d410581c50396097c74041c1812601ac0488e6d013a20e40e082a29cc719a432e829f06d60dbc18d830c907301940338e291d021bac14f86dd804a097a151c2250526014405286fd0db21cd415182fb06de3a5414f8e810396082c2da82451d450a8e0288209219a0714740829f04bd070641c90f302aa390a049c09d044a0244736829300a21aac86f8dd90b0a018c740809306ce0a8c36e81c1014a0dbc05c88391c8638340c58ea1107706f42ae483982fa383236ec1cb0526014437e86d90e6a082c182c5bb1d350a8e04983671bb202fc72183811d29024e048809d0cca19742e680928383018c0bc8191014a02fc721409383823a7c73690df0b0a3a040e5829300a20bec10487370dba1c4c39a86d90dfa376403182250d5619a4333865d0126029405f8e4320c23a841868e0d0472091472d8ea304d216d426c84cf147d089622f8e9a838339b486f85851d02072c149805105f6082439b86dd0e261cd436c86fd1bb2018c0618455014a024e0bc82fb1cda014470690f302fa062c3758e431d42037c07390d11bea132441c4091813a0a8c04890df060a07040bc836b06de0c6c10c8e950d5a1ac41cd837102f2024c14780670d56376c132883b056e1d243a586d10daa1cf4377822520c2036c87a80bb02a6118c03a8005005e094c3018dfa844b443c32386451db208948848e62a21f29b48888a70909b26fc4e486251385070604e83050122437c151910f032220cc1b5836f04323a546ed83710d56099486e844d08aa118441d80bb01b607042ae8ed69077213441f8625107544463128a78a21f0a8c35886ad045a0e6c1b581991d2a0a3c0338ddb04ca03047578e0f08c2013c05286f90da21d2415c864504623ac286ec06704ca030487443058122437c2c282a3013a3a0c18290dd06dd443606f80e51092389a87cc0c908aa43e215dc2bb0149442e3018eaaa21303040188075056e441e37787f50e95441603884630175440e58389e7049a2e4a87dd0fb014944063f38710a1ff318462d862518ad43f638887e70df943ee37f907d024502461118090a1f3029432382bb8e020aec87bc6e10ea143d687a8e370316380a87ac183030e386a874c289213a013c50bc0531c29027e03280671c4d0246151806b21b6027435886ad0cd2199c13b8a1701220dac1b78371060a027c1cd80bb02aa057c07890e91d06383c74a8e2b051e060c032844d00d6199c332804f213a0324756803b08c6023483c8441075543ce71481831c1943c671381831c1543a674a90e19cba098c74150898fe61c32048c091045a3972048c091211128960278a24a11308b474a4091813a0a8c03590db142e43740e48191032a06640bc80b70d6209dc332865d04c60244182821d045e170a048d0e100d61aac04880c50192422472790d31c994386147806721c21d2436886f91c1e3abc027846101494386147806b0d560ae43238e0f1d5a013c84490d31d5543760c88195033205e47408e271c163a3c720828900ca013c23080c5014a1be436887491d060a24182836706e208bc15e86451d211c7e3ec871ea1130a3c03386ab08b6180c52782530e7e1b5437d80a5018a38842898e50942f1ac415186ad04220d9c1b78191045a0e6a04fc6b10d5a02a40668a16813b1ac404e90e100d643a404f82a3211209dc86dc1d704bd422604f90891d65433e3c48722a1130dfc1828366813f43a47348e7f038e014404e82610d62436c049809f02f2433c72a8a771d4a09dc14f836f06d60bec1b89088a1b7437475290f121b60d9a878c6690cba43be11f830ca1bb43a47348e7f038e4384035809d04c21ac41558277053e097c01288491c76019486e90ed018a39544198eb2a1bb0a7c870806b21ba113453080bb03323b7a876c28500a2029484e86fd06e21b641b3873505f60822875d0cd06e20bec1b350e984723aca844c2b721120822872c31b0735438687080af21c9438604e90df0d624384873c23504f9439604e90df0532436c1b550e38fea1c6a870cdeb013a437c53b8e55017e433c14c806304c21aac137825f1cd200940148031109238ec03a86ed0da21c64870836b016e06642158edf1c3e3b540728513028d438604e90db21bf1ac413d827f00de0a7c86b50dd813a1ac405380a901560dac16480cb04f6436613f90d783a2097a868c1910d5615842ab80b9037a0daa3c4c7f30f1129ee38d87f50df529de0c8829907060daa04ec09d1d65293639181a6813b027411f8ea4906706441c0836a813b161474988330139289607280a50df21bec37e86d10daa1b64391871b0e22069c0a3853f024921260ca86ea9067098c11c8e688e0f082420bc7130fb21cda1b4c725049f1fd4383409d8d5621241b4824f06d60a8c1b3809d0b0a3a4c334865d1c3e0c3451283230642294c27988fe86d31aac333865d03323b7c53d8e1e849f212420b83690d621ab435586690cba29dc1b7831b061a0864526824f073608ac52885d11dc1093e70f83710b0a3a4c355884913e2293c1278833013a019c333865d07063a947618edb20c23b7c53dcecd09be134c51c4a7786e2161474986ab109227c4527824f106602740338a76909302742c28e9300ce434442489fb14ea)) (q (ReplayFast.packedGroup 6 0x437a17ec1c104ce023c048809d0d56199432e82fd00e217344de8e6b21bf0a7c12f913d00524344215831b1ab302dc1b749bd8cd219744de830d222a35624dec6ab00e2013c144914706360e046ac80b9053e10ac7448e41004e0e7422f85bb018a05f44248b8b137a04841f6878d013e44726acc6ab00e2199c32e836f016e066421584df0052097c2dcce891d1e16ec2698d5885fb3a2c73b806f053e096c12f913d04c200940e290d11c9a212418d80c502fa38cc1b78065033243b42308ed08383099c17e8eab01220bf4868913d017202c41b8809d011e1aac2158027109239c432e86650b9a0a242dc8e150b7636e489881c104ca37322dcc2891d5238ac22f85bb030643746dc91310382376a17ec067011e024404e86650cba0e0412285c5107644cc69e85b902fa031417e845f1d9520ee73e86451cea16cc6dc46e588be39d2133c08f01220274372883b21be180c87580c504ce0e0412285b884cf1b9486f81cb013a180c0288069011e0a241b382fb219a1ccc36a873f04ce094a875c09d21be180c8a0883b0dca116c034808f0512024417e817d030643ac131826522920e048a6823b1c4605546e9514d8cca19742e2914b056236e42da8de902aa38e28a5cc5521fe188462f51498b7208ec71e50eb83960144129873d0e7e1b4436a87490e6643ac15b514786620c841b345b98cca19742e28d3d1ca50bf60e58051051243b405282630df21bf436886d90e921cd487a90cd0b7216d417d82fd06ce0dc41998327057a18845768dc9228b0ba4886d0c10d39437e8a0883b0dca014404e845b00d2023c14490df0b0a451c8868e4102fa029437e86d90e6a091411c8e911cb216d40e3820aa21b0274047806908b61b9441d914121be451c8a28585221a0144144819110660e0405c836705f645240aa8dd704d608e472c514980d21aac8788e27014a1bec37e86d50db21c6c38881470256144c26485611d1d451e2c280bd018a03240608e411d1a375c0c88381027a00ec02f806b011a121c0e151458b0a451c0be90f1228a39028a3c051051243b482a81c70c8a396411d8e90a28b16140ca86eb01ce37cc0288289070205541b38dd705f600bc03a86ed0dde1b4436a87310e96083415c861b0c4229d286fc83b0d62437c8a1c23904ed437e86f806b04c2450441d86e5013a116c034808f01221aac332865d053e097c89e8025038a21248a190ed018a09142e28e530c8a16d46c08db9081e022c675514382fa060c710514190761b9404e845b00d2023c04891411c1601bc14f825b04be44f41308025038a381442480c51c0605ec87651418c060914899c6650cba171470e8d3d8c8a16d46dc483b9c1e0244868913d0172064432e8669061a0d9c69e818b0d5620ec7574d3d8122434489e829f0cba19a4186836706e2027422d808f0d56199c741860321ba376c0aa8e2b22664184757851309b2133c69e5133813a0244868913d053e3a0c30186e508b601a404782891d5a03243239132a27f098c6e95083807a420a861cb97172618845c546e581221b947384e578d56062c41d8e7a8dcb0274048808f227e39ac30183511cae38fc1c0836706460c5412286e48eaf430c34e46e58cca197432a85c51cfa19146dc8bf91b8a2ba487f85d305a20ddc6d787770b521b940ef875705d1395e04e8091011e44fc7358e09009e116c0348289018a05f41228e7d0c8a415413182391cad44fe704804f08b601a4144806f053e096c12f8261004a21247128183227a434471f80c520aa09143228e7ca27b19a432e819110660c341b7513b9cee16ec76251398fea1bba82ad055057144de06480c11cf2024c6ea5133839601443558d8517f244cc0a186d1014a1d2437e82bd0db20dc439a836705f6433289ac6ab018a032471f90611cf144ce37c873d014a050c12b513180ce01440e590f5225f094c399912d8fea1cfa895c1bd0735447e02890f48383098c130806722220a2435886ad0d56191c322912505620acc1268c551b7a35fc88f862301a2024c0e080a50286152c7118e391c6e08ec830839a838301ac03391110df61bf436a86d90f2e1cd487a8e751cee395c1d18419008a070288fc067222239e47638e3521ea117c88f8734a1e743cc6dc51298df21fcc3765127818209ac15c512597ee18745f951238d621abc01d803d02e929be5358a6f0c3a29b2049c4630125448622d845f1d89447e36c81432235447636c911b8dfa029288cc0a507ce1bf488bc7e70f19445614f8e82a2271ce43e08790a22301440298e74a213071412f50f58396082a869c465044a014435580931d3a398e2b084c91d3616ec41cc3a307d90706216808c812701ac35590d2811f024404e8093011e398c0e080bd1d2a00ec7368e81039601ac112829300a21ac4332865d0caa091411c85c51d46396c2d482770b6a023410587350db21f5c41c8e9f0c8629b431590f3849a2fd241cc441087a3a6474e859f0c06369a047ce0d038202f40478093013a08940488e6d052602d405b8199032a06447508e291c8603940638e9f21a2091411c8ea30b6a20e2868c6b10d5a19a432e830d07360d9a41cc03b00d601443588e5b038e082c39987390daa1b843698791107200a41ce825f002a09dc01c808d08823a6241cc6ab08563a7474d82a38746134c1f641c18126) (ReplayFast.packedGroup 6 0x1ac4334865d0d5a451c89f835518ba1e74036830b163a0e4c161825b1d051e761308e270f3a01bc879513f86a23a1a879c1c504b9317632a866521e60c6c191831518be317454e867d0d3a0ba42e781df0b5244fa879c6550cca2e5c58e90f306660ba45ca81df03c219f434e8b850b9e16a28a3d10306a219a432e82d7228d0b66334865d05b20d44881834305ae0b548a3c2d10f3a3a1c1aa91472292088487983111639452603686b10caa1aac334865d0d5a0c2c58e8a8b072a0bcc0c780e702a1451e334865d228e43cc846830b1515451e35886550cd22a7458e831505e11e7613086ab1c4e01bc12e825b003600a40e881d7015602e41408297054210ac7118e251c5238ec719826b00a20824034845b1b9e1ce404687c1085a1c043ce8419074238bc2208e350192191c052835b1b8d450632a8665048216a489f8b1d170a0784879513f86360c5454e81e1189d44f617f8e02a207440c89bc359221d399e0f085dd1ccd44ce124838b02aa0bf46ec82691cb5443e3088dc69b3f1ac4356823306660cc41cb8dc9138a06f42828d9ea2070d4435886690cba1ab47438355221e440c110823306222c741998331072e2e5449781bd0a0a2dea881c2610cd21974881510f84c219a432e910f22070c2c3089102a21f443c58e833306622e54497865d0cce13cc26d8b62a21f195433486650cba0c4418d822f0b5218546274e878caa19a4332865d172e0c2c1888221045e16a430a8db285b31ac432a86690cba0cfc1a082d905aa0b4412580f9172e2bb418a82f305e23a1c72b830a9d0f19a432e8e2d221e0c34743821f012103e607c808f222b38ac386c23f047238a41318e22833b031c052819d08f103e67168e11222a37740ac81551bf2391c0978e1102aa391c0be81591bf2013c091870d0e261fcc3ec87050e6e03e48668035223b39cc1118e5ea22b09a41328e5f046a3a5a07cc15901f237e2887ce2b21e70c6c1938a8a811f43c435886af032a395c75485b906d6023c039817714ee3a52878c2a705320702047c1951cae1ac432a86690cba023c161837f06de0bcc186821915d218cc57290ed8c420272047c1950d621ab40478dd9054e05542dc839a9d530654334865d0556070415385b906de3aa418650eb85aa0d6419f50e9854e119c31b47f98ff61fe486250df85a20cfc3b287fb0fd21a7286ece270c0638ca2a5c44d08d6119c236854b213a032476b8ecf0a2638d22a5c1430a9638da513c6ab14ea29545238a2709a6103c7624ecb88da18da419c83305561ac435681c1054e3b2c1b3836f03220e6a765c8331d9619a432e830ca1a3119c05d4e59a22239ac744820d041216dc0e38e91047a3962865c5b10c653b2e15581c1054e1ac43568e87073606441b78ea9843218ca743c3670432432a72bc0e7109137c66f8812f1c0d20ce41982a70b72384e05b863690670aac0e046e185a23a1a17ec2fd227e375a36cc37105791b560e585bb041d1b463f3873485fb09ac1328e5884cf013c05290fd02550706048809d0d56199432e808f0512099c17e8e771c1244dc038804f0b9a39d422f86d10daa39ac03381c106ce0bec3708e3f032220cc05c842b004e2124712818301ca029437e86d90e2204ac26484d30ac239ea370c06708be013c144817d048a39f432285b321e641520e0c2fd0122099c73b809d011e1b4436a8e6b00ce39d422f865d0cca173489b8e0903820dc41c08e3f02fa09148748e7d049a19142d98bf48da339d422f8e09009e44dc14486690cba0c348688367032244f41b880b9053e395c73590dd00ce375405280930df239e436886470e920af217ec09d011e0a2404886ab0cd2197402882fd061a43441b3913d016202e414f8ecb0856009c1ce83a510923aa470a8e131c16117c2dd90f50e721b843c883f307cd3aa604f837100a20a247418ea91c56072c22f85bb0306082c86e87351bb61b6404986fd1d5a3b6606480a49d970bf41338eaa85fb08e417e4e8785d2428c19f4a6f8ff61d924dec6470c8a3b6241dc5b50b763b2a17ec1c104ce023c048809d0d62199432e82450b8a0bf47308e670daa19142da82771cb243cc53742fd8cca19542d486b105fa1b5413b883b0c8a186c748826314dd20ee038910f04c609ac7448dd71d2216ec065803b1b5202342cf843f1d0d1b5603886ab053e097c014842b016e16e61b5831b06dd0bf60e3805105121ac489d8ed305fa082c53786450e6209dc368829f0e9244f415c80c51c990bf613082630b0a3a2a0e0c267013a023c14480910cd219740e08367061a0bf42dc8e09226608ec70a8e070b76098c89845b98122023c0e0865d0cd20d9c186809d0cca17342dc8245107516e6048865d0cca0274047826703820d9c17d8669061a0bf402785cd00ce0a240e590cd0e661b5439f8253048a452c69e82b11d9616ec6dc42fd813a0bf42dc8e8b1cee01bc14f825b04be44f41b58261038a39340bc8199032a03147688e3308c2019487645b9809e0d9c17d809d05121aac332865d00e217342dc80b9053e10ac7358e89004e117c2dd884918aa235c10690f10e6a1b6437e87d7014a0ad431545b98d5601c4333865d06d602dc0cc842b09be00a412f85b91cd50bf63558e171c1601c414f825f06d600a405b842a8383099c04886ab03820bf470b8e0b00e2))) (q (q (ReplayFast.packedGroup 6 0xa8421582b91d823ae4323845b1d760294830818b1d7908ae6ee80631d2e3a1414182530396072488e42219d2e1ac435586ad06e20e5c0c7815102aa00940738ddd1bf2018c060802f00ea1bbc3fa874b056e0a04141825f1d0908561bf86b10d56199432e86ad045608542a5883307260e5c199818f02a2055401281bd04f609fc12f8221047607d405c82a10b8a15746cf824b0d560d645b88b9516f62e145c590c30a82174c822424b8d562ff45f18bfb17d22fbc5f985410ba63b7210ac37f0d6219a432e83110616085486d8221063609dc16c422b86fe1ac4334865d06e20b643b283110616085486d822a836703e4716824b03661d961b88b1d1cce2ff20d9c08f01f238b4125854b044e1ac435688330726450c35686b1044e03e4716824b10660e5c0d98e29011e0a741508e251c7601443fd8765227a2e5a3b2c2870d560d641ad86bf10b238dc87c90611c69092e0d982271c5203e47168287011e19a432e82fb042a3894184805106360c54190824b04920a8471d87651c4205fc1b980c510fe427422f8e308ecb38ec71482870d561fec3b28c5f06b61afc71b90611c6a21fc87c47fb9c7638a43558bfd0d7e38dc8308e350c8e2fe23b2c6af0caa199c1aa8aed138a0b441a187650ff61d5417580f301ee130469742d993ee29d41aa8a0484970144713809f039644bc86641b381f238b4113808f0d621ab46de8e2504960b641c98397063606ca6dece2d06fe1ac435690db1d5236f44fb8a7506aa281418d83929b7b1ac46de4ea99c5a1ac42a58dbd84ee08847154833963a2eb22a5d0af13ed0b66047822706fe03e435886ad040e092c1b88393072e0c6c16c437f8d6201bc035827b107d06ce35581930366380c71b82ff172e2dc42a08b7a85b301441138e2901f238b4143808f0d560dfc4198b9710b22dc416c87310fe61d2415b80bd019202ec71a854b20c238ec35f8e36906703e489e8e2c86ff03e4716913d16090b6602890cd04124424713424b81f2389471686690cba380c18882ff163a2c1207cc22701f220cc714422b844209da113c08f0cd2197411390f10456092c89b81950b720dac18682c5043229c431990ed14d5092e047822704960d9c1bf8e2a849719a432e822921dd08ae11390f10caa19a4332865d14ea0b146e3836706d60654125830d043e08ac10c8e390b5236f42e88db284971954332823304820c8c71c85a91b9217746d94227849619a432e82d9044e0c447548b1d058a42be53a835913c92c7658e835306b2317a58ecb9706aa2c72754c6650caa0b6411982410b5219a432e82270622397c75f8ea9215e16745c250af84960aac16a90af067d3aa63328655046609042d48ea9044e19746278c5b0ba2172462a50af86ea42bc3b24ea9858a0ccc5388a630bba29ca16cc24b0cd2197418582d9058a29d475489e485b319a432e830b04960b6458e8c5f1d530d6475342d98cd21974185824b1d4e0d541a98b96849719a432e8bfd13ee0b1415f8bad04960b641858ea885b32fe45fe86550cd2199432e82270466090418885a9160a2fbc1ab8ebf0ba217245f9424b86d60654743408f8cd219740478bfd05b243c41259137032a16e4186821917f22fcc31990ec8497092c743c23f1c550b66125808f17fa1954334866505b238b471582330482388c2d48bef03c22a548468315175a399e1ab8b0490df087c18442d997fa19a432e82d906162c144378e87175921be43786ab17c62ff435886af0d5a0e5416182cb031e2fe40aa80bb037a2fa42a08eaf08ca11a42238ead08ea2f1a16ccbfd0caa19a4332865d044e08cc12083110b522c145f782d9175a0ccc1938bfb152a399c5fc42d986ae452a125c08f17fa195433486650cba092c16c90f321ea3a5c8818bad06ae2c141888315044208bc54a8e5b0b5207845f7510384c231747408e0d1d2e43cc35886ad06360e5c582913305fe088473650f5a1e61ac435690f5175a0ccc198839717f625040de850517d143d61588bf8a1e72ff435886690cba1ab41c9830b175a3aa65828e8786ae3a9a16cce2b1c52023c1258e2d17fa1ac435586ad05b202d405c8e871c46098c71382a11c761afc71b855d17f20ac45d681bd072d3a1e047824b1c5a38a416c886f04c2088489f8e25017238b4714828710da21ac71382a90396095c3a087e70e6a1e7687a85858b6218c216cc287011e21b4437886b04c2096c71382631c46088411d8e251c72072c12b87410fce1cd487a85b10b6a18cc71d424b84c2161487980f9a1e2065475485b91d29023e334865d05b21d943fd875501f243c41259103226e0c3410c808f0c660702047d137043243c432a8665043e08ac2d48633013a443c047914f03c2369c3108dae8e1b1a1c2a186c4849703e487882610b0a16e40ca870d1c4d03e68a6879d05b21d943fd877501f23a5c12582331cbe0dd48a0424b8f3a3a9a07cd14d0f3a38b4708826118ba3a141258e8705b21d943fd875504c609946ee81591bf2038407c914f85a20ba28a6c79d2206452e17d913704c231747428ea7228e098c11f8e96a2933ae422d8ec098bb01b462e51479d4e08e472f513f83a2097289bd0f1222b06541b751038f3a0984716858521e74454713479da26e1e7262ec25d04b6009405a86ea8f3b440c1a882d90eca1fec3f4875504c2) (ReplayFast.packedGroup 6 0x1abc35586ad0afa3aec2b48d6ea31f3b7c35786ad23ed2f8619d8be10c062ff435f918e97c3197433285cd1d9a3b7c289824317c147de2be91f71db546368c68ec6a1eb031c87a8254a3ef1aac19d8be517ba15a472a4be18d560cec5f28be11cfe16dc77051f59d9e031c72651639d26199432e8e890b9a478c8b151dda3ba0a341458e72a3bb477474251f38a263aba0a5c251001e072c0a58e770a2639ea8f8d0db0c6547be22b8eb6a3db191c23d51eb86e606928f2d1e51c3d47a674e8e810c063a928f3ce270c02023a8b7c58507c945468a8916f1d01478632e86650b9a3a3c8f191e0a3cb180c70551e39d2616ec73551e19d2639ac70591df8d7e0bfc5c851dd852239aa311c2ff0c45386e23391028dbb01b436e81509aff06240c68e1a96eb39cc04e86ab0cca19742e68eb70b7635fa58acb751629476e1b98b14844b089475251d9889a45f28ebc6451b1547562168492a3a717146c151d18d56191c35f8d8aa39f191c8e6c6ab1b1636143128d8097cb1aac19d86bf17c9472e23684671dad47263558be517ba150c5eb51c7830a061c75e51c5851643323cbc7f50f2d470e03782970175109e0388426a38339ac7608dd49bbb37747608e84a37f029487e8124a37b1aac75d90611c8d16163c887c10e72161410551bb8d5646e62b0865d0cce136a8dbc6ab085701c421551b58c8e41525e2c6af00e610c42238bc4a24b44945fa4bc5978e2f2c3128bc4a367180c582518d9d9e3b6c301918ca3631aac72190611d3d46be7498ec11bd5095638d873f0f2e09528c6c6650cba463473c51ad8c1609428ccc18500ca466212ac33b051a06140328254a35711b48d151a988ca11b476d51a7838a38028d2c2ff1c3d468e1528636a34346847628e89089e45fc76351a188ae1144745917f1d9d467e14382911cd946761509154a33711b4881519981ca0bfc13351978b7638025ffc64717fe46563128bf8a3270bfc70d51918b662fca8c7ce7b1dbe199432e8ec9231b1734887c5bb17e53b0614b910e813b0274760518b8116112a8c4c5851c01461e6f1827b04ca45c28c2c46b0c6d460e1538636a30301bc150825f00521aac235842aa2ff119c8bec2a10c6d45ee76f84d31c3d317e7478dd71d1a144c0498e8a84ab180c62f8254a2f3386c2898e16a2ef1f9c36b50dd811e437471d51758d621abc0b9425584aa185c20c4c5f851a0cec00880130296105412b462389a6099a30fc61f0c46317a890d1211d9a115c76a51738df202928b8c373067627aa8b7d151050e3a128b6c0a520aa1be43f9874922963a141318e5ea2d7027c71381cb1c0145a622e8e30a2b302d405781c5039645628b3c45d1d6d45968b28293052a39ca8b2ce7f05223b028b1c6ab1d0a3a2c35f85131b053806700820aa2c3199432e85cd17e5457e22f8e4aa2bb098412d515b816e02d431b515984be39023efc7f70fbe1942620ce37032638825bac6ab16ea0d4c1ab8be4962b1aac58a8c4106b22e921afc33b06bd455e2c08556a2ab16c431d51539d2609bc73448ab8d5e1974356866700ce018c0348e411bae3a2c744809309a6137c2be8e8d0ad222aa8a8c28d05063a5a6e8cdd102b237ba8a6c4571d91452e1b982bc839f02dc05a821d0c76073c7345109816a02bc866820922123902530c46114c12dd63558b7506aa2bf22a5c18f1c0a06547088373032e386c8a58179016a42741308c5d1c1609342a58bb2a297117470a514188b2029289fce9705fe3832857c0e50306019c19d82ff028a42bc880871ca27b1d945d651378e020944899c7c10e8944a68948e3a84df0744137512f8f1a0f92894c33b1d251e163f38784a23b074413d47938ee61e4a887c06b04e2096a881c29b0c6d43e689480a4a1eb1fd4879c6fb014929ee0528a7b02891376052847f09ba1be2877ce8106763a5a3dbc06f0f6d09be037826f04b943b65c683591b81436e332865d0b9142be07281229d530cec1284e678a7e36526dec1951b3f0a641b54bfb80ce09425f4c35506e92e5e358827f04fa2e5614b825e96e31ff458ec7f70ecd216688087268ff71eac3b986f68fdb1d143e086f4844f089c3bc47b783ae0a7412f473d8f821b7a2a5c0b7032e18dc70d86bf1c3d0dfe01d817685b319f434e422b8fee1eda113c7ef0fd9085638080a4836704bc17540f985a20baa047c6ab011e089c07c837f0366085474b8e11009e08ac72380c502fa0b6405a80b7032e3af42a58e8504be436c0148e7308560a1475c806908b241547538637048a3b043228ebe8a97152c31b8ec08a9711843fd42d9842a38441158e4702fa013c74b837f0d621abc3558151004a009c073817705b23a142a5873d1d821fec226845b08563ae23fdc28300ce031405290550df63a9c32287f51d7e1cfc1178253039639ca39ece471c221abc32e86ad0cce18dc233846d1d763af42be8eb709be15a42698d488a973a5c742828306fe1aac05c842b1d72152c1528e730b0a44c22a5ce971d0a0a0c03380c51d820aa422d90551d4e19141178ebe85b338440be80c5009e1aac62e825f011602e414082a1084e3b0475c806908b6415475386450497091475f422b86fe0854708804f1d2e1aac0c7815102aa009401380e71bba37e403180c1005e01d437786ed0fea1fcc37d874b0e7a08ac12f80b90502)) (q (ReplayFast.packedGroup 6 0x2f046f0833b0396387c13082771c06094411c87450f821c047568e75889e3b6270fc03b00d6034c35786650cba02340db844300be102470cc5c90c61380e358827704723a526f0c46d0d561584264919f030a01947408e8d0192380a5e0c46d0d5615842648051233e1ac4357827b088e386419d8bc11d3e379413289f713e2103c4f64bc180a20614032844f1c3e376406480a50dfa1f9c5e08de09c3f113c19d80c3086246644f682651c19386623686ab0ac213248cf818500ca3a046eb8e8d0182380e22780a50dfa3a243f38bc187460fdc8974a1b80a2467c0c28a1b17820cec70a8ed7089e380a70ac6af0cba1ab4333851309aa15dc8e44e0380ca3a8406480a50df61fd46ffc71b02be0e2c6ff4bc1807601ac069919f030a01943588e811d1e3a3406484590a2602946f586f9027a08e43f9805f04ee1e8412283ef011a3a44216864f08f5286e35886af0d5609ec2238a1b0676379c5e08e9f1dae099428989f09bcf1ac413d86ab1bb2379c28989f105fa08e46f5c6b10cd21974356830907262c525e0c6ab086227b45e082650a263a8250dc6b104f61aac334865d1d02375c7478e8d0a2610c450d8bc119aa0bf41ac823906122cf26eec26f233e1ac435786ab0d5a0e5c151814980a206140328bc5067633bc37d87f50e3605240a280e522f133be6208e9f1c9e3b5c06291409883113c05280c9018e390a5e2c6ad0d5e15f43558e811c823a3c7468b8b86e6144c2b48c3a8717038c0a242a388da16042ae426f8cd2197433382a3015e02d405480b702f20e2c7168e331c4a01a402882911716437471d826f1d82096c22d8e231b9e09840188bc516ea02fc620853d0d7e0c4470184d905fe2f862678b68978b10b421984311c5e38d42038492971702dc8814b439db637ac770843121152c16301913c95fb144c5f2918e94f71aac5828afd081e2bda1c5c93d0cba0a8c05b91030cca1734334838b1cee3b5489d8b8a87170a8c05b91030cba1ac4357866906220e2c0c98be114f6197433285cd1686090c5e28e751cd639f419d860323212f8632e86650b9a1ac43578e7f1c3e3b3412182ff1dc216dc581912914f73b040b9438b8cd2197418882a3016e440c05a80af17c20e2c1218a7b04b52f5e8f98b1497170c4470b82ff17162e4430e8b8c978b0bfc887833b1c152d0e5eb8b3b867646ca1c5d1631d1d0a8e743838b04922d0c6ee826f1cbe00c473980511676452404e8eb900ca4594037829704be071475b83a30b7638440728183002a1b4c3fa86fb0f16029415180c3017e46f475e4b99a2a6430c312861b17312d0e59d838b00de0a5c76086af0cd2199432e85cd0622448487a8447178a39dc70b8ed522760bfc5c5860916852f163578ec1088e01bc14b825b04c2097c32e86650b9a44440e2824921f23b1c5e2823f1ce12f16357844705fe38646e68e1508622f142dd835919dd3b1e760824922a63b1c8e091611cf1454e355915316dd3b1e2dd8ec71bc245862188b450c4a2d228a9cb8b081e2d0a87cc0651c3e3b6c8d791531d9a039487c51218cd219741888b3b0cca17348908e771c2e3b5489d91df1da144861c5806f052e096c59d865d048619a41888a7b94f6188c8b04a7b8cba19942e686ab14f639fc73a8e7b1cfa144c2d98b6e94f7199c32e84df0d5629ec5b78b5d107645ec7664a7b8a263b7c41d8a7aa1eb03745f9c46501752cee1c58ec10d5e19a432e86671c36111c87a846d17e638dc7188e2d1c66389471a8dcf08620c4470184df05fe134c59d4bf3871643d423686af1d82386c22382490d5619743338bf31d723aec6ee8ebd1d6e10c42898e1109be134c65f50f5852e18da5f9c06521ea386c1c58ec10492466c8d08bf31cee385c7628ecf1bc63b4414882ff01ca099e26980c304cd2fce8cd865d0cd20c4488880651d82386c037829704be071412d826104de2fcc07291210a2645861628b14a2433b5c7648e651bce43e61d180310862030c03c801522ee1bc25f9c6af088e1aac8bc8e191b9a10c45e08cd506b22cf25bad0f900f10e2e332865d071643d486e81851d7239cc742809d0c06173475b8b750b76050c5f950f5a1ea38b48cd8d7ea1eb466c8e346238a2645e417f8e7a871724f432e86230cca17348c990dd0cd20c4419d838b1cee385c76a913b05fe2c0a1c5d1930c464374334865d0622477404f8be12376119419d90f52396197433285cd221e39fc30187651ce20e2c5d6510f85fe385470f91e5221d43d619d91212222472c8b08e7f1cf243d471f516185fe385470f91e50b7645828e5c65d0cca17345828b030c0639fc76685b704863b828c9c6230cd219741888e851d1639ac70582ff17af3a4c332865d1d1217348f18a7b8bfa2e2a311c62323ce38ca311d1f90cd2197418891dd013e188c49ec23f1d4d188e333865d2336137c8818e1b0676188c49e917914f639dc7628ed105fe134c57d493d8d562c5457e8bd723260e2c0df893d0242383a53dc6670cba137c8bc85131cf63b2417f84d115f5188e333865d09be113488886af0d5a15f48c9917914f6039473b8ec51da247d431151938d562bf48e491931cf529ee226851322f239448e580e5018e29ea8fcc6690cba0c447428e8b1cd6382c17f8e0b0d561974333919b1d12137c74784d30a262d728fbcebd1c8e) (ReplayFast.packedGroup 6 0x298405286f90fe61c8c2b381a8844b3a7472683731daa1ab435883971d160cec5d68bb3029718745d741498d5a1ac41378397033e467c0c280650d5605241128257029638fc72a91b900a2457c03780b908ca096c7278261019246d2151c5fd1065052e8cf818500ca1aac1b980c5054639fc372814b0aba1e6c39487d90dfe4444052414b9cfe199432e84651cf217340a542a3818a0dcc0c280650d560144151845b014a1be43f9872314d20e2e028806f0172096c130909c854701440628373030a019435582730aba1e6c39487d90dfe029422b8ecc84e7014403780b92352096c1308ec284af1ab4358826f072e067c139825704a239ea139c6ab1caa394428986bf1bd609148eb8e5284af1ab4358839704ae1ab4358839704a20dcc332865d0b9a3b242dd85fd18a9095e0628051233e06140328edf14c2144c0528deb23b61bf417d87e70e6a08e410481c71cd1089635686b1072e467c0c280650d5e1aac7368e43044a3a941288ea104ae0a8c2ae858104e63a6c2dd90d322260aa2139c06f038a071c12e82731cb50aa6028820a85470144721806f0172119412f8e9f1d360714063919684af01440c280650d56376405f80a50dfa1f9c3c682550172398a12ac06f0d62436412d42518cd2197450d41498d5a1ac41378397033e467c0c280650cca197415486d5029245d403580cb0176113423291110b9a0a8c19d918d1cea1bec3fa873f04a2072c12a8e7e84a3094412b82630c0639a472a8373047a2ebc3278ee085473a4c7208e8d06e6052e32390fe829309bc0cf86ad0d620e5c151814902960e2a0a4d19f02922bf473d46d5a33e47a47368e8121de0894752886b17fa2eb41ab82550fea1ccc36a8e9a833f067c15088610e8647c4434c2451d5521860cf82a11c251d0e358826f033e01bc150825b04be074413f8743019a02ec23691f1048a47cc6f54743833e0a84037825b04c209bc8cf818500ca1d0c73b8e9d1c9a01441b980c523b242723a1c26f033e0a8470986b100de0a8412d825f03a209fc0e2874308da032c05d47438d5a1ac41cb86af0d561d0c06580bb08ce15f488888611cf238fc5c58e7a90c301940c2919f19de1bf43f387352196082a3a1c6af0d561ab47218ea10196144c05d84670afa3a7c2b48c3b17ba0d546ba419fa2b6067a1c5ce7b0a26317a151c6ad0d6209bc1cb8e6b02962f120cfc26f233e061403286b10d56067c73b8e8b00a2072c19d82a30e860e2c236855d20c2387c13b82391d550e2e01d833b1cee014474e919f030a0194768838b0fea1bec38d8ecf0ede208609e8eaa8edf119c069876f00bd1c6e064845301490e2e032871b02be0e2c6fd47439d163a7435886ab04f6378c13280c113e209444fd873f0fea1bec05285491da2418476784511d890a8e745833b1cee072c74e919f030a019435886af0d561ab41cb8e4d06e603145d682a3019600ec311846d0aba158c2c0876f00be04b40d587290fb21d0c8d6476f8cca19744f646238d562e945d986af0d5a3b442a0857b174d0a8e7458e9d0d62461a0cfc26f0d56199432e82a308ce067c83080db10c221a4410803b0c4637ac09e8bc08c4721a419d86ab20c2467c0c280650d62144c73d8051179e1fd437d87330ede37740528623055e3abc72490cc8c471aac83081850c460d7a6eec6ab20c245325e7c0651bfd208619d826f233e061403286b10d5609ec6f38265018227c441089f70a26104c73d80a5039644da434c33b01b61aac83086b10cce3a842898deb10d204f411c82771cb627c41348dd9007602340af805f20be1d8c6fa8e99096e2f3a430c0db0d564184233919f030a199432e8e811cd63a3c02884590a2637ac09e886100762f0602f89ed88163862430c0651bae030405286f90df61fcc3fa86ed0e36030403281470472000c17e8074833f0a8c233826f233e061403286b10d561ab41cb819f1cd639b471f833b06e603144308bad174a104c28980a51cf61be42ae87f30ac61c8c0d4419f8d5a1ac413783970546119c8cf818500ca1aac028814b0aba1584264917517820cec0e5819f13da37747018de11c2a0abc72282510e821f9c39a82091c930d5c8a189fa9c2b2eb42078b9f0882121c7248b9d07e6392a701c4571c9537868cc8e049bbb01442338373018a2eb42099188833f09bc15180510296467c35686b1072e119c35585610aba45d45e0833b0992390c4f68de11bba380c0cf90af1c19380e5d6840f173e11042438e99173a0fcc74d4de188ae3a6a6eed1991c192f0635584670aba158c8cf8e811c820dcc062818500ca06a439487d90dfe468405247458dfe02920a5c0510d5a1ac41378397233e061403291750e8a0cec5e08c5f0a2639441b980c5175a104c05286fb0fea1c6c39f814b04c6399411c8eae98bf1ab4358839713db19a432e89ec978319a432e8ea11437144c4f6c31116291d1603986ad0d620e5c238919f030a01947408e411d1e317c06291db08b2029417d86fd0fce1cd472c42a384de1ac435587451cd60cec1518a1b08da15744f68e1f04ee08e473849ed9cda39ac73c86b10d5e09ec2238dd5086209944f64a1b9cd60cec70a8e7a85471d14735833b04de39b435886af0d561ab41cb8e3f06e62e9428982a31cf51d16137919f030a019435886ab00a2377450d846d0aba)))) (q (q (q (ReplayFast.packedGroup 6 0x8e412283051c4638e42d48e2f0b3e092c12880c11b9e00ec3b74251838e014470090550b62098c128863a849738a423386b1049618dc15a82b3054209dc50142739c4a38dc35886550cca19743568667072604f411c83051c4638bc2d682451c72167c71884d50b9216dc2668d50829338dc8b48e2d1afe3894028919f1c5238d4064871b0df21fcc3d081491c5604f411c82451c4638e40e3864f1c020aec2d880b50c6509461508e26829338b46bf8e2900a238dc38d86f90fe61d2406486b10d5a0dc41c981490579067e0a18e2500a238cc034826f1c5a467c714808f1c4205fc1b980c5033e094486e8e3b00de116c05286f90fe61d2484e914b04c2186c8d3825c84a338b4712825108ae38c2128c0c502fe014403480a50dfa1f9c3c6846d0d5618dc31880b50b6215841398e30833f09bc0a18e2d0d5a1ac41cb8e25233e38ac7148e21018a38cc034817f00a238dc8b480a50df21fcc3d0874906e6067c8a5824b1c7609143228e388497014423386370c620a842d8916a833f38dc71080c51c66023c35786ab0d5a38d42be85691876103c23e81498c9e091471c414384de01940a48eb91ce63a5c0cf819b05ae02748a48251237a03240a1824b1d4d050e04e8e730cca19742e68eb7239e16ec0a19124849708e472f81c7050a014470085b50495094612882d7833639cc74b82d7032646f48a386ab08da1584264844f050a01440e38eb707460fdc8b742d79ce601948e38ebd08b2144c75386550cca04f411c82d7060a3ad42d6917f1cbe3a5c35886ab1d0a09dc1318a4b0b3e092a182c04120bd0b5e74b82391cbe071c14280511d76032470085b105ae0a8431942d79d2e032472f8e8504c64154327824a833f05241378eb9033e0b5c04e8e971ce6199432e85c51d7e17f469e42519d7a144c12882d7848a3a9a128c09d1d2e199432e85c51d7e19148e6419f9d4e3a5c7238e73033e47bc11c8e5f038e11b4062817b050a01440328e01233a0942151c2a10c75094674280c502f60a140288065014a1bf43f3873508da0942139c4c91071067e723817b00ca3af422c819f22fe119c74b80c500a20a1405286fd0fce1cd47428251850a01443ce419f9c8e05ec0328e97018a01441428ebd08b2029437f87d90f7e1bf43f387350a26186435686b1072e1abc3558ebb0afa47dc2b48c3b17ba35d42a686870d861ff43fb87670c020cf482682d704110526032826f0d5606148cf819f029209440c9906104e639dc74e8ed51d9e014422a80c90c8e029437c87f30e921e8415188210577034c0e191230ac60aea151c6d91d3909ce0cf826f0d5605241289061032619a432e8273060a0a8c1c583090daa17f43b246d58daa2ebc6308359163d1b563238eac871709bc0cf814904a2064c355906104e60c14151845b233e061403286d5071644d473c80d3027a191c0e191230ac6017c1f7847f0f561dcc3818e7510e20d54477438b84de067c0a486ab04a241841398193060a0a8c36a86650cba09142e289bd10760e2a36ac6650cba09142e289bd21fd0a8e1518e948c3f29ec1aa8b4886bf0cec5824305a33e06140328ea51cfe3b6c028844f0192029437c87f30f423acc06480d3027a09140e18ee12246158c32782bb80be0fbc23f42738d5a1aac830919f030a019435886650cba0dc41c98273054609142e289bd057644d473c82bd0ea21f0438091111ce90aee122831b057620ec6e042bb85760d648ca912485772e3431290c28547066c32a86650cba39b48d88239048a396c2e285a91d4616d4321859d1b5109ce1b886ab20c2064c7528e7f1db608e422780c91cd21b541318e93037a09cc2ae4251833e09bc1288ed51da21afc4348ed51d3a39dc332865d0609094615d819f04de0d7c15182510c3e0914757461f9cf6199432e85c51dba19142da90ff071744941aa8dc085473a8428982a31bd50d7e334865d14363b7a15dc19f04de1ac4332865d0d5a0e4c15d8e771d3a3b5476886bf048a0c162e28ed30c8a16d46e042bb8d5a09bc3588393033e199432e82bb06be39ec12285c506090d7e15d82a30cca1974122831b0b8a0c1476e86450b6a43b489243058d56144c35f91cd1b0e186c6c142bb8caa1aac332865d1cfe3b7c11c8513048a0c6c2e285a91dc246945b78b730ba22db2151cea51d42144c35f8ea51cda1aac332865d048a0c148e94149833e09bc8cf818500ca1ac4334865d0d5a0e5c0a480af016a0a8c73b8e9d1daa39340288373018a0c4470b883305fe2bcc591833b0c4e1874745915d05750a8e0a480b5015e1ab4358826f072e067c334865d06222c541af825b04aa187c71f8e551c0a0bfc1518765081e0e2a30fc2610cd219741888b15233e0614032861f06e6031441984130bfa1b5673f80512139187e334865d062239b4752913f05461d94304838b87162c2c30e8b0687170d540458b4886bf19a432e83110d5a1ac41cb919f04ae0d7c71f8e411caa381417f8b3a86bf2c540c2806506e60314419841323ca013c05286ff0fb21dc42fe81851cfe3a4c17f835e84af47a4877913c844b1aac5d28bad0a26180c76f41498d5a1ac41378397033e467c0c280650d56052473b8e9d1daa39340288373018a089412b8ed1071615743cd87290fb21bfc3a780a50c3e452a1c5c44d0715095e726818500ca) (ReplayFast.packedGroup 6 0x1abc32a86ab0cd219940a8802501be039c0bb82f30196022c10285a708820f1402f812d1c1e062409190fd049502760a1809f013a3ae474e8e17045a08e48cf804f1cee398417f81c704121ce43e086f5041605546f1822180c60304135803100e9082e04f8143013a08b473b82391cc2071c75c919f1c2e013c17f82090e621fcc3a486690cba0c4474e8141011e1ac435683971c9a03141b98af3056e09341308c5d1d1502760a0808f00da1ac432a86690cba01a4116824504720c44888809d031e055409e827f02a6317417b91dd0416094417e826f06e206f411080690d560624139909d089a1164209855d1cf60bfc4ef42738cca19542d480c9018237546f28de91ba60bfc18289e30b3e377a137c6550cba1ab4350833884a34774358827f222219a432e831100d21aac7368df51bb2396c740913f006a09a40e3820913be1ce420787c10dea01f2105d1111c12383470e8e071b9a37b417e81c7018200bc03a86f10dde1f9c3fa872f0e6a1d2c0f2820b0ba20ae204ed11100d206747088e731c8e3a5c75f8e5f02fa0a1406281c704a21bac05a80b7032e3af48b38e010b6216d431d809c84a3071c14280690282023c06f80e71bf200d41288e010416104415942518b6e3ada0cec6ad0d620e5c88886690cba0c440348141011e467c58a8413082a103c133818904e602d41288e431c7e38f417f915922121ce43e087010dbe02940608dd101c20672128c189233e4444128815904dd0946128825505760dcc17e909c8577376472d8e8104d200c45ba4273a222467c133806d0d56054406f80e704e638fc71e8def05fe071c01a82090567005439e873884e71aac036815101ce06248cf911104df09bc0628373014a427437c82610fe6317439181a5025e37c41318df284df44447368df51cb644fc0e387070449099e7028e0d1c0e05fc0628373213a09841318c5d1c15092e0348c41014a3a7c0628e4e844b03840978122828708a40a141cf80da065c87a419d806a00520a1c09f00da1aac334865d062206740c78151004a2e548ee893d00da1aac0c78151004a2e540a980d902aa050404786af0caa199432e8667047e052411a8243172e16a411281cf04ce418426c84c1049609bc22481431daa385c6f18e611da209a435f8a2684df009c00c840707b9099e357844704dd089632a86ad031e055403686ab02a208fc32e82430d46199411a85a90292006406c82c3036a02ec8f890db00be3aac112848117323aca112c6af088e2e645a141cf8d5601b40a880df0282023c357829b1c3602ec223844d08da35fc0a58e8b1c2e3b3c6f18ed11d8a019c133414b82962c520a4c1491c1d067649e809f028219a432e8311011e01b435886af0caa1ab406a8257047e08d41ca82f1033a3b0414b825f004a1bac05b819702ee073c159805d0af6125a0e7c6af088e073a0cfc19f16290676356809f0cd21974188823f044a1ac411a839501aa09cc0ce42b58282023c07386eb032e092c8858eb285671abc32a8667060a12fc08f4273846a08fc06a82b3027e095c0a0808f0cba199c02f84db1d561aac0a184870aae09cc12542b38d620564073827d0dd602d416642738c063aca12bc03d04ad09be0a18eaa84af1ac4357837e849747847444143962a4794207814305fe39ac3018e7e844b0a6c12191f0833b1ac43568395013e19a432e831123ba3aac332866903ba2c548888141011e01b43578069082610542078e831c1e06240a48143088e110c0ac803b1ce2072c86687390f821c0436f87a9044a04b402f83ef076e00ac06f8015033a37bc01a8e3c833b067475642258e021c54052812301c237bc0638dfc839f2c54755819f881e383c0a481428297103c0a1414985fe39c20a1c61f161d027e0a1809f045a38aa04fc1430296027c0cd81430f6e1ac40a4819f067608c4116822304ee3aac0e791ab044a1aac830865d0cca170c7598ead17fe4492112cea323d23a948d8864317f1073e19d86ab1d2a3abc28989f104c639720cfc1430f6e08b4741409f813e050c0a5c22d1d4d027e35686b102920e5c0a187b7013e3a747268e8b06e60cec5d98bad0c4646ac0a58ed4813f1ac40a181490f6e1ab41cb824b044a027c1118277045a067c23286650cba08c42e186ab0cd2199c26d830b0ac2095c1af81cf1caa098c8b8409f830a1ab435883970f6e454404f8e811d26390422d80c506e608c41118e910c8a22048b642258496050c0a486ad0d620e5c3db82250d5e1aac32e86ad0cce136c8ab4225978a2bf419d8ea11ca20dcc1124251818a02fc6ec424b82860a940a486ad0d620e5c8d1846d0c6608641168bd6833f3abc2898e8317ca3aca0a4c22902871aac13781431c5a38cc714919f00d2067c0a490611c6a113c064824b1c76191c7158e3b1c4a0144332865d0472091471185c51c72071c2da8dc11c020d6c892424b8d56418471a844f032638940288e2d233e11b42b084c91c620e8c1fb863707ca0a842c281cb1c4d05260cf81431c4a0144719806904de38b48cf8d7f1c6e052471d86bf049638ac71d8e290caa199409e8239048a0c147118e390b5238bc322859f1b6d092e71d8e3300d238a40478e3523a2032438d8647081e1be43f987a10aca11f20a4ce2d029209cc7158e251c52119c71b91691afe467c32a8665027a)) (q (ReplayFast.packedGroup 6 0xf9a5c5d10705712dd616d834d04ad2dbe067808c96cf42543bc45498a92189c3604b438a76022c0bb4b3b87361df42c048038c46200a591c5350af52c56162839a96170ccc1cc4b07821a095a582c1f104a12bf636586ba95e714c41374a7b89560bf2534c61d0d8529861e29090949b09bc513c66b212128962528762943712941374a1788da18e2501c6cb066a082a1f0c08b04fd0f5e1eb801d07c127c6068808c93db011c21f83a507b1278e33682ba937b14ac252830a8a33151c28c493d894a099a477c1ff05ed236e194825491af0f24251827291570f2415a4881859e0d5c181487189460c2a435c3cf056921a61a2825690c30f3c15d48598ed2425407c47db8fb6236a41dc1bd072920e61e490909067163401548218a7209ba3fbc29f06d51fd626a87a28fe7046413347ef8b1a162c01547e78cea1aea3f2c22706ed1f8e0dd81af01751f8608d82f68fbb043c18547db8c0a235a3ecc2d106851f560e882588a2f127428b47d3853e4452005c0510f22445c86a911b00160aa23e8c06908b61a8a066c06b019a02ea3e7c52d05e5130e2d784c28f9b109c21583a520d11f2689c878a8f8f064c06d8bf28f87422437647c18a6a05da3dfcf430b763cf23dcc4670c6915fe05680ab0c6d15e62bf86b50af11d9e03a8767034d1ed625585290a9e0bc20b2c1650d751ece3d9845308ba40d23d9d04108a240da3d8c47f0c1e11e23d6c5390d750e3e1a6825087130e3c1c486ba8f57047c29c81728f53128c137479f8cbe092a3cec2db04a11e6e22986a28f2b15cc0e1478d85360b323c3d0a906e91e0e29b86ba8eff0d3c13e477d8532066487a477383321d82353c1c904a61a9c0f2477189461d8a3b7c56b08f11db61cf83e48ecf44e439247658552004c1f34761854e41ca3a8c6a50de11c0e062802f0e051d3e168833c8e9710d403b47438a6e0c2a3a0cf3d0b6e3d02381c2650e051cfe17490bf0eee0dd239ec56b034d1306092907d09811ce605580a906d51cd601483da8e63159c26781a710b20492396c0c70e591cbe25b80fa8e5b15ac394c6a314991bfe0cc86fe8c5b152c316471b8ad626b238cc2a70c711c4e01780748e230a9c1b54709878a4164848470781a21104046470380ea1fb412947018caa0dda37fc2a706d91a9e3538740861f03041428031038e09ac1048733227201d2183c3070cc60c3a37ec20d0df7444c1f346f9830e289237ac06316e91bbe0288e008dcb1a0c86f46e380ce3aa236fc53d11551b6e143914a8ae303242b846d9851644c20a2c06502890826028820880f3018c03c407d80c601f2129c06704a5051e032814687d3014c1f443e780a60f9a03ac06300e91066034841887cb014c1f243ed80a60fb21f5c05307d5083e028820e841b0144106412b809e04aa092c04f0249049e02781268253013c094407780c601da03dc06300f50676339819c8daf1fbc3f046d58fde1d8225fc7e7097d1b4e3f387ce8d531f9c3d846a78fce1cba352c7e70e111a8e3f991728d431fcc3ea46558efe1df2328c77f0ed9188e3e487c68c3f1f243dc46018f921eb22dcc7c90f2916be3ee87cc8b5b1dcc3e945ab8ee61f0a2d4c7730f69169e3b987aa8b0b1dcc3c3454b8f821f6a293c7c10fa114963ec87be8a471f643d945218fb21ca224cc7f5093113563fa8782898f1fd439644c58fca1942261c7e30ca10056371801489831b6c00a44bf8dae005224cc6d3002911f602891c4885343c42dc44258d1e431a211c691219110560378498882719cc35444118ce641b21ccc67320dd0e4606d9064871701c4211408d80d602321bfc6750b510bd633c82f485ef19e417b435f80e210921adc0710851097e037825e84b301bc12c425b80de096a12ec06f04b90c4633986a0861719dc26042fd8d56148a17cc6ab0a490bce355852685e31aac29042d78cea16ba15ec6750b550aee33a85ac856b19dc26342738cee130a137c677097d099e33b84c484af19e417942558cf20be2128c67905e1092e33986a2844b19cc353420b8ce61a920b7c441092505b60b786b902d908161a58276833f0e3435d419d8d221a820a8c287018a0dcc15b414b8ae641c20a4c55d0abe12ac293414381b6124a091c3990d6e0e42052c7730f3d027e3f98718813b0274755809f013a3a9a04fc19d013e054c0aa8069028219a432e809d0616023c35681430d620e4c58a8413081e02943db91511c1e013c0c4812304460bf472e8df71bb600d40608b748247050c04e8e94814b027c0a086690cba0274185808f0d5a050c3588393162a104c0ce86ab00da063c0a880df02aa01a435786550cce44440a4919f0296111c2249061060a101c6bf86a509b204b40db8e0f02461c4c3ec86ff014a067c0608dda833f3a84267904716cd067604e8ea7013e050c04e8069028219a432e830b011e1ab43588393162a104c0ce87b7044645440cf91511d2a39140c4804f018a0dcc870909c833f01a450b8266833b027c0a086690cba0274185808f0d5a050c3588393162a104c034806d222205248cf819d047a067c05a80b702f2081474a820b1c8a435c0628373213a029457986fd049a1f9c6f987110449082e334865d013e0274185814302b2095431b82b4840b381470680c50a95067e0a0808f033e467c0a49111162a104c12b806d0d62) (ReplayFast.packedGroup 6 0x39fe71d8e4795c218145714e3b8c1a181c5744005850e00123b3c0bf0ecd1cc60c0873091871a1472348a59186229219dc0630675317e2328c5e8e070a0c381476180d61d8203cc03100f137c633b8df09c6706dc5914bdd8ba62f723a5c0c30e95146625085188db7031436d4633832e18ca583c34d160d38c629d918a9c4f0d5c8564e2580ca01a47198e3100ce389c3db8e25230238ec332865d1cfd03be0cb80ee90630d2c4184e858d92373218bc10d062d35fe19a8d7e9d07019403387d89d0311b415080ba9cff16ec2e687da9cfb06f42be4e7b8bce0c42585c5f9161539e633685c89cef19bc1864cf1873e0fa20a8c26302a10a8e23582a299c339d4678860f0c1a3382678ce751b5e184c6784e758c0a18243038ce29ce728c43088d2a9cdb14c41854dab8bbe17642f18daa99573274656861b19653276310861d194d2f5e2e885df0bba32aa0a2cca317ae3272077c0ef02891d8606587608413071c14882089cd7129417e46f58186115437a4e698b2200aa20ac0d70816017a0ebc1d708293996077851f0dcd18ce234851d0ab918c631880b90c65137614380c90c9e13723fac3fd086a00cc0618451073e1fd4702878b222e13543d283b109f211e23fac3fd086a00cc06184e709da0ec43fa84789cc7139c27684f31a313986020840900bd1fb62dd87ec9cbf14ec0bb45598a1e156272dc17d018a2e6272cc18b1cab134c0924e538876156c4de83d89ca314e44384e4f886601da3a8c02f017e1d42726c66b04cd01e613580789c97162484845ab8a9a16ac38b4e49838e0822723c6210b793916310835717fd390e337866309bd3906145911e9c7f188480447f98ff20b6271ec6831c7344348504e378f1e445c83e911b0012049271ac58906fd38be335865f09b5383633c8e0c9c3f1a5470f45cba17e0bb22e3c5cb0cbe171a716c53710e138ae33e86c09c530d548624c41830631023a8c0770ea203ea711c7c900ed0c7e349831f107d1cfe167873e9c431a4470fc4a309b538762fc82249c37386c7e78fcd0b663f4270dce1b207616d481e4e1b8b6e16ec8224e19a00a16ec80a4e178c6e172a70ac357215a384e1ba8e118caa20125a1c34f1685383e85f82ea9c1b0d3482b4e098b121722703c2850ddd38161cf83f307c9380e0e387ed85260aa238fc03b0196017a31dc0ad015618ea371c43f0a370e941c5433b8512030488d41458a361b9a002c33b04ca00140a28003001e1fb2002c7210e3e44cc37986e3000a01d23f6c2830fd938060c180e5025537fe1d486709bfb18245a34dfb99e2185c5384ceb8c1233aa6fcc609197937de30489749beb11ac1d4835e9be718246644df189461a643384def8d9a42126e8c4a707b5233e3498323041515f629a857c862f0c5c5ba48c783222eba404c5891011042616f810905ed22fe1a7808b04f522ce1dd83cd0055224e1ab837690b73eb47dd86031f85210e347883f8d96092a412c825002d20c6035806f03fe09f2412c06b00de0b140f88278903f07c412a4017904a205c00b48198cc2082a404c5e92121005e404801710b6211a1b7c34504a1005e00b86cb1b9a1b2c1b783490ce6224c418905707190dbe1b7853d107e01c4036852f05f10dbe40f83490992005c36580b3016202bc1b7855f072a06d4037806d1f023fc41ac833b103204847ad483f907e22cc2a188ba907f14fc2a388c6906f04847b2482d8166029c038806b1ba1180636585f9049506fe0df839a8a2b121c2c044c58c021312207c40f0a2920a629d8446871b185c1c6480990862024416881709ee20da404c8291012205c2828836905320a4035806d0692043c0ba48298a6e067e41f8828802f224c1998017117e233c198819f0a7237bc404419f866220240cf8def89fe20b20cfc327066219dc1a4819f0f5520fe304883e9bdb07d413c4817869201ac03688169bd71a5426d4de98a6221c245fc333117e005a6f3c62f0a96085245fc331064e0d243d581bd0c16204c28288be9bcb0d642ff48c384d2098c79648a59e3209947d14893816202bc038836f0139205e29a81bd02e50e36305889287031a3484f4017869201c4035801f002e01b41988327102e1eac1c0838d037a027446188a502ea047c33b86ba914b14e427c88a48f5701ac00f801700da1eac0b64de180d601bc13e4ddf846609ea6ecc34b1bb1233e1a3806b00de233a42dc61111d9210e421861111c5207e42d881e9bbb181430788929bb7210c4718611107d210e302860b1085233e162827a9197232c306860711c5232e4658605119d37660f8827c9bab425c3ff4dd386061ba43f8485b8c16216a6e8c497088d373e035806d0a6a06dc0b94dcd8d22082a6c3c6d70ffd2c561a38b1490eb1ae41cd4825904a184443a4d7f8d221b2c1054d3d808e0232359c6b30d5a07660ec81db0ce133be1a789f098bf157c054849498ab037424a4c4181ca2e62067c0cf04e202325ffc6850d852ff606c8bf3832602ea5f2c03f00bd2f762f085dd19512f5e2eb85db0ba632823fcc7f90fd12f3e7b98f750b6a3d623f6c2650fd90126024811e8fdb01d43f68bfa978b1b2435d4bc18c0610625d9d13900ed1cbe01b872e975f01bc14f80ba975b03840728ee481db03b43734ba583220db25ccc04f237d2e5e14181c904c6094a5cac45f0b66))) (q (q (ReplayFast.packedGroup 6 0x191c1449054a37713fc272898ca2431a243468d4e8e8b0d5c30e91208a4b1d14292854ca2f32dac1ab8d74810f021c72f4f739ee645e46d151b9859e03dc1754a038a72280a8dac14102e146ce19988429407280c33087dca36314e43d451af866e0892531ca630c0a182c3038a64a35b15042a18d3ea357389c8529110931715042a1898aa35317e418851a7856238528d2c3250415468e85591a196ce0baa8cfc3c3228d122600d8025023d12062408488a33b17e40ce5187a30e31bc276895ca313462463f84e712c1466e056855e9483184452051998a0631e28cbc0b7092946561968b06a3270ca4583519188d2109a8c7c1f9057946362568670a317093c3c5518989c613f44c6518789d2140c4bc4203822e080c17b4335866a0e628c0c04702e945fe30e906ca2f70c8c11251798c36366a8bbc46906bd43e62c490f8a2eb084c2e4510b86420c324e6c9cd2215456600d802907b1450e8ac9142a2e707ec16b5171877e0aea8b5d16b1eb545be27b84fb09fe2582739ce730c0a182c519516b89f213f464c4d1b9a36140463d51699a3614144c44b7f96fe13d459a4b4f969e13ec5954f5b935e25a427a89869dc311a42af4e9d9dc23a747ad91689dc345bc8b58ee0a2df33ec68c84ef18e145b668b86051a2945ae27284fb18fd45a668284e918f12b562c681eb05752b062e485c3042e18da489c91315aa14fc56649138a86150456049119222244c2798ac284670e541198396922314142758910a2cf2ba42f18aa8a2cb14e415a5163921613b452250278a0a13ac280895e8f57029c05781c30f553e567ca84f30a0e31fa7cac96109de26327c9cf93204e15ac7ca4f938ace15947c9516180da01ac0ba515f8b1a07728aec1c302e5436686c844886d303ec1b481a6a2930f3c53cc3a506bd29d653a860b14f1288651086090c1618145114a4f949e36143058a50949f181452749f5a292182c4fa49e78c1618144f349e58c2227928a3c539228d333e0878cce8bd71a5c10c85890bd6171252cd15114b1384e70986c29c57151c71551598c16182450e51578b9e29328a9d06d06ae384a53cc60514f14546305860514b545362f7824a908717bc42144118bde104253acdc70c2229d2502cc5b0c22281250dc52b143537ee1d2835a944337ec30786111441452e2a086c0a29337143088a72949f18445274a63a29218343088a62a29336bc30a8a7094b329643088d9ca28f043c15a514399b2185c52c514189d6140464150c98a82432289fc3570e1944f634b85910ce144ee2a385411a9944de8538c80a05f10041ff83fb205d44d62a38d44a26713bc6a2513180960f6a897c0f3214144a62c681eb06fd449634a8670a24718245a050bda17a1a7239fc3570e7d0de61558378810314ec040454b8a961e42667c1b502ed28c63048cce93ff13dc5bb45278a4e1e42419c60b13fd0f4e16b837f07a620ca516ca2d1462185468f4a318c1628b6516860714614486709906ca23f162488ac697220d396e0708e5a86f3066c1bc51138646092a888c2cf05d137fe1d38dfea21f139427b8d44939b182c30489cca217274430b8ab2a2130aac13b5107843217227e7c3571f9d440e8818d910c263362881c6090c0e335a87ed0fd189d43fe231835ea1fb184c60c50f98d2a170a81bd03715d943d63038d448e031c0440250ef83ea09da876c4e51a912326470860d1191438630388cca1bf14dc21d846304de129c252842aa1bb118c24b4ed5868e3b5286dc5dd0bc22aaa86cc42b08c6112a86bd0cd21a7324428389a6a19b14042828962a19702dc1b650c98a8634e2861c53707a21fca57ec34715f9430686086070c0a3282860ccaf0c1a327a759c50109de3522743ceb31d0d42be65b8dc10baa36da851c025004e097c05c842aa08b02d405b9044a13f06541b5509d82821f6284dc027003a047a84bc6071af142561e28e308913122405d508583360dda5e2c673178941c6256802aa0df18346c2506d8d120d5c361506581e605040ba5061a1461d3a82fc35505b2426c3a7505981f2430416c504788d60a8482241db83b607441bf504584be00a4215504189ee13ec64b503da14a1b0a81dc3c5101140de1ab8a8aa06b036c24b4fd18c0a2a327e7c75921413f363f5869c9f470b1475546c18d0a18843604d259a4a34aa7c0c68f0b8534963108d249eeb18743128ca89ee718743128d989ecb18743128d269d3713e474d4f5b89d614046374f598b961faa796c4af0ce13c662a38d469dc332642718d4c95af181c56b494181ee2502164c2c904fd2bf63398afc9dbf02d40e14edd8fb2428c8a74edb8c3634a276cc605184d3b5e1aa8bd89dab0b1413f4ed397f218345f74c9d993a32ba768c60d17f13b3e24385769d9b0f1415d4ec98bd60dfa759c6071d653b1e30386051aa93b1627a84e119053b0e6a98ebf8c1a357a75ec3d31d77080415d4bff8c422ffa75cc18f01753ade0fa82ba8dc30d543704eb583ea0b5a759c6051b693abe27a84f719453ab60fa837e9d5707d413f4ea999fa13a46394ea589d23402751c60718493a863038c829d3f17dc16b4e9d89ea13dc2708c869d3713d4270895e9d3313ac4bc4e978c0e18146284e95931e18344ca4e93858e09fa748c61d1bc93a3630286071a413a26573862515e13a1e6e2860d1b61) (ReplayFast.packedGroup 6 0xea48bb47bd9b0e1b122ded1f9146915362a6814721c61ef2261c4c30b792006827826e836306c41b181228b5f16bc4005261868a4982933c34503f24982932c4af09b5498e18e81b5024542ee18990baa4c30c4c3ce404d809a2eda92fc6c9062137562dd85b5200d059e3448dd5215905960b38164a3db03248f640158f26005292ec18b099e1eca92dc45d1c09093e22884d11c0903f6387824f01f90a76037829d01750e1e22b83a307c90df61c3837d0d7549661cf83f3096e0ec2927d24f0eed39ae2958e6aa4af1a1c6ea870ca4ab429407c52539c224862928cff50b763faa37dc45f038e1bea927cb1d249b0b4419f524b8a6e09ba924c12f06ed0ace72682ba8413071c15982089f470d1c7d14ecf8a663b3a923c12f248d116629e8458a3ff022c8ff4b7f869a2dfa3eec5390fb947162f891c484070d341014e7d8d9a39f23b0c1990ec101e606080789c671b247194713817e1c4a53dc52914f535962978d64a34b1a4c36491a4a1f7013c87d46f980ca1be271bc04f1c6d39ee3478e7a8df716ec37d87eca48f05f43d94c4180ca31020eac03f03a949162988580a48707d471a5241807a017a91fc5ef06212c161a58b04a47b424489488b287b3012c1ec523b81b643423f2c7e50d3948e65a2860f17252ff614d8bfca343468490c4cf3a47237143078cf2a47318143048cf6a46f09fc13e82c104bd0b2603f82c8a2bb01b4035915ca46b01ac03884489e5b0b8c79652338cc6136a918c3cf21212226065808c800b0304002481185ae0dfc2c583d8901720442808505101520464088507111148be1a481bd0f8112e624e84b896b314f42bd491f86aa247a5a7cb4f16b148b625284a90dcd48ae3fb8191032a05ca914c53922c2043c3d552278b1a07b41bf41db83b6097a89dc0ab1dbd35ce0c786e6809305dc0b980e700913466025811e98c744ec68c8d7297372e6c63146f580661bd28c6c6992319489608781b70af605b4077830aa07b0d5481e914ea3e7153c53d81570af5458e8f984e509f6301a53dc54f14f529768b18a5c9fff043c4de4ffb84c60dd27f4c3c1094e099a7e9c6b702ed3e7e7f48ffb0d7e3ffa452c8a51fa63c841358f9ea2bb029c057915c976f01c45db49d586ae0d544ea522388ca157a547c353151d35960a78d648293052417c5221809a42423a5c0330e95487e0e8825ca43b06543734bd182e605dc036884901ce395c025809d176f0e940154bb5976a2edc27d8bd0976b13dc5da51cd86b6162c1d282ba8f670384092445988b21eca813c29f04bd094e3018252909300a401286ab0dce212405b91b701390e9e1d3838a969f2d3c28090268eb31d641744b8f8d8a42b45c74ee181524732288cb1d0fbe144419f4c019dc20bca440c68911012e6e60083531735486e26b8e9ca4330d541bb52158a5e12cc0a79215242f45dc17952158a5e47f417e835f029e41e28fdc14d05f9409e5938b2b09ee2cd2590c24d23f52c265848b2095eb0d5457a4f95a04e3e525dac50117693cb634c8f2ca3330dfc336858b0b1a0bdc8b5c10500553d6e16e82df00550b8e17082e28e0f011c38342e385c600aa5d8c465092125864b0895d0a0a31c24b0c4ff09ee2582590cbb106b22c826a0cfef0ad63e1a68cc5431a812dc68b58f5b233234621a0c3550d8a2dc41a0521182120bdc16e802a92af404435f8fee9297252c4ab4d358a72413c01581070615346e69a92111a35484e045882896ff043412a4afb86aa0d5c57d4b5996fe2d6269accb91a6a13d46d2521189f613dc64d5187836e15e25c7c685171d25161a989449317262c4cd854713193a6e74d9186a41f269429f8998a41b345c6a584e3192d2c465d0835916212c261ab83551611482e0a682f2a4131b543ff52078a6a2f12902c0ad016e070a901c1930abd48060c8836aa3ff14ec22451fd8a5e0bc28fdd14f06aa41828fbc35517fd359625982fc8bff0d542ff4c3794fe0d645484c299852359427e84e3133130a6683898909e231ea4abc9571851252e61b84e5186e13fc4a54d659912139c4b54d31a3ee139427f899298f313cc4c24c37983e13cc4a44a4598f2291427e84e7190d283669889c709ce35924abcc3709ce255a3e6c4470f9a106c83b4983930613ec27f88f89307283428388fa92cb260c27d84ff12c9260e63a8507130525e627d850712f147e68fc84e509fe23f28fcca2909e623ea8fbcd0109e6260a8fad1f509f6139464151f598ea13bc68051f3980a13bc60f4443944a110a63ccd05130e13c463c4a4592d2138c4cb4a35946a2914273890aa3e319f43408d66a3df174c2ee8ae6888714d41e184870ec60ad4253844b0886057c83b8578a3d31b0457251e78d92233a8f2c0ab01520db2556caef0bbe2ab28f1cbe5048d47862ea8dbea3bf14f471351dda38e09428edc35706e946a636491a8a3b31a241ab861d0562384a8ebce110d85474e1ab870120d9431e34786c9218d47360568560a1a747346a290a70ee2434a8e6c4ef09e647328e8c5390615473e4d384f31a894736648919f134d472e2758505131d39a62c78e68a2eb16448ba51c98b4e1caa8e3c1e903ee00aa8e2c697043247062c785c88daf0b3c34486d6a2171a648854a6794ce182c6d851bf8ff611e2538c6150c1a181c5384a738c2a181c53951bd8192)) (q (ReplayFast.packedGroup 6 0x33c20e5ceeb03960a2c233923b0f8e078a107ca09041e3bfa0f1c191031e3b8c77e8ef31dca133c17f915503c5004e00982b989ba282477f83051df6083e15c8ef68027282477f8eeb1e023bd410783ff0c56004a107ca091dfe19143a440139dd24b4c00941e3841e105c70041298e661cdc89684c720fa04a409282ff000603945d68ef11de601b411c8195175e3ba405d8eed0532078c7774b018c563ba23ebc0d501751e461218eee8bcb133477e44dd827a3bc215cc01701a60fdc22880530f2200341d18ef90572179423587d70b6e3bac15280bb02f2064c0c88efd1de6159426e87488faf0fdc228875307d51e463c882b99e020ae43a4479187ee11442f283e50ea7134477145e5802e034c1fb84510f22445c86a87a50ea61b6477785e50da51d4e88b87a507ee11442368efd0aca1b4c3a4ceef0db308fc77846d38192193c23f45e58aca3bf40c980bb05020a841528eed1dd6072c2db82a88a4f16cc77a92d307ea2e5429385e4887710ec93a46a184c61b62317c465230518ae11c8ef08573191c14480c90c5e0ae42d984510d421f5c31546a18c8e0a24064862f057216cc1fc86d30c2a1792317c5b307f20a2432380c908a21d343a48753222e1a842d38b9507d618bc8f6847f073a0e8c2a1842d1df245dc77e4a09848a3bc20f1c1c904c6078c5fd8859249927ee1a7807f02ed25865b8896122de141c280897c93d72c6c5fb8353172127a65c48c5306a62fc24ebc9d716320d645d449d786ae0d5458049d596360d5c1aa8b02928b25144eb89eb06b228224a2c9d513d20d4c4fd4933923e25144ac491f923e24ca584cb0917352e9e58b8359174d449629791fa9bb70e7c5ca4c3982fa13440944bd588a215ac1fb847e8ff7038487d447b8ff611ea5cccb991c6e248600883e4923f247c4904aff8342474a57ac35506ae2bfa471c0d7248123761ab8af491b32d6c5ea83531855232e5ed8b6906a630e244cd1c705e9223e00d802907b9223625191249007200c835488b823645ea00bc8cb1bb6005c2e7888b03ea3b2416b83c5111a182444c85d7111d223600b88e30bae2362445c0170b9e237444685d72486222a46ec0170b9e176c2f1924311b945ee1a6853922c13f7608691609f5f07e47644ddd9bba226430488e29bb301ac0378dd89bdb0f245138af298b314dc1e7923491db0f243d448df8a6222aa442d2811c4d052635580b3015e01c4036814890ef1ad435b915c908f01ac03786b704f91dfe331866d0b8518d616891a0849b1a4c8bd40179bda221400b80b3016201bc2e7877f063e0b1447288df10ee18d44768847049a186c7ee82290b6e3eba3bfc8cb0162029c035806f059a07d43bf4885802e232c42ec5cf223d005e46585cf1bda21742c488851d5a005a442c5891d5a02c405382cc90bb232c6f6806b00de173c6ed8fa31d5a07d411f865f04fa1adc12580b1015e0d94010821d10ba221443b88df06a631626f6c8cb1bb601ac0378dec9cf3198c73c52d39dd2167c77a52d18d26173c8bd52cf8b9e497a966c1f116fd393629b83cf1c9a218293dc1b5021e2d0a8ffc41d0aa20bc275dc3d51d75475e2c681ed10c1437e1e78e3121be47fa883c35523ae486232bc0d317c9194e32b8653220d0ba62e989be824f038409341cd838e0734174510d8d06443488840d1887a034493d52cb8c1a345a964ccfd0c1a340a963cd330c1a348a962c1bd0af54b0e3068d26a583183448c52bf836a0e6a95ec24307354aee63b860d18e54ae63c48780a0bb41741c34e2381860e1c2188e2295732af43068ab8a56f06243d952b581b209fa661c60d0c1e330a3f2c6830fc94ace122813ea56332447578c728b3b16748d552af847e04fa956cca30c1a32d2955c4ff12ce17744b152a998e6177463b52a78bae26da689cd130a0a260248dc91b03c226e2952c4f709fe26a2951c4f709fe26b2950c4ff137d496613b8a628cb3194c32c84daa41f00dc92c498b9316483c4d8529f85a209341a1510986a641341ba824922111eb633b834f0f591cd600d8734a53b269c30689aca53703cc43852998a6e0f3c1374f2d9e5a00aa5fec46d17f9444e34991129f670a3c14582831f654a5e2b481a8a52b128c949c69909b50da6070817d06d1200629c8800911300ec44452919bd214c4947c04b04dd4a361ac82d506794a2e2369182a513039c07582fc8f3b0c543ce528780de0a8491d4c599fd616dc7da46fd8b6e0a4437e4bab8d2a45d48e0802a963731645d583591635491e2689246a50b0a8412f52838a6e0ad2940ce1111253b5e61a8ed71acd0bbe1a282ef073549fe0728124a4fb0d240b942b784ca0a0c15b527b88c6124a1f3c3a308ae0f9a93cc6110c1a283a93bc0a9016e124a93ac46314f10cfe16a833ea4e7019c0328f08a4e310ec249526f9f720bfc7f5526d8b0a1bda935c69306463872934c5f90e3d380e36485808e7b031c39e46ef8b12179c1bf411f807a047a2d6c0d30385004e2da8e030e7616b42f2400b80160f9c00680130ddd1dbe1fb876e8c571844305862a87530ea417982fd057a47e61d291768a97152c3154ec98b123b22707c0f71c1d0676364819c9c2b1a441124d878c9638523cfc32f03f2361c12886b70f3e0dfa6c3c66d06fd2dd67ad802b0202095a51ac11b16e90ea633582fd05e6) (q (ReplayFast.packedGroup 6 0x27446df8dee964714d496249cd95da2ba45918e370b9e273457583110d261a3c5458ae50c42474a4e6cae90edb459c3b685dd15c240ec23e89cc9c6f2c8c5768e3715d619f434e87f10caa486454a4e379c6e1a3c91f4e3796462bb45728ae90c421a148838a949647066c5914dcb8bea39fa6e4c3370825370e3068ae09b7f14cc6ddc60f156533ee0f582bc98e30d1c16290ee98df31bc6df86251b8931be30e86211b7525e66e18dcb0c3637224afc467092d1d3639986d122721d3403c860f224d230e2c8825e8d83341c27f89988b5f160c36085af118525764ae84ef12f125764ae84f309fe31ba4aec95d09ca257a4bece9b231231c44be84f119f5036606c81c28b7f18845ff85af0b7d38062fa831e9bf70d1419582510cc6082a6d5d0a90601369601983b124da01da69dc3550e19344e916816c9973177c2ee8cb89a0b05f40d34cc1826a1cba60fc3c505ad116e2e9867f2289072e22d81ca87a70094014915907a60f72354c5090f5e1aa43c4872707ca028404a81a697f70d4c1ac8c1297ef118c1c54bf382e6010c0b84bf181d641c25eec32117b922661968531022a0c2c33784a7095222624f1c7ef03fe0aea35cc60519f112f60ff86b9097a278c17b4bdd8d2a08641868bd78cde136a589cafb16252f066318da4828b05146d58bc10bc2176c6d44bc19b562f046da45538aa644925e0c5931b5647825d6c32d16fd0af63f782bc9753184c3038cd0973748f489487ef116645ca5c8d111214a41b25c4c34b1eb60bda46dc34511b52dc635a844a96370d3c0b848ef9afa21be3068d8a8b87163c2e1479d869623ba1c9c34b03e21e72189c34505b64984189886f072510ae1d2842a9413398c50484ff0a0a33ea58cc463087a109a581d2a51a252c06038846917e528267318a091a99284624390689413398c27c8d0493c315046a5464d8a7e359a324c63f0c9a19247f349879a76150c6b649338c1a35f248fcd71235a362a41dc60d1aad20e64ce860d13451f86307908a8faf1f5c4d7898709c2265a3ebc7d7237625f23ebc4f71d311e6e366834910751e46031828304ca41523b6cae50bae2ba23b2c0dd20c51d4e2519298897b0f041ea84bd24210dae878836a8e930f0c941473b8cbe20e237eccc10c26351236dc34d0fc11b663058a3a8c5f0c0c26790ac8c5718345bb45e593c218445be45279b2a18346d144dd8c1a36520fec1990abd04760fe811d05ed131e336865f061111f60fa8ec8882f10fc6fd43f9923e24cc1ab83591269082607082ff04110e5e1a4839687e31ad47e9429d887a27c400e90fe841f031c3cd41e3868a42ea0e5c3a1178105160a28bdd17ae32d20a8c047176d004e27584f7183d002e3a4829d1df6035c5048eff002e078c77380131dee0fc40058f0108ce02ec15282a1054e3bac7768ef31c821b443a681511601002e77b829d1df6282477f86450c563ba41078305080e072c00543f181ae282477f8017002616dc2d98eeb1e020a94868429d853a282477f83f11dee0a1422883f90b6e1b4c3d291170da21d921c1c45102fa04cc1fb84d1070600345cc438382660fdc1c143ff88d60a6c3eb43f183c615ac773438382fa13440944365892614cc24b41e581ba0792154c38306c90a760e58eea84a7143c21540a388aa0a5488d400b9dd6071c77b87ed0e761b443c982530bca04b40058efb01463bac77b81c70fda1cec2d381e31dce2f54323864307fd094e22f82930b7604b402883ed07d600341298efd00160fdc77d425383c63b9c0c0911b018a3bbc12183fb1dfd079614d90d083570a3c129400b81ae119477b81e31dce004c5048eff002e0fec05d86d91dde0314005862f054a0a847798eeb1dda05fc1b985b71c821cdc29081ab0ac6125a005ceff1dee3c042d98eef01ae004c00b80bb0502002c14e8223042e3bb413c8ee904c62842005ceff1dee3c042d9845f03c63b9c77780c51dd6002c0be8ee2825338dc1f240a3818e11f2009c0131ded00b61f8876c80273b8c0e5802d00263b9a016c02d1df60fdc22880c70ad6028c38b85a708f2183c5ea40a38266072c7758c39082e1372016c74914123bfc0f18ee703963bac0bc8285018a00b41f784071dee3bd42db839f0016028c39d87930ea60fa2016ca091dfe02dc05484970ac600b436d86451e0204a40e58eeb050a3bc40e58eeb016e02d411c8ee9038e45541544129825a078c77380c503963bac1428179016e02a439b852103560dcc77981991dc63bf42678128805b02a40e58eeb050a282477f80b5060a017c5f292d3003600b477481c70a4e0aa439984c703ca098413182591dd91b6e0e58eeb14123bfc3158ee9038e078c77380c5050a01440bc80b7015204b477186fd0e9a1b6c779819503323b9477e8065099e446c09480a31ded1bf60e58eeb050a1b4415485278b6e3bda106c1d904bd028e05181cb1dd616dc22e820d1dfa066477184dd85fe3bca23ec1e31dcd105e0bc819503323b8c5d68e551df90ffe3c88efe85731c5c3c983ea841f3bd41cf852683c7004c0e5c22d1de1004e0098eeb14123bfc00b80d305723bd41ff820f1df6119c77b839f03963bb446382a11de61f1c77e8ee308ba0bfc37e41cb9dd6282477f8ef70b6e004c1078efb05723bd41ff801703960a9c7798ee305fe11f439d879309a2) (ReplayFast.packedGroup 6 0x196e14f865a949b17cc1e483110d6a293254ac69115292b3e81690250c063f6a561c06d1d71244e4898ac3159d3cae8218f3501923caa821c0c101863f8a7cdcf9b0ad6410a6d0cda12082345a789c34f04fd329e6548b998c0a329a094c605196100365cc800d025123a603180691e250ae615c812491ab235430388e89e5b117c1f546678d32136c71786670cde3cb2133d04f04cd3cb68c68f2c8faf28243eb5077899e134480f4db18c0a36c2838c05308be44621d9c4b7006e0eca259c6ab0ce212c625984b0a0d706dc29a8b1a896312c40154eed8cd63bb223fc4550c8e11fa834c581032615da82fc5f5222540fe81f8c0ea0ab141c2778994a07f32d465b8aab20be2eea40fc34b103d31e62728c78a06f11ac1af4e8180de3a0256ec0a9016e125a561cadd0a8e2b0a6cad1351b293f9e2a0853f19111e0e33b87829f33159c2b28f9887bf01041ef4fd3895613626ead0171baa3f027e7cacd09ca2afa64cc3671fdd31be83f8aba92d313247ca8c9909da25a24bccc6f12f13dee03380631e452f5e3318bd69ed719bc25384a9238e1b6a780c70117fd3bfe7ca8997190e140c6a64efd899a133c7b54efb832e11a43758027236d3be6331866d0b8929ce04590d894cf29cc533451b88d6146a77ac1411de93bde34285410d8936ae6d58376977f23745df427983b209e26fccdf91a553bd692783769de73f3c850819b0eaa15ec82991de844f0ddc11382d899cf183c3068ce6956b18143048ab49de318140e74bc997f228463048bc8878f1814612408981120f1c50843a7874e136a0f9c1e703e600aa777c4a315e52d660cd8b5894fb0d5c1aa8a7c951f2a3c54c4a7f952243ac53f4eed81e239a2775c353067d2ab686d8aac997b32ec3028cbc9dd317d47564ee7970e181c5c94ee39dc63b964db860713853b8e306860513690a36148828d1f5927a692a8e288dc3077c37046a785061a9a4ebc9d713d1196e331865b0cd219bc1064ec39d8e3b0a767c6051909361684b8d848227318c6c641038206044c01545af8ba216ba1c1c0c7070530e60998c3897ab031c5ea488d8cee2232329c5f10ca50ade06082b68f2b064c3ca4eb588aa47b2576c02515d90b261a482c8948b222c91441858a6a2912002c1850009257e06e895e96471b34591402d88a200b22e1c6950b8504761a5811c87ff01c41ff4eab81ba1e3270ec52923fd384619692cc9bf71a548e04de788d645f26edc13124b90c76266925a83630c740d84dcb8d923b3a6e1c06324e536ee25192908f3f17d43cf4d7f8cba19942e48630991714c415a4bd1869a46625c7d0c5171d2e6e1a39236971711548de4aed80324852575c6b117a12ba629a9224948b1adc8f9495d92ba291228ac5330a292b66170913c95a331f46478543191516ae2d587b295930cdc7424abb830649fa559c13b11c50856027818904292aa602383a5087e0f6a54ec46324e10e160ca8bae86f70dec1c286ba9517147483b473182661cc203ac0c1171601d21fac3f51bb527463308e76831b063435f8de6939b14c43648576922f04640838e68864b1b2c6fd41cf95d2073c56c832515d6245c27b8aba922f2a2c5648dbb0ea639fa3e2c3530f9917b636a8300864b17b419289168bdb2ba45cd8ad115162b2434889cd153a073c56c81a10a0613e45548abb0ee22acc23a8aed13a2150483582250f8a17b482991e893a3273454e832313a12e6e5458ac9039e2b645cd8ae9064a245c27c8abb0a5623b46e1432595162b245cd8ae90d220c9470e4b9b95162b2434881cf15b22aa4281891715d20c946e58224864b273454e832513a12a2e0e78ad909da245c2708abb09d22aa46bf9146939b073c56c89cd159213ac57589cd15922e6c5858aa8939b2ba45458aa9139a2aec3b88dba939b073c56c84f709f22732165c34903730b2c0dc839a95cb07449424a8b839e2b642808503139b273457549d1951640dc572903715da2a2c71388051cfe1844307865506ea274455982ab069e022c7554ae595da073c56c853d0a8615045648ad1095638443ba90531c8a2b9434a84d89c23073c56c856706ed36fe83184650152157a6bfc3c91cfd2e6e0e784e915b12cee1e58272952b17d48d749cd9afe245a0e7c1cf15d62a5455489cd23512a560e78aeb16762e6c19b8a95122d2e6e0e78b9b15d52cee4e681cf15d62b86364820a939b073c575869115922cec57481cf15d62bb43478ae50c4218c43488ac90d262a2c4e685f91ef6104c0908337122d27360e78aeb139a14f457485cf1b7e197c349868f15162bb457285d90ba22aa45708ead161627448d38a9c9b7f073c9678aea9737372c0ce4b3b9552073c57589cd0a7a2ba43478aed0c622b9431085d907c616bc81f85f515c12a562788ac88f9b0b541c0476d8d0e0d545f48e110d890e5e366853506922cec3cd43518bee2e6a0e7caed15d21db40e742c18a6a42620e7c9cd0a7a1fe41a88a9506aa2a7436681bd072e0d240de8535139a2ba4308860f1b7e274455986ab0582022c3e681cf02e53a6e07991b4939b2ba44e68dba9d330f1472ac5f71d6927364e68ae90c2239fc4e881f51caa398e2fb8c1e9cab1b245758aa91caa13ec55d4e5595d218444e890df1cfd3906430866b253138de2439094939b27345918a9c9b7f39fc33a8ae90c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265219fc33f0d362b640a287e100ba26dc27f8d210ee233823f0cad90bae0cfc34d8145150226cc27f87e095b30cfc556c5cf1c5e4452540cbdd00ba05124b1d04f020639b219fc33f0d3605145408d5500ba258a540c5d71aa2175c02e84f31365236e50c83b914350cfe19f8d5511b6258e27989b691b70cfc6aa805d09de32823b6c6051a3d0cfe19f8a570bc6236c540869b226e0cfc46d85e315021db44b184f30886330a4b1c4f319f91db62f1801712fe26ec4b1898f12a2471450c899d127e151c325876c943319dc35584a514322b64553c1191a692a062e7805d1fb631ca46dc4ff11b5295e18d8396884315441788e1d1cfa108487f48db91b613944c748db8bc601742728c80867f173c19f8d930bae363c10c8a57222a236c3368d11221613fc4d34a57867e364c8878d1121a6183c66b49238d2e0b6c18a8922943319dc35584a515b209cc1e583c307722bb4015433f867e286428289b694330cfc27b84eb1a42429c6aa48db8a72005c2e788da867f175c19f8a570bae286485384f71a390cfe54085e30d36017419f92b08fc334743b887e09503005c2e784f70a0a13ac4bf898f0a72236e46d911494af14144d94a1989d63542507c64506e9248e10c830c91b7245c4384855989e29a462947bd8c0a2fba37ccd930c22295a372c331072d0526198814886d342840e7412f825e0da224dc5330b010cf656885410a8e31fa145c34f0427022c29d817281a3034495641b38242495a068c0d103660514109833d0bba0a2c64b84eb190a429c893428b8d9a2ba4145433d867a0cfe64884eb1902429c866433d8d9a2ba44b184f31c3e3202109c1b3177a2fec5df814510aa0344109833d224e429c89a433d9822177455682d506b219f4145810f214e3ffc7368c85191a126c2a387bd0b2a46aa145c96709e6387c64242138366051400b85cf01a2084c6518c0b1921084e145810f036e39b457491650cc219ac25383f1008e17241098d348517387c89b41b381a214e442a81b30692425c14590bb22aa0d643068aab0dca416430a814101e628540ba808b18cd0a2e1a48539194a2cb455383590dca41640a080f302e206f40da8ca28367034429c885511ba283c59a87eb0fd242fc58e875d1dfe236c34182d5067e0cf4181830102820a2c4918de50ff211843068aab181e1f9485e81b3018a1be2491c683155e304c3ab86150fca03cc50c819b1635236e59a87eb163a2cdc5998a81161a184482c924d03362764079814116352156068863d91163daa1edc71f1da906fe1ed808b1ae5034606892ac82931b340df40d1a576444c5969097194203448528aa706b20b5433e84ff12c6052475781b718ce434431e8b430d8603cc858414981a2425c8528aa709fe258c596835920b21b94079814121a241ac75740d1a55a034465c8e1121a1034684b834d173a14bc355867901a20dc442a892322d6346c1ac814912c23a740da810d232612ac0bb817111b6198c16f814103aa088c44490eb047a107c3288dfb05e2201429e8b8e81a32e7446e80d121de0d345ce84ff09ca4464820896722ce321288ccb9d11ba1834068c34d194a31cc88c8eaf09fe13943fc819b12c6320429e8579021a03443da516b924638444b04923872e2c8c194854f12b9215642a83291245034606887c09a3731ec6098d1b09fe0e5c194896aa2cf06dc086854f0f6a1f040688578a14b45546524b9d973a0c9c8524923964e13fc49151558c1a32da852c39712c206d4086813e872f06f440b839690ab2d3c42a81bd072f0e5c5914ef9821a3be265cd2ab25512fee8528b2c977f329465c8cb6973b2e745df8bfb21a13be60db813e97f72f5c5824bbf98ce43440f8823f07c12cd634e82d90d062cda586cb37166a089c5864b9d92ba23741b38e9d232a0b7c5d6810d069a0cb429a81b702e21b9c8ad8223047a3be40a28ff291bb237458688dd17f62e7246ecbbf06a6237459b5145a09e0c2a651cca3219a3242163c2bf058e02ea85dc60d166535ce29c89bd061612a46b9817487b714e44de830b056a12a425383db2176011c6b9513d8dce49f289bcca312c613cc6404379a22242840ef80f306f131962798c64a26b1774895cc9709d63212893c5dd12ce141464b4fdb9fb61f7285dcce307b5302e275913686f32d0c1bc83e097730d3c85d4a0f9772328c6508c0b165a283c55350c581aa017a5ded0c5177944666518c0b0fca2cb27b5c53902363dac1854fdb8cd64452574c53915d21f7408781b722ca16042bd8047088203bc7ed51138c0e183465750ef8c1a31da507c3530d060b443ab86e5217a1f9407981410562066c58d8a0ea1bf04345a150db83be3b5286cc1b71c053abe7578c90a1a3434430686151429434693c8ca0a18b2ee42ee8bbaa177022c13e50a98c1a327e6508605193d429659985dd1669304660785dd182142661ba8249055622fa84bcbb91dff18345dd4c7d8a2631f2633ceff18da18346334eff8c1e184c650496992d23bfa6b9cd7302ed42561de924aa117045c8b55077873e0ec2821c6cd069244aa36dc11b0db619bc185493d8a5624f2816d25f0cc239b2812c45107c93f2e8168fcb0b6e408a7fdc3531ff641327edc17119de05b27b7d0771edd0f861a783e09d73046c1a682730cde095a671c04b23012996532861719c5) (ReplayFast.packedGroup 6 0xba645984af0bb60ba48cf8ce08bbb472c8e742e994d622cc25782e90bba33ac86985051dc533ae2578ce094d7173c2ed88b3095e3442459c8b314d5306e7178ac094d712bc17485dd0c0a175e77184ff1a3d12be17485d70bb6173c257903b1c6a07d451044af895e3a645354b7596ea00948ee4bfb8c12306a459c05d0bb50ba62ed805d05d10bd60fc82dd065a0bd4080835085d32fec68c88b30fc2387c675850505d1346645985db0b9e34445fdc5db116614e41e49156916722cc63c88b309fe3b924bac327072d22ce5fd85db0b9e0f145cc84ff12e90b7e74481ce85bb19b416e82df1166463a68bc12111012dbe13a8b6e9a23338424383c308190ba617489b699f32d5c27f893098f33a346954a8198f22a02676c2d50685333e5cc84f7199d33ae6c985d31b312d865b084f31259335e5b284f3126105261a382c50291333e66d86091b39330e30e8dac98430f2472a4c1d999218246af444b8786112a48bd0c9122d2f2e825827693d713dc2758d0093ab27544f54b2f8ba6263a4c3c9870a823c621e5c327079526ee69184ff13750f2e08d834d1d72095c1e583b91eb51b6e60e83531795045e08b81f703d21b6a509c4ad09b520465c084f716b5045e1a6838f04aa045c7ad46db869a422c7ad8256831b11840c6469797a20dfc33682028bb71b6c2e788110bb6430461081f50d2e0b5a2edc6db0bb6178c2f08da91022173c59781f505ae0f3c25748118db6173c6108cc32182284c0fa881105560b1466785d7195e303c65b8f7522a5333e36d8ca690230d3c4084cc38db6178c2ed84fb1a4d20461f0827f010a2042610cbf5165f176c36d8a6a942707ec59785d716651b6e661847d0db5282e3048b248db7308486041ef8a72046c7f486db061612a40f746178c2e282c3048a128c2f182c30b8c6a984330842f085e3198613bc283847d1aaa429c4db4cc39442173c6108a630b1248c25d6c1f917593086610847d195332a47394cbd86ae29a2654c4fb17eb2fd43028611142531a63aa875d211d308663490c10bc63082634c5e12181319e3138524984313ec6904c0b8a0e13ec4bf4bf3878234d25dec34f0fcd2e6665e860f1bf129b655a81ce94d729ac536485d9606175c5fd4697879e12bc2ed85d718cd12be6058ceb1b710cfe257929283f71a5c19f81fb0bae21740fd85e30bae1a5c19f85cf17e60cfc0fd85e30bae2ef45cc485d8792395442e8a6a97e70f3c88f860f18d12ef62e78e4a83f707ec19f8697177a30842e7812d1bda1f820fdc697067e07ec1e78bf30bb6319a0fdc1fb18431a5c19f8cb917e6176c6108cae98cf319c6574c218d2e0cfc3a98c6697e72ef4610850719512ef634b833f002e173c5f98bbd079201744ca84eb135a329657982d7094e2f662548bd8977b30845f98ca5184218c434b833f002e0c8466185db195e321465b862503f60f541e084eb2012325c2db8fc30422258a0fdccc30bb6321434b833f002e2ef40fd81eb209e13ac5798c969987308434b833f1b72330c1e78cea9987308419f8bbd03ea29b265cc53911d932964df85db12cd328e1248c7098e7182c4e948fb8c2223ea34bc6971842175c6058c730bae0cfc74c8a6a98e7175c2f18b988d2f1a5c0968bf309e62a02629c53518a51a5e6108bf3067e1a5c69385db18ee31cc6fc4697867e1a5c2ed84e5190a357c6f98c739d3201744844c678c1231b2629c6cd212530be25882f09843217419f4c1186360b148214a6b8c0a184453549099386182c4844c0b8c0a183c674497592ea18244e14bfba546345c282898497e70cfc33a801717e607ec0f5866697eb32bc3058a1497e70cfc2e78bef9c5e0dfa5ecc1fb03d600aa1e2c3c5090e10325dfc0eb1a312ef62e782d694db36e43058a6c973b02ac05c8494971f371c3048cf8966b14046d04b0d8fde424256cc3c9228d004e0098c2f09ca3082388c1950e21289e1e78a2725312ab61df909093d314fc6cd46bb877234d2294c5290d7526ce00c808c92470d2466749179b2a35aa1cacbf3011a49f20d6c1ad0729236e8a08c94913302a48cd47df8cee1aac25286708e030f2c01e82b4820714dc360830b04de0ef408146c18a6e129c827810307a20ad2340c539122d1446947830a89431b0427284f313110cfe34d833f094214440a285d30bba1a6c34085d30bba017495046819a4e1dc456c4511955a12864d98a57067e177428885d31ab6128427989be89430cfc2ee85110ba6315c34d81451366005c3808d27113247bc5fa85d30bba356c8f8869b11b6360425087df0ffa1a046e048db944a2b62380c511067e17742e9869789ca356a340c5471c511446288831b072e26ca288c33f0bba178400b8681190a248c02e8acb132a13fc68188db0d2e18642ee8d3f132a47c428845958e021b0a288c5dd1ace30d45ec8ed705a2441c81e86c3026a16543fe851113d11a06586833f0bba248c34084f312311a0619f85dd0bc21a0450cc4f312cd1a0634085dd002e471463c84f314321a5c4d1861909422cd471589c8966b1ff44a187dfa17e0b448a785950fbd2c362e7805d1fb60cfc2f084e525512b663098cec93670cfc2ee85e1136644aa540cd0309fe265234bc53904321a5c00b85cf0b8a245e3358917061526ce02e833f0bba1f863f08d4b09e626b23f0c50509d6)) (q (ReplayFast.packedGroup 6 0x45fc8ed82270c52189c44a8897018a1b62084ca21023a1e743fc81091ce91e763ce87f98c0a333a3cec6050c12336c17486830d3a1fac85f80130c1218142808ce118da235c07990a1156912f60db90de821304540844013802604745d6811d0026384453140138d06004c174869d0fd2414c08e879d10aa243425e883309ca1fe4565490d90aa2ad2482cc1d09de31b242ac68300260ba434e87eb217e44340ef879d0fe2195408e88551c820de402e8ca890ab215400948f79a0613bc63b485594420ba442a48ed8c0a414242ac6830d3a1fac58e910d03be1fc432a834f2212284216fc68305d21a743f4905305bd213e3028c7290672af43fcd17f1f9d1e765318e7f00260ba4341869d0fd642fc3f8865506f239d2360cc5923ae1b0494c44bd98b20f3c94c8ad50d81042625e883103fe04243ce8fe907aa3d6a009c013023a3a5c101805d22c5080e10186b715d11f960db8535069e05dc0428b430fba37448b242039b9e14d40db87dd021e05dc8b283d5079e413c44492b3244d004e1018012881f2eb408e42038d060474174904904063f32115c4a5242e39aa101cfff0456181c8cf8ad9182e310c618840f1879047608e8203125e13cc28384ff0a0a2d8c5988b5516f61dc42988b4511da184c5c246d983021ca2101c683023a0ba410189530d3a1fc432a87e920a6271483691db0c82270a101c50509fe141c08e82e90406309463a8d151a5e0d5c3fc853d0fca066c2bc8d2b090e183c65d42038406047434182e9094614e431e830b0bd3073c0798e38840713fc28384f3023a1a0c174869b1a02320c34e87eb217e18f419c81cf214203cc098916508123d9a08ec2031066080c2f4811d0db21d4c30489248db3080c36c411d840604742f4c2030bd220ce3028cf88bd3141428382030bd21b643a988330a6223b450548338ea6182459f46d98c0a335a2f4c507040617a459687710c0e448a2f4c60716c1080e41986d904061a0c17488550d3a1fa482988f7109e182c4c1890d20da186431285e91209213e1018833109d23de36c82030d36182c2de485590aa20ce36c82030d060ba427f88330d3a1fa4829891d11ee182c49a491d89fe247249ac983146e41b431286190bd228ba48ec4f30c1628a247bc2030db213fc516483389fe1b6410188328db3080c36c8d1a90ab080c30588f6909f182c30389028db3080c27985070a0a213c36c853110aa1d4c476861690ab080c279860b0c0a290a36cc6d90ea6450a427c63d1269196e6758966860725b4277895a84071a0c17483030c7a196c34e87e920a6213c48e8855040613ec4b38cbd12d524764278ee290ab262465e8984909f196c34182e90d3a1fa482983030c7a141c27f884f040631dc65e8c7a909f1a0c181865b05d213fc34e87e920a618f43038d21197a348a32dc303109e18f432d860704062542427c3030c7a196c27f8ea30406308a181c68305d2215434e87e920a60c0c42782e910aa0c0c341869d0fd642fc3f8865506f222ae3028df6909f246465e891c8607215434182e90d3a1fa418184ff20a6213c55f8cbd1579213e27f868305d21a743f886550fd642fc1bc8b988607141c279868305d2215434e87e90eba1fac85f8539126a22ac42788dd0fca04d409990a106060b54549484f8a72237c476891101e6428442749118792237c57981190cd620040f682ba9157141428384f311562a945788c7e915723b4455912f122124d61748539126a141c55390c0926b1414341869d0fd642fc49a887101e6428456b49358a0a13cc87a485585d2215449a89551d22256242ac68305d213fc548885515362e8461587570d3a0d640988dd290ab141c34182e910aa1a7434187e920a6308460788dd14d2304a42ac68305d21a7430387e920a62152548c2cf1521215642a8c5092e326a423a89709ad7046408387ee869711f40fa827720960d2c2fb824695e34a6c85042df8c0a0b7c8368af0942318145084a078c0a182c5034a9185aa2a4268fc1c101392cb63038b2c8d2f20c434b4d1b8c0a24225e8c6051bf90b762fb81f9183d080e0fc85f710620b741018bd097f718145fd4aa7888633822c5c1f5056714e415d82b315aa162c5534c05947e2f363088d5a920f241c30889c29117183c635434b8e3e09fa08ec607125904261a58109103e0aec336811c85eb17dc17a42dd8bee0b721e5c88b07952efe2f8911488ff032423f43d380420f4a3b7c0c70edd24e606389388bd317a487c42c18d9a0b020f7c88b03dd2bb625d8bbe95d714d486c473b8be61cea3cac0db0f292ab60138aec8d5f1abc57549e38b162ab2474c06511d118be343862e8e9b0a143a6420980a208224a4c337027d1e460608790928f010469a454d830e15321e9c01b07a5083e0c0820e927748b43ee476f88a21dba49cc181252d12f641884bc903f20c44f144af9dce1834257465b8cb613fc27d89468cb725242838c04865b0cb427284ff12750cb649c84f317990afe28384ef132508161968b05103e07c416282050cb604dc091408381063a4a13ec27f057e09f268ccbb907c20afe15f825e9a2313ec2838988966b1a6c59a4ceb89f6141c4c2485593ae21525bac32d1eb62dd220dc41b158129ae0de8535245e039c93e48b3821e14e458d45dba41229a210bc2171d96137a257c6051709) (ReplayFast.packedGroup 6 0x19a46bf881f847a0e3a31ecbed18960d4c5c0425184a20c9e208863084a3207c31e8251104a2c12128c3270c7a0944412c66f0cc6136c3eb481f9c222eb418b47cb8f96232a259c01d005201c425984268bdb1a2436185ed0ffd1f2e589835915f62e8a189cd331db634ba177c31305dd1f0681787c120660fdc81847c187fa0fcc81c46d98c1a483220dc8d916220d541ab8af8871b163c20d419f871a067a35cc5d1138d19e658189c086570cac307860d19c9180600989f48bc317843e045338a662f12294c6ab0a51178e58489791fe917862f185e1136d0bd6309860d168d08de4bc9014840b0814933839314c5081611b8205021a08dc41282f514c512b62f8877e86df399c6be423786de08dc33c908d0cd2314a18fc5f9063d0f2e27f89b086fb186c6614237846e0dbe0f881f914c50d1660082fc842f2fc45d58695042e170a195ccf70c2636d2193c1f9062f0c5c308860f0c1a287a18bca650c2618545114313930e360c29f8d5c85df261c6cd411398c62f04089853f1ad108de08683cb064e0dbc33186010fae0c9c5eb836e82c736d43038dc4821b058c4ba810c83c72f9402f803d04a9058e33486ad068a0c9c8468257046a420c177410d895a043434c8327146a19e40f19261062e2584365831f062608dc195816306f912b641286b9064e043408b8b05095a48ca35cca63021a2f5c3e545cd92f2405a1cdcf631fde0bfc7de43258d2a39a42e640fd81c203f43d9410d868a0c9c086832507360cac11a82430d710e6e32b86d8821b0c9c1cb810d064e0d1412a8235103e0e6c1f8813f0e3d207e0da8656821b04343da47f98a7214ec1eb47e783ba3a042e647e5936e13cc6aa47c1938e177c4dc47b58f6a25a225ed24b18b2413a16fc4bd05bd1ed67ca86268f3b14c46f747578eae16d42db90088eaf3ee42d98fc28ea7403c7fe84351e6d0cae1a2832b0d960e6a36cd08304a91ae6195883f0cc60dba353c04b07b90ca67ce8f1d04d23eb2192c329064a0e62326c79f14c518a68fa8d611a5a138c658433d867a2b447f38c9a897b32ac25e4325847a0c92313c6270a0613a44cb4627935e13c46a645e9a022402c3018fd8881f0f3c24743bf877e103a2a4c54320090eae33683aa897b3dd465b440f9a96368c2a3891e877f46b4326891e86f302e46ac436981b6125217bc2f7190631d42708c9485ef0bdc76284e31a910bde7528d1485bf327465942af8bf2104a14ec68f065e4532115d041166a31da113c6ab0a5e1f9a106c5f7079232920ffc7ef05c637c208ecd3d13e23b842bc41118a0e13bc4c7410b821e1f92084c4a504560e94179410187c22ee414b820c809b0f8445f8e31242607440268d652145004e0098101023a04240888b9304062d5408589e51c6e13ec598410b8202004c91c41098202004c5bd811d02122d8c85384f716a90426009810109d62dea080c01313ce0d3c0888101023a06dc6e78109168603fc08587ef1d6e0efc015922703da090c1f04101844e07fc080810900261a6c74c8b4e844f004c4f3410183fe004c303810083ff004c08889e7023a1b040844111802612ba084c01317a104064ff8b508027004c20781108027004c08081cf05d204442c98a05021227dc3088bf882131a0c34e87eb217e44443f88655163a3fec08441118202298a084c6830d3a1fc432a87eb163a44341678757006a0d4c82686a706e904060098683023a0ba41a781010d3a1fac3f890bf163a195408881090a76022c1bc8175039e05040ff8eeb1da5042608e801302021a0c174869d0fd642fc0888b1d021241ac0a08eeb178e040434182e90d3a1fac58e811d0212004c85f811120d60504775860f17f1042608e80130212429c1138cd909ee32ea113c0130c1e367408e810909ee429c5cc411181e604341b441098202004c34182e90d3a1fa482981090c1e30742758d9c8213336467a913f198d04060098683023a0ba408081b70212004c60c860f18b50406009811d0202429c61284f7188d04060098683023a0ba461984eb188e06dc0808109897a17a45a14101802630cc2758c47023a040410184e51849040687e8013823a0b7c5d68013021204740db81010d060444174869d0fd2414c3f58b1d217e13240968227030a0a7453d87c1028203cc77590a1152e45fc54c42278ac6181434182e90d3a1fc432a87e90eba414c3f590bf055e182c53a884113a60d5c8ed822720da220431485491cb64282157c6830d3a1fc432a87e920a6294445b8d8b116a0d5c8ed822720da389c31482af05ed0426084801305be1d4c0808e7309ee454216fca630203189c1a78109023a040408881090026189c3a9868305d21a743f886550fd642fc1bc87e920a60b7c81d86b9157e45fc55e46b98d7245fc27d8aae8d7313ec55546278212044408e8e1105d21a0c34e87f10caa1fac85f83791cfd0bde0c08c668223281c08e81090c4e0d3c74b8101906207fc0888101103e0efc5ba41ff83fe0bdc35c866d22e11ae60ff883105ee2e243368ebc8c4f281c08e810905d2189c045853b069e06dc0b981411cbe03cc341869d0fd62c74548875714fe2a82313c01302123a5c3a98ed90c0a13dc624454f8946492a14ec7b50a9e0a748c341098d062fec174869d0fe219543f490530212158c08e812d0c121ae41ab906d1c4e))) (q (q (ReplayFast.packedGroup 6 0x63614a818c841300d4104422b804233ea113c3b9128d07fe3078cde83ef205c29a842103ed07e618984eb0a0a264a0d8c3ab13910546078847d144104765db8c2e81e306c408e815114420d3c07883c9148a0aca078ca2102a23954510834f02a20474084869b07760f346f082e30bee0d441bf92270cd609f4078833f0fad03c619080ff01e2055409f4151823a06c4084869b0d9e054429c863114420d3c3d682271bc247343328669013a0acc2f181c121e20a74760834282a308ac08ec1ff03f204240ff811d252a054208ec631036e2b648538fff021e1f7419784a922ca0d6c1ea832d00d6047423788b2865b14d468983f124ee41a20ffc1b105d21a6c0ff8445091a34c41968a811296128430e85fe891b17dc5f7444580ba07fe0ff844488df1b9c05a9277032e11ba0ffc109144207fc71782bb22b20d3c33a8dcf04fa02143334445888a12343028904891b331c2778c6a888b183c3048c1d09de32ba214ceb311b505462a9860f02a10c0e4ca861111f909de6ad860f198908ae2c7822a83ff259430284ac83df19ac6b58272836306c408485f7063628842228c70817702ec1ca848d1cfa154426341db983a183c3028cc6837318143078972836312c408481db069214e40dc827704fe01bc04282b3078234d40d885791f2a128c34c88710d66057c87241b18a7206c408781b512762c6a0dcc5390692042434d84e50606202c7ca81ef0d3221c41ea83c1020e0b8c3f781ff0fbe1ab48e6809d00be0d8c21481b889cb2224272458da286140430b44e58a72248a263d21d059326cc1644395837a14d41a4839489630b1451044458f6e0dfc9139027098d0d0e108915e83b704241a48a2104ee09fc0ed92630e3d076e1b081da86070c6c82142c9837a14d4535913c82a30c0c2838c64821304245e8923882130ba41648a2100260424638824906861a0c0a843438d061a743f58b1d17924a345c741db83b6097c2fb915915a9054634e87e920a61814307847d19b23344674914b19e904265108aad00260d3c11388470b1a0aec29781510212050417486830d3a1fac58e834318e2092467686050b790d0e5108aad00260d3c11388470b1a0aec29781510212050417486830d3a1fac58e801d18e209242728bc882a328845568013069e089c423858d06fe17dc5108aad00260d3c11388470592163415d82e90d061a743f58b1d0a5e45645cd8151010a12c41798141176a0b546518342859319d429a8445002637bc1648b230582199423282bb06fe101424945e39d762fca2e1c2c50381111622280128b1b16343f78085173516f63078bc6888b06f41a4867518a6111433291cd057602743578a3d1a7916ae30786111439163e302860f18d6140466c4579858a11f41a386750f3a11148e686311a3d154e82a8a19190914a63e588dd07c6275227bc1c70e9a1fb2272c7d906860b5454643cb89ee0f2a237c57908de1f8a256c65b19d613fc63b44499a2231ec27f896a888b1b34294441d8c5a1c521dbc18b0b550eae2798d66872724243028906871f02a48cb4315862a29721c6c445083a02ea022c04516dd0d363368eec865f14c47f44327a1da345218ac3150a0a13ac47e4315920213cc51d43139a9213cc4d543098a7629ca16ec60d03e10b6e29d84b1083e1f3c8fe920b02b2488c41442a584460a9402f429da13e48040b941f987923a7a00ec1f9072600720fcca6303f20a7400e42558c52181412a429d862a0a72152c73906110a7616d838e84af1024137425591ee139427d8c84822f183408b861509ee28ca128c60f182d081631e8af5174d058e8bc8c3a803b08140b181f9003a0cbc00986010d2e09041f08cf2843f04cc1bb4163840a004c00e832f02c6081400e832f002618346d842178c2625da0fbc553017507c630a8a3283df1ea43da41e98082017a00ec34d0039078e37c81178c2a183452d4105903239b2058c0b106b20d5c5cf40b195ee0d545874027a1ba1122011cf8d02663d9a00ec0230f3e00745828a62803b00740118669240d008e0118631040a004c1b385e28047081400e81e90026009c1c78b05020a095c08d8023160e02c45848367129616f450682b11fbd02c610f85c70afe1e32013c01d1df2041400e81e9040a078c08b80b30162004c31b802683c704143bf8e79054a46141d58205003a07a4009857f03c60edc67941e98d920a72082c105047a2dfa082c105047a0952082c5f10bde008c08d895c80472f5c1c7825703d207dc08281ef004641e434a8c1a8047008c10b41ef97ae207a0cfc0b9219501c647d8984803b081400e8117064e14ec0cf4027802e01c4037836711ca2c24567401d80522094013801d13c6298a00ec8250052009c00e82dd14c500764128029004e007432681ee81a30c4c7b28d24804f07c468c401d84a200742568251003a170c7d782050026009c068877f160e189a013c58f071900761028251104a17bc3678367003a0e9404e8e0c803b3ae42f885ef003a009c0118e9d04620c922dac5b50b663f121d5c66f075507be2fd81ef175a2582412c8250f3e3382412c205002633ca256c5c7095a088c1c7438d8bde3e020cfcdd9033d0c9e7ee915c84a30c9c1028367071a027412886cf1c190e361288071022e11ac31b8631054a20942f7868f0719209610286cf1c1a) (ReplayFast.packedGroup 6 0x121c9578116872b213c0e743898c2223ca1acc243045208d43ab8fab1f821bec80b43358e4a438c393910101ca2aec0a384c90643143c2ab417182e204141748cb482e332dc8608321181e04345558105196a0b643f590bf02e2077c19a41718642303c0868aab0692041465a82d90fd62c740a8853b177641640798e4d18ee13fc4b381b5168605c450a8141253e32ba190c105196a0b643f590bf218200745558321066b453c5dd432186e2041465a82d90fe219540ef8151177640fc5f4824904c62ee450a42d5a0c203e20b3c1210702059c36a853d0ef242142bd4105872a10841d4810512ce0b5454a838a85ab2eec19a8c0f196e2ccc1ac82d5020a259c1c483210eaa1dd4850921901e6066c09f43f18d9617d48334335820a259c2fa8334820b0ea40828bba86031a24180920921590b461678357234504161c48cb705a20fc436491e71d0a2ccc1c5835907021d7c85f8e0f214231dc079810487e30e2464b844b07e2303c36582d1196e11142118b3307160d640d943f1996e0b441aa81a1234603dc63b853907e10e261918388889713e463b4389996e2ccc1c4844b07160cdc4b385f50666067416f8c0f15fe325a237c5f50339117634884da88970e2465b8b33003a2aac19b896702420ccc60788810dd2201416f906c87131a3c2f38b3306221a3c00e8aab196e1b2c36486ef181e325c0ef8b912356186429e85430a820e247e98c8c888b479c64b8539072a32dc82f86cb181e06841f8c63507e203cc438838a87e3494c69d43a9803a2aaa1cad11319410e2e7678c82871300745518389190e0ba41c58ea1190217ac8868b288717320c0ef8ec907150e2664183890717181c6404389991246cc603868f0bde320c00e8aa30b1217ac2e28b29040e0b3c1ab8c850d12176c180437b8bde497a100c20103da00aa1b7c0c70f610d6e2dd845f1c0d0c6e029806908ae446a170c2851c910b2626d84d70956421a10cc219122e355a15ec4870895099e844878909a611744908e588433245c1b7420da40a18ec76f863883ef26c44958357129d05de77e8f6e81b305dc06c8174823b37fc1c5405b83ee08343da81f700b60e24126869305c225f4349820b0d6e1ad41ad826f020e0c3408e871f210611140b980a901d9047608e90b9060d08363da86930712082c35a830b12f907de3da81138462093205dc6b70d6a0fc40ba818f0b59016e18d805b022627440fb820d182202ea078ce6301e102ee18d80ba841b0b241e488208227016c18d8211043208a4118822306f6015c08990430591044e73180f11c020c6c10683c9209e14e413382bd0226039c1d4437b8462088c10c8e010e3e25747d18e0106f627d20fbc05b1c02257402d8e010cea0c6c3da86cd072a0d2482b81f686f703c418fc3cf05ad0b2670087d683cf3934078405b86360e5c237831f0fae19dc18d853900b608a41bd830680b70c6c23785390962274412b805700b6079c197405b89620c6c237831f0a72274412b824703be12b407982c90cf6016c18d855714ce07ec34e848d202512c6258846e80b7016c18b44b18422015c19744ad80ae451410889d10615128648d890a891b3d6448942378d6a21d2089c6310aae044c11b446f863611bc366848d162a298a246c1bd08dd12067dc845d1f7d11be85987b4888b017c73087f2884317d412643dd8fee367c13d43db872e1f5a1e6c4690ab90f2e355852d15f903660c780d887571a142df439583ea0f6a1c6c53112c6413c1e0826e86c714d4087886a84971a4c364824a835b1a4c57040bb8bee1b34821879b05961c240d682c301750ace1598e4117b24a62134c2691fa90d8627a8ea883df168c0f743458c4236ca013c027091d0b2616482e1065d0b6e29c811919c609ca164c1191675016e1e18771094a0b6c108830706c20d8c240834502b2016c1c641ad86920d8c0d641f78d9a410c3cd82cb05860d8c0fb82c887131a4c73b42db927a1294861810705b600aa1b5c5f91c290d6e73b851086874ae483b41e78422079c1234331848608f41f042e185c20844186432f8d762002193c04107b90b7685f8b1d0685042e8cf810a858b004c024c01d0091023e4f58326810f0f2c8b4404985d20d2419f80490cee29c493d808b011e06f43ce808708861abc08b408f867e0cbc3f582dd0c0e2c7419f853b009219dc538808b0692073c16281750282023c1c488bf04921f6476842c581e60b1216ec33f14e20cbc3f58b4301e6181c162c08b039e436c2e542c1858211043578c52822f0d6c02f40878232021a024c33f05ba045c02483490a7606d404582c51daa22fc0ef8249065e1fac30381cf0b9603cc0ba814106610cbe16c869d0d060cba198cb1d0c0e073c2e587d912822f4a024c33f022e022c29d927d00921f4c16288be80930cfc08b808b0a7601220f2d15b03ca4614909404986920b1476a8123066201221adc0d70101045e08b82dd867e14ec16e808b037a0d240a480491da90b7619f85930582121c86084fb05b90d461a48331257d0d0e07c8e9b24990cfe2c98ce083ef12940fb42c9872a0b24373432f9702204428084eb166e1dc45b4432da04216ec7e44321a0a61d7431743138c1e2ac2171c3cf097908ae00d822a8567129c84a429d8e762932048c36b016e0d9c10c8719045202420dfc34f037d)) (q (ReplayFast.packedGroup 6 0x48418f831eae135c0be807b07b22ec41d28fbd1f760fdc39e90cf070d01ee0be8fb900f210b403d8fbd0ede472439e407b8002418a025cfb901be128c03d8fbd07ee012c0008f5709ae136c29e8699210600f402f8f83022a15ac1c18aa519362cac1ae82cf0601052e0a98f7c81bf01ec7de83f70096028e2a8838a809701ec7de84b507de012c7db8fb90aa2028c78e8fb900963edc1f7807b1f7a12d403c802d0f1e148c284856b02be3e0a025c4090095028e0168033086a0d0a025c10f01be012c03d8fbd00f23ee42a8896d131a11d44ca404b820e385403d80df081a0f240258fc1002e3ef403c8bab014625c44df40df9f82005c03d8fbd00f214dc3b187710786289c3808661209e3edc112801d1c620c5406f8f9d046a07447d88fad0c9e099478e815f0e363e0a06fc59f0bba1282051c0a3254e26e2051c5d30d7101ee051848f021e037c0a58fbb02d6286c03d416b87de3edc1d084b509921ea40b58f1d006610cc1d887810f120e1c7dc414b814603ae00080ea80f701e42ab807a81d7118c24a40df880e028c24740bd95763df2051c10f060a14dc03c92352496198433584a301d63d5c471803d08162c347e082251f7217242688991165e265a03dc98b1f7d01e603c8fbd025a0c147db807b1e92028c2bc8f830ae63efc05e8f1d1f720c743c584d50872483a03dc0791f7a15e47c180a30ae63efc2ba812d060a3edc471803d02a6102c243801d1efa3f047dc8187002e0c740a5878b023e426c87180df25122fdc03d8146814701e47de812d060a3edc05e8f1d0af23e0c0518f4911c600f41f7840b003a3f047dc8017073e054c7be814b023e037c7ab818309a207142878d65028e1e543e3871d0e420dc4161911721ee3ec41f482b70eae0a847d641c580f23ef42bc8f83038a119483d41c59f8215e47c1812d1f7e135c504839908220bbc1068756829715e47c181531efa3edc1cf8053017a3c74019806300f23ef419791b1143607140a58fbf002b3d5c18e80e5002906362358fba80f301e405ec5791f06057c7a480a382623d5a03dc5131f7501e62bc8f8300f2064c7df8f57017a01ec7db8f1d025a0004020823500be00747ce83ef0262133c7dc8f4915da00c405b91251c4610ac7dd40799eae02f403d8fb71e3a15e47c1812d000207540988f491cc2420c7e083ef00f23ed414c82a880f33ee4268801700f2013c0618063031206347df8bfd1f861d5c05191171e5906367dc80c300c615940c683ff1f7610c482e418d9f861d5c321818c83ab15e47c18a77060d06a67118fb8817b3ec403d8fb7025a000405e8e6123c6091c7ab85791f0601ec7db81311e923ee4268845100a600040968e611f82193c00b801d1e3a054c7be81830f223eb40e88227213606a41ef842d0ae203a20d4c5a51d5a487a074c0c308f601da05ec12d00020fbc73091e280f711fc78e407988aa114c7e18bfd1f7d001e21a8da4800300040658f1c8003001c7df80d31f06035c7de856908a614b405e806300f211e43d187a10f4e44e4290893900ee0004018820f1f3a08d47d882ad00f5029e21a91bf0e95001e0038fb701a63e0c258852d01ae3ef405e80d501963ec478e84350e961bcc37b85210b4e3ad47e1928b1f6a0dcc2b581a8800f168c0658f1d01a63e0c25880d71f7a1cf439585a7014e001c1d28fb91f7610c43b740a781ae3ef42d180d31f0612c42b580cb1e3a03547d882590ecd001e0658f1d000e198c33780a71cde39c4018802f1f3a3d2407481d48b47034c2bc8f8284b3001c055826104d609947ce8fad03a609622c7c1531f0515e60998f56896711447dc447f8fea3ee203cc0d7086e3ef2003cfb901963c7403c80d71f7a11fc7db8007085a10c48fc8fba800f035c7de845101a63e0c296876f0f4a1e8c88b91390966001c1f2855189a23d5a259c0cb1e3a02f403b447f81a63e0c0658f1d01ae3ef405e843500661dbc5d987a28507191c0b8407981ae3ef47df85651f7e3ee40658f1d00f2034c7c1407980c6014c06b8fbd08a614b405e80ad00f2083c3d08479085a10c421a8fbb14f23eda03cc47f01ae3ef4229852d01aa3ec41418fad09661e943d19117227201e47dd838709a63d5a03cc0d71f7a02f4055855100f23e743ea826100f515462168435206e0e947db44b38a5a035c7de80bd015a39bc23c86d3085a10c47e084b31f7511fe7e1847f01aa3ec223fc06300a6035c7de84530a5a02f4144847f0f421a8c0c58f56896737d481b82a30b8212ca296c0d70a0b3ef4272c3f71f71131e0278f56897b183c0b844b182fa3d5a256c68b06ae1884709448d82ea092484e430d86a6084a120c1f502a10796120829b03c909061f08ae5117d070634783108123199435586b108fa07d475686310576024404e8417048609fa048c6690cba170c0e0836701220904186433181160d3c0fa8331244e09f2225d0450dd501fe35a834f00fe4ad44fd4213842603cc07c8755217e29bc3bb90990e9d084e29d808b069e2d0c0ba819b1de905061aa808b02821ddc85f8b1d01f241949264141a4322fa40cd82ab04260f840a086e0888b06dc38f44238c0a222a1d4c4cd075103fe182813f008f011c0358305080e110438380ff021e0f5c3f78eac87530fcc18e878f0a46143208bc03b0ae615bc67781690882) (q (ReplayFast.packedGroup 6 0x1dc7c1802d000d01de00180771f6e00cc00340779f7201ec7ab80031e9201dc00383911f7d01ee00183ef000e00cc2058fb71f823d5c7dc839f00063d2425b8053005e018c03c800101c2134403b8fbf032601ec7028cf101421d5c3d980fd09823a04387871705a63eb426a85a903920ecc22d850a80f712dc017878b09aa10e41d840779bb641fc18e4075800601e405f81810ace001c0d380330e4e3edc88b804a80e7376c7ab404b863a3ee201cc0391f3a09ac7d882431f820fec7dc40399f3a09ac7d8804b0072090c7e0404b9f3a09ac7d880730652000c000829704c248bc166403980063d2401780391f3a3f0c0238fb100e6012c194829704c2096a025c007080e000c7a4802f0002123c54e8fb90eae10b47dd83e70f9201f2023c26b0512191403a40438a620f5a01cc007046a3ec4203864b02e1001e0018f49000e03847ab40079f7a10dc7de8fb908a2001c02184e50186000c7a4802f00f2000403b80e90de21bdc88b86a50b4e03ec23c876f096a15942708f831f7e0fac580803908123f04327875705363ec201cc0390715010e7de80c300063d2401780791f7610c403b86f10d4a03ec27280031e9200bc7de8fbb0862030c03b86f70b4e113c23c84e103510046239847502e1001e7de8fb707fa3ef47db807900063d243a586f10d4a030c25b872f0022001a01ec43b1f7a00f47df856508a6105c7df84c900063d2403c850f076e3d5a01ec43f23f100e64f68f1d01860e947dc84510002010402f84c9000601e40008f5709ae04fc580828118822a2c7be4033874a01042038e52805b066c001813f1eae3d240718079060a3edc39787052112491c7dc4015818a47aa006c31d23161cba001c04b00063c7403c800d1f6e00547de815f1f0605647be817b0ac6031c0d38727222e3ee42a8802c802b00347db80031e3a05647be8169009614d47378e711f720fcc00a843d090e3eec2b78fbf05f2135c2668c7c802b00347db839f00a6000c78e815f1f0605647be817b00ca05a4021804b000239bc738808d006609d4067856f1f3a3eb47df803903920052019c56300f239bc7388fb1018a069c3939117063a01ea006c0031e3a057c7c181591efa00040068441008e090c2038fb109263d5c062846501ca1cc47df400d9f7a3ee422880031e3a057c7c1804b0ac601e406383f7014d000e0198fb7009601e4000803d00063ef405e8f83036e054c8418e611efa0fbc7e08fb9002e11447ab84d103060394006908105720a047118757031a1f8a05ec0031f7a012c0198fb7007a158c03c8fb907ee1144053cf57012b05f468284d1022a1c8a001cfb900663edc7ab80790096158c01e840721063e0c682872522721c9c880872302fa013c182810f00020e5c03184d1024a000c3b3807704c210b41ec83a51f76124c22b80b908ce1a8c1668fc305123ec201ec0c3017e3ef47c181b7060900ce039804b0ac601e400080330186030405f8fbd1f623e0c01e81b7035e15cc8418415046a3efc24384851f823e748e18fb9002e167c19483a9058e07ec0848902806700cc7ab407b8ade3efa019c14b00960e5c03d878f00663ee203dc04b0ac601e483e8521157634142c78f7c80670e7c1f980330ac601e4127831d07d20f941c38fbd1f7e16c4050845f1f7615cc7e18f830ece09847558fb104ca0a8c7d6404b80f201ec1f7804b014e3edc07380eb085a10f478e80331f723d5c268809500ee1bc4376910104ce2aec7df86331ef90256025807901d6039c21e8f1d014e3edc7dc8f5709a2025405f8e051f061e3c0a9907d017903ae02580eb01cf3d5c0a58f571f76029c7db807b07de01e47dc83870f161e3c89c907d15763df40a981591f063c7401980bf1c9d029e025840700f5012e0538fb700f6012c00b84091f81012e0538fb700f610247ab8fb909a201ec7de80a71f6e039c2b58f83096604147df8193009601e40008fc1026e070c00e8b0b02be054c1ed8aed1e3a3df46f580c3188219e414090730ead039e7de8f570966039c0a5c4d11f71039e0738fb902d6060c0a5416b80f60fbc03c81150f5e143407380a71f6e01ec0258079081204dc7e0898d003a2bb46f5885c81cf04147df807b1f06039c7ab41158f1242241f28011024904167ab84cf1f7a159429e807b07de01e47dc84d7020a263409b8f82814f3ef403d83ef02d63efc08a8f831eae031c2298565014e3df40728730814f05640538f1c822b052c0b58fbf1f7a3d5c2678079022a3ee20b5cfbd00f6012c03c800102d63e0c0c98f57026e070c585815f02a60f6c78e8f7d09921d2c3e18aba82d73d5c03d80e780ba05f47de804b00f2007408f80e70e7a0cd47be411598de00b2082c0c70ad2099c3918d0481bf16847ce40a3859e31a4850407b8096028c000807b1f7a418c90d407ba1063e0c2b5807b1f6e0ff47ab8fb9049e114488b87a506dd028e03d8fb70002028c06f90631f7a0ff41c585511f71037e6e6807b1f6e028c00090631f7a0ff40828e150b9e1b2c841803d00be08f47c18f9d0ad62a5420882431812326c6488c931f620dcc2cc83aa81473efc34d90831f0601ec7db80790ace0ea47dc407b80963ee403d8e9d01463efc266838b07f63f048418f830bea159c36c8d44814701ec7dc800120c63ef41fb80a280f713247dc804b00f2) (ReplayFast.packedGroup 6 0xe22022d22106fd00f63428e1280771d5c6ea40398fa609ea01bc01d150900be1ca802f00670cc4120402f9c762b8a016c48b0101007e0e78e7f0662213a00ac6050c1a175a007c53b069e022c2468bb8801b0d5c70940079f323e6a001c01f004a199a000cfb91eae13447dc800d1f760e8c22b8f57000e00541f680010b6218c2000cfb9001a3eec1d18457000e00043878797083217f47e14001801a3eec7dc8f57000e00541d1845707da000c7a480e100a601a403c8001024e396455d92b705f63efc7be8fb500da1dcc3ab8fc1047a3e7401a800f08321e6425f81c90fa63eb2007c00100da1dcc006800e802b000c7a480e1001a3eec1d1845700f200043c5878f0f2e41f420c81271cb22aec95b82fb1f7e3df47da806d0ee6003e3e9885a800f3d5c0068fbb1f72003c7db84331e3a000c7a480e1001a3eec22b80071f0601e40aa8f7d03060fcc268872f022a1c12007cf57001e3ef42168fb9000e3e0c00080151e3a101c0178fbf031600b2017c573176100b6268840700063d240068fbb08ae014c03c80010f661c5c8808793070e0fec7e082431f62124c19d84671f8500567ab800f1f7a10b40038f83080e1114247400f885a000c7a480e1001a3eec7dc83a300a6001c7c1806900f20004218842f1e3a3edc69e81551efa060c00780c91f6209c413a8fad1f3a134484081c90981003e0c180031e9203847dc80071f0600347dd800f0e1e4404871831b028e0a042898fbf032603342368fc305120a3c7d882711f59003e0c180031e923ee403c84d10f65001e03c80070302003c7de80c70ad2069c393800f1f7a3ee41fb800d1f760e8c88b800f1f7a00b4812400f805e1ebc0018f49000e003c7db84b70ace01e400a80330a1100be0078fb7000e1e24025402d899a001a00ac4cd1f71003e0cd80030029001e0068fbb000e115c7dc4007800e14140cd8003001e3edc00ac13f0609003e0198007801e3f0c0168fb51f7e066c0068fbb00063d240008015098e001c143828d1f623a0411a81971f3a3df409f80e3005e090c1828fc11f6e167c1d08cc107661614385402f801e3f0c00a8f5700f23ef42b580951f7100567df846d0336000c7a480791cde39c406380bf018a3ef478e8fb104863f0411a813f01fe045c7ce82d70e3e3edc62a859f0e9212dc4bf4007801e3f0c0168fb502fe00347dd806921e644e43518723000e3c7488d878500f21ca400a873d0ac63ec47de895f0486101c7e0802f1f6d001e0bf80031e9201e40038713002a06941308fb106e23aaa007c02d1f6a05fc0068fbb00d201e430c8295006e3c7405f800f1f72014c1d190710fa20d6439180151f61003e01b8f1d00063d2405f800f1f6e00b47da82950c3205fc0068fbb00d23ee402983fb21e63f0489c823d00721c4a01bc00f1f6e00b47da82951f7e00047378e711f72014c01b8fbd08ca1c1c2208407069e15bc248403782fe00347dd806900f21cb2007c4c7001e00ce1f98fb8801f00b47da800f017e031478e8fb104863f0401787810f120fd47dc402f801a3eec1d080031e9212dc01b83b30762167c21680451f39003e0068fbb00d205fc14a83a100063d2425b803700f2446c87987d10d4a1e148968723076210b42198f1d0076222413080150e5e3ec400780cf03563eb2016c0031e9200bc7db84b71f7e00347dd8079000200b47e187610ee63c7403684330ea2038c7be402d800600bc7df8199000200b42328baf033600cc3be806d00d605b2019c00d1f763eb43018fb700023ec4019840b047a3e745cb8747014a47540e540339f623eb4147800d1f76180c7db8fc10c8a3ee41fa85b30a9500be7df8199000200b42328baf1f5a00347dd8fb9074600bc7e0801707f61dcc3be8fc310b63ecc3ab8fb1172a19142a5402f880e06640008465175e3eb411e82431f3a3ec401790e91f8500be0e4800d1f76000c7a480010c061c0c0b78f1c805b3ef40068fbb00063d247dc802d1f6e10bc03b8032805b3ef40008fbf000e3c7403587731f8613947dc800d1f760e8c0178fc1081200b2019c42f241d00be321802f172900b60068fbb1f7e3ef40038f1d09ca3ee41d1800100d61dcc7e1802d04860d647e083e70c8600be88b87a517a900b60038f1d1f7e3ef4272800100d61dcc7e182831f6100360398fbf1f72133424080031e9200bc7be80e3005a3c7403c800d1f6e00f421f80331f7a13942b2838b0a9a10242878fc10a361d5c2e38991230e351a039c0031e9200b478e8073087e3edc25b8037087a3ef41fe842d005e3df407180790e5e1c2c2c283b500ea08f42cd8fc080eb000c0168f1d00e610fc7db8f49005e3df4071842d087a3ef403c872f006e0ff425b870b0b0a037c1da4073a3f23edc23480031e9200bc7be80e300f21cbc382809f084e143c0a381831ead00be0168f1d00e63efc0aa8f830a3a11a43718fb7005e3ef403a842d15160ff40018f49096e00dc1ce83b11f7201de3c287a50edd01d60398fbf0a3a4642039c02f1f7a00b478e80031e9201e42b281551f06060406381a70e4e4404039402f805a3c740178fbf087a118c0aa8f8306be159c0018f4900f20e741d28fb71f7212dc1f984cd0d5100be28e8b18805b000c7a4802f00ee3e0c05f8075000e3efc0168f7d0a3a156c7db84b71eae04bc2b18632805b))))) (q (q (q (ReplayFast.packedGroup 6 0x1da40f086d511421f1482f885681d3428c074411b90b23a0a08cc0cd01bd041e30288bc81ff01a403187411e3d037e06f88d10c1a23aa06fc8eb01be0cc4307889a81bf211430888ea81bb1844428406d8c1a037a02fc12f010100e625191d1069e061c29c90a70072128c16d908300be032c0b94039894611747288119214e061c862834f252a39440ac815301fe037401c801306ce01b45848ea680db01b47288119020e39a434a811b02b24a542518677111a0b940e98278807300e409140dd81fe39440a981590232429c94a806d030e0d3c1308631031a066406e90c50696051480b8f671e6e3f947c68ffd0ea6403c027817d05121bd206eceef01fe39440a98159020e14e40c39295069e2b7424780dd0dd622fc3c187d302fd06662c585fa81bb0374013418d9ca204648538187218a394407f815302b24a540368187069e06347178f1303da178a0c6c6310bf6051401c81230026173207fd0a7252a03fc728815904723b520c5d11d04fd061e8d88771079233820c1c2391d6105fe09186ce82f71c7c749805e81f7178407d416f9de2037a0b5cfe11fd60dcc7c440cf9ce613fc1c9401b8d2a006c067857f064905267438cf3066227d2020c2b5008245120a3c7cd05ba1d7a066c333019903c602582d501f9033600e80f1019a3bc2078c01d028e03c4066804b09e2062a0a3ca030d96082c07880cd0cc62c1c0b58abc81e303343658dcd003a2b2a066c6cb1b9a051c10580f102de05ec0bf814920ce17e40b88d030bea35541d78583059e19ec06686151a7e184c52183cb199105260bd8187028e1b2c83385f90bea05c40c184e309d24b2c0a481f082ff05ec0a386cb20ce37348598b6516ae17e4271817082f705ec0a386cb20ce082c330817f03172c2c0b8417f87de05fa0c3c17b0d96082c33088210d96419c2fc8dcd072e25f20bdc17b028e1b2c83385f90bea327c0c1c6cb1b9a355427483971b2505ee2c986cb20ce082c32e85f914c61fe457e4147828e05ec3659067059639820bdc6cb20ce17d4585817b1b9a42a4274860d1d8e354a0bdcb0b02f505fe121818282f71b2c83380f10486061c0bf82cb02f5061e07888430d963734859818721063d2c7a683f3071613447a3418782460de438c418384e609bc841823682ff0fc40b78621072e13720bdcf5106a249020b7c6cb20ce17d43658dcd1086419c1cb85f902da05bc3068d5109d2327a0b7cd5b09d205c20b6cd8f0c1a36620b5c39702dd03c607886cb0416198c0798869108605ac57390670bea183456f416b828e05b40788843072e05ac0bd898109c226a20bdc0f709da45b20b5c0f10d96082c0798661108637340b58cff0e8609da0b5c6cb0416198c07988691b9a210c0788ac701ee051c4c840f18d9637340b580f1041603cc833866123a217d4964416b81e61b2c6e6816b20ce17e41cb814712fa26f40bd83e30aae4014278898a82f7155c07d833d106d03c61cb86cb0416198c079886901e205ec36590671b9a17d4565860d158905ee07886cb20ce373407b85f5028e3a52078c0f102f603dc0a38b0b01f613d44d6417b8d96082c33180f310d205ba078c6cb0416198c079886901e205be270808081e31b2c83380f7028e17e42fa80f10c1a13a44d3416b82da1b2c6e690b3072e05ac5a5916d09d22c2c593416b872e051c0b586cb1b9a42cc07b892709c224aa0b6c6cb0416198407991d082d742cc365820b0cc603cc4348a8d21661b2c105866310d2419c30685f5150d051e1a486cb20ce06d495e413f8ba217540b8408f827e023c0a3816b1d860d8c0ed416b89de023c09f814702d643040b686c117e905b6211817082d7110c6708ddd1222288209fc13f00ba051a09fc69b04a9023e09f88ed011d04fe0a3810f02d605b48818749027d05b628084eb07161d240ed413f8852181c09f416b828e1f748b2853915b20f3c2c6834f22c212a4253820101d5052e64f8501027d051e0a3814b028e05ac30281b082d705ac0b780eb03be051c174869b05b21fac30290bf0aa6237c07982ed02d905be0a3816f0c0a1f920a5c6050fc1051e0fc816f029605ac15f814702f613cc4098911072505ee4568d5f122229020b7c60702de13cc75f416f8b263b8a0b6c01d01bd05ae69886051501052e6a984f31369051e07d84f3071504fe8998c9e825f03e403c4125803a020208bc60d187904167b98d9680b71a4c935832300b61ab410540ff803a0ce207ec0ff01fa041449f411583f61a72084c2e90d39041619888f50c22250a07fc9370c1e250a07ec60d128503ee0b880f18c1a183c3088c9f12b60cc447c40eb9c82054203bc5351779006636480768007006400140e98d56112a073cec901e1039662c82b281c7009411540df805e2bba01fc03f0549033e2c887e6819b127426284b8818703dc31a40c18c0a05c205fcc9f013e028621080a0817b453c07c81df01e602f2050c171014204a205ecec903cd029e0b880a58c0a32ca050c03317e9027e64f8171097a2c94198861113b102561aa8212811b2de46cd8357188902067788ada80fb1a3c2f38e0880f70eec404407980f22fac307861117860cc44f9407997ce18345f540778d96081203ac5f7144d01ce430815080d71a3c1bd404b809601ac487404ba5822454025891880d7183c48c404b8662) (ReplayFast.packedGroup 6 0x18144fb412b8eda3482091cc0b21ae37a4088411d90063bda08ac17700f601960328fca815f02bc059855e811317cc92f40878bea372203dc07b1aa22f3451f833104ed01ee3068d5a80cb16d41964055878e309a015c60b17f1000e04792950005006e280916c8007047408a867f03f60b640018dc11a5213ec656860d012636b2001c1fb05b2000c5ee8448800747140fd807b00ca0b64043811d0006006c0158089024500ae08e8003069e378408a867b24ca39a45df401b869e378408a867b09ae2f5c932855500aa00ac10d801a824713fc10b89ba800701ec0fd82d9023a194c00188d503e501ee23e811c80cb04740fd82d91152048c33a858900ca000c03d8200824707ec16c92c6810f07ec16c8bdd010d04760fd82d914e900fe334803f1cb9002600484c0823700243fd411980120d6a084c0090429041e00482088203002429240ff80122e2a077c00921f503b6004849881d7002435140e98012446a073c6911425037e0cf81fc81bb13c42818d36813b18146bb409b8c1a292a04cc61114a5025e30686111495024e0fa80e680db025c6c6806d191e024c14e88ee8127025c6c6806d191e21bc6be85f301320f140494099812e3634687886f1afa35d404c89a5152a13846a140999a1e13e46ba40979b16184452a80331265024e6c5860f19a901b64378d7d00da2694283850309e236346ba846f1a8501b64378d7d00da363419b85f5152a104c6a184e91ae901b64378d7d117613ec28084ef1a1e35d46a180eb1b7607ac1c6406784ca09ac7d040659d9a0542017c08b245d003e079800e80171a6c036400980160024017806505b223c2032c2e90011002e004802f0212002433e800b02b201940338edd03be024c30680090cfa234a049c0090cfe025a017c093005d025e76487da805f21cc00e87eb163a3a0c01780088127007430281cf0fd62c74741886c80170074429400981be0464005800880d30ac4256406381ee0b42030c0f722d9002600480611082181441e40618c1618444704009813a03a403088e900c601a40338f2500123ce439c8384801301a4030806301d203fc7a180dd01263c140768f3f0012026c04b809901de1afc264888710f222741a9812b0c1e182420e40ff81da135c074806300d2018447487111e723c140768f3f099e041a06ec06900c2018c0748f0501da3cfc0338f25069e14ec9158f3909ae041c2698f3c813b024c074806111d201a403180671e4a02e405b86dc80c303b404980e9013a03746e1806300ce01843888f2103ca019c0318dc31e063c9c6eb80ff1ef6134c08340dd81d2370c1a780dd1b7a09ea06ec06301d2019c79480ed1e4e370c6eb80931e42037407780ff0662234c306811a813b024c82381010fee0274076809301d2019403480631e2a3c5c78780ef0d7e388444388791172229c1a9851710be1eec3288f0d1d060c64429410181264112077c6bf020e231429f88b881db024c074907501da02dc0cb819311d20a2c1d3855681db024c07483cd20ea19cc03480631bc623a407680ef0ce21574031806900ce3c9405c846d11863d0c79e87db0f7e16cc78f8f41045e3cca06ec06300ce3ca479386bf1e41024e06e8331023a0d3c06e80e90662048c0a683dd00c201a403181e51192024c79c812f1e85024e06e83311192024c1a780e9024618cc28f841f00c207941a78331024605341ee806302023cec30e90e08203018435581e5069e0cc4091814f0ce6018c08d861d1e8a150c083869103e60402091c52f00ca018c03388e91e12379c9158f171e1e047435f86bd024604be30e811b8236220a091c06500ce21b41a0887e823b234c30388e6823723c41aa8872820f21f4457835510cd03fe33986911c86137c08e80b71cc903a604580dd81ba183c30488e081bb225c30288908127041c460400b80160d3c0499206813b411485186e6812701a403180670d5638940498dd701d2378a049ce2510921aac04581550126409c12f809d0172109a049ce2500d2019c7058e8b0dbe3bec747400b8d9201a403180670016389462e8dd71d1605540498efb0af9002e08c801d0016046c86387db0a6a1b24034806300ce481c0918485025e15ec06e815d032e102c0ce85610a3a3c943db80fe81bb431c44487db00ca018c0338f0911d2075c15180dc825f121403092070d9219cc032806300ce15cc0b281570fc63c5478488e9053e0a5c6f38f0f1e163c5c35f884b11e20ac44434123a40e1f6c29a86c90ce6019403180671c0615dc83481bb02ca055c7848e8103ae037678b8f070b763c42005c0dd0d92046c28a81bb0a6a121c8348aeb1b96431c3ed867300ca018c033920702ca055c0b0812f057a3c240058e8101ee3c5c45386211145046e06e920702364694719853d1592048c308861502fe3722091c06500ce209c4178823103a1a341a0884a823705cc032806702360674091882b10ca3b740f0818c8247061429a86c910e23bbc0b0816902b616042ad88e8823704bc36481230236066443384f110c5046e0328069105e208c741811b0ed603cc30f89bd106a1464425419980ca019c08d8edd01e60784816818d8c2205fe2fa88cc82e705cc06ec0dd103505ce09780f70236208c308887282b31814436412f900e184440a412380ca019c43d880d113e20ac4328e831dba)) (q (ReplayFast.packedGroup 6 0x1b661a86051865003e8a780f903be003a034c0a520b5015e05281d880930d9c08a87cb040a275429f8e1a805b01d40168a25001100b629b83c3246a143c531830900ae00a4197401383ea004a00dc0490066288402483cf0026003400d8363005a2f9200dc3310a022962009c04902a2004c039831f18b207ba009c049001a006c052801302a2314c0de866505820aea031c60f16810126009806900c6012434d800d0a0e048c49680f301f638f2034c04900d2429c372814a80d30034372801a805f02940de86cd068e00bc82d808b0516212472b823304f9018e024810d1c8d00e680384cd2025002601c800d00c60024034894d00da140c61d406d813205742378063001201a44a68039001a13c4616406980c6002404c815d00d2021c61d40698132057454a8039001a018c00484e91859018e06680988073026400480cd187e045c04c80390012033454a894d053a0154348808909f230ea01cc099019a02640ae829d001230b402a803909c230ea01cc0090132057414e8055185a00e4273894c8073021c04c4009803a00247788ad28013055c00480390132429c0bf806316ba056c14e8203001a13a45b5406380da002401c90a7013201a4031807703360efc4424077801200e404c810f129101a63648ae880c7002401c810f0132429c031821902e22212031c099053a003403484e900ed00e604c803900da018c03e800d0be6025c05f81df183e056204bc0630132002454a80691a1a138469f407d80c601a404c800909d201dc54a8d3e80ef002404c86110c1e01dc1988a95197d01de04c8009152a28e2034c0771ae21844307806880ef0264043800880d333341988a4880c702746bc403982fe056c5b9861113be0cc407a400980da00e413080690ac6018c0bf8077001206145b9407780ee14e40318097014601a40d0806d01320b3c344835705a236ac0d980f3040e21c403e8d3880ef018c03b40978072185405180690342158c01c826100da01dc167835700120b4444981b30a7203cc3ba887120a630145ff8d3e80ef05fc06c406b8bb20032034c03900c605fc03b80970a7200e403680a301320b3c1ab806b00d21b240b98167214203cc6f486111a7d01a66b680691ae101ae036803900d635c415887451add01ae0358098812f018c0bf809701b303645b94097812e02640b186c90a6a028c031806d01fa02643648e7b1a11025e0b1806302fe00e403680971a1a342c0348b4c82c7018c0bf806d00122daa04bc06302fe00e404b807681b3184401c409781321b2429a80a301fa01b203bc61116e5018e30a803980da018c03b809701b200e4004815702b705fc5b64141859e0d5c3ac40d980ee0dc41738097069e1eac04c805b00ee036469b80a306e22dac0b182cf07021d7c36a90bf0ef2428406ec13506ed0366036807706e2025c1a780630146068406e81410a72056c5ae8d39059e0d5c168875901e6077c3098cbf011603641f0415b8342150c442815a828301b40048b4d09c22d7206ec07706e20b9c04b834f0f56016c04c409b8a06003204bc063012d01de03b8a5100ee018c04d407780c614d403682e7028201dc303816480ef2ea40a040638132018c36480dd00ee199477440dd8132018c36485350146164c0bf806d13be0b3c06e8a2b01fb05cc8dc40dd93be0d5c04c86c90a6a059c7108a3880c7028c2c9817f00da03744ef8a4900c60b3c1ab82d1036614e40798871147103760518593013201b419880fd001200e414e80dd001903f60bf8b7301eb183c59e40a380da028c47f89a101ea078459080fc81eb268405188ff02fe24a48ec89a2814706644b78331107100261ab80a3031a25ec00487770ffa0ddc2b38e2680130d5c85f91112142002407980f50336065c1ba826d11fe2d0c4b781998c1226820cbc1a30ef21dd436a905311021cc47134009a14203d4888803503be203c1ab8689059e02644428dab09c20ddc2a281cd0ef21b544408009093e1b5c2cb8587133a1bbc4cf418d86ae0b4485587790daa0406098888081470d5c458916d1336139c8dc80f70eaa42fc05190530eee41b4713837506ee0a4c0c08461018a04020c2c06d0c22018e4ef8a2b11fe018c52441419aee01b4518834f0a6a05045ef417f82fe0274527833102b105fe04c8d790bea093404c4165869e2f8c0a081ce81330264527803302bb05746c2409982ca36243068d7b066202620b9c3570eaa42fc82987771c4e2d641bb41718336252204bc09714a105a61d7800c82cb334c3078d8882b7056c5b9415d8c1a02720adc60d16d90566302860f19a1055e303906e82ab1d5485f90530eee283c361414f8b6601ea0a6c3f7001904a61fe800c81830fec00640a787e60032052c673014a19d474340a58cb2023a04fc09f0c4a186c6db40a19b4e0df46d4409f868a36ba006d0c1014204a400691b32182027c0b886110c1e27f41988c02813f05c405280a702e2183404f40a7801a04a4053817121a2184437781df017e00744e540bf9722190439f40a7801a11f4860400d994e003417d9113017d0036053868517ea16c40608b31003a073c094817105be00340668c0c801b2e4400681df05560f84211412f86ae059a094cbf52226327c019812902e10246366809100ed002e00e800a803713ec00d402b825e1844015412f93f2) (ReplayFast.packedGroup 6 0x2c0628005066e012c19186c9084a17e411680d120523f1c273807b0b6e4072068c0cd06cd03160688535001603342fc86c9000a0cdc025832315062adc09085771eee3db411f86ff018903460058005066e012c04c8ab6818b3de47ae86451579026e29c803f01f602f203ac0cd011602046248c4302c62c5c62280750b5e1a2431082cf0b06132c2614035819a18144a94005801600d493580cd013600141fc8c98818349ac005409b80ba00d600584110069014e049816901a100d6005809b20060304053900f1ff2090c7f180eb0bea08c411e8aa900023ea48058107006a0b8407a8fef054e0a7c8088fd90bd216ec35040358016400c04d80c1201e17d4118823d1f52029c7fc8aa92016041c1d18001038e090c7f180351f1603140008f63073605f41538119202100d600081c700a604dc7b1839b1e9e0384153803501da404439987ec820f033408382fb02122e941cd4109819a041c17d84570182403c1218fe300020a140028f8b018a3d8c1cd84d118820db40ca8f7e820f030480782431fc6000404d82e10e6e41f40838f8b18723d8a083c005026e3d8c7a784d1024d03d61d1828501ea03147c581371ec6041c7a740f5a1aa115c0848f6281d7030480782431e6a3f8c11e8fa9046200040e3874d0fda18c4808409b809e400c06080a7201e3fe438f81e904863cd4118823d0c763f8c0008fa909ee4042027c411001500c6050809b22d900160028f8b02663d8a002c00b019a001409680310b5a064408983068063002c00282fb025a0abc12586570e3e08c41218fa91e6a00041878fe2800b002c069812d000a0abc92080311ec500167b1800502be00c60988f4e800b033479a8f63009e04b42d681911fde064c806920501a644ec5618f7f02f203d40008231044608a48078fa91fc63cac1108031050e001437690111fb203ac6f3845881eb0334005812d0b5a06447f78193201a3d8c17f84110262133c1068f4f12ae03d41b58b68816f02dc05680b908ca05120b1cda30a4e18443078a5f066233720aec15d1332022c4d8415d8132026c6a7415b80161b240e041598d8e18fc2b64157803a2af20aac323001505462fc800a829717d400540e387a6038a013c30501ae009a030c0610101052630a8d92828b441400b41419b2618146c840cd819a002a095c4ed00f5048e7b484cf2029045e27684e722d904466a2860d1a9504362f7800a80cf019c01f8256802f00fc00b40b5816a42da085c5b90eb503f603d854713d101be0379177001103ee898826e81eb3d8c09990831f150366710800a80e7064c039406593ae024c811814d2055018e29882b5060a1602001c00b0b9e000c34791af0609005e03380968007018c00b806b00060512031c0cd002e101c56e806b00ca0bec03180f5019e3884911817701b103d6031801700d6101c072806506ae42ba072cc57027e314206cc07b027e3552067d1e5033e125a032c063002e4b440358065170d01ae1e4840e80cb4b44032813f005a0bd2032c06325a22e32031c60d0b9e0194035802d07920934031406b80ca005c2e7806b091e0f3c1268b8280cb005c032806b00ea123c1e78d8f00ea01ac00e8adf019a36b4626868906ae055485080f31c5a022c03d4065802e0f243068064817f03cc05ec03f00ce0c2a032c0cd005a02f4128802d03fe00b42e78b9d0f720bec1c780cd06da0b3c673862106ae17b41038064817b00741894017880e005a001c02d0005005e00b85cf08262acc816409182a6024200bc5cf028a0f041ea8017225234d2052c1930ab10036201800c8147100400640a189fa003204fc47700190266278800c811f0f8c006408b89d20032043c4f5001901d62ef800c80e7143c2ae400985fa0022037c2f30011019e2958008808f12ac004401f803e29b2018c031008d015e1b08c9e801f003c02b8f2304c63cba02bc06704d100ce2688f70805713342678bce803700343e584e30835005620687c10019004e039896c801f3e8478d82651f49000e001832a80170524001c02b011e0d3c045800321ce22fa001c02b0016023c1a780150066042c00d808707a2003c009800302f5004e047801b0056005404383bd07a200cc007801300ae01d40df401380de34d2005c033001600ac00a90d3001e004a047c03314c5006e00a800f00361a640474093813e0282043c0150056153c019800f001a002c00a9147022100fe2528008806700ac0728014805733840198a208007077c00a801b03f6000c01f823b0305003e00a802d001e3084670400f805e0052001c0870006003c18b81e3002a00b4009c5010019000e00980030fd642fc0078015003a1a6c015408794ae004a017c02d1441004e00a801b0026023c65c80148027003c00a8099062d003e00a800b001e006c0098187010e00bc2ee4087801e005402e801a801f003c00ac0150066024a00ac0870016028c00a89b6814713fc0514087810e024c01980a3801604aa04ec1410ace46aa049ce73019e021e27d80868027024c009402b805602f40b74099805a006a005c00b067d003e94a808e8017002c16280030fd62c7485f8a710c0e003c768409785e20022048ce6b0011022617d80b10db5021e02e800c805f02440178ce080fb138c00640778f0e0e0203ac4bb0d4d01ce309898e80871b2424d80431c05))) (q (q (ReplayFast.packedGroup 6 0x94447821d00020de4233925100f6039c1934073801600240a88025008201cc0b18087258d01ce257835700aa021c08980458c1a05fa020c01106f206dc020801103520094056800902a2002c6148045000a05340f48ff6808b0e44233848307ae3e7a020c1b7035200441bc8025001205440538129185200141c88467200a402435f8fea804b0094008800902a201040d381ad0d6e06cc0399147008a123c2208d7280e7043c0d9404180220de4012800902a2013c29c80d90166002c8418243047a010418582b50e6a198409386b707c207f46b980650e0e0012012c0730012054401281290a72004422680ad1fee07a48418243046204b47a6830b1fc200044e88f6101c20324142837901de06247f540738012004417d83791ec208c493740258012054406c8011001600141c88467004a0bec1bc900520123fac7b086bf099e20ec6b340258022001405b8467001205441c8804f01b240148048073035a07ac07e81070c420092039c0d906f23fac7b086bf17c101ae0c684db09ae01cc02340258c36358a008c0110012054401281b720690096002809b001205440a682310002090c0088137004a04b40688065052201947b090091e9a3f8417f818908aa01aa012c0090016069c35b80d3048608f41188307118e496200dc1d9060d00460048151002206a481a800501b2002c018929d013e021c4c240118012054400d897d003600440048151035a06ec06881e90049006e004815101a614e40f4924105690046004815101b640d40a183650326049c330865d00220c2c0b081f6802300440048151206a06b41c8819b003a03440d7823d0382090c118808d00364a1c0bb88a500da23f44f78a29139e030c523408d835a03440a8804f003605dc03d9251000100460048151206a064c093865d00d2050a004c04f033e07cc0cc86b5028a198400881b3240600240e281f10d6e032c024822304522f2a004c009031e06f2008c145033e066433086b501a604dc02e830b0052067c0e28199028a034433086b503e6002c0f28111011a025c0088004812f2b74911849708c6025a046c1f3038a0794027807b00da067c06580d1033600740088005023a123c5b48acd061a2f6a01dc19f038a07cc0278115007601ec045808c81ab183407d40cb8016298a04dc04f0c6101ae064811a808b0534002401181460534810400b801603440a58199028a197c02290912252067c04d81d505c601ac002806500320044044409b8296051432f81f92252002c027863104ba032c04d819f01a2051432f81f31fea3f5c7f6860305ee298451040cb809e18c400580d10296051432f909103e6067c21d800501363fac7f98ff500ca190c2d9810500ba02a609589be813707cc0cc801903ca13840e34065829a3faa015c0d10055016607a8a8f02dd00860948017829a3fda007c017001e06441228021024d01360a68f88805301f4045916c801f02a4055817b002e003c06b80290042038c1228327034a009600d8025203a029c80d40258252053480c40218326003c065801d004a016408f80ba802f003c06b8029002a038c193400f831602f4087802101b2035c06985390372007402d8029015a05a4054803f04de032c06a80ab0abe18e451e80172292026c026825b00ca04fc11e81ff03fa003c0e441ff82ee22947c98a3a827f00ac09f81771f2628ec11188a4827f07340f3813f000d00ae08a81cd03ca00ac70d418b8316052c894418b83161cd405680d70a7200a40658253088d062e06b85390196035400a826f0cc2091409386b716e2062c18b40b189da072a044c08901622d220f5c53f0a8e058a071c14b03d6038a0b4c187021a45d2067c1c702d20742066c0cd019d039606680e480cb0334032401b819a006a005c4210015010e021800a811303340444049819a01220fec0cd0a51037e06680de81cf039c00541fb819a44ea02dc05b0015006600c800a811b033404641f99dd2002a0fbc533001507ce70a800a83e3033410641ef819a07da05dc0cd017506b60d6800a83db0dac00541e7819a08120f2c0cd0f950786157800a8163033405841d9819a48020ebd02d0015075614e800a83a7273400541d1819a275a0e6c0cd13a9072e06683f8839303344a241c7819a106a0e2c24d0015070e0668876838349a400541bf819a3b5a0dec0cd0b5906e6701800a836b497c005419d833a002a0d9c0cd240906c6863800a83572f1400541a99d0a002a0d3c8cf001506966e6800a83471094005419f8826002a0ccd0670015065e188800a832b1a7c00541938d92002a0c8c69300150636348800a830f1a3c0054185819a313a036c0cd00d9015606680548307033460a417f819a310a0bdc0cd06d905e6066895482e3033454f416f819a2a820b3c0cd18ad05960668b1e828b089400541278416002a090c0cd140104660668b16822703346244109819a3182083c9e11acd03ee6ab85411a8903b619881b881d70cdc00540c58c1a183c3088b5116720cc44ed4037803a020400580cd0d92001419b83230096031407580ed233a00dc1ab84e700d900de0058005066e012c19184e7006d03d60668a7d186d03b60058005066e012c0628323014203ae066805506ae2a0a062c00b018a06742fa8005066e1b248ce804b01422ae2062c00b000a0cdc02580c50142) (ReplayFast.packedGroup 6 0x65c0c981fb0366001c007807f15861ad435b8175010a070c1a68187032e064c0d98ac0801f08e4000400b812202f2003c187032e0044005802f030e065c0c980110366001c035800f00e2005c30884ed1451005e2768d02801f061c0cb8193002206cc035800709f213841814007830e065c0c980110012003c0cd916d003a001c04085e5002e296c2d5903b03c5005e30889ad1b4646e45b38892802303ac000400f8002061c0cb80eb0017064c38f9083017500260aa8000800f044c3088120800b2d4c07b8a888003001c002800103c207b40058ee3096a045c27c8110800f01740004005800205440a2866103321ad40f68007000a002c00492c9001b101c13740098002054406081e103da0024005804f003a00348b68011002e003c80980df038e3fca00bd2c31a39003e02a800f002e2d5c55e859d1a41005e02a860d1b0e2d42008c5670a863e34694800f9a661744691400d800205440a2866103321ad40f081ed000e0014016826f18be000c01c4001800e001400e800d034e06b435a8add091e20b4008922300b60064000808f0052022c802810302c6151c007803f012d000600d8019002e00340d681a70d6a001c002848f105a0074008805b15ba488c6818103001e084424b800108ce02dc0838e18803712d40438017002200340d6920c802f006c00681ad0016021c00b401b801a06b400581a70d6a001c002848f105a0074008805b15ba488c00c801b0206003c10884970002119c05b8e1903d6035200dc011001a06b4005916d0c1a015a00cc00d035a0044027807b00520044027807b001a06b40d386b5000e0014247882d003a016c56e92230206003c24b8467016e07ac80a808b02090046008860d002200340d680d90016005c043876c802f18340a04011801a06b406c800b002e31e2006c011001a002c3068605030900460688007000a00440d4818d0592418c26b4011809e0024008816b001a002c0fe86311fea18340494011800e00141218229033e257c3b2803a801b001c002800d019a0024008801b003200841ab8f870052123c005801d004645b455e8d211a06159c04e8615034a3fc40ef8a330d6e020c8314023801a002c00bc087002e364a010c02502c5006e006801900362df200cc007000a0034066801101b200645b2808b16f90066003800515ba488c00c835702c6022c6b3401980123e1c0bb8ff10ace352a006c011009e00740c981270cc200346e08ae7171a0b3c00c8539061605cc85a4019809e00340d4807b00fa349a006c193024e19740d4800b001a023c6aa86150c26290c0348cc8801b06a400680190022008c0108d66804701f4699802186ae03447f5401996ca01f45ab400d8326049c33081a9001a2d9404c87dd1261003629c8193024e198418580f30352004400e800d011e2b2c7798d66801b14e40c981270cc209bc0038005001a04b4182400d8326049c330801d001a1f74025400d8a72064c0938661061603cc13783ad033e173c003800c8023001c005804f003a059c0b2817101ca00440c981a9024e01b4330808f00fa015429c826f06160eb4079800da142042c00640118212013c0b38007000a2b74089801101b201b4911808f0a9100460118112800f002c0088007035200640108163008201141ab862a8083044c1ab8b7c8043001c0f680d9013e0084012c0871a65008600381ed01b20084011c08700a9008600381ed013e004400c80d906ae006e0438b568033001c0d4800b08e200240278019003635040b6401b8022034200cc0190042013c00883790e32001c0d481ed0012002c00d814d02c638fc6c94021800e07b40324019800e07b400c8009003715ac0264019800e06a430680178c0e3672003c0090016005c0f0815100ba001c00d929d004600640bf85d1022500660048011002e054402e8019003a002c0f0800700364a74011808103321adc35a802116ee35146c982cf0c9e01da010c5d116fa0074040800b253a00243068d4b028e01e200dc01108e2006400d800901a23e4a00dc01108e2005c02e804f03c2006c06f801902a200247c38d411fe63d7c7fa81330c8626b2003c019002e05440f0801100ba013c010800701be006c7f986431fe9001e027801703c20174010807b000e18c4091400780ba05440f08009009e001c3218022804302a46cc400788e226fc4d48643000d006600b81510332004402e8021004a006402080b1037d01060a884710022002400580070ba20742012c011009e0732010c011002e017402781e1003605440cc8009004200642b58f891f1e3d4c268814e80433e34011856b03dd006e05a8a16802f004423880090016013c00e802100860134051814d0ad6401c12182311fc20004028801702d6037c802818100360de438c90088037191c0a480fe802f01d40364011818200840e280c10462000411e824300160024026814d018e014417d8fe11f4e0a1417086d10e9a3cc45549001089e03a40be8f608013002400880b9002e08c400d4017802202e402780170f72010200bc01700220de4012800902a2002c0278053019e029c8114041800a00240a88129002f01040088379004a00240a8802900e6005c002839108ce3e7c0b1808709ae341a039c00902a20094020802900220de4039808d00ca0012046c0110172013c005800902a2)) (q (ReplayFast.packedGroup 5 0x1d740068d3321421d543ae90bf0eee0034007c0010c0a34ba006c88106ae087a005c18d09b1000e6658d570662291a000c00901b2034400085630006008c00881b324060034007800701b2066c00581770a8201ec80f814d0239003601680190019003e0008563002203640ae400d82a20da400a40038006006c009800109da0004001800d01b2158c19080bd002203cc29c803f0a2202bc00b801d02a203c40cb82490cc6197c007803903ba0cba009c00301b200042b1800d0642005c0d1802d03aa034403681e500f6009c0088012804f068403380391f2e3e442db8f84801b000c00080d1001a008e001801b805a008a006c00d1f25000e0008563002e036429c8025032e19840c3830b005e00e492080ab015a226431c802a8003036400080030002079c00d8049002e05440cb8661080e2bca00dc00103ce14c400b802700020364001c01103ca02640e540018066011400185310036036c00080290569011601980450006000402840458092000e06c800300da353c5af9121003a020403c8d4b009601140208a691a91012e6a58d4f16be01b403d91f7002201044c6403381b2000c0ea802d001a00cc02486fc806714e400b8027803209bc3308025032d00360a88539002e065c330800c800703440138003006600b406c8c5f02ed00ce01380d9000603446df817680070344025804d000600cc0278051802e0044031404f880a0002019c0332041013600b8c8b15e619840cb81510001012e2b98176804f009c025801b804a075c00a801b2105012e01380d101b2012c00c8177113200a601481e8809714e406c826f007e0c840bb40278092049402480d1004e05da024c0172489009e06c83210a7a0b9c0b186870d8a1ff485f80bf00bd008e0ea80890c26074200bc017005a075467040178d6a064c008871f004e004401c80d90012008c0c9801503d202ac05688990c6e005c015404581b200444ca804511fa47644c9404581b211f474a40438096139c5654041859e1ff43ff8805217e1b5432a82eb2492220201dc4f900c100660088019000e006c0f880d9017a06cc05280070012054401c80488037006429c830b0cc205440da40198772006406c801b097614e40038407081200e400481530076058402081d303e20122020c0d903560c8201dc539005a01ba000cab3000100e61168000805f04ec0004029827a0002012c2450001008e0ca8000804308fc000401b8272000200cc6ad0cba10240cb4007821a001a00bc1871c2d001e00080eb030e065c0c980070366070c3408ac0800f0004003801d030e065c0c981fb0d6e005c0af848904be377c13e4017830e) (q (ReplayFast.packedGroup 4 0x104722807b0a6a04ba009c00100aa001409a8f00801b0004003800301ee071a003c00700120162003c12d0032007c0cd8023003606d433d800d004e004c0148021000d00a630c8594800f00040138563000e192401b400785f615cc00380390055009e0008abf09ce2b32006c0010019006e011801b0005008e00f812d033a06cc035401f80320bec0018135026203447aa401b800200ec08b8ab68033073c0048fd08007000c00e801e802f00042768cfc802b0004018400d8086055a001c00d00060674009c06d0002139c02a40038002003402a84f9001a000c0048118801b003400b80150026000c004861109ce2772006c017001a006404a83310c1a1ef200cc01509ce004c0ed4017802a004c001800909ce2d9200ac013001a000c004800116ae2d2c3438001038e2be407c875520a629a45aa40138006004c00a8001001213e45ab401580260674001800916f9004e0ce8013000618140048b7a8027000c000800909f20312006c001000600340ce800916b613e45c0400d8002000c006800916b50036273800300122da2005c0470015000e000800300aa139c05084f900da0674089860d0c1e18440bf81831d320482001d0a10eaa42fc3ae8777001a004c27384f902c606746b3860d0c1e184400140138002428485f87770eaa) (ReplayFast.packedGroup 3 0x128011000600041c940038002001c4e4800500060024498847d03ea0d5c4df884d138600f415588ab1e263a6438f400780020e4c001800101d90016000803502f1000e7718001803a00240008003000e03dc002800f1a6500160008007000603dc02a800d000a2d5c08080010006001c07b80550daa1de406e4005800604d40008003000e03dc02a800d001600540ce8f0106ee1de436a815b000203dc02a80051a2e01ea005c001001a001c00180f700aa004c0308611215606843ba877b1e02183482986230e1a056429e85410016005c03d847d1451004e000800d000e000c07b8055032606740d88013059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31489 : (runProg 6 (evenMask 217) (s31489,get4 s31489 0) p31489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h68 h75 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s31489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R (R Z7748 u28 28) u99 99),(R u1 Z3 1)⟩,⟨Z909,Z5240,Z909,Z909⟩,⟨(R u44 Z1835 44),(R (R Z5586 u93 93) u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u54 Z2729 54),Z6168,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4457 u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1129,Z5315,Z1129,Z1129⟩,⟨Z2057,Z5674,Z2057,Z2057⟩,⟨(R u57 Z3021 57),Z6452,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z469,Z4777,Z469,Z469⟩,⟨(R Z1363 u28 28),(R Z5425 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2259 44),(R Z5757 u117 117),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4863,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R Z5493 u127 127),Z1638,Z1638⟩,⟨(R Z2506 u108 108),(R Z5829 u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3632,(R Z7359 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4197 u93 93),(R Z7780 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R Z5264 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,Z5610,Z1908,Z1908⟩,⟨Z2830,Z6236,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z315 7),Z4567,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5351 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5695 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3118 u108 108),Z6524,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z503,Z4800,Z503,Z503⟩,⟨(R u84 Z1428 84),Z5441,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2342,(R Z5776 u120 120),Z2342,Z2342⟩,⟨Z3447,Z6973,Z3447,Z3447⟩⟩,⟨⟨Z777,(R Z4879 u117 117),Z777,Z777⟩,⟨(R u1 Z1666 1),(R Z5511 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),(R Z5850 u120 120),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3689,(R Z7505 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4243 u120 120),Z7834,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 Z1014 84),(R Z5281 u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1963,(R Z5631 u127 127),Z1963,Z1963⟩,⟨(R u54 Z2882 54),Z6304,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4663 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5382,Z1210,Z1210⟩,⟨(R Z2185 u108 108),Z5718,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6600,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4822 u93 93) u117 117),Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5458,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨Z3521,Z7025,Z3521,Z3521⟩⟩,⟨⟨Z804,Z4896,Z804,Z804⟩,⟨Z1746,(R Z5534 u93 93),Z1746,Z1746⟩,⟨Z2644,(R (R Z5867 u120 120) u127 127),Z2644,Z2644⟩,⟨Z3756,(R Z7595 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4369 u93 93),Z194,Z194⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5651 u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6380,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4711 u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5404 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2243 44),(R Z5739 u117 117),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3326,Z6712,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z690 78),Z4842,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨(R Z2453 u127 127),(R Z5812 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3575,(R (R (R Z7250 u28 28) u75 75) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z882,Z5215,Z882,Z882⟩,⟨Z1764,(R Z5561 u93 93),Z1764,Z1764⟩,⟨Z2680,(R Z6076 u99 99),Z2680,Z2680⟩,⟨Z3837,(R (R Z7690 u28 28) u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3984,(R (R Z7753 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R Z5246 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u68 Z1860 68),Z5591,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6184 u75 75),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z292,Z4488,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5322,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R Z5679 u127 127),Z2069,Z2069⟩,⟨(R u57 Z3031 57),(R Z6468 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,(R Z4781 u120 120),Z476,Z476⟩,⟨Z1389,(R Z5429 u93 93),Z1389,Z1389⟩,⟨(R u44 Z2264 44),Z5762,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3415,Z6920,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),(R Z4867 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R Z5498 u127 127),Z1646,Z1646⟩,⟨(R u121 Z2535 121),(R Z5835 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R (R Z7446 u28 28) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,Z7789,(R u65 Z33 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),Z5268,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R Z1922 u117 117),Z5615,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2840,Z6252,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),(R Z4588 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,(R Z5359 u117 117),Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z5699 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3123 u108 108),(R (R Z6544 u28 28) u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z518,Z4805,Z518,Z518⟩,⟨Z1432,Z5445,Z1432,Z1432⟩,⟨(R u126 Z2377 126),(R Z5782 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z6981,Z3472,Z3472⟩⟩,⟨⟨(R Z782 u14 14),Z4884,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5515 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u118 118),(R Z5854 u120 120),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3694,(R Z7526 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4249 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨(R Z1975 u118 118),(R Z5635 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2890 54),Z6320,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4679 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5386 u117 117),Z1222,Z1222⟩,⟨Z2189,(R Z5722 u120 120),Z2189,Z2189⟩,⟨(R u126 Z3302 126),(R Z6644 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4828,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5463 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2415,(R Z5798 u117 117),Z2415,Z2415⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4902 u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R (R Z5539 u93 93) u120 120),Z1752,Z1752⟩,⟨(R Z2663 u99 99),(R (R Z5871 u117 117) u127 127),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3763,Z7603,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5302 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5658,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6400,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4720 u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5412 u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2247 44),(R Z5743 u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z695 78),Z4847,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5480 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2463,(R Z5816 u127 127),Z2463,Z2463⟩,⟨Z3593,(R (R Z7256 u28 28) u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z892 84),(R Z5221 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1789,(R (R Z5568 u93 93) u117 117),Z1789,Z1789⟩,⟨Z2695,Z6096,Z2695,Z2695⟩,⟨Z3858,(R Z7733 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4024,(R Z7762 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),Z5253,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1883,Z5596,Z1883,Z1883⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6200 u75 75),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4539 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),(R Z5327 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,Z5687,Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z6488,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z480,Z4790,Z480,Z480⟩,⟨(R Z1393 u75 75),Z5433,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3425,(R Z6925 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4871,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1653,(R Z5502 u127 127),Z1653,Z1653⟩,⟨(R u121 Z2548 121),(R Z5839 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7454 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4220,(R Z7801 u99 99),(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R Z5273 u117 117),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨Z1928,Z5619,Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6268 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4621,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5367,Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z5703 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6564 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4810 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1437 84),(R Z5450 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2386 126),(R Z5786 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z6994 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z790,(R Z4888 u127 127),Z790,Z790⟩,⟨Z1734,(R Z5519 u93 93),Z1734,Z1734⟩,⟨Z2613,(R Z5858 u117 117),Z2613,Z2613⟩,⟨Z3727,(R Z7578 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4303 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5289 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5640 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6340,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4687,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5393 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2198 44),(R Z5728 u117 117),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4832,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨Z2429,Z5802,Z2429,Z2429⟩,⟨Z3550,(R Z7136 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z5204 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5544 u93 93),Z1756,Z1756⟩,⟨Z2667,Z6044,Z2667,Z2667⟩,⟨Z3799,Z7631,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4409 u93 93) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5307 u117 117) u120 120),Z1105,Z1105⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨(R u121 Z2964 121),(R Z6412 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4727 u120 120) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1336,(R (R Z5416 u120 120) u127 127),Z1336,Z1336⟩,⟨(R u44 Z2251 44),(R (R Z5747 u117 117) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z701 78),Z4854,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1606,(R Z5484 u117 117),Z1606,Z1606⟩,⟨Z2488,(R Z5820 u120 120),Z2488,Z2488⟩,⟨Z3610,(R Z7263 u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z901 84),(R Z5227 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R (R Z5576 u93 93) u127 127),Z1819,Z1819⟩,⟨(R u84 Z2702 84),Z6116,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3864,(R Z7738 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u127 127),(R Z7769 u99 99),(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R Z5257 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1894,(R Z5604 u117 117),Z1894,Z1894⟩,⟨Z2825,(R Z6216 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),(R Z4544 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5339 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),Z5691,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3060 121),Z6504,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4796 u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨(R Z2321 u61 61),Z5772,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4875 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,(R (R Z5507 u120 120) u127 127),Z1657,Z1657⟩,⟨Z2570,(R Z5844 u120 120),Z2570,Z2570⟩,⟨Z3665,Z7481,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R Z7825 u99 99),(R u1 Z45 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z5277,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u54 Z1943 54),(R Z5624 u127 127),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6288,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4647 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),Z5376,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5707 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6580,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z584,(R Z4816 u93 93),Z584,Z584⟩,⟨Z1443,Z5454,Z1443,Z1443⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5790,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z798 78),Z4892,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1740,(R Z5526 u93 93),Z1740,Z1740⟩,⟨Z2631,(R (R Z5863 u117 117) u120 120),Z2631,Z2631⟩,⟨Z3739,(R (R Z7590 u28 28) u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R Z4355 u117 117),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5646 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6356,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4696 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1254 57),(R Z5399 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5734 u117 117),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3322,Z6684,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z683 78),(R Z4837 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨Z2449,(R Z5807 u117 117),Z2449,Z2449⟩,⟨Z3566,(R (R Z7220 u75 75) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),Z5210,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R (R Z5556 u93 93) u120 120),Z1760,Z1760⟩,⟨Z2672,Z6060,Z2672,Z2672⟩,⟨Z3823,(R Z7647 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4419 u93 93) u127 127),Z270,Z270⟩,⟨(R Z1125 u118 118),(R (R Z5311 u120 120) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,Z5670,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6432,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4772,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,(R Z5421 u93 93),Z1340,Z1340⟩,⟨(R u44 Z2255 44),(R (R Z5751 u120 120) u127 127),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4859,Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),(R Z5825 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3616,(R Z7286 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5232 u93 93) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1824,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1824,Z1824⟩,⟨(R u84 Z2712 84),Z6136,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3880,(R Z7743 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R (R Z7749 u28 28) u99 99),(R u1 Z5 1)⟩,⟨Z910,Z5241,Z910,Z910⟩,⟨(R Z1841 u4 4),Z5587,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2735,(R Z6172 u75 75),Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4459 u120 120),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5317,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5676 u117 117),Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z6456 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z470,Z4778,Z470,Z470⟩,⟨(R Z1364 u28 28),(R Z5426 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2260 44),(R Z5758 u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3390,(R Z6905 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R Z4864 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,Z5494,Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z5831 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7413 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4199 u93 93),(R Z7781 u99 99),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z999 68) 84),(R Z5265 u120 120),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1919,Z5611,Z1919,Z1919⟩,⟨Z2833,Z6240,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z316 7),(R Z4579 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z5354,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5696,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3119,Z6528,Z3119,Z3119⟩⟩,⟨⟨Z514,Z4801,Z514,Z514⟩,⟨(R u84 Z1429 84),(R Z5442 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2344,(R Z5778 u127 127),Z2344,Z2344⟩,⟨Z3469,(R Z6975 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z778,(R Z4880 u120 120),Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z5512 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R (R Z5851 u120 120) u127 127),Z2589,Z2589⟩,⟨Z3690,Z7513,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4244 u120 120),Z7846,(R u65 Z66 65)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R Z5282 u120 120),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R Z1971 u118 118),Z5632,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2884,Z6308,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),Z4668,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z5383,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2186 u108 108),Z5719,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6628,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4823 u93 93) u120 120),Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z5459,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,(R Z5795 u127 127),Z2407,Z2407⟩,⟨Z3522,Z7026,Z3522,Z3522⟩⟩,⟨⟨Z809,(R (R Z4898 u117 117) u120 120),Z809,Z809⟩,⟨Z1749,(R Z5535 u93 93),Z1749,Z1749⟩,⟨(R Z2660 u99 99),(R Z5868 u127 127),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3757,(R Z7596 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4375 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z5652 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6384,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4712 u117 117) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5405 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2244 44),(R Z5740 u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3327,(R Z6884 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z691 78),Z4843,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1585,(R Z5477 u117 117),Z1585,Z1585⟩,⟨Z2454,(R (R Z5813 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3579,(R (R Z7252 u28 28) u75 75),Z3579,Z3579⟩⟩,⟨⟨(R Z885 u20 20),Z5216,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R (R Z5562 u93 93) u117 117),Z1773,Z1773⟩,⟨Z2683,Z6080,Z2683,Z2683⟩,⟨Z3839,(R Z7692 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4004,(R Z7754 u28 28),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5247,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u68 Z1863 68),Z5592,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6188 u75 75),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4496,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1141 7),(R Z5323 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5680,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z6472,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4782,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1390 u75 75),(R (R Z5430 u93 93) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u44 Z2266 44),Z5763,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3420,Z6921,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),Z4868,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z5499 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R (R Z5836 u120 120) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7448 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4215,Z7790,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1003 84),Z5269,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1923 u117 117),(R Z5616 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2848,(R Z6256 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5360 u120 120),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z5700,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,Z4806,Z519,Z519⟩,⟨Z1433,Z5447,Z1433,Z1433⟩,⟨(R u126 Z2380 126),(R (R Z5783 u117 117) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R Z6982 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z783,(R Z4885 u117 117),Z783,Z783⟩,⟨(R Z1706 u99 99),(R Z5516 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2610,Z5855,Z2610,Z2610⟩,⟨Z3696,(R Z7529 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4251 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5286,Z1025,Z1025⟩,⟨(R Z1976 u118 118),(R Z5637 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2891 54),(R Z6324 u99 99),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4680 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1225 84),(R Z5387 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2190 44),(R Z5724 u127 127),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R u126 Z3303 126),(R Z6648 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z625,Z4829,Z625,Z625⟩,⟨(R u126 Z1544 126),Z5464,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2417,(R Z5799 u120 120),Z2417,Z2417⟩,⟨Z3546,(R Z7129 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z5196,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R (R Z5541 u93 93) u127 127),Z1753,Z1753⟩,⟨(R Z2664 u99 99),(R (R Z5872 u120 120) u127 127),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3784,Z7604,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5303 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5659 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z6404,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4723 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5413 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2248 44),(R Z5744 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z696 78),(R Z4848 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5481,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u44 Z2472 44),Z5817,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3595,(R (R Z7258 u75 75) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z894 84),(R Z5222 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1790,(R (R Z5569 u93 93) u120 120),Z1790,Z1790⟩,⟨(R u84 Z2696 84),Z6100,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3859,(R (R Z7734 u28 28) u99 99),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4036 u117 117),(R Z7766 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R Z5254 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1885,(R Z5597 u127 127),Z1885,Z1885⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6204 u75 75),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4540 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5328 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z5688,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z6492,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z481,Z4792,Z481,Z481⟩,⟨Z1421,Z5434,Z1421,Z1421⟩,⟨Z2310,Z5769,Z2310,Z2310⟩,⟨Z3427,Z6926,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z4872 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1654,(R (R Z5503 u117 117) u120 120),Z1654,Z1654⟩,⟨Z2560,(R Z5840 u120 120),Z2560,Z2560⟩,⟨Z3651,Z7456,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4221,Z7810,(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z5274 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z5621 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6272,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5369 u117 117),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R Z6568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4812 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1438 84),(R Z5451 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2388 126),(R (R Z5787 u120 120) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z6995 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z794,Z4889,Z794,Z794⟩,⟨Z1736,(R (R Z5520 u93 93) u127 127),Z1736,Z1736⟩,⟨Z2619,(R (R Z5859 u117 117) u127 127),Z2619,Z2619⟩,⟨Z3729,Z7587,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5642 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6344,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4691 u127 127),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1244 57),(R Z5394 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z5730,Z2207,Z2207⟩,⟨Z3319,Z6668,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z679 78),(R Z4834 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1554,Z5468,Z1554,Z1554⟩,⟨Z2431,(R Z5803 u117 117),Z2431,Z2431⟩,⟨Z3551,(R (R Z7192 u28 28) u75 75),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z845 65),(R Z5205 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R (R Z5547 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2668,Z6048,Z2668,Z2668⟩,⟨Z3800,Z7634,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4411 u93 93) u120 120),Z247,Z247⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6416,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4768,Z440,Z440⟩,⟨Z1337,(R Z5418 u93 93),Z1337,Z1337⟩,⟨(R u44 Z2252 44),(R Z5748 u117 117),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z702 78),(R Z4855 u117 117),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1614,(R Z5485 u120 120),Z1614,Z1614⟩,⟨Z2489,Z5821,Z2489,Z2489⟩,⟨Z3613,(R (R Z7276 u75 75) u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z902 84),(R Z5228 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u44 Z1820 44),(R (R Z5577 u93 93) u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2706,Z6124,Z2706,Z2706⟩,⟨Z3866,(R Z7739 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4191,Z7771,(R u65 Z22 65)⟩,⟨Z958,Z5260,Z958,Z958⟩,⟨Z1898,(R Z5605 u120 120),Z1898,Z1898⟩,⟨Z2826,(R Z6224 u75 75),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),Z4547,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z5342,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5692 u127 127),Z2083,Z2083⟩,⟨Z3071,(R Z6508 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z485 78),Z4797,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1425 84),Z5438,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2334,(R Z5773 u127 127),Z2334,Z2334⟩,⟨Z3443,(R Z6952 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z758,Z4876,Z758,Z758⟩,⟨Z1658,(R Z5508 u127 127),Z1658,Z1658⟩,⟨(R u54 Z2572 54),(R Z5846 u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3666,Z7486,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4236,(R Z7830 u99 99),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z1011 84),Z5278,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1951,Z5625,Z1951,Z1951⟩,⟨(R (R Z2877 u117 117) u127 127),Z6292,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4648 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1206,(R Z5378 u117 117),Z1206,Z1206⟩,⟨Z2171,(R Z5713 u117 117),Z2171,Z2171⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6584,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4817 u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,Z5455,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5791,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3506,Z7008,Z3506,Z3506⟩⟩,⟨⟨(R u78 Z799 78),(R Z4893 u127 127),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1741,(R (R Z5529 u93 93) u120 120),Z1741,Z1741⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3741,(R Z7591 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4356 u117 117),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5295 u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5647 u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6360,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4699 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R Z5400 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z5735 u120 120),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3323,Z6688,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z684 78),Z4838,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1569,(R Z5472 u127 127),Z1569,Z1569⟩,⟨(R Z2450 u127 127),(R Z5808 u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3569,(R Z7235 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),Z5212,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R (R Z5558 u93 93) u127 127),Z1761,Z1761⟩,⟨Z2674,(R Z6064 u28 28),Z2674,Z2674⟩,⟨Z3824,Z7658,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4431,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1126 u118 118),(R Z5312 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2053,(R Z5671 u127 127),Z2053,Z2053⟩,⟨Z3018,Z6440,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u14 14),Z4774,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R u44 Z2256 44),Z5754,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4860,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1634,(R Z5490 u117 117),Z1634,Z1634⟩,⟨(R Z2503 u108 108),Z5826,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,(R Z7292 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z5234 u93 93) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 Z1826 44),(R (R Z5582 u93 93) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2713 u120 120),Z6148,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3881,(R Z7745 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R (R Z7751 u28 28) u99 99),(R u1 Z6 1)⟩,⟨Z915,(R Z5243 u117 117),Z915,Z915⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6176 u75 75),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4464,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1135 7),Z5318,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z5677 u120 120),Z2061,Z2061⟩,⟨(R u57 Z3029 57),Z6460,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4779,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1372,(R (R Z5427 u93 93) u117 117),Z1372,Z1372⟩,⟨(R u44 Z2261 44),Z5759,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3412,(R Z6911 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z719 7),(R Z4865 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1641,(R Z5495 u117 117),Z1641,Z1641⟩,⟨(R u57 Z2518 57),(R (R Z5832 u117 117) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7414,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4200 u93 93),Z7785,(R u65 Z31 65)⟩,⟨(R u84 Z1000 84),Z5266,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1920 u117 117),(R Z5613 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2836,Z6244,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),Z4584,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5356,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5697 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u108 108),Z6532,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z515,Z4802,Z515,Z515⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨Z2345,(R Z5779 u117 117),Z2345,Z2345⟩,⟨Z3470,Z6976,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u14 14),(R Z4882 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1692 65),(R Z5513 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z5852 u127 127),Z2596,Z2596⟩,⟨Z3691,(R Z7515 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,Z7852,(R u65 Z67 65)⟩,⟨(R u84 (R u68 Z1016 68) 84),Z5283,(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R Z1973 u118 118),Z5633,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2885,(R Z6312 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z342 7),(R Z4671 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5384,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2187,Z5720,Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6632 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4825 u93 93) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1539 126),(R Z5460 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2411,Z5796,Z2411,Z2411⟩,⟨Z3524,Z7035,Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z4900 u117 117) u127 127),Z811,Z811⟩,⟨Z1750,(R Z5537 u93 93),Z1750,Z1750⟩,⟨Z2661,(R (R Z5869 u117 117) u120 120),Z2661,Z2661⟩,⟨Z3758,(R Z7598 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5300 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5654,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z6392,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4716 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u93 93),(R Z5408 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2245 44),Z5741,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3331,Z6885,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z692 78),(R Z4845 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1600 u93 93),(R Z5478 u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u44 Z2459 44),(R Z5814 u120 120),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3589,(R (R Z7254 u28 28) u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z887 u20 20),(R Z5218 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R (R Z5565 u93 93) u127 127),Z1787,Z1787⟩,⟨(R Z2689 u20 20),Z6084,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3840,(R Z7695 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4011,(R Z7760 u28 28),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),Z5248,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5594 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6192 u75 75),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z296,(R Z4504 u120 120),Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5324 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R Z5684 u120 120),Z2074,Z2074⟩,⟨(R u57 Z3034 57),Z6476,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4783 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1391 u75 75),Z5431,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u44 Z2267 44),(R Z5765 u120 120),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3422,(R Z6922 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z4869,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1651,(R Z5500 u120 120),Z1651,Z1651⟩,⟨(R u121 Z2542 121),(R Z5837 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7451 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4216,Z7796,Z35⟩,⟨(R u84 (R u68 Z1004 68) 84),Z5271,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1924,Z5617,Z1924,Z1924⟩,⟨Z2849,Z6260,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),(R Z4608 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5361,Z1184,Z1184⟩,⟨(R u121 Z2123 121),(R Z5701 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3195 126),(R Z6552 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z546,Z4807,Z546,Z546⟩,⟨(R u84 Z1434 84),Z5448,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2382 126),(R Z5784 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z787 78),(R Z4886 u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1712,(R (R Z5517 u93 93) u117 117),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R Z5856 u127 127),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3713,(R Z7568 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4252 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,Z5287,Z1032,Z1032⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨(R u54 Z2894 54),Z6328,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4683 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R Z5389 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u44 Z2194 44),Z5725,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3306 126),(R Z6652 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4830,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5465,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2423,Z5800,Z2423,Z2423⟩,⟨Z3547,(R (R Z7130 u28 28) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z5197,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R Z5542 u93 93),Z1754,Z1754⟩,⟨(R Z2665 u99 99),(R Z6036 u75 75),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3789,(R Z7615 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5304 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2023 71),(R Z5660 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6408,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4724 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5414 u117 117) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2249 44),Z5745,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z699 78),Z4850,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1604 u127 127),Z5482,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5818,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3596,(R Z7260 u75 75),Z3596,Z3596⟩⟩,⟨⟨Z897,(R Z5224 u93 93),Z897,Z897⟩,⟨Z1791,(R (R Z5571 u93 93) u127 127),Z1791,Z1791⟩,⟨Z2700,(R Z6104 u75 75),Z2700,Z2700⟩,⟨Z3860,(R Z7735 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4039 u120 120),(R Z7767 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z5255 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1888,Z5601,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6208 u75 75) u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4541 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5336 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R Z5689 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),(R Z6496 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z482,Z4793,Z482,Z482⟩,⟨(R u84 Z1422 84),Z5435,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5770 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,Z6929,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),(R Z4873 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R Z5504 u117 117),Z1655,Z1655⟩,⟨Z2564,(R Z5842 u127 127),Z2564,Z2564⟩,⟨Z3658,Z7458,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4223,(R Z7818 u99 99),(R u1 Z43 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5275,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1937,(R Z5622 u120 120),Z1937,Z1937⟩,⟨(R (R Z2874 u117 117) u120 120),Z6276,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4637 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R Z5370 u120 120),Z1202,Z1202⟩,⟨Z2136,(R Z5705 u120 120),Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z6572,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4813 u93 93),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1439,Z5452,Z1439,Z1439⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5788 u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,(R Z6996 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z796 78),(R Z4890 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1738,(R Z5522 u93 93),Z1738,Z1738⟩,⟨Z2620,(R Z5860 u120 120),Z2620,Z2620⟩,⟨Z3732,(R Z7588 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4324,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1047,(R Z5291 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R Z5643 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6348,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4692 u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1248 57),(R Z5396 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5731 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z680 78),(R Z4835 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1557,(R Z5469 u117 117),Z1557,Z1557⟩,⟨Z2434,(R Z5804 u120 120),Z2434,Z2434⟩,⟨Z3563,(R Z7193 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z5208 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R (R Z5550 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2669,Z6052,Z2669,Z2669⟩,⟨Z3818,(R Z7636 u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4412 u93 93) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1114,(R (R Z5309 u117 117) u127 127),Z1114,Z1114⟩,⟨Z2044,(R Z5668 u117 117),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4770 u93 93),Z450,Z450⟩,⟨Z1338,(R Z5419 u93 93),Z1338,Z1338⟩,⟨(R u44 Z2253 44),(R (R Z5749 u117 117) u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z703 78),(R Z4856 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5487 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z5822 u127 127),Z2495,Z2495⟩,⟨Z3614,(R (R Z7277 u75 75) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z903 84),(R Z5229 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,(R (R Z5578 u93 93) u120 120),Z1821,Z1821⟩,⟨(R u84 Z2707 84),Z6128,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3868,(R Z7740 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R Z7777 u99 99),(R u65 Z23 65)⟩,⟨(R Z969 u67 67),Z5261,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1899,(R Z5607 u127 127),Z1899,Z1899⟩,⟨Z2827,(R Z6228 u75 75),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z311 7),(R Z4551 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1167 71),(R Z5348 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6512,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,(R Z4798 u127 127),Z486,Z486⟩,⟨Z1426,(R Z5439 u117 117),Z1426,Z1426⟩,⟨Z2336,Z5774,Z2336,Z2336⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z765,Z4877,Z765,Z765⟩,⟨Z1659,(R Z5509 u93 93),Z1659,Z1659⟩,⟨(R u54 Z2573 54),(R (R Z5847 u117 117) u120 120),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3668,(R Z7491 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4239 u117 117),(R Z7831 u99 99),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 (R u68 Z1012 68) 84),Z5279,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1954,Z5626,Z1954,Z1954⟩,⟨(R u54 Z2879 54),Z6296,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨(R Z1207 u20 20),(R Z5379 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2180,(R Z5714 u120 120),Z2180,Z2180⟩,⟨Z3229,Z6592,Z3229,Z3229⟩⟩,⟨⟨(R u68 Z589 68),(R Z4818 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5456,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,(R Z5792 u117 117),Z2401,Z2401⟩,⟨Z3517,(R Z7016 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z800 78),(R Z4894 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1743,(R Z5530 u93 93),Z1743,Z1743⟩,⟨Z2634,(R (R Z5865 u117 117) u127 127),Z2634,Z2634⟩,⟨Z3752,(R Z7592 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4364,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5296,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5648 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6364 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4700 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5402 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),(R Z5737 u127 127),(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3324,Z6704,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z686 78),Z4839,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1571,Z5473,Z1571,Z1571⟩,⟨(R Z2451 u127 127),(R Z5810 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z7243 u75 75),Z3572,Z3572⟩⟩,⟨⟨Z859,Z5213,Z859,Z859⟩,⟨Z1762,(R Z5559 u93 93),Z1762,Z1762⟩,⟨Z2677,Z6068,Z2677,Z2677⟩,⟨Z3830,(R Z7672 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4435,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1127 u118 118),(R Z5313 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2054,Z5672,Z2054,Z2054⟩,⟨(R u57 Z3019 57),Z6444,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z464,Z4775,Z464,Z464⟩,⟨Z1355,(R Z5423 u93 93),Z1355,Z1355⟩,⟨(R u44 Z2257 44),Z5755,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1635,(R Z5491 u120 120),Z1635,Z1635⟩,⟨Z2504,(R Z5827 u127 127),Z2504,Z2504⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z907,Z5235,Z907,Z907⟩,⟨(R u44 Z1829 44),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u54 Z2722 54),Z6152,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3882,(R Z7746 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3983,(R (R Z7752 u28 28) u99 99),(R u1 Z7 1)⟩,⟨Z917,(R Z5244 u120 120),Z917,Z917⟩,⟨(R u68 Z1857 68),Z5589,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6180 u75 75),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4467 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1137 7),Z5321,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,Z5678,Z2067,Z2067⟩,⟨(R u57 Z3030 57),Z6464,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4780 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1388 u75 75),(R (R Z5428 u93 93) u120 120),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 Z2262 44),(R Z5760 u127 127),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3413,Z6919,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1642,(R Z5496 u120 120),Z1642,Z1642⟩,⟨(R u57 Z2521 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3641,(R Z7444 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,Z7788,(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z5267 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),(R Z5614 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2839,Z6248,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R Z4587 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z5357,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5698 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u108 108),(R Z6536 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z517,Z4804,Z517,Z517⟩,⟨(R u84 Z1431 84),Z5444,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2346,(R Z5780 u120 120),Z2346,Z2346⟩,⟨Z3471,Z6979,Z3471,Z3471⟩⟩,⟨⟨(R Z780 u14 14),Z4883,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5514 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u118 118),(R Z5853 u117 117),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3692,(R (R Z7524 u28 28) u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1018 84),(R Z5284 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1974 u118 118),(R Z5634 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2888,Z6316,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4672 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5385,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2188 u108 108),(R Z5721 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6636 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4826,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1541 126),(R Z5461 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2413,Z5797,Z2413,Z2413⟩,⟨Z3525,(R (R Z7043 u28 28) u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z814 1),(R Z4901 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R (R Z5538 u93 93) u117 117),Z1751,Z1751⟩,⟨(R Z2662 u99 99),(R (R (R Z5870 u117 117) u120 120) u127 127),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3762,Z7600,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4387 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1080 54),Z5301,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2013 71),Z5657,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6396,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4719 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5409 u120 120),Z1288,Z1288⟩,⟨(R u44 Z2246 44),(R Z5742 u127 127),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3333,Z6886,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z693 78),(R Z4846 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5479,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u44 Z2461 44),(R (R Z5815 u120 120) u127 127),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3591,(R (R Z7255 u28 28) u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z891 84),(R Z5219 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,(R Z5566 u93 93),Z1788,Z1788⟩,⟨Z2694,Z6092,Z2694,Z2694⟩,⟨Z3854,Z7732,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R Z7761 u28 28),(R u1 Z15 1)⟩,⟨Z943,Z5252,Z943,Z943⟩,⟨Z1879,(R Z5595 u120 120),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z6196 u28 28) u75 75),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4536,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5326 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R Z5686 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4788,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1392 u75 75),Z5432,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2295,(R Z5767 u127 127),Z2295,Z2295⟩,⟨Z3424,Z6923,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),Z4870,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,Z5501,Z1652,Z1652⟩,⟨(R u121 Z2547 121),Z5838,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R Z7452 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4219,(R Z7798 u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),Z5272,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1925,Z5618,Z1925,Z1925⟩,⟨Z2850,Z6264,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),(R Z4619 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z5362 u127 127),Z1196,Z1196⟩,⟨(R u121 Z2125 121),(R (R Z5702 u117 117) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),(R Z6560 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z547,(R Z4809 u117 117),Z547,Z547⟩,⟨(R u84 Z1435 84),Z5449,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5785 u117 117) u127 127),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3491,(R Z6985 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z788 78),Z4887,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1726,(R (R Z5518 u93 93) u120 120),Z1726,Z1726⟩,⟨(R Z2612 u118 118),(R (R Z5857 u117 117) u120 120),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3725,Z7577,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4280,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5288 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5639 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2897,Z6332,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4684 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2196 44),Z5726,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6656,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z632 78),Z4831,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5466,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2428,(R Z5801 u127 127),Z2428,Z2428⟩,⟨Z3548,(R Z7132 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5543 u93 93),Z1755,Z1755⟩,⟨Z2666,Z6040,Z2666,Z2666⟩,⟨Z3795,Z7630,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5306 u127 127),Z1103,Z1103⟩,⟨(R Z2024 u99 99),Z5663,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2963 121),(R Z6410 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4725 u120 120) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5415 u120 120),Z1328,Z1328⟩,⟨(R u44 Z2250 44),(R Z5746 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z700 78),Z4851,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5483,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2482,(R Z5819 u117 117),Z2482,Z2482⟩,⟨Z3608,(R Z7262 u75 75),Z3608,Z3608⟩⟩,⟨⟨Z899,(R Z5226 u93 93),Z899,Z899⟩,⟨Z1818,(R (R Z5573 u93 93) u117 117),Z1818,Z1818⟩,⟨(R u84 Z2701 84),Z6112,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3861,(R Z7736 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4044,(R Z7768 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),Z5256,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z5602,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6212 u75 75),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4543 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R (R Z5337 u93 93) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z5690 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),Z6500,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4795 u117 117),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1423,Z5436,Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5771 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z6931,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),Z4874,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R (R Z5505 u117 117) u127 127),Z1656,Z1656⟩,⟨(R u54 Z2567 54),(R Z5843 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3663,Z7459,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4228,(R Z7820 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z1009 84),(R Z5276 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1940 54),Z5623,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6284,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4639 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),Z5373,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2151 44),(R (R Z5706 u120 120) u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3203 126),(R Z6576 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4815 u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u84 Z1440 84),(R Z5453 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2391 126),Z5789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z6999 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z797 78),(R Z4891 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1739,(R Z5525 u93 93),Z1739,Z1739⟩,⟨Z2623,(R (R Z5861 u120 120) u127 127),Z2623,Z2623⟩,⟨Z3735,(R Z7589 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4331,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1049,Z5292,Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z5644 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6352,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4695 u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1253 57),Z5397,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z5732,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z681 78),Z4836,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1560,(R Z5470 u120 120),Z1560,Z1560⟩,⟨(R Z2448 u127 127),(R Z5806 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3564,(R (R Z7217 u28 28) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5551 u93 93),Z1759,Z1759⟩,⟨Z2671,Z6056,Z2671,Z2671⟩,⟨Z3821,(R Z7643 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4416 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1124 u118 118),(R Z5310 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2047,(R Z5669 u120 120),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z456,Z4771,Z456,Z456⟩,⟨Z1339,(R Z5420 u93 93),Z1339,Z1339⟩,⟨(R u44 Z2254 44),(R Z5750 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3380,(R Z6894 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z704 78),(R Z4858 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z5824 u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,(R Z7285 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5231 u93 93) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u44 Z1823 44),(R (R Z5580 u93 93) u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2708 84),(R Z6132 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3875,(R (R Z7741 u28 28) u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4196,(R Z7779 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z5262,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,Z5608,Z1902,Z1902⟩,⟨Z2828,(R Z6232 u75 75),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z314 7),Z4555,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5349 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R Z5694 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3115,Z6516,Z3115,Z3115⟩⟩,⟨⟨Z490,(R Z4799 u93 93),Z490,Z490⟩,⟨Z1427,(R Z5440 u120 120),Z1427,Z1427⟩,⟨Z2339,(R Z5775 u117 117),Z2339,Z2339⟩,⟨Z3446,Z6965,Z3446,Z3446⟩⟩,⟨⟨Z775,Z4878,Z775,Z775⟩,⟨(R u1 Z1663 1),(R Z5510 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z5849 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3670,Z7503,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4240 u117 117),(R Z7832 u99 99),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5280,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1957,(R Z5629 u120 120),Z1957,Z1957⟩,⟨(R u54 Z2881 54),Z6300,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4660 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z5381 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2183 u108 108),Z5717,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3231,Z6596,Z3231,Z3231⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4820 u93 93),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5457,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,(R Z5793 u120 120),Z2402,Z2402⟩,⟨Z3519,Z7024,Z3519,Z3519⟩⟩,⟨⟨Z803,(R Z4895 u120 120),Z803,Z803⟩,⟨Z1744,(R (R Z5531 u93 93) u127 127),Z1744,Z1744⟩,⟨Z2635,(R Z5866 u120 120),Z2635,Z2635⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z4367 u127 127),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5297 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6368,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4704,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5738,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3325,Z6708,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z689 78),Z4840,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1574,Z5474,Z1574,Z1574⟩,⟨(R Z2452 u127 127),(R (R Z5811 u117 117) u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3574,(R (R Z7248 u28 28) u75 75),Z3574,Z3574⟩⟩,⟨⟨Z864,Z5214,Z864,Z864⟩,⟨Z1763,(R Z5560 u93 93),Z1763,Z1763⟩,⟨Z2678,Z6072,Z2678,Z2678⟩,⟨Z3835,(R Z7688 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4455 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1128 u118 118),Z5314,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2055,Z5673,Z2055,Z2055⟩,⟨(R u57 Z3020 57),Z6448,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4776,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,(R Z5424 u93 93),Z1358,Z1358⟩,⟨(R u44 Z2258 44),Z5756,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3386,Z6899,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),Z4862,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5492,Z1637,Z1637⟩,⟨(R Z2505 u108 108),(R Z5828 u117 117),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3620,(R Z7357 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z908,Z5237,Z908,Z908⟩,⟨(R u44 Z1832 44),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u54 Z2726 54),Z6160,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3883,(R Z7747 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31489 ok31489)
