import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s42683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 130853024677926) (lf 90117)) (node (lf 53330676293661) (lf 12483387450) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251522628260181950494) (lf 9372062981116543303732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 16443293766) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1663115) (lf 3342663) (lf 1663115) (lf 1663115)) (node (lf 15503515811) (lf 1106006) (lf 15503515811) (lf 15503515811)) (node (lf 11953868501719538221060) (lf 981886980059775034) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047258181) (lf 891817184522125320) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 6863008536317934354460) (lf 11879702699) (lf 11879702699)) (node (lf 14698537163) (lf 116554944135252) (lf 14698537163) (lf 14698537163)) (node (lf 13503584176538181550126) (lf 108861046964236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 120407194820755) (lf 1116987274648551468) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437512784544503578662) (lf 9371810775139363586092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 134700240912392) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 7010483408616565243930) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3227941) (lf 127555160834096) (lf 1335431)) (node (lf 15100813469) (lf 105562176782400) (lf 15100813469) (lf 15100813469)) (node (lf 140200551833759) (lf 8043681236124437119030) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 1103503968053215306) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (node (lf 15570698404) (lf 1117012562409111563) (lf 15570698404) (lf 15570698404)) (node (lf 98530627489893313900199942) (lf 9371846814931498893376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 1044957166320730120) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10182836931262867980292) (lf 774704900767711243) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1369129474381430800) (lf 7822320292945868685340) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120959836651660) (lf 136353669906516) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023669) (lf 7010456383720266088468) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305586188) (lf 981883680853491723) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 119858310889516) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470487) (lf 1103503963892465676) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061708313116862) (lf 7674728324857902694426) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 114362497499206) (lf 4630618117)) (node (lf 11208532131) (lf 13422878792) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 9371954895824997842998) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 999880487445102600) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695883) (lf 3514795) (lf 1695883) (lf 1695883)) (node (lf 3288703019) (lf 819207) (lf 3288703019) (lf 3288703019)) (node (lf 40136939708425) (lf 12885721152) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 6125012663782550487052) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525670533) (lf 981870486713761803) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 9150593952646429409308) (lf 3691405347) (lf 3691405347)) (node (lf 16040730831) (lf 1144040757645852758) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 114359142055956) (lf 8121147495) (lf 8121147495))) (node (node (lf 8117414157133615939724) (lf 954863185621057590) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844155546) (lf 100067638165556) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136354475966664) (lf 1103489671583268896) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326211) (lf 127554087092256) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3309887) (lf 7674737351848366751806) (lf 1237127)) (node (lf 10773348923200854310916) (lf 14227767303) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 105565599039546) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 11140382728) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123812) (lf 1144050653854679160) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15638012103) (lf 8265123239698251857992) (lf 15638012103) (lf 15638012103)) (node (lf 16040878251) (lf 7674566187574735667212) (lf 16040878251) (lf 16040878251))) (node (node (lf 1319063) (lf 837764092583575563) (lf 1319063) (lf 1319063)) (node (lf 169328347742228) (lf 819749696892747820) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 1117015860944076896) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 8781370837496880168982) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 1144014369366392843) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244527) (lf 1008905279020646452) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253867210) (lf 1103503965637296166) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 96768029491236) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 111062083518506) (lf 548875)) (node (lf 10625756967207516225564) (lf 1144016568389681163) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140200686117051) (lf 837769592960401462) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690001999) (lf 16443572328) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875298467) (lf 139647037456470) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295802051) (lf 9371954898024021098554) (lf 14295802051) (lf 14295802051)) (node (lf 13134550210374361710628) (lf 891820483057057800) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 9371765730346996776988) (lf 11745452199) (lf 11745452199)) (node (lf 14027415693) (lf 981901273710936148) (lf 14027415693) (lf 14027415693)) (node (lf 17114718415) (lf 127552744914956) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043492070650799079562) (lf 819754091852234763) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 954857685714108460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 134703328296968) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 91269800181786) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597579) (lf 3260711) (lf 111063425695806) (lf 1597579)) (node (lf 12953329809) (lf 1144019867529101376) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588751483038) (lf 954863183272247350) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 1103512764549021776) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 647179) (lf 3490135) (lf 647179) (lf 647179)) (node (lf 102816082665643) (lf 123152013983755) (lf 102816082665643) (lf 102816082665643)) (node (lf 113812943986883) (lf 9150539929242110165056) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 7305577262904345001996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12147925139) (lf 819740903148535836) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 954848889621086236) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 119853479051350) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7010483405318030360596) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 12080021511) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 9150593961442522431532) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104422856248672326) (lf 1103509461987557396) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249067201) (lf 91270202834976) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 114362765934666) (lf 10000375941)) (node (lf 11476983971) (lf 1144024265575612488) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 1144014369366769718) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321425) (lf 999881586956746760) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433759) (lf 3506533) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 136348502524004) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874309) (lf 9371981922920320254016) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 7231817308207136849932) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 85771235917852) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1144000075715608604) (lf 12148170899) (lf 12148170899)) (node (lf 14966972615) (lf 1008926170010091610) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 7305793440084505690132) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 981884780365135883) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 102266661453876) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275530) (lf 1103478676735262756) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 8560226103384309628990) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 1117009264881107028) (lf 12148121765) (lf 12148121765)) (node (lf 13624713411) (lf 9371846811632964010042) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 11408850952) (lf 6913024035) (lf 6913024035))) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 7822194192156302082076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638077641) (lf 9371927884122838220872) (lf 15638077641) (lf 15638077641)) (node (lf 15973761194) (lf 90169349013516) (lf 15973761194) (lf 15973761194))) (node (node (lf 32437673631771) (lf 954857684640038923) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 7084387488397454164012) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085524113) (lf 136354475212896) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924200) (lf 7453250300183650320406) (lf 25233924200) (lf 25233924200))) (node (node (lf 12819095707) (lf 954865384644313146) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 8265123228703135580212) (lf 35738356211743) (lf 35738356211743)) (node (lf 999919527894007962) (lf 1103503965905731626) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 114360215797796) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 130853293113386) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 954868679756480523) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117039) (lf 7379562420672666271798) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 1103490773510832196) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 10537279629) (lf 3178833) (lf 10537279629) (lf 10537279629)) (node (lf 15637733541) (lf 1008926172627337306) (lf 15637733541) (lf 15637733541)) (node (lf 954873085387358340) (lf 1144016568390025274) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 1044942872669356040) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 100064618266635) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 102265050841116) (lf 16040452263) (lf 16040452263)) (node (lf 14832771269) (lf 123159530176596) (lf 14832771269) (lf 14832771269)) (node (lf 1144045712428351662) (lf 8191210129628363997196) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1286173) (lf 864790088797028363) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 9371900847131911159852) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681532436) (lf 134705744510984) (lf 186922681532436) (lf 186922681532436)) (node (lf 141304358756543) (lf 104463939911706) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 130854635290686) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 981894678989979720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 100062269718582) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479582) (lf 693631310173929480) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 81605370723245044590002182) (lf 3490139) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 15033491552) (lf 12550774955) (lf 12550774955)) (node (lf 927851487757353094) (lf 12885606464) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143526599) (lf 82472767504396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136283283) (lf 900805696441352220) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 9371900838335818137628) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 123152013983830) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 91269397528596) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230797) (lf 1116991672695062580) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648923) (lf 126455380754476) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101239497) (lf 1103490770423824406) (lf 15101239497) (lf 15101239497)) (node (lf 1157564758855778496) (lf 7453250305681208459296) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 127557308317776) (lf 13221666949)) (node (lf 15235113123) (lf 981901276059746388) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595480224) (lf 136351656640566) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 936833390257324040) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 103915728511147) (lf 15435874315) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101532530700077023300) (lf 954873078876897352) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621353597059760200) (lf 8781343810401557757964) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10256777031044682629126) (lf 1116978478555529244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 139648446742556) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 1117012562409193562) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 100062269456395) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 9371810779537410097204) (lf 12953559213) (lf 12953559213)) (node (lf 12765570287405265141786) (lf 1103490771363348516) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 7453376406470775062560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138699) (lf 3547567) (lf 8560199085085080240196) (lf 1138699)) (node (lf 1368103) (lf 119855827861590) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 9150539925943575281722) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 13153894408) (lf 1859779) (lf 1859779))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 8486276978811053899804) (lf 4228259887) (lf 4228259887)) (node (lf 1486237360290619402) (lf 13422592072) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 827437) (lf 91268860657676) (lf 827437) (lf 827437))) (node (node (lf 85232590957989897410068490) (lf 981879282806915083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857884217955877012) (lf 837764095402262572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 1144040757645852772) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 111060741341206) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14966841503) (lf 981886982408585274) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148527) (lf 1008905279289163828) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 1103489672657010736) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 96768163708966) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 108863462883376) (lf 1335429)) (node (lf 15100813471) (lf 981890277923356683) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866551) (lf 8486367065097252634678) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451359) (lf 1103512763743715396) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11610988677) (lf 3391829) (lf 11610988677) (lf 11610988677)) (node (lf 127555161342116) (lf 14630469639) (lf 127555161342116) (lf 127555161342116)) (node (lf 47834058006599) (lf 139650460008506) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 936859778536783880) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 46732801122323) (lf 9060401163) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605713) (lf 8486367050803601473564) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960239354052) (lf 1117009263874310228) (lf 120960239354052) (lf 120960239354052)) (node (lf 811091) (lf 8781541968785162420236) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 954862082686615563) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107986125593821334) (lf 1116987273641639980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803989) (lf 1103486371706159116) (lf 14832803989) (lf 14832803989)) (node (lf 140203773386943) (lf 114359544709146) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 122058944790596) (lf 2483101701)) (node (lf 6644080675) (lf 109960223293512) (lf 6644080675) (lf 6644080675)) (node (lf 1441187619047604256) (lf 981884781036519478) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 720657306387382280) (lf 1843297) (lf 1843297))) (node (node (lf 1433745) (lf 3375457) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1144037459715145824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 8559964867118130970636) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147925125) (lf 954848892238331932) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 981870487385358364) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 819286) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 104463537258516) (lf 2007253) (lf 2007253))) (node (node (lf 103914386137229) (lf 837769595309211702) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 9372062976718496792620) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040021) (lf 1103509462390210586) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 108862389141536) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3440955) (lf 130857453863016) (lf 73735)) (node (lf 55528894275619) (lf 116554944118791) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 7822284280641524072506) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 855771894291628040) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957261) (lf 3309935) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 16644104312) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 1008916274136924232) (lf 13490512069) (lf 13490512069)) (node (lf 15638257865) (lf 7010483400919983849484) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282224791) (lf 1144000076588236828) (lf 12282224791) (lf 12282224791)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791076880) (lf 139652607492186) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114783975) (lf 7010483406417541988374) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596055) (lf 12214255627) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1103509463061299236) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 8781587015776552484896) (lf 3178765) (lf 3178765)))) (node (node (node (lf 614411) (lf 3211591) (lf 8560226107782356140102) (lf 614411)) (node (lf 10847144907794593103878) (lf 123154631229526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 102261292974138) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 14898937864) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 7084360458003596869660) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 139651399532616) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291503) (lf 8191120057635816423436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102814874558611) (lf 11543085063) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 864785692227010604) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 139653412798566) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 130851950936086) (lf 2007261) (lf 2007261))) (node (node (lf 53328528793629) (lf 102261292744715) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216672815) (lf 1144013269855141940) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810645) (lf 1103509463866605616) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 111061815083046) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 8191210143922015158310) (lf 155653)) (node (lf 53330676293649) (lf 1116994971229945914) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405495) (lf 7379535399074901999670) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690034767) (lf 16443326538) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 704523) (lf 12282355879) (lf 12282355879)) (node (lf 11953940559313576148996) (lf 119859250413626) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 936853181466918920) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 14698504387) (lf 14227783764) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 111060070252556) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 1116987273641295883) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437512784544503578646) (lf 109962706092076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 134700509380616) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 7231844337501482516506) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3162407) (lf 130853695766576) (lf 1597575)) (node (lf 106113677893777) (lf 12886007872) (lf 106113677893777) (lf 106113677893777)) (node (lf 7084410014100092207262) (lf 109963377180726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 1103509465611436106) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 1144034161180262490) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 954868679890862144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 1071978764487606280) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10182981046450943836164) (lf 774704907143184412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1369129474381414416) (lf 900805694092541980) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 120960239304844) (lf 139652204838996) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007267) (lf 7231817312605183361044) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397525) (lf 98962757812231) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 9371927868729675431980) (lf 32439015923739) (lf 32439015923739)) (node (lf 47834326425623) (lf 1103509461450686476) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148553160883421374) (lf 8560172040397571784730) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 122059079008326) (lf 2483200005)) (node (lf 11476967587) (lf 13422362635) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 1035927976699265078) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556703776) (lf 747680004065902600) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1302663) (lf 3539297) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1106020) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 1116998268758032448) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136348821) (lf 1008892084880637963) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 1035913683048103964) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 16643981398) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 122055723565076) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414155484147122316) (lf 100064618528822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 846779546229620890) (lf 9371765743541136310324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794139) (lf 1103490771094913056) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 130852622024736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3326271) (lf 8191246185913173721150) (lf 1368199)) (node (lf 11611185315) (lf 14228185172) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 9150449853951027707962) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 855775192826560520) (lf 6778806339) (lf 6778806339))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 1144050653250650123) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399365) (lf 981894676641169480) (lf 14027399365) (lf 14027399365)) (node (lf 16040681643) (lf 8560009903114404757516) (lf 16040681643) (lf 16040681643))) (node (node (lf 1319061) (lf 837764098019508268) (lf 1319061) (lf 1319061)) (node (lf 103915996995749) (lf 100067101294636) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101206729) (lf 1144037459110953056) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161192) (lf 91269531746326) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12819112095) (lf 864793387331960843) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 98962758090804) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253867162) (lf 1103509463195516966) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 104464611000356) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 114360618450986) (lf 286739)) (node (lf 87046201075363972919820304) (lf 900825487650652224) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 8486340043499488362550) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701911) (lf 16443621486) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 139646433148939) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295834821) (lf 1035930175722520634) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 909834881834975240) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 7084387479601361141788) (lf 12819226795) (lf 12819226795)) (node (lf 14832722117) (lf 119860995244116) (lf 14832722117) (lf 14832722117)) (node (lf 17114718383) (lf 130851279847436) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618172539944263818) (lf 837768495797583924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841239) (lf 8486457131592242069548) (lf 105015642841239) (lf 105015642841239)) (node (lf 186922681647172) (lf 134703462531080) (lf 186922681647172) (lf 186922681647172)) (node (lf 141304358953183) (lf 8191102050933888303130) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335443) (lf 3309863) (lf 114361960628286) (lf 1335443)) (node (lf 15100813457) (lf 1144019866924613643) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588483047582) (lf 116560447045686) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 1103509466953613406) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 385055) (lf 3359067) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 123154631262304) (lf 11745468587) (lf 11745468587)) (node (lf 127007083520195) (lf 9371900858127027437632) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777063) (lf 5682272791614206427148) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295408787) (lf 819740897712504843) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 8486457122796149047324) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 14630469718) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7231844334202947633172) (lf 2023635) (lf 2023635))) (node (node (lf 103914386186389) (lf 12080701492) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414162721943142426) (lf 9371954890327439704108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104422856248672278) (lf 1103472078725873686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 7010510433512864399392) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 127556905664586) (lf 11074117765)) (node (lf 12013854883) (lf 1144024264971190283) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305052832) (lf 126456051843126) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 17248821471) (lf 720660604922314760) (lf 17248821471) (lf 17248821471))) (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 136347495727115) (lf 3288702989) (lf 3288702989)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 7305604284502109274124) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832446984211) (lf 1035913685262712860) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 126454307012636) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 123159932829786) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 981884783653765174) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 8043645206227906461748) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275482) (lf 16443015204) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 7674737355146901635140) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1117009263874179083) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 909820588183601160) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 774704903586414620) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 123158724870216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15973564586) (lf 7010501415318493364236) (lf 15973564586) (lf 15973564586))) (node (node (lf 50031738724379) (lf 954857688331354156) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098981675319574692) (lf 7822257251347178405932) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018103) (lf 104463671476246) (lf 17249018103) (lf 17249018103))) (node (node (lf 14966579355) (lf 954865381221548043) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 981883681524891700) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 1103509463463952426) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 122056797306916) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 7453376411968333201450) (lf 1106053)) (node (lf 106113677910173) (lf 105562176667712) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117023) (lf 7822284278442500816950) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938767) (lf 1103496271069052996) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11611021453) (lf 3244369) (lf 11611021453) (lf 11611021453)) (node (lf 15637815463) (lf 119855827943514) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 936857579513495560) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 102263641554955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150422815860589019164) (lf 16040583343) (lf 16040583343)) (node (lf 14027366541) (lf 9150593983432754987092) (lf 14027366541) (lf 14027366541)) (node (lf 974947) (lf 8560145011103226118156) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 900818890580885556) (lf 18143888236565) (lf 18143888236565)) (node (lf 855784546461073558) (lf 1008900880974135340) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14295916741) (lf 1103469879031496716) (lf 14295916741) (lf 14295916741)) (node (lf 140204310388959) (lf 107762474844186) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1089541) (lf 3244331) (lf 108864805060676) (lf 1089541)) (node (lf 1335331) (lf 981894675969933323) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 1035927976699150390) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 720652908340805640) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1187979) (lf 3539291) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 15033171979) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 981890278594658368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 7010438364923710062604) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10537312389) (lf 900805692213133323) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 85768618557468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 15033172054) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453250299084138692628) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 1116991671687872523) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399583387) (lf 9371981911925203976236) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950549) (lf 16442933274) (lf 16711950549) (lf 16711950549)) (node (lf 3162371) (lf 96767761055776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 130855843250256) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 981901273039798283) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231053472) (lf 139650191573046) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305041) (lf 1044919782924828680) (lf 15101305041) (lf 15101305041))) (node (node (lf 1140957193) (lf 3178861) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 15436177510) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532526851584983048) (lf 116561655005256) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1621361843598311496) (lf 6125039685380314759180) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10256777044239291965446) (lf 1116978477548142603) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 9372062967922403770396) (lf 12550824083) (lf 12550824083)) (node (lf 53331750363153) (lf 1144034160576069722) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 7453178242589612261398) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112411) (lf 100064887078966) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 109963242962996) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 1103492970386636836) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106507) (lf 3178821) (lf 8191291225207982391364) (lf 106507)) (node (lf 56628540137507) (lf 119852807929867) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235342531) (lf 9371900854828492554298) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 13288128520) (lf 1859747) (lf 1859747))) (node (node (lf 936845490254913676) (lf 3449251) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7449485359) (lf 94568469331996) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 1117002666804543560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 24428445740) (lf 8191102043237306908684) (lf 24428445740) (lf 24428445740))) (node (node (lf 87421711769747) (lf 981879286095626284) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098981675319459988) (lf 102266124582956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6107619411) (lf 16643981412) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 114359276273686) (lf 2105589) (lf 2105589))) (node (node (lf 8191210140627843104918) (lf 981886979388424203) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 123157382692916) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1103490772168654896) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 104464745218086) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 111062486171696) (lf 1597573)) (node (lf 123708011454623) (lf 1008911878707740736) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866543) (lf 105565330604086) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418639) (lf 1103496271203270726) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11611119757) (lf 3424597) (lf 11611119757) (lf 11611119757)) (node (lf 127555161342116) (lf 14630469643) (lf 127555161342116) (lf 127555161342116)) (node (lf 56630687899719) (lf 9372062984415078187066) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1044946171204288520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 29139004465157) (lf 119855827861515) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 105563585773596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280788394124) (lf 1144030862041186388) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 811059) (lf 8191264172823892541452) (lf 811059) (lf 811059))) (node (node (lf 1279039888305635348) (lf 98965106901044) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107989974220062870) (lf 1144008871808516140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14295802005) (lf 1103489670241091596) (lf 14295802005) (lf 14295802005)) (node (lf 1153061708850118878) (lf 122056126218266) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 127556503011396) (lf 4630585349)) (node (lf 2886000675) (lf 109960491728968) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 119858981978166) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 9932275720) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 1144037459110920203) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 8781325796003048243212) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295408773) (lf 85770967367708) (lf 14295408773) (lf 14295408773)) (node (lf 3557187619) (lf 119857237147676) (lf 3557187619) (lf 3557187619)) (node (lf 14027448523) (lf 139646433263702) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 107762072190996) (lf 2007221) (lf 2007221))) (node (node (lf 6936696433977169445004) (lf 837769590141796363) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 6863008549512073887796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843401) (lf 1103472079396962336) (lf 1843401) (lf 1843401)) (node (lf 3260675) (lf 111061412429856) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3506491) (lf 7305793463174249873470) (lf 188423)) (node (lf 29140078338053) (lf 116557293060180) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033730115) (lf 8265006138411358617658) (lf 5033730115) (lf 5033730115)) (node (lf 17248821409) (lf 891800691847462920) (lf 17248821409) (lf 17248821409))) (node (node (lf 2214731785) (lf 3342703) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 16643981323) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 13422477384) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 7231844329804901122060) (lf 16712016073) (lf 16712016073))) (node (node (lf 819742003734659206) (lf 810742494416699403) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347856932) (lf 6863008545114027376684) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396644407632502259728) (lf 9372063002007264231514) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 7305631311597431685142) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858207) (lf 1116992772206690358) (lf 6375858207) (lf 6375858207)) (node (lf 7084401006900703232156) (lf 9150539922645040398388) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245066907) (lf 16443031590) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155211) (lf 3227975) (lf 8560289158177139441734) (lf 1155211)) (node (lf 10847144912193109417990) (lf 9060515926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 12482953274) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 15570108424) (lf 6778806341) (lf 6778806341))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 810733701544968220) (lf 4228243495) (lf 4228243495)) (node (lf 1663171) (lf 9372062992111659581512) (lf 1663171) (lf 1663171)) (node (lf 1648378493358686254) (lf 96766418878476) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 120407060603027) (lf 11543830572) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 864785693166534700) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 9372063008604333998182) (lf 6107586579) (lf 6107586579)) (node (lf 2007229) (lf 8191210135125922136086) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293663) (lf 1035930177937129530) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216672799) (lf 126455917625396) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832803997) (lf 1103512762401538096) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 114360350015526) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 96768432144426) (lf 286725)) (node (lf 10625612834976808796176) (lf 1116994970222805003) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405487) (lf 7822257256844736544822) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 16443375696) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 136348502523990) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 1008908577824047162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 999903577189629960) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 819740900799725596) (lf 12819243183) (lf 12819243183)) (node (lf 14027415749) (lf 1117009263874195540) (lf 14027415749) (lf 14027415749)) (node (lf 16040911055) (lf 114358605185036) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 1144008872681259052) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512780695877238806) (lf 954857684774584364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 134701180551176) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 7305631313796454940698) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204363) (lf 3211559) (lf 107764890763326) (lf 1204363)) (node (lf 123705863938193) (lf 12885426187) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371810785588751548590) (lf 9150485880549023481910) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862863) (lf 1103503968455868496) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647185) (lf 3408215) (lf 647185) (lf 647185)) (node (lf 10994466657705893576714) (lf 1144034160575987723) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217821735768226848774) (lf 8043735284817523802176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 81373255860236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10182981059645083369476) (lf 810733703893778460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702701) (lf 109961632350236) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 98962757812235) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 1008900881242652716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641372183) (lf 16442884116) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067257) (lf 8560226083593100328986) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 127556637229126) (lf 4630683653)) (node (lf 12013838499) (lf 13422911560) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744801) (lf 12214632502) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321437) (lf 10066509832) (lf 15101321437) (lf 15101321437))) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 819211) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 1144019866924908608) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 84671790792716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283269) (lf 1008892087766876188) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 10469802012) (lf 12550840499) (lf 12550840499)) (node (lf 14966972619) (lf 17046683734) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 127553281785876) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615890572) (lf 100061329932299) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855786745484361882) (lf 7084387492795500675124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909905947) (lf 1103503965234642976) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 7305766425083811184672) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3350935) (lf 8560181067388035842110) (lf 1630343)) (node (lf 12148056227) (lf 14227767307) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 900822185827434554) (lf 6644359235) (lf 6644359235)) (node (lf 6778806307) (lf 891803990382395400) (lf 6778806307) (lf 6778806307))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580123788) (lf 6715389547731715719196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128107132035269) (lf 119860189937736) (lf 128107132035269) (lf 128107132035269)) (node (lf 15235375275) (lf 8781370831999322030092) (lf 15235375275) (lf 15235375275))) (node (node (lf 10738647188) (lf 900814492802809900) (lf 10738647188) (lf 10738647188)) (node (lf 103915996995733) (lf 9150404810258172526636) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027399313) (lf 126458870415456) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161192) (lf 8191102048734865047574) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14966595743) (lf 900822189115768890) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 12080300084) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253801626) (lf 16443064362) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3391773) (lf 122057199960106) (lf 548883)) (node (lf 10625756967207516225552) (lf 900825483422728203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372703) (lf 102266795671606) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001951) (lf 1103489673596534846) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9731940485) (lf 3293515) (lf 9731940485) (lf 9731940485)) (node (lf 8486322024707295297670) (lf 139647305891926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495621) (lf 12483067962) (lf 13490495621) (lf 13490495621)) (node (lf 57731273482311) (lf 936856480001851400) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14161207443) (lf 85770966892555) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 837755299309240348) (lf 16040452267) (lf 16040452267)) (node (lf 13624713357) (lf 9150566961834990714964) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452495) (lf 7305766414088694906892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043618171440365453450) (lf 837768490630152203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 186922681647124) (lf 134704133701640) (lf 186922681647124) (lf 186922681647124)) (node (lf 141304358887647) (lf 93468823470106) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3326247) (lf 122058542137406) (lf 1597587)) (node (lf 15101075617) (lf 954873081225707592) (lf 15101075617) (lf 15101075617)) (node (lf 9371806279240076607646) (lf 9150539923744552026166) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465621479630) (lf 1103512766159634536) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 647199) (lf 3391835) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 1035951068658057312) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007486189767) (lf 981890277923536960) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 5903633720499123699724) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516339626131) (lf 837755296490422283) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 116558702215196) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7305631310497920057364) (lf 2023603) (lf 2023603))) (node (node (lf 121506572230805) (lf 12080021515) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559979) (lf 11543543852) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104419007622332438) (lf 1103478675795738646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 7674593220167616217120) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 130855440597066) (lf 13221601413)) (node (lf 15235080355) (lf 116557292945492) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151792) (lf 9150620988537844842550) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321377) (lf 10334978056) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 139647037456484) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7453178237092054122508) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 47832447049751) (lf 10469212171) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 9371981903129110954012) (lf 12282388643) (lf 12282388643)) (node (lf 16040845519) (lf 9150593986731289870426) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 5903651740395191353366) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 1008906381149601846) (lf 4228128799) (lf 4228128799)) (node (lf 12685107357) (lf 864790091213045812) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224209946) (lf 1103486373316771876) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 8560145022098342395936) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989884648439812) (lf 3506497) (lf 8560181070686570725444) (lf 1188989884648439812)) (node (lf 12148056197) (lf 1144030862645379156) (lf 12148056197) (lf 12148056197)) (node (lf 15235326147) (lf 954865382295502906) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 11811553288) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879587985) (lf 3375481) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 8043555121041219354652) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 15168258218) (lf 7453223273088327909388) (lf 15168258218) (lf 15168258218))) (node (node (lf 85231410240267290920763402) (lf 94567060389932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574676) (lf 8043618180232095678508) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 16712130793) (lf 107762206408726) (lf 16712130793) (lf 16712130793))) (node (node (lf 12819095703) (lf 102263641784378) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956079) (lf 119858847760436) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853205) (lf 16443113520) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 127554355527716) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7674755355251759988778) (lf 1138821)) (node (lf 123705863954589) (lf 105558888153099) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309487) (lf 8265006136212335362102) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 1103503967650562116) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 95118293049477) (lf 3342673) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815461) (lf 119853479051275) (lf 15637815461) (lf 15637815461)) (node (lf 47833655337027) (lf 9371981919621785370682) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808365639) (lf 999907975236206600) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1220629) (lf 109960223064075) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9371783744745506291740) (lf 1450033) (lf 1450033)) (node (lf 14832771213) (lf 1035944469373681748) (lf 14832771213) (lf 14832771213)) (node (lf 974931) (lf 7453376395475658784780) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 900818886352863243) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161190) (lf 94564711579692) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295916693) (lf 1103472078054785036) (lf 14295916693) (lf 14295916693)) (node (lf 140204310388927) (lf 108861986488346) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 872488965) (lf 3260715) (lf 111063828348996) (lf 872488965)) (node (lf 2617548835) (lf 1008916276754251848) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 12214517814) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 9395339272) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 1117015861950873696) (lf 12550791339) (lf 12550791339)) (node (lf 1035937878814244998) (lf 119859653066816) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805726941383) (lf 7305586270103599759372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12147990677) (lf 954848891969896476) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 10469687324) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 1117015860944044118) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8191120062033862934548) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914654638221) (lf 1144013270459334708) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 136350985551916) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843413) (lf 1103489671180615706) (lf 1843413) (lf 1843413)) (node (lf 3187075) (lf 104464342564896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696851353733) (lf 3359035) (lf 127558247841886) (lf 882795696851353733)) (node (lf 1351717) (lf 981901276328181844) (lf 1351717) (lf 1351717)) (node (lf 1153027620096835744) (lf 9372062982216054931510) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15101304993) (lf 747685501624123400) (lf 15101304993) (lf 15101304993))) (node (node (lf 2214731789) (lf 3162479) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 1117019160485757030) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532530700077006856) (lf 9150539933640156676168) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915977) (lf 6272613637970259607564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546515) (lf 1144000076319801372) (lf 10671546515) (lf 10671546515)) (node (lf 6863008549520194945170) (lf 7822230229749414133804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396644407632502259728) (lf 126458467762266) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 8191048005539336503318) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596059) (lf 1035927978913873974) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 1103496268921569316) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7674755349754201849888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 221195) (lf 3195205) (lf 8560226106682844512324) (lf 221195)) (node (lf 56628540203047) (lf 119856096297046) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 981886979388653626) (lf 14161633475) (lf 14161633475)) (node (lf 7047258211) (lf 13556596744) (lf 7047258211) (lf 7047258211))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 126457259802696) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 93467883945996) (lf 1957999) (lf 1957999))) (node (node (lf 102815008792731) (lf 1008900880973791243) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 9150422824656682041388) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 17046683748) (lf 5839151171) (lf 5839151171)) (node (lf 2105565) (lf 122055857782806) (lf 2105565) (lf 2105565))) (node (node (lf 1318945) (lf 1008908580172857402) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 9371954894725486215220) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843421) (lf 1103496269726875696) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 114361021104176) (lf 1138823)) (node (lf 10805813393) (lf 1008911876090232843) (lf 10805813393) (lf 10805813393)) (node (lf 140200551866527) (lf 9150449851752004452406) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 1103503967784779846) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 6346382602072256233604) (lf 3473749) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15570616484) (lf 14630871130) (lf 15570616484) (lf 15570616484)) (node (lf 56630687883331) (lf 900825484362317888) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 999913472794427400) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801187861) (lf 1105931) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 9150449837458353291292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114362766885004) (lf 126458065109076) (lf 114362766885004) (lf 114362766885004)) (node (lf 679987) (lf 8781650055176219508748) (lf 679987) (lf 679987))) (node (node (lf 1279039888305635340) (lf 98961818288139) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653868811560468630) (lf 8265123224305089069100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1103490769752735756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708850118846) (lf 127553684439066) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 130855037943876) (lf 1409392645)) (node (lf 3422871587) (lf 1035937874518523976) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421873) (lf 1008906378800791606) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818512) (lf 882786895388639240) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1302667) (lf 3440993) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 1144037459983581280) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 5903651734897633214476) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14295670933) (lf 85767678558219) (lf 14295670933) (lf 14295670933)) (node (lf 3557187603) (lf 1008892085149630492) (lf 3557187603) (lf 3557187603)) (node (lf 14027448519) (lf 15435874390) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 8117288054694580748428) (lf 864791193073483830) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221098) (lf 7084369478396991160372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2040033) (lf 1103478676466827296) (lf 2040033) (lf 2040033)) (node (lf 3293443) (lf 114359947362336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3522875) (lf 7674728344649111994430) (lf 319495)) (node (lf 55528894341157) (lf 116554944118795) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570601027) (lf 864793389747929146) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005126304) (lf 936836688792256520) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 16644137080) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399367) (lf 1117002666804428872) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 7305631306099873546252) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805764245) (lf 819749693805658123) (lf 10805764245) (lf 10805764245)) (node (lf 169328347856916) (lf 7084369473998944649260) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027448521) (lf 1035951066443448416) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 7453205264187376533526) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572614550798358) (lf 1116992771199516683) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 9371900851529957670964) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 93469494558756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1269899) (lf 3260743) (lf 8560226109981379395658) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 6711590923) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692867) (lf 1116994970223034426) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778806309) (lf 15972810760) (lf 6778806309) (lf 6778806309))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 8486313007608072929308) (lf 7449468967) (lf 7449468967)) (node (lf 1794251) (lf 981901273039814740) (lf 1794251) (lf 1794251)) (node (lf 1648386740299874350) (lf 104463000387596) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 120409073885339) (lf 11543085067) (lf 120409073885339) (lf 120409073885339)) (node (lf 65425170161687) (lf 105564659515436) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698586323) (lf 139654620758136) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 8191246163922941165590) (lf 1810621) (lf 1810621))) (node (node (lf 35736342732817) (lf 12483354682) (lf 35736342732817) (lf 35736342732817)) (node (lf 96111964126363120197550110) (lf 136351522422836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810589) (lf 16443228222) (lf 1810589) (lf 1810589)) (node (lf 3293463) (lf 122056931524646) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 108863060230186) (lf 548869)) (node (lf 10625756950164884652048) (lf 1144016568994218042) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405471) (lf 8264979114614571089974) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034719) (lf 16443490398) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15503646887) (lf 136347495612427) (lf 15503646887) (lf 15503646887)) (node (lf 13490495683) (lf 123157785346106) (lf 13490495683) (lf 13490495683)) (node (lf 6778560549) (lf 1044939574134423560) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 100066027552796) (lf 16040468655) (lf 16040468655)) (node (lf 14832771275) (lf 8265123246295321624660) (lf 14832771275) (lf 14832771275)) (node (lf 16040911023) (lf 122055186694156) (lf 16040911023) (lf 16040911023))) (node (node (lf 6862900449933387776138) (lf 819754097288069172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11437512784544503480342) (lf 8265096202707324796972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 981901281160872082) (lf 2007048) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563640382) (lf 7453205266386399789082) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3227943) (lf 108864402407486) (lf 1335435)) (node (lf 123708011454621) (lf 1116998269764829248) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751548574) (lf 9371846809433940754486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862815) (lf 1103509466014089296) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 253963) (lf 3424599) (lf 253963) (lf 253963)) (node (lf 10994520702000933650442) (lf 1144034161448697946) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98531217821735768159698950) (lf 116561118134336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 7010429357724455305228) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10537312403) (lf 810733698323546123) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 954848888681562140) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 1008926169741606998) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 87970862596116) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638235) (lf 98965375451188) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629402) (lf 123156845821996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65426780905495) (lf 1103489670777962516) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 90170691190816) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 130855172161606) (lf 4630814725)) (node (lf 15235063971) (lf 1117002667811340360) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 1116992771199893558) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212113) (lf 891795194289242120) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695879) (lf 3457381) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 1138788) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 126456722931776) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7010456379322219577356) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 85768618082315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1116978477548732444) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 1144050653250650198) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 8191210134026410508308) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 981884783385329718) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 837768493448773684) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 1103509462792863776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7453340377673756033056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188959098322862084) (lf 3375425) (lf 8191291221909447508030) (lf 1188959098322862084)) (node (lf 99517413499043) (lf 14228217940) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 109963645616186) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 999890383049900040) (lf 6913024067) (lf 6913024067))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 6862963500321660567580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012101) (lf 9150566955237920948296) (lf 15638012101) (lf 15638012101)) (node (lf 15973761226) (lf 6272631652368769122316) (lf 15973761226) (lf 15973761226))) (node (node (lf 1269787) (lf 954857688062918700) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 9371765739143089799212) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 9371981940512506298464) (lf 15101206673) (lf 15101206673)) (node (lf 25233924214) (lf 8560036930209727168534) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671579287) (lf 900822184887795723) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 1144013269855027252) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 1103489672254357546) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 108862657576996) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3440925) (lf 127554758180906) (lf 548899)) (node (lf 10625756967207516209168) (lf 954868683179196480) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200686117047) (lf 9150422830154240180278) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701903) (lf 1103509464806129726) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 95118293082253) (lf 3342667) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637157) (lf 1008926169741606923) (lf 11879637157) (lf 11879637157)) (node (lf 14295801989) (lf 1116994970223149114) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 999906875724562440) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 98965106622475) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8486340029205837201436) (lf 12819226791) (lf 12819226791)) (node (lf 14832722061) (lf 1008922871475208276) (lf 14832722061) (lf 14832722061)) (node (lf 140203773452463) (lf 7453340366678639755276) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 864790093561856052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 134705073340424) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358887615) (lf 7453250302382673575962) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3162411) (lf 127556100358206) (lf 1597603)) (node (lf 123708011454609) (lf 109960223178824) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 9371900852629469298742) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 666609712007053320) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 647215) (lf 3440987) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 15033171975) (lf 11611234467) (lf 11611234467)) (node (lf 127007486173379) (lf 105559827857472) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608413863) (lf 6124994649384040972300) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108525670547) (lf 864776894657298443) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 9150539909450900865052) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1144034160575987798) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 103914386186381) (lf 12080734260) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 1144008871808630828) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104422856248573974) (lf 16442900502) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248821441) (lf 93469226123296) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 122059750096976) (lf 11074183301)) (node (lf 12013887651) (lf 116554004594699) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231151776) (lf 9371981917422762115126) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345490641) (lf 882790193923571720) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7600842271574581133446) (lf 3457383) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 15436144742) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 9372062987713613070400) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 8191048000041778364428) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632915856606773254) (lf 10470121500) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 136349911810076) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 14630551642) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 84672461881366) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 1008906378532012043) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 1558295504352788506) (lf 1103489671851704356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 8781505950983259668512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989885118226438) (lf 3522881) (lf 7674755369545411149892) (lf 1188989885118226438)) (node (lf 810742502000967812) (lf 1144030862041055243) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 116560715481146) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 12751192072) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 774704904525938716) (lf 3288719399) (lf 3288719399)) (node (lf 1486230763019452426) (lf 1035937872303915080) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 130857051963562) (lf 8781388846397831544844) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85232590831888008332066826) (lf 94567328825388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098977826827436180) (lf 8264979109117012951084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839167571) (lf 15435874404) (lf 5839167571) (lf 5839167571)) (node (lf 17249018089) (lf 108861718052886) (lf 17249018089) (lf 17249018089))) (node (node (lf 14966579351) (lf 102260353220619) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 9371927873127721943092) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810651) (lf 1103486374122078256) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 93469628776486) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 107763951239216) (lf 1204357)) (node (lf 12953329823) (lf 981890280943468608) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 864791190724673590) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 1103509465208782916) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10537246853) (lf 3375445) (lf 10537246853) (lf 10537246853)) (node (lf 11812520100) (lf 1035947770123173978) (lf 11812520100) (lf 11812520100)) (node (lf 56629748359235) (lf 136351925076026) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365607) (lf 1044943972181000200) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 46731190509587) (lf 116557292929035) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622125) (lf 864776897073512476) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832672909) (lf 14227898452) (lf 14832672909) (lf 14832672909)) (node (lf 974899) (lf 8191246158425383026700) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 954862086109429812) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220161174) (lf 11543429164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804037) (lf 16442818572) (lf 14832804037) (lf 14832804037)) (node (lf 140204310257855) (lf 111061009776666) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 114362363281476) (lf 1409359877)) (node (lf 2885984291) (lf 1008916274136809483) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 1116992771199778870) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144036915530023070) (lf 693635708220506120) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 1117015860944044043) (lf 12550758563) (lf 12550758563)) (node (lf 1035941177416278150) (lf 1008911876358930496) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805726941351) (lf 7453160222693544607756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14295474325) (lf 954848888546885643) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 1116978477548617756) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 126450683117654) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 96766955749396) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682637) (lf 1144013269854748683) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 139649520484396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745097) (lf 1103503964831989786) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 107762877497376) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3391803) (lf 130856782774366) (lf 1105927)) (node (lf 29140078338083) (lf 1008922874092453972) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 10737680392) (lf 17248821457) (lf 17248821457))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1144040758250029158) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 981894675970048072) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 87970325725196) (lf 16712016103) (lf 16712016103))) (node (node (lf 12282159251) (lf 1144000075715018763) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 8043591158634331406380) (lf 1482805) (lf 1482805)) (node (lf 1513254010252492816) (lf 136354072559706) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130743) (lf 87970996813846) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 954862083760619572) (lf 12685058205) (lf 12685058205)) (node (lf 121510733373595) (lf 1103503965503078436) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 8560226086891635212320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 352267) (lf 3162439) (lf 8560289157077627813956) (lf 352267)) (node (lf 10846928735012479320070) (lf 123151745466379) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 1008908577555529786) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 13959299080) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 9371720694350722990108) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 136352864600136) (lf 1695947) (lf 1695947)) (node (lf 69826438291535) (lf 7453250294686092181516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120407194837147) (lf 1008900883859898412) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 9371783753541599313964) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839151123) (lf 136354877866086) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 127553416003606) (lf 2105533) (lf 2105533))) (node (node (lf 35736342749213) (lf 102261292744711) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823216705567) (lf 12080414772) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304989) (lf 1103503966308384816) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 108862791794726) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 122057602613296) (lf 1204359)) (node (lf 12953329821) (lf 105559827677191) (lf 12953329821) (lf 12953329821)) (node (lf 140200551833775) (lf 900819986804178998) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195727) (lf 1103509465343000646) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 139275) (lf 3490133) (lf 139275) (lf 139275)) (node (lf 15570698406) (lf 1117012563415990362) (lf 15570698406) (lf 15570698406)) (node (lf 56630687948871) (lf 109964048269376) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1044949469739221000) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801122309) (lf 136348502523915) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369121227842879504) (lf 9371810766343270563868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 120960239353996) (lf 9371981933915436531796) (lf 120960239353996) (lf 120960239353996)) (node (lf 1666396739890462770) (lf 84672327663636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279038238836817932) (lf 981883683873701940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 981879283478380588) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 1103496267310956556) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061708849987774) (lf 8191210137324945391642) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 111063962566726) (lf 2483134469)) (node (lf 6644097059) (lf 13422362631) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421857) (lf 123157516910646) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818464) (lf 891794094777597960) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1433739) (lf 3490145) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 126452897726564) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 9371954901322555981888) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 6051225687487578062860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339626117) (lf 981870489734168604) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 123155772080156) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 1117019159478976598) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 111060607123476) (lf 8523817079) (lf 8523817079))) (node (node (lf 8117414157133615939732) (lf 900819990092513334) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844221082) (lf 819754094939258932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040009) (lf 16442982432) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 122056528871456) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 3244351) (lf 8560172060188781084734) (lf 581639)) (node (lf 55528894275589) (lf 1035944471588290644) (lf 55528894275589) (lf 55528894275589)) (node (lf 6644342851) (lf 8486367067296275890234) (lf 6644342851) (lf 6644342851)) (node (lf 1859683) (lf 11006148616) (lf 1859683) (lf 1859683))) (node (node (lf 5435957257) (lf 3359091) (lf 5435957257) (lf 5435957257)) (node (lf 103915460010125) (lf 17046683659) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1144024264971305032) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040878283) (lf 7453205258689818394636) (lf 16040878283) (lf 16040878283))) (node (node (lf 1237141) (lf 819749699509993516) (lf 1237141) (lf 1237141)) (node (lf 1387137825643986964) (lf 819749695953223724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206735) (lf 15033204832) (lf 15101206735) (lf 15101206735)) (node (lf 1144050661371723958) (lf 7674566193072293806102) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10805829787) (lf 1144014369970962486) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 981883680853770292) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 1103496269055787046) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7453250307880231714852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1400971) (lf 3293511) (lf 8560289163674697580624) (lf 1400971)) (node (lf 12282290339) (lf 126452897726550) (lf 12282290339) (lf 12282290339)) (node (lf 55531042054213) (lf 8265123232001670463546) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 882809985133166600) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 98966515908636) (lf 7449600047) (lf 7449600047)) (node (lf 13893198019) (lf 1008922871206690900) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 107761535320076) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 102815008776339) (lf 11543863340) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 9150449846254446313516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 134699569741832) (lf 14295916739) (lf 14295916739)) (node (lf 140753864720572) (lf 87971265249306) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 53328528777233) (lf 12482723851) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251527134608588390430) (lf 139650057355316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 16443277380) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 127554489745446) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p42683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac058522d8f061002915c05902a148a63e88892a44f1f840585225a2e609e2470c8ff11c21c7a911c4dd0ad5487e02c921e907b1f4441e522181b601be02c806ea43f00e4033521d81b60bbc8bf521b80b2464a035c05900d548662188320a35718ec2ad517f80b21ff445a882b04ee002c002917e8ffb01643ea87fd235546768ce827a87ff1e0c1ff5217a34220128c3c0110162461c3db521583da0e52909c0cd0ad5484612182e4910321944404b43968602c2907c7e30161483601b805901b6064c03487ef0241482e8f7843aa4134724102520780b2034c0428069240b1f443ee520381fa053a900c5730c02172a8ffc6011ac547f60f491fb860a10a28fcc3e5086547de0ec81d722a60e9c8fac90510af23fc42b51f391ae20d28f8c89510ca1f7a8dcc07b01d20b6c8dc51ef91e221aa3dfc7bf11291ef645a87bca2db02c48b680688f8f1f1c44f51eda1de18fa8f5c73f0ec947a648288ad91fe22b2478c8f311e11fa63f480b0a3cf22a44608908913323fc44c51e586720d72433c43310ab219c42a51e3851e0e528f0d14f06b5477e3a4860b0f11477619c835aa3b707a4216406b899a00ec03551d9909621c447c908ea3af212c43888f90ecd47568cb8454a3a70cfc1f983a6a32f039c8cb4901920624048a947ef8fde23f43e751d1874e215448188ed0ec9473e2a080cea39b1534319516b816e02f48b551c78672471a8e5c2a50162461c418482f91f620ba413c8eb104d472640d87d191d61f428dec05d2379471e1ad911d074d47164818854a387032c21651c186b646fe8a78764907720c441d831ea37b00dc03351bb867245468a887648fb723f43ed516fa2de0c7a8dcc04b013946be03b805d047646bc15291b7904a23f4418519da33a209a8dac22708a946ce02e91aea33307240ca80b1010e2d0e3f088fb0fb12bc606b82c7063d208e5788afd04ba2d0a3e1c8810f7f02c43e187ea8f6b208c41587b50f7e1f3443f91988fcb1f940585199a33201aa43dc8eb10f546c641588b510fd46be11d8278a35b03f48cd51ab80ce000c0a751a9810a0c6c8d3c7db107723f441d51a58102468e29d80cea337466c05851a191d61fe28cfc7f9233b23ac3f2519b8fce43640a7483f8f7e20fa8ccc0070945465e03d81b322d51fd647d87f4a32b016c01c80db2327019c8c8c0b122db45b43e6518f91ae201a8c6c877102d45ee8bd8822a31707440a7518991f6208a401c8fd100521de47d8876a30f23f43f15185888210a28c1c80711ae222a8c0c817040d062e03e818a8ff71fec46b8828a2ff053c033917d8fea45ee47d87cca2f323f43f751778f7e20aa8bac0e3040945ce41580b10f7e1fa20c7c07d031d45c611d8276831f04240c7516f816220e48b6c8fb0fc145ae024809ca2d302dc05c842ca2cf425c3b1509b80fa063a213c73f2135109621380c90849214e06584288f931f24429511da23a21528b2c24b049a1cd287cc3d30bfa43e28b1c58d22c3227c3b387c78f8e23da8afc7cb225d457639f91530f971f2c480515b874e1c742e551598122148a8abc16b0335455644f83390f8e21241ae51538e7e1e22885d10b10a945461ae914f91de211647f8844a29b23bc3b351458e7645123e2c8f10f8a21ac21948a391461f2e3e588ed0ecd452e18a8432a29315bc2c651478e9a126c2d4514586860db28a1c0cd0c69450608a835ca27f1c741ae513d8e7e1d9a89dd0d1006144e6100863e90cf1f2c43351378c7e15bc45e913591361632899c86d0f8e22fc31f51318ae2172a897c74b0f1144b61e68135225144ae21a838310ce2136481884ca2531cdc1a2836ca24f18f4892c89911fe22ea891c201086944862b985ca908f211c21a87c510d5447e480911d9206210a88dc33706b9446639c8345027a0db288bc5ef0efd238e471871ea22b203c44dc8f3113522ae45589031015444e3a9879ca22322c4460885aa21f225c886c9031155442e48188eca21305ac57751078f8a21441c151058b961c7c45788f311c5440e2d49101912e43fe48188a2a1fb23cc42350fb8bfa024411281c0a1f3088c04881c0a14b1c8c85250f787a61dfa87ac30b057143ce2f784fd0a3143c631e90ef91e223cc45e50ed8f4a1dc2875c74b07d60e02874c56f0b15439e12282430785439612182d50571438e20483bea1c31cec1e7836aa1bf0f2c1e150dd8f52436e1e8877e8963019425850d991ae1fea86bc6a50d5a1cd286ac3c9068a0daa869c0c1018e00c2868c245048e1cd2867c0650a8612c2866cbb50796325a865c54d019d43260838586a18f17d428f50c58a7e430e0f2862ea183149c2ac50bf805a11ac236814706ce1cd285ec5f50a4542ee05a80c3046142e632890b78a7e15aa85ac0c9046142ce22390b181da0cca133c12904ce00c2857c7530eb21b72327c3070e21191e32786470efd18c629e806509ae119c259462d8c62032c31650ad8e4a42ae2fe90a987b21dfa853c725214b0f4c851c5fd0efd428612482b8918b23fc462509f8bea1dfa84ec7330e560a1c1cc45698e661cac0f381e9072d15862b08569019d426e3b290998f0e425e476909592062402849c7430ecd42460888188a11f1d143b3508d8afe1604018508b8ece422638b835aa10f0cfc1ef83a4a10b0924184828ca1071804840c5730b91) (q (ReplayFast.packedGroup 6 0x10c43f4886107f94bb62fb81c4a5d700ec26092e989464b9e91a8068a5cb01f43128621019e007c0c452e383ce04240c352918bb64242042c0852522081a970c10f068a061a96fc431039a019a96ec1d706f6053a96dc187031604442f052d9857a08dc41d52d78f9a01a20dac1b50efd4b562a58478a5a700e403452a9806a4aa2418c67310614b460168105020e12e4358c6b10d6a1cd2967c5fb0efd4b361828332a5971d6c3cd447388e611c439a52c987ae0daa963c5f50a3119461bd86510ff609da962d1a904f1111e22484470efd4b0e26e84b6a583235445785c8a57f17f40df52bd8ae2172295dc601040d45ee8bd8276a5730d0c1b552b78a9212e295ac19504094ace29588c0a56301840f680cea55f00d426592ad80d24aae9028086a553065404352a7860e0cca94fc42908560f3494f52a58fb2021a929c06124a549ee069927aa54317e43bf42a787420bdc400882f2542002c15352a381d20b6c19952a18742074c0b6529f86960f0a94ec407019d432e18281f1249d20860f890ca84c308dc152882104c14a6e38892998cd61bb294bc45909410406080815aa37b07b403091bca52b081c949c08725231f6c40c528fa3ee1242946c035032a019a940c54d25014a2e1c8838b0e69432e18990caa5131fc43ee52878cd61b02934c57124d14a168e48206a507152425852818f32499a93fc339074949f68ee911d074949ee01a9244a4f314f4258527786b6211493ac869086549ce0a89271a1b21eea937c85b11621722936c2df0efd49ae09181510fea1fb28c0c8c1230149a642e871ea4cf0c4c388521782a2485c0b75243a486108a932c6ed0ce609ba931c39f02d94986868826ea4bf1f44034525d8a96496e23384b2a4b3196c3bf52578f82210a921c3130f3548ee066842290770bb441d82a4a473119c26d8490a46f012c07382df036a0272915c799062610aa913c5a9244b22a4469521d810a48668d587dca41b1f4403752078392064c01b8066a407119c24851f788da11ac39a51b183aa23028bed24522fa462a3c7c3130f1e10aa8d7c84d108546ae3e8924490432084419519d917e18f21cdc0d7007e0b1c8ce439387261cb41cd51a9a362128a058c1d90161467603991a8968701cc5a1519980ba48928cac05d233942fe06a91989207014485f47c38a5e1f0a47fc1d123ed1ed602f87b491fb072c8ca42678272099a3f1c2f70fc523ee06f923a91e714ac8d548eb85e24862474c0792485239e07c920c91cb01cc90348e38396495a46fc1cb245523760e5921c91b714a491b48d980e648e246bc2f5235d01b602c806c80d30164034416d80ea05b213bc05d04ed02260398088854b01dc152416f80ea05ba0b8c07502e1128e02f84a2810b01cc04244ef80f213ba250c05f0941129e02f84a6894b017c252427b80ba09ea0a8c05b02a1054e02d8152829f016c0a744f180f213c2043c073010d0a9e03b82a689e701e427948d591e6238a453c8f3114d21464798850901b23fc40647b991d61ee2410c8eb10411fc647587f0918323ec91347b391f61eca442c8fb11a921c647d888490df21c4437485d90e22172425c8711095204e438881283bb23040ee48bf918222fa458c8c1116122a646088a8913f230444f481191822042467c8dd119d220e46e8882918f237446347c192061f02466c9031199219643288da91a3219446848b790ca22da44ac865112922d645a88d8903b235c40e47b791fa1eda43ac8fd10e91c7e474871e91a7239c38f481591ca1c7a3e0c8df0e3d1bce46986f283bb20540ee40118f8200423ddc7bb00211ee63dc80108f6f1edc00847b38f660042033c0db00b2019a8b8c05d22e1462e07e805b231543160e490c4a2530f2489451198792446287ac07f21e943b639b90eca1cb01fc87250b981de42e21b7c73b06dd0dc639d8370851b018c14642b980fe0ae2850c07f214112ce03284b282b701840ad409d80f602722cec7390b390db639d836c86e71cec1b9436b8e760daa3b8c7370ee1424603e9090831301f40c4418780fa061a0c6c07d031912d603284b4896f019425b50d58e764352867c46f219d42160319084a3e71e9c3bf51bd8626473a8b9c81b0409019e9048066a18b01d407c819302d920c63388030837b03748de41bb837a1df40dd47f985e20384218831a8fc701dc0e983a122e605b2328c1d300ba0dec90146138ca24312058c833106223ac47e87f90fc602c40a844b980ca12e2058c613016145ce1538807a3e6201a430c8b510c1114e3ba877d0899112e22987770895223e432888e900323ec400427da2e609f2415c07301ae0b1c01f80848f7b00443de882aa4af03dc0a7525580fa07ac927525383c2033a928c157022509e602e82788fcf1f9c058524f81e2493629f80ce96872d0c0444b0b96020fac585524b8652033a3f9c8d70fe5492606780e901da071291ac8770f991f0e02c80790f8648d2923c003248b0164033524388c213ca8ced19d016145c617a9170910f23f4443524180fe0c04067522f80b248ba8cfc0b1233e0542917d22f094148fe1c7842ca46703a491e47e181621f8447d9232a47b018c18180cea477132c2aa517f86f645fa91cc035011148d6293805908c248d291bc059246b131425152339122155a918c6590ad548be00380688fd7) (ReplayFast.packedGroup 6 0x20403f87290dd925164af8adc8a37257c28d8adc92470b1c77a451b8f5a146c1e987372145146e4a789591246146c06080bd00fa29d4317894492b3020403e85ff12b217bc2f249599246256404085b900f600a400a94430922274ea22851c939717f41e989738f5a1cdc3bf49598ea629d453c86051519248e49180c1017e02f400e807d043e4c0249cc1c92519248e4e980c1017e02f403e851b0c5e248c3a9842d12723e6c81683f3139605ac4ac493992722a443058aa69273180430a8abc924716e406080bd0a3618bc03e89231272295ca208a54928b05ac7cd492393a6146c49194430f5a1dc406080bd0c5e0cfc040807b0ade25cca238945152205ac30a8abd0f3e0f74a2283a70a3a216423d9356a88f180454e5445818202cc2b5497380f63c1c03f900d057e0b0c80f82951fd5248e06080bd0c5e01f44bb892312e651060b586011f35146e3d694410ee217bc040807b280613a4273851aa8070304059808100f6500aa21c7ad0db61dc2a20c0c1017a020403e872b0ea618d42f4543fa4e2238aa1ec22d08a950ce040807b00520054a19543b91a6227c2c54aab8de22aaaa1cc58d113e234aa07c7a90efd50262fe851e92df23bc847495fa81e257a4b5c6f50f0d257e4af896f12d60cfc3a294089e3f3c9c78f81951d4950ae2f5942aa813020403f876711de5024040807d0ada15c497e897292df25bc4af543791de21148f2496f8bf201ec03e896f12460f4c09b81c292df50944b9816b211e23bc45685b512ee48044b75435810201f42b685710bce25caa19c5210a3e158c2485431a3ae0d72a14c3d300f601f4a1451d9a3b20d72a17c6ff116a1fa2760c3f3084d3aae7558ec106f63b1aa16c8ef108a4772a15c08100fa18842f254298bee089c0e054278ae21632a12c08100fa17b4a0c54239092227c8a454218b1a507e1ae941d90962282a0dc07b00fe0b92a0cc57d0bcd505e03d807f05cd5056381879aa8271ea43cf46a38d461cd2790c3d51e4150461e8807b00fe5032a07c6f1158d272e55383f313954bd629792f493a7274c4af540d86560b92790c26905cd3a9e7538f20a80f01fc04080c1017e4fda794c745280d3a9e7538f29032e3b62a05c857109d5026470865f0dd9441e88389069e433c847c05405a80a0e0aa03c3830ece50163e488f8a6ab1cec9aa49d38de2274aa01c56b0a3d500630285caa7ff00d4034920511b14ff610f844ea7f701ec03e85f7044207029fcc6f50dd54fde94d86eaa7eb2354483538387a24e0a9f9c77d08a93c8679081991d8d3a9e0c981951d4d1c6638987190b514fc612782510e694fbe30093ed915a22ec31f53eb8c9a18d29f4c05d046a1eca252c69b09494f9e03c853111814f9617d81db0fc94f8e09c8372a7c307a41dc8186a7bf03b49eec1e3019d4f6e07693d983ca033a9ebc54b096d0b3e18082cf27ab090c15c53d39f72406481381e3060a110421143a387462382845c43510d221ac42288f121154f463678cf4a79f1b343648cf0a79b1bc45da4901920223b29e5c053251d4f269db80cf00fa0f0a9e3d32d211d4f1697384a0a78747a42e54011911e00421c3c529098a4b9c252437f86fe1c5c1c353c1806a021a9dfc5c709e520de4328836a77b1ae414653bb8f561dfa0b6c1d101fa05b29dcd2290aad4ede03f830b019d4ed6087909aa7671edc3e753b1806e49128cfc05b233d4ebe0298030a75b1e9c3cd53ab8cda1d7439a53a9865e0f4404982e4a74f14dc34784a2a74b079c084815aa747152425b53718a864dc29d0c34307ae0db29cfc1e907720c2c211539d877243d29cdd0fd10d54e66201834b0779457e1f9915ea72f17f404d81c4a72b0c1421653938a9a193a9c8c3dd26154e3e0fa863ea70f15bc9c3538d8c16477c9c5c63f271322fc4845387a3be16349c2c89b120d4e0e1958454a70304d41b6537f84d20daa9bec13d06d94dee2f9877ea6f3040c0c35377901a22ea9bac30b08554dce2a68710a6e311bc259536f81360ba29b6c33710960d6a9b5c6050c7d4da61a283c2a6cf18542e853658ade4d8e44c858aa6c315f42ce535f87ca0ea29aec5ef013605f40e1535b8c1618fa9acc33707d60e0a9abc89b0b154d561e7877ea6a70d0c1b7535190b243f48f2534f8562437a9a6c5ff0bc54d2e113844ea6930f741df53358bde4cd29a1c5f126854d1e44c860b268b22ec31e534382fa178a9a0c6050b994cfe23d90f2a26b01d403c93070ae244d4457533d861610a299dc1410b394ce62a7863ca66f16342c5811508f6071429181f50a9e190a99ac4fd0bc14cce2be85e0a6630f2c3bf532f8e861d9c996d1ef08694cae1128215019d4ca6478908ea64f050c1b8532590224c8e08e819ea64313f498fc7230dcd4c768e2880aa6370ac4374531985620ef298bc33907554c56195844ca6271e5c1df531180ea01cc987c20103394c369009309115d4c2e0fa844ea61323c43b353078ae2173a8edc30b0772476a982c0790a662302981c07b01ce033a980c5fd21f20f4c067807b03814bfe3be8518a5fb17bc2f352fb88ce136425852f98d3e205646788149eab3d5497bc1d125ed3d567aa8f5103b23e7a7aac1d703a6076c7aa52f783aa074c7bd52f588c2131c974524d83ca03bc92652f3807603742668068a5e319ac37352ef85e2))) (q (ReplayFast.packedGroup 6 0x39da85fc075217d45fe17d917e8d8721141b046bf8d861ca435f54cd806a464aa45d4750976031c05a948b0ad63d02a45c4bb146a17042cd8065097651d4a4594cba08253262609036a98f12eca4554c38046004c24854c183720272a3ac4bb00ca008c009949d1ce652d4a3a8f3d297b166c248547580ca527473994b5208601847b780631fee15442a984bb146a030c08a803701ee52f43e687cf0faa1fd43ed9179107e4b7481394c11e02530c0b294750322048ca62c5890b81530e03080651ede04540318ff7016a015c009901905de0c7c15d809d0a1a40fc03c88c103a205940d28f94a983019473980370186008404388d9032206640cb82bb1f723e549ce9475297f401c15f9018a97b01949d88e72a433486404354bb8bba147a944c19925113e1627e851e9d973b2c7c281971db93b2e0cc81931d9552e63b494b78f8e43a2a59c73f0f0952be27e86e6a94f026c291549d946a130c25e8ad90ed223bc44c949d14c643a454054a580c20592a4ed49d2949521e11a948692f72b0c378897aa94b130c2628e7aa86f47b43b44e4b87ca454a71cc3cd085138de8d08152930326044d8825d159138ce422835a9c6350dc3b44e2f9c6238e471781951c6d38c67188e33032e392a718c199032638c2a4ec4c5097a39c42cd86c7146a2b643b488f7117e5236030938f02c94a26043928902453d2603980791c6a143473a4a35a91a28d42dc84bb00ca008c0098f491ce61244a5a4f498976008c00984c5097a3d229d9d4b51ce54ba63309224946b28d436d8a40a2034ecc034507b80ca39cc2618e7a9ef3003c00292e8946b523451a907b018e030c8768634946b28d406380c5018643b4a52842b0b7e29247bc8a0b07d618d481650ed8ea643b271fc1f502c938f61e6949c946b16e43d6948d146a1dc43aa94a920f638f471f94a69ef316fc4df4e3f80c652cc7fe4e3d8b7e28f2548c8750f9d28d636b86db148228d408a8e3e946b1b6c548948d0046004c51a84911c7938fe5318acf150215bc8a39101229128d65488061146a28b40b28a2f03ea44da548c6d70eda38fc01b94b700c2059410f85bf291a037c03280571522410c7ba84c501ee24545168069145e24c451e87cd093a04743d9899304e652bc4df4a9181be1eb406380c300ca008c009863529121244a5a8a3d1ef252e43cc8a909ef328b4498811d13260f3c1b9829508992a4601b806500c2015c8238f79152240f407b891500d226fc22c87cd04e61ecaa5cc02300261244a4480df00ca018402b852d0d360bf47b790330996245451789bf029a1f82a5bc06102ca087c2df8037291a037c06380c300ca018c02b8f631fee3ff429484c50c6a24545168069145e24c4a4487d10ade169c08e89bf132605341e7836d22521f9419a873113ca0fc47f983810f32213c362900111c21a5451e4e3f8db61eb439b80c70186018471f8a2d02ca087c498811d13260f3c73c91170c5d38fe01180131c7e3d262488e709c7f523403284bd1ce538f60328e3d098a132c7a44e3d80ca38fc25e8e3ca96b13142659032a9671a4c82a54b18eae29d283dc065296241ec2678e94a96313142618ea0a95f1d5ca485277866e49da975c45925d552b692b835a907b20f418f54ab87ba0e72a54c0c7018652a2801c3eb200552a63a98634a94f0194821519d8f12467448454a5818a030c031806107261d5c1cc8a75069610a2a51c3eb225e5286219949f90de242a9cbc3d9272d52762f8817d037d524e9f4949311811fbe09187ef2489428e1eb90a2a93710241e38450a933018c0308419292f0d2c1ce51278ade449c2c554958b5644042c5549180c601841a18398a91b16fc2dc94912919524e1f38380a923031c061862f016a008c009856b092243ca912c74d244a451aa47d0ff11715236827948b818e02d42b5548980c601842078392a45f1f4c43e84c5245d521e17791988f6b1ed413c512b83a2074c89554858e5e1ccc129548387960efaa40c5f1038951fe11a947d85fa09e2a3dc55524bf497c44954798a9612caa3bc7050cd61aea91fc30f247d51d607684410c9a08c2a39c75b0f3951c617980d70fc951be2ed909a911b13bc37d88b5111951b604e946b879a428a0b8c5c702e148b60ed82ff245951a602d81d90fd1519e07381a5013911de23b8734a8cb02d4059846900a200c2a31c10d02b551860d49378a8bf074407e8193242d51769968768a8b706ac9bc5459913621aaa2bc22f0ace1972a29c3d903824bb4a0ac103213549be3d387410e861cf469e926f1a561884a0a526f8e821d0c69e8745186a514c1ee841918f6515c2ff87990cd61c5c38a926ea8af1e9c39e9414a8ab4caca20526fa5e21ba427682a324de0e92a27d44f10b5514e3a1873d0e8234f43d387030f3951460b383a6a7330f1c9cc46779086212c3e088f90cee1d8a882c33f02d64412a27c8b10b955136455819ca8970f1c3bf54498eb21e6aa23c7410ec551163d790daa8431c5438b9420a88317dc32e54138eb6103ca09535789fa148294cc6050b914a361ec809b05c92af61f58434954f020403f9298952340f473e84c1208d2a367308ff509823fda53cc75514eb1eb43b84a578a3601ec03f832b04d20b8a52ac26906e5257e8078f09057e408228dc51b1401251687f85aa8a37146c2de894492b3) (q (ReplayFast.packedGroup 6 0x16727a4c5710b152ad644c88bb0c852ab62b893628f971f2c3c24a1b807a4a224e6c82504f11fbe3e287688cab170c317461d8bba06222cbc1cb01c2467a21cd4d50ad5069e2e184f2824b049430e8061034e391407b84391cee12f4294907b1ce219540ec85a5139a39b42cb81a7097618740308e4501ee10e473b81250a5212f4738865503b216944e68e6d0fde1fdc8bc94fb2986018472280f700c6398406180b50b12048c0c885b5046211041c98e6f06f6270a4e6c0611c8a018c73082ef01ca3d248cf4655a9f6069c09284391cee130c0318e6100ca018473c864d293a28d455a8655139a0e4c1ee890115721e643cb8e7d07321a6c39886c51559195651a8ab51cf2018472280631cc201941bd86551cdd1fbea7d81a7024a10e473b84c30c3a018472280f700c6398403292dd1cde0c8473c864d293a28d455a865592022ae43cc87971cfa1a6c556866b0d89165e02182951cbd069e0d380dd01a6049426284c10b2e407480b85131df5165e0d380db01a6049426084bb018e02d42cb856b0caa144ca7c46558cb23b5a2cbc065024a1314a6581a701a63c1428b80db29c6381406280b5088e0ccc04d82dd24b242ea0d3c61d006e069c922450b8a5e06f623084ee834f1f343fa87cf024a131430e806300c206f4a7d84391ee63fec07b92dd2056165c0d3864d0642413a0d3c61d024a131425d94e10fb600dc061801f0a16143478280870322065c85d8f99088a069a2cbc61d024a13140308f7301ee018c7fd87cf22f21f3401b84bb00ae412403c846127d2522c7f4900b298616242cb81230322530428f4439aa0a53ea190c1d90b4a05420dec7cd0fea049426284c10c3a018481b8f6d01ee06f432c94dd1f6e169446f41bd824a130426294c7206d049625d80c7016a0194a6d94fb024a52d40de4125a9b60194a7d84bb018e02d40929045099e06f69189040834f512c0c341258c3a0194a6d94fb006e12eca81904101be53fca6d861d00c201947b780f7097653eca81904101be0494326904303b214ac19083dd0cb6195470081f5016a004c3fa8801029e0dd40de93d3073e1dfc0d383cd07963e5404e816d032e3c020dec06500c63fdc02b8021062a0bbc3f74125a9b6019425d861d29f601847b795032082037c07b80631fee015c01081252086076429583210872406417781bd0f9a1fbe460807700e601d48038f011f2a0a5c16b939c8873536c30e806100ca3dbc07b84bb006e53eca81904101be049482181d90a560c8406180b5088208c40c894c30b121fba190c06100ca3dbc0318ff700ae0e4c81382fb06f624448cd412580ca12eca7d80611ede540c82086c700c63fdc2ff8a3528ea2ad4092832107ba0dec1c989cc8643019480c81f5204e110450d843923de1da2092d4db0c3a01840328f6f097600dca7d9503208217fca3a8a35156a037c07b80631fee07d418a82ef037a1f343e787d5052e1fd48bc883f04aa530c96e8589024a422c190550783b2053aa82c4bb2a07031c05a9230a0d741ac26584cd20f141ae83584cf20d945fe0eb917eaa0317bc28f48a38e86228c2d454fb8c3a0454a5252858396036c94254f58ade48928d5d1ab103553562fa94faa8b70664a2d54c1816a004c16b809ca91701dc11d87b6a8b70354043529582461fc440241a78186007c0d383af030d4a260cc9294916f00f406a92888c3b12ec06380b50c3a15aca2d94d500ca39cc73884bd1ced187630e945b29aa01947398e711cae12f432c8e768c3b53d431c945b29aa522c03281cf1b0e38ec7398e710a6a12f422c8e770ca6187445b8e3529f653040dc83d52a1122de3ef8057003e01cc06a80410fd60bec17a8e6f1cd2021c0c8819527c2393230ec0651ce6018472285a50a6a031c0628881116e129c30e868b0d361e043888e7ca9f7195c3bf4e8d89863a32a7ad45b00c63982a2dd4fb007653d4a4580c300ca5404a8186390ca6196432b950501b6073c79e8e010efe541ca84836921aa0f54a2d94c1250a3e540ca8f00aa13007c00985b5028d541e06d8191250954160328fb8aa07531ca80d4fb099653d40329040a50b4a1492254ff8f9a4912a7ec2c7011153ee03294d5206653d6260948b29aa53d40308f6ca9f319647db54f790f21efe44384ee8ab31efc2ac54f58b4a2a02a79c23504ed53c61e68188a9df22844258360a9ab12ec01180130922535425d80c7016a166ca6b92311e4d535e0308e3ea9ab0194a6b859b1c76535479e54ed8402190a923c53500ae07642d2891901ba0bbc460919f0f9a491aa75d11b1385466611d9198a3670bd48d94901920247aaa60c0b500265302a74c74529cb46fc88d54e18046004c39c8490a917522ca7094e50c9239e2a72d48b29c25394a7485b5097a535c73854e9a9c239daa73c17d06960efaa72d4e129b552663ad9498a9c3522ca7084c1099611ec03294e50c92410aa72c06529955386a4584bb00ca008c00994e10c9216d424894b5206d475e8eb91e4a9c73ef42628fb8a9c312ec2da94c32071537e942921ea9bb40dc3249038a917522c55854db80ca39caa6cc8ef108a446aa6bc4bb298553562628f40a9a716d4248423f847e08f43e054cf8ec61f04476548b8c72522a746c4bf1d19522ea4584bb018e02d42b594cea1471cec85154d192a2080451354cfa8ea) (ReplayFast.packedGroup 6 0x272b2ac16726cd577e30295deaca70fac8ef56518eba19bc39a564f809203a404e564d8c2a181469a564b8bf2025cb24c48f0a45591e19b9430ab030804ac056458c2a34c2b21c731077959068f68766ac7f0d2c20a83bcac7b014c027859ca693454c0b39348ac771cdc1a587570e692e162b98b848f8b1f143b25639a1e247aab1bc34b078949de1f59276ac2b0c54b0a56358ae258ce2b78d2ca2b317f48ac5631843e0712b17c47f0b1558b60298490ac570cdc470914cac0f0a1cb03562985460b9ab13c0e70139589639087230d75507ea0f8590ac47182c3c256218eae0e52466c8cd11d9495e330874f24ad587e19b874f0f81452e1ee914aab1b22fc454889f0e9215bc305958cac3b0d2cb0dc75d0731566e2b7959b2235580e3ae9602ac33177c39a561784ba47868f0908eac2b07d421d56138ea61e6a5c7cb8f2c230974b07c33706b554de2f883cd2a6d11de23a847692e70f1c4b9560d8e4a1dfab05c547019d58261e3834b08060efab03c75d2a5157fe08e95a0919714e48b748c99192232c425889f2bfe0d7ab02c6c9288d580e14386c0ab435084ad05601902621bc10083cb21be0ef40b383dd261e10dc041831505c957fe38e858eab1f0474a10958eabfb09541ad55fb8e5a438aafcc4190eb61e7a89fd13f0b1d44de3059136abef0d2c9d5552daa5a1e7aafac34b082e0ef2af9c3bd03d206228f0c33723c157c604c82e4abdf4c8c98e9534a26b047489a5115a22a4522af6c8452bd747941ae8337181155be1e8956e964705ac591558fab1e1d9aaf4c80d0341579e3678bd2abcb04ac92855e3819610aaaf0c63f21df43bc3b155df8c1634a2aeec20127d94cee2fc848f2675576e42c95d98e7e4c22aebc3d112e557561ef93c6aba71e94aac55d1824a2922ae7c125148d282e0928a0aab9b0fac9e355cb82d64c5aae4c21f272d571e18595c583d210a29a2c8ad2689570e0b39316ab83026c1ec95bfa66e1da2adec71d0b9d56ee2b280cea7771cdc9dd520ba4161d9aadcc74b07d61e1aadbc211019d56c620c95b0a66f17f447788f7113222fc99b55b58f4e5122ad9c7a90f3556c63ad87a2aa9b553493f511da23a49faad7c3e523d6442c93f55ada2224c1aad5d1e5229e47aaad4c7590d89569e19a8394a4af0cdc92b911aab4b0e5cad1c1e702120622ad0c7672b3f23bc422954b9132552aacec71d0b19566ea0e858ca21f420c8879148ab3303bc2b55597a3c21da2acac2010341564e20b8396ab231d5435d4cfd8c0a182c67e558f8d8623baac6c58b0b5212f431e55898ae25624983558ba5325626887858aab0f18144805585a73610eaac1c0e50fc1560621d91ef0ec955b62b7956caaff443445c557da1fa22baabdc7210efd458e2b79162aaf34c5c88e91dcaaef0f9463d5575914e16a2ab9c11d229155c623f90e8aadf0cac1744ab5823a080455a9148aadb04748b1c74322c555ae0298522aad315942468522a8b351648a454d9a9b2423a8ecc337023a4762ab3c201278d55965a7811d1a41558e0ef80ceaac343f488d555f8d26459aaaec857210d264e0928992a9df0474a774931824a24c2a77d4ef0b2128b60928a2c833708040cd555b8db21afaaacc7530f3d555e1008ccaaaab077c11855538a722d0aaa8c32d05d1553e1f991d32a9b47d43c3554ba27e1632aa4c8f1101d2f0e39f8745178551ee06f947a911b14cc44654538bee514a8afc74b22bd021606a8084aa2307bc0ad4a1b81aa286a917c0df245d51c60399470a7cb01749f2438781be0e1a972c1eb25c9194617d8650a5a3152c96847c381be1f0aa87c7432a2153f62a7950e807f00fca7e548b80ba522a746c4c71d1905c60ea8170a6af17bc9ab44a58a6e12929e8c6c927a1551e06c8086a7bf0c149ef53eb83ca4faa9b3c57326cd4d761e6935ca55f036495748f381c623ca475c0e111d5551629788e891cb00d447255398be254e2a7dc52729f5536e0f594daaa8707ac30e549d81d25272a2dc03d28b5529e2fe94a6a86717d4a19523f83da48fa9bec3cf26f94e061eb9380a77b0c449de554187d644ba915c1f12455238e02d88e291b3034c46c50e3878e438aa93c7a92a4d54961a29524a8df07aca37553f826a4e82948c1eb2521444e3d29112a1430c24850553d809609baa9dd53513f11ed634d87b4aa7305f42f2553782fa178c39983c2aa6b01d403b9316aa671534a98c30d019d54be2a492faaa5b1cb41de47c78f8e424aa95c227288154a61a58394aa4f103ca39552587920ef2a91c7310d8154863998398aa3f00dc96f551d868a0f241df4f79857a1fe23dacf790f69546e4498556aa3315340f887990c65545e3d3879eaa2b013c0a35513864a09baa88c56f0b5935ee3a687430e9235eaa87c4c520d533be67993cf19dd487601a921ca8df0444a37550d846a0bec13b550b8afa178aa84c1eb26f1541639a91f72a0719bc01851678e7e459c3c254ff88ce49e2a7dc45b09e553e63549478a43b034c90e54e18222177c84d54dd808e13243428482a59710a49658422a9b715142ee8632a99f19c427d86e6a997090414654c785620b82a61c21f29830f4c3d4844ea93b0b4ca3ec04d013951d603a80fd03a2461a9e9c66126c71b24a6752898d3651f292cc5fd0389422e43884eea0f70bbc8c950178bf2)))) (q (q (ReplayFast.packedGroup 6 0x13d42f0537b8f4e4deabe0c44d2f7f0c1c9ed57bd8826104406757bb8c421972b3ec3c72cf94e6e9cd975eaf73181489757b78dd2428436257b580f6020429057b380fa02042f348e98a62171c47457b182ae0e6200ec3cd00fa01fc05e80bf253e0072bd7c75d050e59a2bc3c0b7043a5e1abd6c1bb274a0592bd5c7310e520e5abd4c27f04a5200e40187ceae371cfcb8d57a78d6e1cd2bd2c3d3044e4bb2bd1c5710b1d5e860f88428af3f1d74360575bad025d6abcec57d0b02426abcdd33d03c607a40e057998bf604dcb3f575b8bf64234bad803099fb593467e8d4c98ab31546675797806205e4b434d7b80fa426c06180309a8335ec6a0579583c64dd2bc9c34327555e467f68f090586403abc7c2bd08655e3638b8788af170af493f578980fa01fc1e14fdd8eee0712491d00512463f72bc3d09b03815d9e0409766af0b0f5c09a821d03895e0e31994db2f0307c41df577f87be0e9abbec3eb07ca2d6abbdc3e5074d5de629f8634aeef1cacb34572b82f65caabbac6350bc95dce18083070dd15dc618082b8aedf0f7421355478082551abb6c34506d95dae0f4909aaed30d149c0576788d200c2431c0cd05711bf637e886510c55d9607b8150908f211c1ad56f9816e5be2bb1c85711c217141d3571b9af65c6abb0d6910bcd4d663a5935898ab326c1ef8c54aebf0f9421a54e3a9c6395ab19d6f52c6634328d7d60f235e4d62baec1770bc55d6e09783cd02f2044c0b081bea80b1cfca02913cae771d74ba68734983b5cec60e575987ca300ababd51102c95d5605c80b708515d4e26184cf1ce504b60968030aea30d1c1a48030ae9b0d34ba6574f80c60314b964b9b97562e8c3008b9aae9b0d3c01850998e7e426280fc73f0f9534b6188828c91bb3ff473c901f1eea23747df4c1d98c60fcc60e4cfd8c1634b262cccfd18b147d61f2878923ea0ea255cc62d0c6a05dc10881be95472ae4551860115115d2e0b98127042206eaba4c5730c2a451aba3c1c50386084484d57458bfe459aba1c09b28115d0609a8372ae7f1ccc1ca573d87ca0e9262cccff0c2a341a609cc5907e6304ab9dc3eb07ca303ab9cc5f102ee179ab9bc851120d041e08281070e6956de10e95b6ae6b078c21457338bfa1482b98d1dd07ca44724fac9f50c1627b2b97d42d23d55cb603080c308520e4aa29d32b019e023ca29572b8b0a178a6a0c7411a815ca634c87c0a53b101494e57278bee5112b92c73f0e863512b91c73f0e8a314ab90d3a5037d5c7e3648bfaae3b05f42f3571b8e8e34fab8cc6dd05355c5e05c80b708555c5612a8296ae2709fc1cc57118bee0f348f9570f88ce12d2b86c6cb1aed52ae3a494aaae175a2c3b157098ae215bc69553558f5e4d52b83c30508555c1633e962aae075b941b5570187d610cab7fc3dd278d5bf606d8068995b15c42b78cacadf71d248f38784a7871d2430a857327861e12b7cc0bb0c6d5bde1e6841d02ea0efa5c2c57117095bd62b885731a0959d620d967507795bce2b3855f019d540e33695028cef1d1433b48738cde21cab78d651006152ae87f90950ae618542d58789029252aab77c17d077d5bb630a8b92add715c4b74c61526915b9e244859ca3cf479c2d5534991de23b445690952692172aaecd1df2bb2241a4a2c94511d95b96132826d00615b8e3ae82870cda12ac36056e1866e1d2c46a56df8c0a50048f4912eadbb04548a456db90e21f62b6cc2f322dd19de19b87c1287619dc476835b0d0a1d8ab15c7452c555b5ea0e858ead4b5a9442156d58ea20cdc46956d3acd6033ab5bc5732d6e172aa56c33729595b463a485730c2a4f0c3c455598f4a5564b5c862ead9f025c92c56cd866e1d4446a56cb82ce06fa9c5d38b0f114fb69f69082ad931c542e556c782ce172ab62c6050c1634aab61cd5924023512b60d541223e583ab5fc133012e070ab5ec47f1e914e6e9cd835cad771b6c87656b98f4a444c2a69558ad6f59642d556b58a8a18baaddc55d2b755a8eb519130a83317ec0be9418ad67180431f56b188e612e21c3c5a5070d5abe05d8634a13342643b3530d8e864c32b56c54d0c5d5aae3ac879cad53049452056a789da11ec28c56a5a21a172a9a3d34721d15a8e457889b1e915a8602681c2a6eb0f0c9ba83bead3f23d4467869ead3b153c2ff863cacbf059cb2f487385021b02241c7b310e6120ab4dc5ff0f3d5a6619b8382a68b18149a29298a2c31d148b08f48a1e343c43b354018ae25002b4bc21f08955a5619b874507015a4e29f84f50a315a462a28634803b01f400e9686ad1f5a041de568d81de4562b45c73f0e8a1d0462755758a8a151cb094bef8c7a55fc2e64be7aaea22f25efcbdf17de18045f34bdf8c1618145ef568983c606fab43c3bf078201fcb40568580fa01fc1e05683817618bab40c35106a600c2b3fc07d00f6070aafdd5fb2cdd59f6204844eacf704dc2ce56798a4259de075856aaceb0c343ce5673819a18bab38c3bd0dc21cd2b37c7a908121e7ab36c601268a420a8d6c05b235959ae1118450ac6304dcb1851418ada1c748a054a1a9421e1aa94c4032a5159a636086bd2ccf152c2585141a2821672b32c1670b9d598e36b8770acc31b5c53c565f83ea06fab2ec34b08320efab2dc34b08320ef2ac5c5712b15596645388aeac271e94b0956578092) (q (ReplayFast.packedGroup 6 0x454ca5985a90c7a18fc08e8459039a14dc55f4a5f8ec210bc39e8a8914da15bc52f85a10ebe57444ef868b09761d9cb2088ef11da23dc44c90ff117e452487485ab0b5218f408e8459029a14a455fc0e3040a46342514a5f8ade1cf439583dd14be1d742018ad7140e0ce4962885911e2229c46a87630d1a16a252fc0c5018610b49a195ff12a927ee06380c308ca18d439589f18bde178a4a5d7291511168603180610725119639080c701861ea4232862f0b421cac49fc4fd25f916862ea97e888cb52a455889ab0f52046c390872b08ca168449f85f12fd924fe2d0873d0ece23dc45f872b0186007c0c385e30bda18fc0fa8917803e004c0a394a48b431cf43ad876711de22b405a8013122e0f441e9809d0b42270c4e389b91252246e0b592008b43049439e876711ee22fc31f863d01c6030c00f909b11da43fc217833723c250c4021891b07ba07344a5893f127615cc2d5837b0b41252e031806103260664755491b866e1cf43ac876711da50c48f081250186007c84d88f7117e23bc42b8845085e246c31e80e312961e547888e851f3e065c16688e4922f1cf43ac875b0ece23dc45f88ed11de215c422842f122e0f743ca863d0c7e038c48d894b115a215c39489c31372420c93f84ed05461bba4a5c12521fe21344568857108a015c19b83810706252c53f89fb0ae6420c90091e523ba49fc2d4823f08c214bc02182f528e9252e4a581cb115a211403787cd0fa61fd440e82052236064c90097649297019474a869b1d45246e21789f123ca4b149038e78922f1ea439e876711ee22fc985863e8b43018c7338f8b00d2064c9044465823652a439e8ab10ece23dc45f863f03ea59f208dc9ab156252a42328acd15021cf43ac875b0ece23bc44c88450b4218043d485ff0236275454b891713f65fbc8ee8a5f2c5643a433f8abe922f1d6c3ac89d50e56245c9a185ed1296297c489c11d2235046e39e875b0ece23bc42b88450b42169430087a90bfe1c84c0389130236246cbf789c113d20cdc0a591e523ba010cc02491b824a246a08dc1250236246e51885b714a1046e422875b0e7a1cac9a189170bda270449a83370296446c08d9804922f1ea4390944a9227246c48b95350bda512c48958079132215c395914930020474c0598071236243648695352686244ac05c721138e24a4c04c5f121ed601e08f873d066e6016092806500ae5f7c739827300da23843e686670f65600e0378e60b00303fc07b858cafff04942db8a2ea58b0ce41d34acd93562ac4a548acd15120494bf892c513ea0ce439e806128620454beccf671276087c0b252c595620494bf88acd154617fc4d594a90e7a1cac9a1893b258a5f9c19b8f6728614b1603180612fb12b3623285a11562182ca548aa313561cf4395812521265fc4477884511325ffc503833923ba47944708115300225542f892c514da43a433f8accafff52a4558909311de226409297f10c162a8c2ff89ab0e564d0c4aa980122925ffac00c11d2fff16dc53652c589161672232d2c529522ac484988ef1132119409297f10c1626acbb7c5b72e5301845369149022a04740b2821f12a94b16a5489ab08ca4b144e1875d14fe2a24032806300c23dbc7b186932edd4b165448aa30bfe2ac439e872b066e0494bf887671e5223bc1f9884513ea4d0c49d911b1ecf04742db8a4c88cb1194540459f8cc229ea232c75b0eb217fc4d58ab129521cf430086090b3e275454b833721263ca4476884d070a11942b797ff14bd119617d90ff024a16b411f87c108ca4b122cfcab10c0252a42ff89ab0e7a167c3b388ed109a43fc2d68f67066e0e1434c962a9ecf1cf43ad876711da43fc2d6849b11de22644e389bf30023d9c39e97289ecf018c0308f670f8160063d4875b0e421cac19c89b9078e4d0c494877f0bda55cc4e0459f80ca01842cf8f6eafff1ea4bf7c7210e565fbabfec56f0b51557e34d955e928b45741bd894521255fee030837b1ee95fe630589b4afef018408a811d02ca087c4a851c981b608148e48068a95352a456c4f678d1a3d9cbfac4e909ce43ca7a5d22f1ccd390617f863d0c7e14b407181cd0fce230440e87cd040a064408e81471c8248bc7a557f382ce474aa54ca350ea652a43d68aa30e421cac2f797eca0eb130483a4aa395622a8c305860514e15fc6517860b14915fbe2f697edafd2178a523c1250b6e291abf5cae10c162a12bf4c0c3003e512c3bf83d3030d5f9e4e1860b13bd5f9642b83a4afc704742c857e18eba5242befc06500c63fdc2d28ffcafbb1cc43948398afb70ce43e057d988060e4abebce610d3639ca96bc03927d24b5abb7c06500c601847b783930d365dbabeac5ed0efd5f4e19f83df07014c661e59318afa34c6c1589642aa1b0f548a247bd846a1ef4a86567d8f5259f2b99c09b2e655d061eb9740ae3b17c4b8e56e38db25b8aa95c7af2a55531e1e594c6807f035c01f572b8be25caabb6c3c92ed9466e02d919aa257072489552ef839a4bba058c05b0161537e06d94dea3531a6c8d49288a78b072cbb2522f899600ec03448dfa45e131486c88df001a000c9e25585ab0a4792be7c32f064e033abe6c7a70e721dfabddc7a70bd65eea336c66d09614dfe1ea937eaf971d64387879caf930f543bf57c781de473abe2c22f2f794cb69968764af87) (ReplayFast.packedGroup 6 0x22e444c88a7212a43a48a485ab0b52477c02297f70aee0f74513849d0726252a24fcab10e3228d224ec5a30e92182c31f88bb1172226484a823f21d2477c22c927125b90fb6bfd8ffc83bb527cbaf411b82362ac40ee87f3146a26c446983ed0eb6573c4ed87ed0b6e29a424e81f50c7e243445d449d946a1cf455886770eb22b543ad95cf13b60cdc2db8a690ade127424f84bb123e018c02b88dd29a207ec101890d109e229445d863d124a16ac0a58928924b28d43ad89db123e1cf439680c70186018c02b97d30702280c1ee83e7079a249446083bf153e18bc3e681671cce48bcb514929866e09d41398699230e1c7ca1d804726d92496396872b02fa4d0c1e69312921b211444c960f121a43a246ec56f066e18fc45d88bd1186211444c88a710de583c1ae90e90b5615dc21d8435008e0dec72a88e101ba24923f6c1dd0fe628d4ae785b703ba1fcc51a89b107da1d6c4ed8337023619dc4698ab10e7a29a42b785a9114a229c42288bd2c1e0d7489c863f022a25440fa939713010fb6469811b03ba19dc3f98a35123e2ac439e805715c21fb446e8a690b8215bc25d85a91152229c48488bd0f121e1431f863d07da0fbc29682030fc11fb60ee87f3146a573c2db88d30fe628d40ee811b0cee031c06186351252252c031806115c22ac453487ed271a4e1c0fa811502c9252e57080c50186018c4ed842b200524a606388d3018618d43f98a3503ba2b8408d86771362247c558873d018a018446e8a691252276c21583eb29465b047428f7b271a4674177852911f924a62b7891f0e7a015c1ba875d15aa127434d86990f0a5bec48289091132238445f914930020cec31f811f287d23760ee87f3146a291a469c1dd0fe628d454247f383ba2ac446987f31509234e46981dd15625fac3ad89b102361d6456a873d0e562372492c669220123764ed95cf1562180454f85ff018a030c032806300c216dc53489251ede3fdc1bd88dd08464d0ca6890bb1f7124962b7833700c601842d28f630d321c7ca1d884b2c1e24363438ac891a72ac43f9c7530e3304942df97f08cef2ac45138a350ea628a43058a1283bb046c33b898f03ba2ac439e8a130c1628a43ad89bd14161d9c477889923c2234c8748687144119de0ee8ab10e7a1fcc3b388ef108a226438c890d0cee18044e1960f2ffe29347a4868714f519de38c81dd0fe604945518759121a29c44e38a97146216dc528856f1526198433b490d8eb62a8a38cc5ef156207743f9873d02361cac2ff85e302ce24940e7820304021c6419b9431022a535a38ccab10e5617fc39e876711de203442b890d108a049402b87190c12182c4cf89551252252c9a185b7137227044fd8339258a47741f093170ade046408f87e5046e238433387b892ab1cac3ad895526865d3a38cc72b13861c649628986924b077449287f28e331cac38c83e5130d267ebf8875b137d261e49d934313d9252e4ef875913a9249639e8ab10ece23e4437843b11ee22fc32180e500ae10d417881db0a561cac2ff88ef101a215c48681250fc124561f289f4921b4c4448647f383ba17fc558873d0e56015c48787f31326261c25d908f11de23dc47c8857117e21bc4cd860d0c0218244cf891507ce0f7c4c59343124a080432195832415245648a93430be2262c2f1833f28a12456891892491bb01940308f6b0b4a409a3f9c75b2ff2266a0eecab102361cf439480c701861d9c47788ad150207743ad86350fe628a480f86f50dce13b484184fd142d1fce1ba873d0ece23e4437806300c21fcc21a843303ea0c5446e47f380c601843f6c3dd072507760638a81018607743ac863515621cf43b388f7117e252c89c81250e5a1cac3f689bf13be24a42db915d07ca27044dc856f079a4d0c9a489c68fdb252c0ee875915621cf43b388f7117e2a04476909511de226409280652a8229242db8a6d21d218f423d854f0db213aa0eecab10e7a1d9c47b88bf129644e454088ed21fe21344778845024a1d845078993137e28f448a83372c1e50c42bb81dd0c8253143f6464191f221bc47b88bf04061904072843a83bb07ec0a683e9225607722bbc0f70aee16aa3f6c043024a0194031805702461fb43f987d300d229042d48e650aea4fa2520c49f093a524a507c9ab15621cf4540876711ee22fc2db89fb022a5232503c315052d27ee3b388ef11324524a1883371381252e08d8a2291a716dc50747c394260fac4e147198eb62a222d0c3cd077d119629b82352351046e4fd8465023626ac55894a90e7a1f0c2d08a410ece23bc44c80c7018618d403180611eea3ff41bd915d129516863e1873d0eba16841ee840322ba2a245368ad7140e15bcb948339112e227c46990ff11ee1c6434687629483277c4e08abf13851f0ebff85b7018e030c31a8ab10ec21cf403180612ba204943b3901f22ba28c447788ed11ee0bfc1ee8573261a22b487f88bf0b424bdc84185ab0b5218f43af89bf0d160dec3e18e6693f727ec09285b714812b3642b92c494bf030c030801f0b42100c0c3821f026e05924fdc9fb02ce031c06184650c6a046c4d58ab129521cf4030801f14be2b342d083dd08061e240c38905043e215c0b292c5022a27b49c389e8959b298c5408abf8ec21d7c345842f0e7a1d9c2b788ef11da23dc44c909521fe22fcac6914921d2))) (q (ReplayFast.packedGroup 6 0x1b2abbc6612c3d557e1468296a45f037c91755398e8a4cb2a94c7392405542e39b87391a41542639c94eb9a2e1b2468e54d7823a2cd2924c7790ef64922a62c0e9038952de33586e8a9673ffc7bb837b205d52a60f281df2bf5525e20496b92ba6444c1e387a92f8259f2a49c66b0e061ba2967c73907b24b3a93ec33924f952363d483d1081e4c52a45c409089951d620c9606a8a34bf4a8485e0a87f1c0c35d54318db20a729fac0dd243d4fa63819526a7431534bdf536d8eae1dc2989c4fd2a714c2e2a6854525e14bde0f59780a4e31d6438186bca3db17bc2f04e4780b2391a8f3c0dd01c2039472e4e4780b6017c723420b8c76082a8d7c05901ba0bb43f3439b88620bc41cd51ab805e009c0108019079a5a3a8d4c57d06960614af251a38e725f528c6d6132196444a8c2c605296545b63a491e70f1144ae2f585f70311441e3be82e4a20743a42b79102a20b0fcc19f83a49f0758641e14eab85620f041de8731021e550c3764ea39f063a8c75550038bf616727c5c07f061a5f1a7c1c1991d553df639d873498bf1cacb9f4c199992317c1f98c188f6b14dc3da4f7b81a601a27b3c53d096d219e84383df10cd3d963029095221a5b243c24f518f525ef43cf4edba93e2af2764ccb12aee3512761cec3032e064c76d4ec39d9206647c14ea99d863aa27a5d2870e213c9679181951e553b0e79681951e493aae76b81931d893a8e0cb8f7e9d2b19848824e6781fa0542732c0fd02dd395638382b30dd139261e981c09c874fc415c4e4183d20ee496d4ad5a356083a566c1cb23912b262e18188957f4fc487a4a97839a3d42549c4d729fd29fe230852f09450e9e19f83a694e32d648f28b7294db07ac0c34a5f871e112a528c07700ea3b0a4e6c2f51399291e017802d06aa47da520c54308de12e251ac5390a5a18f2380c5390e010e1602d805d07092736a4589cc8aeb46843dc85752ec928a62f586210bc5289e09e83729443037441e8068942f0c44a6547c78f8e43a2509c68323c1283e2b78a0bac5619e48f04a0784aa47824fdc5270aad27d6029826e93bf5d44018812906d927560a193a0938f4fd43c449bd8e765e4a4dacc8507e630f240ac8150d39267e2b584f70a41263e151927e930f085c206844a93030f3c95c49558656531a4a5c5030bc12516029976692531ddc3ba813715712496a5b913c922b1d2c8d749118b8e3e22487c74b220e44ba486c3cd077e1c9ca3548dd83be01f407791a291a7077c0c341b5836e06d245cc1e3230922960d48188908301648b647f381ca0c7c2ab889510811fb601b80f90326036c0b7880300d11f0e03f8309019d1c6629784610941111607c81c902dd094615c82510dcd10fe222843f0efd19de56688688c8317b4a854611862a5c522cfc1f508825a6c31f45998f520f4c24ec739259d0fbea1191e487db0f74b4d439da3da424a13ec74323ad08fe11f8ab1018e030c31a849d073a26d484988ed212a477c305901f05fe264c48788f7117e43fc47788990e86018c02b85b7132e15bc8a490e92c8218f42d585a90aee072c07185290fca466c3e889451e9508fe1ce849d02362ac484988ed212a23bc44c8125018e030c31a823f04fa0fb41f7427d847e2ac484988ef1132049406380c30c6a09f41f7d76f149109f684988ed212a0494032806300c2182c8ef901f20863ff41ee86f52abe0e4c4ea955b137d08fe558909311da1d0c06380c30c6a0194031806100ae16642cf97e71222277c4de901f22ba3dd48218ffd0c820bfc29b83ef0b46557c11f827c8b3f2ac484988ed212a23bc422874300c6018419b83ed1452583ca188255022a05940fa8a0724150fb6031860b07da477a2ccc0c500c6018433b972c893f0954363829c873b127408d899b093e04541ce8a890e7e018c89e91d711de27b4422952929d51296335931a893f046c24e899b093e0e765448a13227a23e44378125145e246455880c7018618d4032806300c2015c2db8a4d2bfe568408c811f0b320e74308860f0b3e10d484c843304060bcc8cf87e510f61f440348e43094a391a2cfca1300c601841ee87c3292e24521ced13d11da425403180612a8245744e183dd07ca0e7439989868b332a24558913d11ee22fc48c8057154618fc80f915d0c8218f40e682ff0a5a1f8224fc11b093a266c0928a2f12322a2455880c7018618d402b801f002610bc2cc85b7093e2934538913d203e457447788f7113222fc7a4847b1c8116660928a2f1512031c06186351546127e2db8a4d0b32167c24f913c8b3f019403180610ada1cbc39986c1073229fc4e1859f2c55166639f80610d8e1d8c47788990b3215b4bec858c8b331cfc3638763093f23bc42b89f102ce127c4e191d32b423d9c4c3449f8186018c030801f2a52059410f8186893b127424f8a84893b031c061863502362ac4062806300c21fcc08a8719146a2b844d8849d13b60e4c1cc83dd0e660d2c8ef9387140610a44828a6914be215c09b85990bc64b144a8816b153d127608a87ed15c212749c388a506f65f7a38ccab10e325faa452c56f0e92019403180610b565bec7248f651efa229429b869b01b6226497590e88fe7031c0618635156201840b281f5093e5fac4d8849d0fdb291c534467786960e6224ecae10e92247c031806100ae15bc31f88bb117a) (q (ReplayFast.packedGroup 6 0x1c849858b871726349c2c7c57117aa22644228115026a163c5f0833711c219fc1af4bd5a72e42ac10f87b0970f4c2cc50872d0ade44f45c38b9d16de18541e69348970f226445698a10e5a0f64c52856f18fe18547a485c908f613b4b994ab9915a211467f8b8707b22ae46838c590ae62f5463583d90e521cb4158965497ab1cf4396833f07e6271c480867923ba4e045ea4ab990ae2114396872b0be25a4463583f331522f548f292c5022a059c2f185e70a8a2ae2c54c72d2701629e8e983f302ce4d348ae58a5894a0ac437a83bd07ba4262b3dc5fb2cf5628e3ae8c3ea6171d64395893f266a05dc9855721ae420592b48d3432d225c72985d30b0c6962863ac8d6aad234bdcb48589f83e218d2c4ec2b10dd9626e9ab8489313300c433982b7312f13f43765895813a03ac8795003806242342449002b1271dd428c8521312303ac04e56558dda0f0c2769654893b0f3424e588f8e621ca41ca588d8a56076c46053dd86264f72452c103114961de0709876b11703dc1bd87bcb1130f4c2284fdd8eea3f72959c0e325654f461e7914499df33bc9e88cf6b10f0134bb358838e22151c376587fb1063a94c438293210a0b4c850830301d261fcc0a9889077d61fec3f8ea4b1130f1c199587f82ca0b4cc43908501d219ac181987eb10b01ec1e69884b0ff61fc19958839d4a621c842988302c9621e16990a1060603a4bd586e7310e5824199588781d201ec27b923d03be0592c42c0972f2d620e03d81df2466620627b92f0b0ff0b4c85083c701d201ec37385430a1e48f422381df0e4e0efa9cec3b927c24e7484d85f11e3d5b2632696c8b0fb09049d7587b88ce12c2c3cc5d50311497e01d84cb24bd61cec3994450ad56146c28908ba1161f32c3bc2f30fc9092e125838d051961d635486dcb0c703bc2a098629f5f119c7d758738bea15aa9d3c4c7274d4f9e0e793e6905b03c441656c98a8a5b22c38d39f23b61ea4a24586f8a7e1924317586d8f325be2c35c37b04ed05c61cf8170af4f18dc2ec85dd127d1ace35997a6b0d31e6c39486e684f309e48c487cd243d619e29682ff0fc9473e29b869b094520b618391ce800f20b48c488810f9a128c003806c91e71f5c44a88f2b0cb1374867586389d248c2c30c0df108112e635c854b0971617e0f6815ab0bb149cc2dc45b09dd602e0f887990dc6602c31b58598d161c42c2bc1cd05e22302c2ac07705ee1f92c29c5410f32192431a53afa3ee4eba005c00b04ed614606f8068906f0be415288370df55df60ac8396a33301dc8cc48d7857a235a353d35125891a8e35386a29f5f136ca7c4f1f87b2023c0e24c958c763eba627cea31e3d2da65b4977d0de2613a60ccc19192a0f7c627584f989233141ef8c90aefb1bc4a65d4cb182e0fcc62e54cb87d60f946044c0b98320fac1f28c0a96d3532c5ae8b6907e62e02a65d77d16ce0f7c5bb4c55a9960a8260ecc1d18a961368478c48b09730541f98c5ab093036c10250df8796437ac23c52b0fc15d762f8975cb08b17f428c525f81be497c4fd584381c24b62c20c459274d4ffe06993feb07f01240a3583d80a2051a95dc1d121b2463c40e8151257605ba328c2350ca154a60269528b077389c26184cf1b15128600684a0a1bf437c0f483bc980f0f941f58c06b07318ccbba80ceb06f043c0c3575987d65d62655cc2f18e60f7c6555385a70a3d22c1ac4c5097a3a42c19c5bd0c5960c694a816eb05f00640178490b05b08048ab54ad8e8a52b2c14c143305160ae143829eb0530f5c2fd967eb04f04d4b3f57ed850e0a72569c08100fe01f41e083c50efa1ccc2f34ac7954e2b1c56997eca217423c88590869e4301ec03f8f20b04b01ec03e85fb1c91608e2fb91f295a71b245695821817e02f4216940c9db73b6caa0581f8bf26076040807b0a3d5dd606080bd010201f4bba581b80f601fc3bb82e6b0330f1cbc4581782be451252bd36914ad605639687310d754fdea0680c1017e020403d807f00fa0f4c10f81c10eea1154c0793f6a7370ce49cd506b8d8e131c835581386965e22c08c07f00fa0d2c86f54bf817e02cc1994ecba97e3c02754cecb1d51603e204832b0a35603605f80bd0a36108aa91c72d2a45602e31a85eb0bcd601e3ae8287250d58de03f807d083258dac02c08100fe1bb2c00c195040d5ffe3ae97f8a81b01ec03f97fb0a360f44a0657fb80fe01f4bf8531587a24c52bfcc2870d821cc41ca57f780fe01f41e583c0afe30f1c1e057ef8c9242da9b4c07f00fa0f249b4543f8eb219aca1f57ed95ba01fc04080c1017e1b1c87693f6afd71b6c9b657e9805e00b41aa57e784d25d02befc02d0b065f6697e8a6d0bc15f561e582d3060a0f0c0f480cead370f64b4d57c1843e04dc9cb57bf87965e4c156968eaf2700c40c296868c3f13d430f85e0864f0c9cbe796f309ea431abc0c3d504d20b82bb7c6d9219d5bee39187210e6e1b7414986c49c4f3644b7d8e26ae9f151c9335205a40a2362af2c4c509965792b9fc4f70dcd5cb639b82870db95ca636286dcabcb579470f56fb898a387ab69d71f17ed38ce4628e330e361a22b64c5dd218537d606f80dd1be95a8e91e86bc847b08d411e835aa37f1d148df960ead375f3cb69561985624e62af2ce1700a654a2ae8c2ef04f1286e0e78a1aab07024c1745235a46a) (ReplayFast.packedGroup 6 0x160cbbb401d802a00726a0c73f1a8159462fe96beaad317bcb495457869a5942674c7af28ad3386046956899af335c674860b19c153fe86794ff0a3d54c637386ed0a9654c262acc55053d31ae2ee8c6aa277013c89d580181aa6002733c1d11ccd4b7610b844a80174684413800b25b90ffe17f83fe835b07ac08181ad30f110f621e84430efd610625f9840aa431caca90542f83b61e0ca1753b3a7664102c85c7290e625baac84d75f320f47bc89e59058c7a17242a784ed3089640e2b79336b19f15f4b3d519d8c1646729c4c60b2ca64e2489c55f18f52633a8b9c3bb2be25a022bbc56f0e861d9cb2088ef11da23dc44c90ff117e452487485ab0aee18f402281cb0242038c3f89172a7fb0f4c9fe4edb84023b6a144c28904a5527e3a483e523f2527c3c451f38bea47cac80c75b2cba0d2c20c95a4b1ff15c4a1385cb2d970454b6558fda19e1462c7dc325251963e61438392b1ef17d4998544184425102c7ac3df074e064c9e358f381ba464ac78c54127b963bebe78450b1db0c4414f58ad82d60f94c5658eba6ee42141de58e98922013486350239ab205ac5a85011a0223c2c15f9022a99b01cc02c80d32999639e2a0856a904b2094c72c7db007d638e27e87750dda1bac397878d0bc16386c7080cf0c563d42c70c6290e1256cac6fc70325e1637637686e731b70c3438851cb80ee472aa5ec0512979636613883150531635e15b8252b1ab0ce41af58d3852e4dde187828c939b08ec4e65157a2ae4ddcb5958d182d60e9a8f1c40f23c5633ec57879eb19b1024c57966eb19708a4c5f548b8f520f1ca4558c9867e2382c63c67d11c125ae29485568e27197c389896b0dd16316c4b98c38e5e24fac60d42d227962ee4858788a53f623c35e51cd87ca477a71cd29f0ee638e48e698bb07a662fa94fc799253e62ec1e9854d313e1ebc3bf58bf86621152c5ec63d1ad538e6940831303e21e6494f8e39317662fcc6086c707ba1bd436c98bcb183598494058bfa5020194031879903e20c4c2a6863702fa10b43ae8f4ab17b0494ae78427149162ee18981f10f324a7c71c842902fa153431b48df8a52237ac5cc1cb040d38e60e08e491c714a7e2f885f72a3147363cc81f10626153441093b700fa4a7c72494290be2473238fc6610e9a1c7ac5bc57d09fa51442ce58b58aa2183cb1c58b38f5a0f3c22758b18eb21894386879aa3831b243a091c0b15f1ea4227844d27421e72c56d153315724148adc857115a456ac54c187031a07ac2f058a781060afc49158a588e612c2c51c051251d490e36b936c99431ebca2544a78a6a16942534a91a4861e7a342c3df07e63282242c68500da2a4424258a185f66182973c4c125cd4efe29893beb0fb070402481beafe7013c02581c2a5cf4b9c38c507b80b241eabe4c1e3046202e421156f1816602f411849bd868626f4b78575d82060622b86c10303be0622b75c47309695ba636286c10dea1b1c8b3557f8c7e55fc2e456c787be421c42a8436ad6b33f46b64cef99de5a4436786cd1add5a46b868d72acab188cbae56478db20a82b08c7212889582e01782b9061a533aac9c673312d556e1dc946ea9e30ac41e582e6a25744ac8f9511fac1e447cadc53ed82b20d2cac953d9891e405a9a5c3cf06e54d261a1932782720dba985c2872ab50e86817900f07423e72935c3d504d24ae28f1c3cf068626048f1844ca42f53c41de51998102018c188960a9a4f02042a293d89a1f18049f64d078ac642f267fc6011a8931fe6a596c51ab131de1e3844e98d707acb5a4c5b89ce148a62cc72b0e660e5a5eac7af07a64d2a5cec66b0db92e1e3d694b12c420a4c2264ab980c661f24dac549313d243e17a919891ff03c485b4807823a45542c8467f8bde09f639d97c882971cac39698a1029609f433f88070eb223fc3788d488cff09f4395872d0eb2052c47f98a1121e19fc5ce490fb1421cb40a583cd3149201e30a8573079a4d2489e467fa27a1cb41e6858f8ae65ba213ec72d0296163c13e8be1079a201a13ec72d02960f34c51873d0ece23bc476884504fa0f741de82b117265844698427db1460cdc2c798a10e7a591c8f0873d109a0e0c84a915303b216240c8867e8297163cc5198a10e7a1cb40a58c7704fa44f4477884523ba2f841eb880782860db213ec5890322095413e8be107e60cfc8ae8f2923ae076433fc04301ee49aa13ec3d7264d052e0a5858f0bf6628cc508137261644f4476909511de22b463f85730c2a550462d83d3043e5b1c0df414b8b1e1624c5198a103220cfc1f9867f227a3ca48ae88ef029a052c30a884510ae62a45f4827d258a47740b78043252919fe2c7872b0bf66284c51913d11de215cc53458f8cfe1cacc50872d0eba628c2c7875911fe17c464289b5227a457447785ff10ae5fcc2f1467f8cfe163cc50875d0e5a352430a913d22ba26d41e6880691ff0f34b4848079a1e5bac6a4467f9a62163e39e858f22991996070916e8b1f628cc5081910eb21cf442b86f1157219fc19f83f30b1e15bc89e940522ba426447088ed029a052c30a8665109a0e0417e910523a60a94403816e8b1f628cc50867f07e60cfc3ac86f11572215c0c887550e7a1c843958b930b1e349c2f891d302ce178c47f85ff121d23fe47f80fd242d19fe3ac98a131461bc455c87550e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x16d41bcc0c3016a66aa011ca233352008c1bc81f500c2018c1c983dd0f2f573c092932f145d0de6ae794a506f228b42da859b026e2ac47db820112610de608a83792b42264a1bcc12529221d6c51789251491008e0928a39024a26fccd495cf144601840118379297a38fc092861113265db4aea89e48c231d143b388ef108a018c19b835b0c22482a1bcc125145e66a4ae78125137e1d1406280c300c63fd40308f6d06f64094215876711da0de403290330b4a168c81c87c127a648ac3cb865f0d8a28f2cd5d67b046166a62df96a8b34f0454a13569f8cc25a7acd2c54f21e5668ea57872f266966863999987333f0adc1e156a180a25a82ccdc2b1269e0f043938731069607c43bf878f263563362be9090a9fb1cd41dd8e42a6fb0f1c204968531992fd69be934b334229541a48bf512f65b9283cc7430e8a270a5fad34b14aa4df439980230e621cb41e799a13336446483c84690b3a1dd4c658bf520ea15142a395b297eb11bc01184ff0eea53f4ccf844d17ea43d4374599f859e193c37454fd8eea5edc5fa999f051e0a547a5507994aa4df439987310e5a446439c999ca0eb5ef4af84e9fa9fa3a7c83a9078b3430f3c09e914514ad5ca61489728b33f1dd4066830717e9667637386ed061a390ac1ac0cd333153f6a7e98351d2d666e1a3937caac72144be94be98dea447a5f0c07d2ac52f7e5ef8be117d13ba63b9877b08a90af615e8ee8b333108cad9842cb32f32d465d860119616486bf1811d32413b3603980791d9946b603a91ac878b0f1484d599580fa15a4cc4975cb32705acb685991817a4da421446ff8a5a0bcc37f551b8a5a546acc7c3cb077947c6293855523e20222cc6d08d0b39662e1a18396994b15cc6525983b30618babe5c7a72f95662639a99878b0a160c018598598a2332c1ef8c96b30718dc3d3879cb303078c118597f8a5a156acbed93731b93e0ec4e85472635175e7c1873726366274158934f077a437c3c783130efe10ac2eb875321221cd27c1c737313a0ac4b1d8757069657d47c19091269d65ee11580f2b2ef65dc64f5979991a33047258d74b2ef33dc67c8bd32b5e319acbacd5f1a72182c6ba4f8197fe57fc6914f59993e2c941008cea90071114401995c8f17192c05d80b70f1618d27a6c673055e1ba254bca9703a2072c0eb8f80952f2a5c0e481d31eb12a5e54b8f4cb2e74214374597180d23dec01b8ea4a42f0f2c15882e494ab0f5452a43c5a42e0f12cb7c585022554ce03f9532a36301d48d8596d807251ea1dbc1e9076e60dab22c0dd00b20bcc29b9192907b037441e92f2962b034c3da4b0b816e032c2b54b0396162c0c58a4bf58efa114c22a822927b92f865fa861517c1358eb228d6299bf18143008cdead3b43ccb4e9334a85b50b43b1596b8e724a82cb4c40932cf0f1c1de5097a11e425cadc5965824e06eacb1c79d27421e7acb0c1bb038a17c4bb5595fb06e645406185ef2fbe5d42caec03701b64912caac4c132a9656e9718f98b2b301dc17687e4b2af03c42b55955a52e00ec91a59538f521024c445951a826103cc57594f8e5a1cc435e594d8a3e51f428c594b855e19ccbd45949883e5f2aca3d8a50d8965160b38676b28715cc3009224b2830d3c928593f8ce6094ac9ec3d9169d64eea0e835c846f08dc8e5541da83a509a5e5c16b32612be65e58af902d62f12aeec1eb031544468889340a34f0bc4578c03f234e2bc2634d75918d1517e2ff9138a263577489851ef87ca47ba33bc6770869180e17a823b0549165e1ef833f211e4f1c79488ef11f2073c07b93c510ae21bc8d09087074e10cc40d807705da064ca2f80e10b2e180c10351ef886a47bc8f55939805a006c0a359378e0e4bc2b52c16b2d4a4792c97c16b0ae2513ea2783a69a0f02642468d0697773164187952096032eec580811d180948e6029923896172c0c5854b1f84c609ac0184b03b25e2c7c1f98b02a2ab4554a134bbd978a474c5de59358a720bcc0e781fd22dd64ce1ee8396af1b0f94bc6977ab2630f7c1d355e7abce2ff2c97c3e507be2c22c96c47f100d64ae2a79638abb7576cc8d4bf197e22bec1008bccb25331bc588811d17915586ab0880eb24f31b44898b0cb24b1b9439a42f785f60bdc7f755579ad2555c5a7592383265d7ac90d41d06bd647e1f2915cb23b2d145fb8d172bfe35cac27cd1b2bfe2d22a65d4cb309d4d360b3934cb2370f949625919874e0e9473387fb2365645e085985eb22b043c0c659138ae618542d4591187e644bac87c5b7219e599c39886e69ab733f46ad590d825604ec018580183926002c78c0ef31e10ffe0ed83fe8fdb07243f6585383e2614ac35c2fb30d5603e0e58152ac471d24b11540db01e5032c1ac4c330695f7e27c97de9d570f2c755566b87a659aac24c1cb309146be03b91aeb217037403756938e5e5a4ac73c723321562c607898e6ac2317d4b0858798a924faabcbc0f1254d5b9e2fc96e6aa1717ac30f523380f648ca938c66b24e139563378e54848f091c4fa5509aa12542a7bdc0351ef522e618288b8888b064c22247c380c61f0ab8dc7812e350076014801c9a831d846a04ce98bea33a2bc1c7a731614cce2f69332ae1b068cb864a5180e629420c7c1e7031d546e070951aaeef1514bc156bf879a5e5a9e9c74127a54bbe07092eead27) (q (ReplayFast.packedGroup 6 0x23bc52dc2a32ab929363638a49850e49c251ec09b038528e61e78a2e94631d04330833f26c528be009875b32a128b61e8845494471c24b094a038cd61c0c37749fda0ee41c42e38fa293e30f2cccd49ed8912123c4c949e98562590cc4e49e58026626c247935693b75dcc074833293af63a487949c3937e0ee449f49c18a9a18d24dfc4fd312e1bac335928093734cd4989872f136317bc27e98971c8217924a5c013330e252c01849ab8bd6188439787290bc21b7c2cf4993802624fc0c2989893171cd4418c013106125b6094846492631c0c252459f8c424eb2232c0132e0508fe00982652dca19c4cc4412d811e485a090d66f0e420f1cafd8185030644aa08dc7032891031e3ce8729295d030e2f784fd266a17948538585030d02d620794c280cb00ec06d910080c705e4cb24061802604fc096405781e248f2009d9a90025008e17e8b1480431164240401f88b21192009c0b515622b6400986c70046007c030832b052a008403188f7117e015c0b2934b0236167c11f4057822a018c4778845003e015c09e823f291241e4061899300c9030e8dd89aa80cb26e488d898a8043008c0098295003e0cac05a8ad90d8e018403188ef1132008410f8165022a0192010c06311ee22fc47788990b12007c03281152696008411f40b580261b1c56c8063004626c408a85bb0b6a28b44778899003e0cac032d1490169018e00f896d23d61d8ca4487431511004e56c802300265aa42db8063022a030cbf080c700ca23ba063d0790ecd030e4df806511de25b48f5944712622b5a032c89914c645245404063803e018c09085bb15620f3c06380c300ca01849e8816506da41e40fa87330e5a548c97089c10b3e18fc9f589f11545270687789bf95861b2456749178f5e08b4227459f8f52167a010c01f0f52046c558859f122d004e00f802300c6004c010832b04de0a724bdc5f526a9008e01189ab15b25aa44bd801f00c601844eb8393053e0a5c20186d904aa2b0c4fe8acf067247024bdcad90e8a1d9c4778845066e0d6c12a8063052d008e011897a9363007c030822d02c9266e3d783d32369265ebb6899382c659f24b6d0790ec5259e72b8e790c7639da4a8c1ff2335083e3a583f32715082630298fe8143083c050820892771ce49bd4121803e018410f81208047007c031832b004524d62b7943a9263522400f491f8bda4d8248ec3cd29cd246603c80751ea51e5e399859c8c230f7cbc79086893f0f649b74379814201a2062c7a72d5502d64b686f114f5015e4b386f114b5008e1348296803f007c511805706f22ac40118a4d0e86424c47b88bf016a24d41008919227102d6526909311de21143a18061016a059408a8135132e08fc8eb911b13d252644e040b5949a424c47c886f03ea058c05a89972a7e5db44e0891d13d102d6526909311f221bc03183570876046c18a849f13825c548f040238b6e008a02bc01f004666a42db8a68803f008c2dd8a23335202d402b89b1003e0314061806500c22ac4308953f026a0594bb681f508462a147b59027086a16948994611b3522ac451180b500ae26c400f8061217653440b28435150a0454a2c401f8e76018c03083dd0726276c1f583df15c2280cbb683c92a3a045409a816712a22a1400f8ab1222a066a00fc0c3003e44aa05ac0b515620de62dd8022816b288c02b8061016a07d4100816506f204548b140b580c2018c05a839307ba18e402b8a230c2254fca48873d12325902308d32f133502d631c8a2300ae02d4308899b20f2270c3cb876711f221bc48c81352eda27b448ec3df08692466511806500c6018485d8f571f723ea472b92472415184605a8a2300ae07d4100837980c2266c49d8121826a059205ac061212615bc47788990b1a045471f856f212623bc44c858d21d2011408a88f7117e18e402b80c3016a01843cb86430c2248bc3e7917902ca08c40c892af024203dc07c8eb1034a3d3a02bc023097666a4511806100ae0d5c1bc8115023e04642dd8ab1023605940fa8931123e127c83c8767241623dc47c88bf10de190c21a852b01ca076c17889190c2201a43e6891d1181246603080571232270c8cf89931c89127e031806107260e641ee8335108e127ca2e491f944666a401183790b762ac4030811502ca07d449885ff06ae08fc06180b50462018c5428601153e17c448f83932a4252641ee85e3328a280a48fca233352008c1bc85bb00c20454558816503ea24c45428601153e18443068609023e276c48f8057132621b445f86430a9e21a444c933f21d1264e21a843b07ce63ca498c06300c218fc45d88c3108a21bc21a843b07ba0c541c9879713b65c54b074797a0f25902308c06500c239142d28e7286f3008ccd495a106ae2a142dd823f22920fbc4508a031096526488d89da824b0d14b774023b352008ca528379027a28b4ae794a5022a04948b18a2e86f3008ca5281153352573c4c983792b4228b21bcca23004666a4ae785b515625294092806500c204dc4988a2f04020e747ab85a51f71008e030806300460e4c1ee81f5144666a43cb4023804628b40fa99a92b9e049451189bf024a423c30893c711de264c1ef889913ca5db4b6e8a2e804707d4011847b3352573c0928a39137e16d48478ab1145e0de447b857d117e5acc5184a39804611ec03180612a42) (ReplayFast.packedGroup 6 0x307ab81c7590e061e8ab7fc5b504615bce0ba9458a81f1ea422095ba893b12741e981a10bf61ce4a0756e58662033a9aec40f301a514a51dc3d3145d259684d8e48893b25940d08a3b0f4a127251dcaa3034204dc4b283cd147633ac67b8cdb26ba4e5c67281f52335506627e9418adbb583c88d96ab84aa5a3e08a9614947717ecbe6496599e225943d2968f034125960d096ab14765e641ec86f112c9400e99d9002ad7f13f4c6f56abad5641c40d085fb026e33c4b6e857d0b025afab6ed6ab0eb6068409b8cf126765b9c9bd8a9f026e4e5c0fa8161072e0f74b435615a72e585424f56bf953e0f6404d9746ad5b4284a4956ab8bae33c47d1cc6719ee3e8c6114a6387b2298ab54d7e931495a6e18398ecad1f4b3c54f56898e5e1cccca35687993e517467b566583d25a222ebc5b5034306842eb84092ff6525cb3285c0ad035ab43ce524b8662492ab32c5d7034208b4b3e41218c420482009c0133341590e009998caa67004ca994be180262f82afdc013332941d60099074abe3004ccc455cf8026661a9bec01326f944ee009913aab77004ccb14b1f80262c7aadbc013321954c60099530a92f004ca4b55a7802663c2abec01331c1557600995f0a2e7004c8b94d278026349aa2ac01328a9540e0099502937b004c4de5523802662128d2c013234954760099886a75f004c9d7494580262512416c01310594f7600993dca007004c801550580265f52193c013064d539e009969aa9a3004cbdf54a580265ceaa4cc0132f2552460099838a493004c924524b8026492a7a8c0131ea14636009918c9f17004c7c5548980265a3aa2cc0132f9d514e00997bca88f004cbe2544180265f1a46ec01311b9277e00989dea743004c9d053df80265afa9edc0132b6d4f4e009975aa793004cbb3529d80264a729dbc0132ea14eb600996f2a6f7004cba6536f8026514a9b1c0132b754d8600996e4a6ab004cb40533f80265a1a997c0132a0949060099240a657004c9ed530380264eda980c01327914b8600993dea4af004c981525580264caa927c01326014936009924c9043004c41050cb8026432a923c01324a9478e009924e84cf004c13340cf8026033a2b0c0130ac100c60098030a11b004c84651bb812203ca895c2012d65175e669912b0f4a1cdc0d091bb0bae33c45928bd3023a2a7c1e59117056224c4672965b19ea15c492b8c228baf46ec89581a107920d149b48cf1225204a409c88310bae2a7a8ddd12b0f4a1cdca3581a0a2af0d149bf513390624c6a895d12b2266455c2f78cf719b633ac7ac919b19c946d6100919bad66466c45e51578bea44aa899c5fd22570684895913319e2455c54f8c9f19ee2c947ac82b12bfe596c5e98c232dfe5492899ccdb034244ac67883cd0ade2a7c67b8ceb01360ac499b965b211e308a895c1a119e244ac8ab9132a3371d0c984515787962a7a899c7a70efe336c39d8cf717a655b459251318c424cd2895c7a703420f34a3587270e425e24b7b967500265bcc3d3822128821894067915901224bb428f84fb297944562b7874d0cc250ea720c11d07dd28c686786c48343334c51885ef1c820684aeb8aa2834339043d28a31222a44ac6788ceb1eb22a7c64f8b250bde19fc5e9811d19b6452455a88a10a9e204c0d084fd0106147a895ce410f4a1cdc8558aa2a22b16f472050ef8f4a428a83cd2db0bc939067208cf6a0ef004c04d9397294e5ccc46e81c29c8333c46338a3119a639043d490770bfe1884314862b19d6336c2b7874320f2308c3ad840f21de33bc85d82872b4d43be0098a452bc21bc40fa8b8307a263ba83cc7430ade0cfc83c90bb8cea1a04a1d50798e8615bc3b188ef1132632433d90e8a0ef39046788a310bde1bc45c190dd0e4a4cd2720ccd319e2319c5188e410bfe188466d856f0e863e8c611907119d61d8caf086f11eb22e0c1ec809b266d41c63638a4919dd39065188c671c8217027d1cc9f211e0f7c47788f9278e215c378886f1eb2421c5c18f5788660a8c7a9c3152519390600987a7193e29147208c230eb6167ca8b83dd06261084b7997bb03ea517408d8cee9c83423c4778857162b64c48438ae182ce0a8cc624ad98a56155256bc73b06866292567cf4908f66412561c3d901365ccc0e184ed2cc92a1633597b69463334c5428a3119e233946338a9f002629143a987a50e6e0f4485591f3164a33ac66d95f10c020f74207992f18452ac615186e8955b058c22a4a8599a628c46338aa319ca1e9439b90ab150a2f4c592811d0b7a33ac7ac915719b52a165428aa399e22a7e3788b82950b339439b83d523e61e948558c9f164a33ac0b591310c02336a518ccd314622a1467b8cef158e319c6788ce5153e579c9f48a1318452a7e00987590f520f3c5178c232be20f7454f8b25325e17fc08d4a9f8f52428a544c32b04d20a82542ccf7002628c46788c67151233945228bd30ae22a14611875b081e504c2ff98af07a20f4c5c18b2504ba05ac08e85cb2afa6352544cc67079e33945228a2f18462a163a28a818ae21d8c477889914f7632433d8f4894d31d6c8f14a319462334a531c09b05cd28c66728cf118ce33dc64f8a310d8e33bc3409271050e45846114a3199ee1bc45c185711462308c9358bd306721da4acb88ef0d0e2ab2518ca310e8a33d43b28703296e))) (q (ReplayFast.packedGroup 6 0x10d40e9984699cf5ab49384cd9a4d6290a133c3d506865434133836a94871d84c8e495587965f42092c387024a0f1c4aa8ac719de290c5514ad989f6624a4aacaa31846044c6018ad911de2114092838719b225545e94cd985624ea41e383452a4a437c1ee84052602109c27b93f897d30954b144a4386560ac4a6384a50cd61bb49d4826b0e0a13ec51fd29d2911255619b835b0cf309544aa41fd8bfa41da092c3871846049433c8c0303fa33bc6788c9f2bce1bc45c1868317d212920fed1eb11da23e484a884d10de33c45218a3f193e2f4c59283eb2b7255043789359157a10cc29c81d903fa5b6233cc38722ae2a8a092cc2302260e1c6018cf1024a339caf38c9f0cf23364672467987d60cdc33c8cda99cf300c6118113070e33cc6738c9e99b3336489e4cf3a3d6327c66cc8ed212a05f42f8801d079a55042ff93430e665bbc9ba81e330fa004a092c38702260f341a2812519b1339e67291eb11da4254aa08ce38c2a336a66cc387068a300c1e68ce5227a163c66d412582fa04949ba81f1262533561f997b90c0a05acc554cd18ae6513a53dc57114f531a6116844a984f335c302861519b130961ec8c11813617f40e04387870e33da33cc74b0c2a15cc33c4b2387e642548e2912f0bfe0e9c0b38640870f0e1c6338c0318460fcc2da8ceb2bb2336a570c3f302d6283e34191c68be717cca224679938e19e4b604a0b8f5e089cc44438799ee334c6338387180633c46118a0f18ce0e1c5058c0318460cfc39f8b2517a604748a84a898f5e50f2505ccd318ce0e1c6018cf11846282c5448a0fabce4f3c1f9833f0e7e1d9ca0288ef11da215c4268a0f32325a52544ca891805282e1c38c2319e23094af38ce50ae2282a1c3ccf718ce0e1c6018c2318d233ba487c3f3067e1cfc84b908f2baa23bc47688f922be073c42b884d10de14e4882838123f20384487438798ce0e1c0898cf918462a268f588ef10ae474c5709104870f33dc1c38b230d8e2a245514b239822308c3a28c67067e300c8f583f311de215c1d38b2319a6309c6724c578bea09f2608cc5719de319c6018c23182231a6363874b07e60cfc3b3909911da1bd4426838104e2653c9bf8aa298af309467b4c27984e2402612c11318461d143b18c2518ce315c1f98cf898af334c19f8745022633e48af8ce5184f1d8c47788991e9219ecbb14c2591de22b444c8cd119c615c4a138f49022a11ec5518ac38bfa2b0a591cb2319c5304666a8cf3184a339c19f874b0ae242ea601c11319f12b663b291eb0e8a309a1c3c38702261a14212902f19de319c3458ad918063ed419f8c571cde5c8c3b380db00de23bc47687cd10ae21348c483a523660e0256cc5c10cb219340b185c10c72044c3428425205639bc8168f390a5600dca3d4387822633ec34286dd0b8210941c348db8e0a1c1c06743878c720d5c46d83871f6a30440948139031a39bc7c880db00de1f4c3eb881d112a600477e809d2df2159c8168ad92055304679c8fb502ca39bc9d288e71f210e1e34582190cb205843268163031640ac1c38e6f205a3d5479c8f9101be1abc3548059006e14ac03a8ff320620bf48c948db8d161cec1ea826914aa4dfc55394d51fc6058c09c815f322a4edc8158fb51cde3dac7c8845701c601bc03a80fd0f9a4b5c43b8ff311b61abc813468598d21a146084cfb822617049c0974104ca09b4bf3813507ae17dc9fd822113be06fc9da80c901964f5427d929b299d315e0898cfb19aa33ccb1a874b2175308601c92848d0b31a43428c56983f1c14a3b854325e1300e6138c251822300c6108c1f0c2a647a634cc6907be5d646134a3194624bc27acc62f15212fd60b5930c834351342e7411399e2044c54f83d10341175e3ac937c893b04f45fa41a182261ea4cb581a0822706840898cf1093a1e9454f83cb32d512766788113093a068439c85b519ee3d6466d8ceb073a2a7c30083cb056217e467298e30efd044e0d085b9193e33dc2eb8cf11f4641c424e85d7164a044c3b488f7117e3d646758fc12d0e44e436e83dd0bfe5c0a84ec70325e93e169ec803098cb07c4b39842295730c9419680ce822712740d085d72de2058c0b08f850eb645940d0849d0bae5bc47c2875b0226337463290b102c2058c55c909ca5eb533c258943e95731ce41438ab8a13b068424e85b90bae337463290b11f0a5bc43ad811303c65bfc07380ef0dba17e439c85230b26123c93082a09573427414b93d924c1044e0b081630bf21ce49a98343228a662c1cc923703c65bfc07785230a3e164c55c8113216b13f40c54f85893a175c66e8c65216206842fc85b92f9242d497a87a321720794b7f80bb01ce3e1297ac49d19ba42c497a870318a94bd638186dca16b1d648578c5498cb12742eb816102c65bc40d090b518ca1d6c8b2cc59072e5b9c9ec937a98cb068424e85d702c642d40b085f90b7231943ac91650f4642e40f296ff0176024c7c2cf850c5d459624e81a10b72175c0b181610e0631921c3cf6b1cde40b48158f39204e00dc1c34c65857633bc36e8e7b1e8a3ddc9ff8f09012608c406581e5096e41546329044a16b05840b196f10bf21ce40f197c92dfe1d6c04980ef0a46147c2c98489091e4dec1cc91652792044c0c58c6b2669337605c90b4993b037c97a4c658b4a319466e8c9d0b2e) (q (ReplayFast.packedGroup 6 0x1d84092526fa4de5c8a835d02319313a4e07582e49d1b41ac7468e8909923a4ab8ad7531cee131c82056ffafca2412b7cc73f0f0d5bbe7a48bec8303573c0c092fcadcb557483a9447317d508e08e9422adb317ac13e4665a11e23e443790970a725734b8081cf0cc9513ea278b60ad5f540c35e569d82c6113ab49c57311455a1e05d8332ace70c1c14c56358c4a033ab18c32d054158a6210977cac3b024c28f55e98096013c0e255e7a7b6071287bc5f70f5e43daaedc4c3220556c6aff8b4aab4b08640b2556982b2105c1c95525881a543e0ac83929acf18046b3550d8c1644e2a73d5690c69520605d80cb046151de3ad84210c4e1e7aa27d13d11f221bc477885707ca6304bc591f8a70f15bcbed516d83ea4e2a71fc60b0ade45b49c3938b022a052471f544da6926532a1ed5cf0bd14fe62f5877ea7a30f4cb184d639ac635229e7c2510dd54d361e99480a69302dcb57530b809a071297ac7390afa1cd296bc739211a5292951c5e10ef21cd294fc16107314a1620f80cea3fb105420b80ce8ac305142b051d788ce599a8e3c63503d6179a336c6bf0d7a152433651b380c2071285dc73f0c0a43c283bc6f1155141c6029829aa00704dc8014f6b83e2033a601c5b11a392496081818c9173185472541f9917207e436789250b76336a492c8b90b7616d40fc86cf1806334c340892498ef504c2a69526917307e436488b90ec233bc63b8d3c9eab1bc45d84c778d92424c477889918ee16dc68e48b983f21b3c45c8ceb050e336c60186c71ea93d2e3788b96949b0d2c20195a52c1122e645c875d158e1b1c14396e320620a749b08b1f0b6e29346998bf32ada3442526ca4d1a0657fc5f24a4d83f20a1c3638a4d1eaa28e267dc60b0aed31de34090e891735b8c143875d03f22b1c3639031053a2c7c45c8ad78de22bca45ccc7715ae1b1c2db913d11da425467d88b91a22340c65391cd18dd33ee143875d2c0e19ac1ee8f6b0d7922e689e88ed21fe1e04143875d0d8e22e41ca97f90726653c24981490dea543c764909898ef1d741439031158e5b8c363829d26c233ea56bc1f90eba0a1c8188ac72dc61b1c14e8b1f149228e63788bb683f31d840fc8a38923b121c28c4561826200c20fcc1f9158e1b1c48e822d20e21584bc1840f2826112c31396e48ac324740fc87af045a31dc64686c720e21d7469c8561168a35d42dd828720622b5c7a58d4f02d641dc85d93c29e9717acb4997d895af433c35f85471e9524762b081f90ec246ccbc1891d15ae16d4c8e4ad78eba0a1c8188ac70d8e33cc56b95032f3d46ce660875d1a7215845a28d75050e46cc6a7861520ee62b41a58c8ca36734e448e82870ac22d140fc8ac70d8e5a4c4de8bf72ada464e2da8d16a2cb08bc87dc331089531de2018c76a0e3102c1459071089542ee37a994e937b1d7414390310e7633cc4de50778c2a15cc1ca839907ba05248b650718eba0c14183929ea0630d3cbd84fe38ec216ec67745618ac21d8451cccef123b16ec0fc4561949a35d469c874303f22b1c36382872a7e2fdc48e83d303fe1ebc1138561089e115464683dd081610341988339019e28e46a785730c2a271c32f97af095e5e7a48ec2871a721d740fc85bb212623b484a8fe3123a353a7f1d0951aea1854a55834b32f12476a9f8bf7050e07e42fb8ac70d8e5a4ca858fe3079a2474b0e817d082a43ec9584fe3998235d46469979269a576a7d1c5bb022515861e982270f5e113c206840b08aa0cc42b080cf095a54ac410930a947317dcb49861e83f307e46af4667883224720fcc1f92a7e199a3ddc17b32dd1a362a694e68ccf2fdc3b08a3919de35bc0fc8d390e821d9c47690ff11de21145608ac506ea1a3464691d723ba010c2db8d170ade046433397da8d1b0d2c1e6868d2cba16846ba83dd2bb11a360b3817d261a353a333c56f0e821a3433486672a1e16a43dd81d921b2053a51cca3917ed33ee0ff8cfa947334e414386c721263d544778d75108a51d46468a3923b91c3e387870d019d3d563ae860b203e457437a83dd253d33ee143875d07a6087c363982b053a0cac67d872f0e621c8c337988f07324984a9e81570266658251cc255053904be097964291730a1c56386c72dc660ac14e9755060a22e48fe83332546659458f4317998a576465741f983f2357a0ffc4032c0d07e65a283170ec22b1c7d18cef1ade3d5493590d504da09943a09031147235d45a284bb15822b147f1997503f207fc80f90f10df21bdc3f05031968a2eb4bb6811519820804905876711de0b2caf44fe387921cec1a596410bfe65d4ad8875b2cb6640437095f09eab0c5c5a28fa30ec23d546774fa3ac0e0f742018419198235d4c8391229f231d6c11f99009ed71bd484c4f558b6e290a67dcac70d8e1d74143982b0d7a0ca4198870519f610340674cfb958e1b1c14f8393066205640674cf384da4d2218bc7610d8e0c5c6778d5f0eba19ac14386bd0dea29246ba8d390633182c80f43178b6e0c5c18c8d5f1aea345c521913d27a223bc47b8115113222fc2c694270b2215b46a78cd988f65a7218cc3171abe2d146468cc11aea0804c8443178b6e2b1c18b8a3914850c5e6af84bb0d8e33646738ac5158233045a28d6f175a08043a0964124161d9c18b8319059623bc47b88f9101a22fc437930f0c86) (ReplayFast.packedGroup 6 0x66f615c99ba93a701ec04089d2b343500c418506185421abc14b505d879e668282dc6dd19fd3cb6b058f2b89f61bb274dc139276d3a0e2e38e9a9cff39fc74184c10996418273fd05d1cfe131482d4f239d5238bc2608ec31d4a3cac0ca8f229e573cac2608f2cb05314649b88e8ca60300b42484143b052050c98059b58a7a15aacd8c54b2b653a0e74084bd1d05260624e8980b35f4f543765999859e66d2cc5c6ab052d52d686794b4b16766f473051d5a3724752c1ac5f90a41574604084fb08c94e562b580c10a82533c232534ba19e4f5cc7386e6a253618442080d31e092a2654486910d26411a544cff70d1e40024c0ca89130243841a383cf2252662c3d696612ba144a65449129335e66c2894d9b115124d2c0b1832b2f8e435487083472ee2260452b93b706921cc439993952cc262ccccc94cf19ae11e49d984ff0226499a66bd3c90dd92a2613283cf19ae44a454498350b8166fe46d828525e213fc06758358f5a52c4b309834a25344a4cd8c97b0b8152d69eb86eea25309a48948aa2a53f037c03751298b7a0f3cbe38cd72962295c23291292cc252d4b878cfea25362c4a674cd7879e0a5454485c1079e5f1c14a99b105224a7c52b84650ce209a43d6844d2cc209940b1836d22521cccccc90f5337e335c37659bf8ce213ec23c59bd9fee13147fd59bbb1061ba2cdcc4ff0dcd66de18682b8b36b66cc32798830ce2434acd9c6e90dd6020441859b1879e1eb422a59af94ea1cb487059ad8f2a1d7acd5c051092166a635c93d6b34343841a395d0b337034c06d8ed6b0c7618c7de5999b30e470c25b5995a05a3dd41bd8ffcb3234f5c23c598d8692056ac52c6ad3149662e1e78a890b8165e63b085c0b28f1cec9b483452be1634e3ae839499db14f4cab4cd788d21242613cc2719ae337c67656c599d65b1459251078a2e441ac5fc037006a3a9294fc3430eae4a7ac1ac29f26ee11329cac5bd27295c5606d820c9d1b3a3474f55d1b1a611329cac7ad079e632c5859979216e1504b0995d1052a4ae486a8373272a5a72ae8cb0b0eda1eb41e78455089a058c8949145306953262a4987aa96b651ca5a84cf099239c2a5ace7b099640ea67fd71519fd465e8cb98bf01394ece9d994b5299239da980c4892601209611a88252ba133fe73d9051098a411263fccff18fd66263988478b30f4e8c9eb9612b2ff04548945979b2ae566422a596f8c162d4263fcd331ad6185463f56c598ce33e46118cd519c933feb628cff18fd65966b28d33093633aaa5ad4b5097a39c28e1c0cd2385658e0f8989f019a10b2cb0cd0318de246c685595180f6020428e586389963edac1ad0b70ad6618cc1a5947a0a239dc2669036acc71d54b3148cd919a1d92c91c75b0b3d647e5a2816b1a9d646e9d5950329496466c8d992323c9645e187991386221e72200c16b080129ee44c8a7ab21b509c5f65909a84e3d24561c1151585560eac180ceb20f05acac458f38ae2587a593c0f913992c865938b2b09362c821f4c5732c3d05361f4814d070532b61ef9931032654e2651ccad19450c8e3ea883f06454c06980836cb1e31804c8258ef8e56545ac76d4a727925d0ac74c90f192563862608e7ab1ab421414b58b786060a325afc6f116bd62be24d9044a6031ccc980496d868a25b2154c025055162b63b08386a6bb10249ae58ab81ca65fac53c7493225579625d95e48417038c10548df81b6237a4f4c3cb13d15f7e2f797deb1431eb498a54778f4e51da766c0751d995b9e1c599168aeb15fcb7340ff81fe15d2c45c039314145ce02e988a8f7b01743de510180b244021d8c3b122e5121601c8484a0f7037483d539d83d24e7295dc0fd2575602e2a6980a95ab036c56a550580f65412973c03b25cd626e18a98a6b13317bcc5b585781c2615a959c1cf25652796a1289e4abcb133caf2549995a65262b42c5ef28a11ed617e87b48417073c10554d1afee5342a44d685291162261428325052d55460499550b10f11e439586c0b10b419474384c120bd1c3638690748b031ccc2c0857f26c20dbac23c09700a960e605f9990aff309b40288372a6030d1c2b093d9276d329620e841b2601328e6528ca288cb4edc23257a5844e17dcbd281031c915f96140829cafc3324c3648c8cafab17f4b904ac388f62b0aa00d42726d64314a00572187a6087cb90446593be00ac23257d19aea1b246bc57cf82fa4dd2be6ccc10d92331abe4cd390d9234f2b72c7592f065b924b6c3c912da5db2be3c26d02724d2abe2c32b04d2591abdfd0e916695ef65a586c916895ede0fc8c450d92312abd8d78f18555ebe1e8832b151156c6ad8971eaf3f14fc2a09998af2730a45df95ff16095e3eaff8b06af171d0c3a28c30aefb1d0c3a28c34aecf0cdc606576383f230aabadc1e90f1d34bea1391491a5d358eaef8d62aeb305d415a80ceaea707bc0f6879e98871d143a08c42aea34774b078c08a87b421417048038b8e200a99fc183287930660c18c190bca1ccc97b4c198306179a154c3cb005a005ca44933f055205fc0674c0b98163062964c62b266530ce3a08c3295f32be45de413f827e09b41329750827f0f5c9648373027e4edaba8c3d700c24edc1b6542f8a7250ba51fc3c7147d5d36256862e98671d0c3a28c32ae830cdcb9dc11d283d56c6ad88d1c824b)))) (q (q (ReplayFast.packedGroup 6 0x1b9a851c77d334266cc18899baa13f04fc3bb9663027a1702833c77d133e148a832d64f066603c42915063a1a620c2655c15b02c90db606680bb33760ccc1248296827f04fc1a2938106d904fe09f836d2fce32aa764c887103134b69538d2d0531295e34292a714ae0c4414b4d2f8f56598a689c17d0be2160c28185e6997f0334af14143ad8635aa09fc36d2ed20db40a1813f0bfa609a0a1c143299d3226399998898831b5cac8414398820db46448cbf2ff2050c68985bf0921344e017802d08da121cbe8826931da62c424f4cbf8bfa5ed4b998ca9827e32763388f2c99130f3c1b687b1214531061b6808109f604fa605c039193929a66448cbf07be31023e5d8dd019a66f2342c0b901761c42254d69b0e225a1c62a436d8e764f8c1b6936922ae25b434284a908ce624c84f836d26d225b4a6784a906da0d142a587cb25ee18d23e5c36d26d225b425484710d0a47b41e7836d26d225b4254873b068a00b423986b50a9629a40648710895312a42fa868506da4da44b683cf005a0d143e58a690b06178439d864b0efd1f2e1b68685095217d4bb691570e7645ac3bf8657218d12a6342836d26d225b41e784a9005a0d1453485ef0b06178431a854d299d12a61b6868526d225b488c80cb0ce212a43958479090e17043aa98dc89530db49b4896d22ae0f3c3388685299e1bd488c93e3005e0d1497b933f2eda45ac08a873b23ee1cd428e856d0a9e2c2c2df87cb19fa12a42c68899117618f46b447cbae461f2c63f9309117a62f24acc76311de22646978d228f975c8c63f87ca924b0ad479544a99a2612a468686051a491a169f195d089571afcbcb829e8953344c5978ca91a4a3b6c61644439d0e41a4262906486db4f8c1b68f2108ca29549bf834704d212a42de8959124a289caa883cf0b7e1cc419a84252ba23cac9ca94cf0556110c25598dd2406153434296c5084a301663f8e8520c613148334685a99630143428c0b0cc231fc76497092449110e221816302be60cc0f944ab8e621ccc37192d50e2112a69f1836d04d212ac9bf8c57303611941a384a931061b74c315883879e0db41348a5509564dfc62b93e330361194a67995f2aa21094c4188dab10f662c15058838432192c0af81f289574f8c1b68f2108ca4dfcc4184a9890e1cc439995d108f212a425598dcb1070db41348a270b815f1ea658c1d180a1b3c23f8591113e23dcb918762a9d7215c44c83a50b2231b2655c5b527c65744a1997c708ca099433897d0982753ac6904c059956304c1f283eb18090c0e36c964706060a729f1c26d27c5618e15098b70539277ec3197c686db5f1c13682652ba25f4439886710cd60db44ef812921a701fc05f90d292b32564bef802513bd618e13682650e765744be887310e5219c41b698a313a6277abe8c6ed336e1b9abe3c37302720dac399872d0e621cecae8999caf8b5f446be56e38e5e6014846430386060ccaa5ac5f5277550f6167829ea6eb0334b4351ff868a4edcb058d52a3ab12cca3c9371019a4f3a56cc48915b265aa870d8631cad417601685ed0a065f626adc0c9016e0cca534c18926e9295e199955e932f032406582b906661ba415082970d561c42431d0a1052d13fe25b88632969110e46d86d7337e653a1e7c4430f5229a452b84430f520f3cbe38997319611946ad872d26fe0db482e802f09fd41763d4969c9ab719c483a86ef8e1266e227fc79521ea514c27f86ee9aa71cc479593b6888725ec2214959afbe17bcbba80308887110c86a976d12b2100c0b1815f339e112a4acc4432eda43549b4896d005e5da48ab83452f8e26041e7873b02c616fc4ac844b080e10146a998eb0ebe673423b91d49aa712ac36c99c4955b47fc6a94959930216fc22190d526d225b4bb497c706520cc414782950ce20d149b483cf130225645568407253a12a4ce24aad8ce200b401783450e760efc556875f328e11dc0c480cb31b92ab633884ab0d7e1b8c243988692b30ef4cdd86e90e0a4a72221c3cf0886451409492b904ca0d0cbe3815f155a00c403f80bf12b20a1c869980492b325641cc4aad879e110c8a281632572099493589812dc619c4556844b21ea102ccdd4aad9302110c01483cf25725f1c6ad4443888604d4bea44438886295c1e7837314aa5f1c23295d1335d110ebe383cf14ae11944c0844320ba356c556505d88860d9c13497c7079e295c2328671005a00bc4c0873b0f5a356ccd7850308ee13fc0c6862d0ebe1b64c41829f21ea1adc3744d5b8ce20a3c14a82cf20ba1bb425584691ab54176016802f06526662221c981079e110c19597c5287a0a5a221c3cf2f8e295c232844320ba19c401797711e55110e870872d0e665f1c1e784650ce200b44c0873b333a140c27f818d0c5a110cc41c16302be6742221c671005e43d422186e92c8e0c4cc4159d1889607cc92559cf851e0e4ac97cd2118a22d3c6ab992f192d46760ec8f9aa0bb0f3c95c89812c8e41725b2cb9917522d945dc87512339434e33899b321a61c42377c6710ddd66be33886e70dda0c34cd759cd89ce0a7abb0d7610bc54756c49936323aa1472ce5c66b326e66bace4cd17284e353ace3c77508923922ce2c48726c613aace1cc7f20a9670641691a50dcd2ed65da96b58de235ca6adc02d2a0613ecc434cfd99fa5ad46ad86011a8d) (q (ReplayFast.packedGroup 6 0xf7cc988433058244245cf4b658de22e345d08a7b16c515862b08b6519530f5c2fe982719512d960988e7f0eb20f3c381866b0ac25ab435e86c70ed223bc42b86e90546239c7428b65210e311273fc3cf0ac239fa753c6f116c53a1664686f116e539fe7428c330ece23bc47c88e710ae2d944378d5f1cfe3112742c8e716ca323273fc3df210e5754219820105822bba697cc85161a44e462e4d2d82621cec1e491f30ac131563ac870325e21e5cbb78a84980f0cfc1ef8f28936318844d59131136263ba5b4c3df18892d963788c0516e657545b14561868a4e042b04ad98ce21d6438184732b520a4435d456196ca0f3c1a2976d022a0f241ee83bf02ce5df44738561022a1d9c477880d15ae066c2ca4561988a357c5a2908f2a92066a0a2c3c926d2051456c856096cb2d945b4977d0ece23e44378435180b2b5c100859496d331146af956716892d961e788e791ce2df2534c5ff2665295e5348c073095265e1e184ab2eb9239e3788cc090c71bc43648bb08f97595406747978cd61ba485086bc8d6f03c427f46b3877a10ac255c3bd03d20f0a1b6c6f117190b3e9b8925d0dcd0a66066828c8433433c9784155813200c209fd7b5043104c60aa85bb079e04fc1e483d707aa05542df84ab0efa0a645b4836304da09941b4813109761094273836d02ca33748598c5485330f3c09f83c907aa12ac0aa813105320144094847509ce0b3a351cd5f0b2b1bc45d344ab82aa16ec09f83d702aa16dc1e483d50b2a672c1e7813109fa143413289450e760d8c33583690eee598c34584bb06ae2da42558cdd21664f54ce686e90d6604443518cfd325d1a8e5b486b6895718b4212816525c63a9c255899719f916560aa83cf027e1b6409883d507920c0cb23829d017202dc8588281214216541b7998d02c91656059805102525194a8186ec8953251423a87ca826304c40aa813f0eee1b6c3b88729079e0f54b3183c9059f12a437490a1287a0a72098c1550b76055409f877d059e04c41e784bb079210941ea83d705320994136836316d20db40b28cdd246e42cc62a84e90a450db63af873b06ae4b8c0b0836d0e5e418c602862d18fe12ae7a38fcb1f3e239c742436db37a1cd40649462853304fc1ea83c9079e0a62098c13f06d20d9416783cf07920f5439d81310ebe04a409c84ab005e19cc1b6873531ba13f486444aba0c6218a098c3650e76051409885950ebe1cd423ac67320c50b3e335813f154e12ac0aa86d90d160f3c1e483d507ae1cec351826504da0d8cce582cf053e428437486b90d6613ac23a95cf0a9e62449b0811116d21adcb5a8b648d6f18b4212899718fe3d1c7cf81971e210b3e33582cf1ab65dcc27f86e9216603c40b284eb28c61ac2351c13f095605541e783c907aa0f5c1b78347069219ac36c92250542356c65544ffaee60cca255c13f07aa0da40aa86d906ca5f941e4866b154e1b6439d82a1053a5dc437486ed025204e435b84770061055609f815507aa2a8a14cc36f0e620d1c4314155879e04fc1e4829907aa09940aa84ff0e7609b41b193092b22295c2de842516d21b746779884870f2d2c5a28b2d166a1984a7a429994ae16f41c384ab02aa04fc1ea83c90dba0a641b78c9d335512ae0aa86dd02aa0a642cd836e870f0e1c0aa813f07aa0f241e786dd19de0a641b784ab23aa00bc27f4299827e0f541e483cf0e620d1ccde80b92ee634b4cb982988957109408a97c731090e1e09f877d027a1e5c1b742198b0216720aaca571a5e0f3c09f83c9084a0f54553866b070e4c2410c836904da672c8678b691e5a13dc9b084911cfe159c2558285019e0554ad244ab879e04fc1e4842514ae34bc1c3930904321cec1b18aa704da0f54ce590cf07ae2da433583691e5a124473f989126c213dc25586a30e560434b4481652b4a1c1ca2046a3b39613f4335868b0d461ba487280c903163c8c56b8997168d3c8e32c8f22932f2b5c58d8b49161a243c5824219879e04fc1e48a571a5e0e1c3358aa7084a0f543be87770e7641941b787330e5a0d1c1a4999d23fe13dc5b489970a0a4e5410c822b11b6033c8518a84a72b5d5c32e5065a6120f3c09f83c90cd62a9c1ea83d70efa3cb4cd58129027200c472a828120ca0a5a984c5b514ad30160aa92e32ec1295e09f8a5706c609b4132836907aa0f5c1e483cf0e76301498493952b234a3c24887291e594e569ca8aa2a89b62549ab539596d213fc2128e7f16166244833935701de062c791933f95ae2d12984c13f07920f5452b82650efa500c1368369079e0f5c2ba96e326c22da496a862d084a31fc81652d589fa4cd40c097792899301613283c907aa1ddcb31866b2fa213f42e0862d219e0f3c1e483870efa500c136826506d210941ea96430a0a2da460244ffa3aa19c427f51edadc6167284fd4812b31295e84f836f068e1cc409f83d507920f3c8f6886394ae66f4374977310c547b609f83d707aa1df4a01909f06de47fc39d83c90e5a1ccc398999d09fa64541a38335079e1ddcb31838716d21df4a018425132e01348f6922599ba0ae485998870dd147b6753816502922b5c5a38f291609265e27b8055011a14244cb8e7f019e428ebb99060a13f04fc84f83cf0efa0f241eb83d5027a04e409490a3280620c414b9773337a419401799aaa147421485150d38a0a) (ReplayFast.packedGroup 6 0x4fc8968349002604fc1a383630eae4354136834526fe5db41e493690e7625b4ae88671299e240cc6e868531261504a36851c86c754fc5014347802604fcbb6813121aa43b436396bb02261d4c3d2811504aa0d149bf83c926d20f3c39d946b23e6445c950896d0ce21cd42b688e704d2163444e8899118e22ec1a3847f0d1219847aa43479a9e2d1469c912b1abd09a61b68d16827f04fca9f813f002643bc098413f802616fc1a4834706de09a49358c9d00261d5c1b18cf313be04a43be83693342289c09f436380261d5c8a293530eee1df43b8940306c50dbe134926b193a004c3ab83430e7643b4b5d8347069233cc4ef95910efa5ed41b193530252057cb89823e86c70a448189360869316e400943478b7a004a134c013079e04c487696bb0f4a1d4ccc386c702260d8c13483d526fe3c84cb5867f14aa315c19a83470692045409c84a92ba2354c018829719120a8c18a847b06de0dcc6518cb1332e4ba4663437386e61bd408983870b0220542c888971142471443783a5086e08045884815965a30ac63782012d8d16066b28c3f1a226594330874f2e1220521c3c3dd2ba617fc62e8387227222ec44c88ad0b2265821b7ccc106de0f74a758869086e16044ac436faba617fc1b794eb117634bc2c0c3a510b2226cce4436f96d232321b1c01302621e94b5d873b06c647cc95089de86c7004c09887530e7616f42c087330e620d941b1999d09fa0dba2c0c131002616f42dc87530f4a5aec1e7873b0b0209b49934581ab22323ca268580991f02748334c47a75a431a501c3c9257209b41a2875b083259745018109072d265e15889968027004c8ab8d2c9797138cba1401380265f9c6548012968f1594cd54013802604c49358d2c93ab1d6cb14446588ee1482009c013079e1cec696926b07aa4dfc52a8335022a3c848f989d527c61194bef8b471aee34846288d57188e19843a79268968f330c6478b471aa235845e5931d305934b60098bb4988f2d3c64b998518a263446ab4bcb991e311c5e58d50990b16d4a014c65a0b6044a62ecc8719760f7c61f4c05990e32ecbbf8c3e944f09fc14199bc93ab0f541348a2692b331746428201161913fe2a3879a86e7584c632911286df29541e7836f06e61cb439883470eee12a42c084ff052d1b1637686e70e164f522c0c0b701763d622b0cec31e4a3a92254c28d26ee644a20fc62708450dae15c90f50192033438599830f45004e009926b04d20f540988f21083e1c0c1b58a55299e3a6a20fc01324d63c841ea82690ec20dac52a834702721194ae88d53083e0b4cc3186dd090e322426f851c883f004c935826931aa5e02132c7090dcd04fe1a18399242a04fa11fc8311e5a00c20a2d5c52f42178a09fc343072a0f3c86a91fb052d04f63ad841f05060e52009c56106861cec009813f0eba19ac39a813d154e160209fc013027e5db486a82650ac227540a2413f827e1584009823f04ca09b436296e313aa0d0c09e91450efa47b4254815724a2062c06481e92f5666f2362c0130afa08fc132813f0ac227541a183cf09fa24fc99a97d125c61ca41cc839705065e8211fc561002604f49a9413f802644642b0875b002627540fc83430ec23a142fc823f12b20dbc09f825508f6122c36e876911de164c4628f7d0cbe1a24c8f8f9d031e1b124acc13d002508fe3ad89d5068650942be84fd2d0a08fc1b746c5872e10840c544738e861d0469b40138ac254fc00942c191b61ba2009c56103f20d0c39d8cf305824da41e490d52eda25b413281150252280c602875d2bee0a1cb03950308e657ec00983dd0d8a1bd4213972512b130162b08cf305825db40948a03022a4da44b683c903f230143388d410ec623b484a89592ba2533cc6e86f50d0a15043c2809d218e31fa602c56119e60b04bb681291406435413283c926d2573c83195d1266a52bc5b2c54d31b9280e86a83c926d20d0c39d8f90937f624428c42c18ac233cc1a183cf0e760b043ae828731a6586c81881ed0cd61cd462a98392eaa10a446d80cd2d5e1fce36c968885830f3c2b081f9137e1da447788ed1132425416088e71d0a280c5b28d4f1a7222e46ba42c18ac207e41e789bf0ed223e443788ef1132215c3f988e71d0a2d9468b8b451a722eb46ba91492ebe47e40c982c126bd2d963788b8d172e55c42dd8aa28fe715844df81f9079e1da467983432fbe17bcbba88e71d0a13f43f98b6506de09949b095cf25a926fe2b081f90ec226fc602947703163a14696991f1e472b5c378816b174134b67ce85bb0db930164df856103f21da41e788e71d0a280e47788ad0fe6357c6a78b45123634e24dfc56103f21da43ad83cf19e60d0c50188e71d0a13f42f787f316ca0dbc13297d1047e1cbcbd9423f89fa0994be88cf306861cec11f95cf02ae5eac99a8abf137d2d964778899022a51442b6858d1a2d1fce47c886f11ee22fc47788990b2a301456b86f122725174321843b171a2e5c30483e12ae21fca501c75b06861ceca3b8621324650ac4d585eb20f257c437182652f51158669681310ac21cec50183d73045280e1e781310ac2280c5b24e7f8b9242045cfc5711a01280e3ac87030cd656d406296ad0c4e1af436284230db2433c1858a0296cb0f3c2b081310b6a26c44738e8518661d9c47788f910ae21bc5b28c452216))) (q (ReplayFast.packedGroup 6 0x263e33c913d11de1bc4341884516b2583c5b1497b9f022d4233cc0130cf11fce3a1874516bd19e64c7873921c617e486e897b17fe1fcc33c8c528fe725ec87183d1131e1ce42fc90dd0be62ffcb918c5319321d948df88ef04aa19f442b88ad31920cac2b68d5105c224fc15181670fe5263e8718a7b07a22c243d48a81131e1d14bd8498f87a22c243d48765189a23bcc94884510ae477412a832b262a263c1704b09985e25ec58486798cf246fa66cc5f52866511439387231f2130be4bd8d232e462d4408e8c4c96132c246478c2e94f7438c1e8926b0f5229ec540c4091f9529ee93587a915020f445ec8bc117e62f243a2876511de23dc44c8a7b117e2fb488b8be50e4a3364874526b92f62ffa540c5f52866511439387231f2225ec5ff89b117b22f049378bc915022fb2871d26b24d225ec51c86f10f521ce42fc944b0ec246dc5b18745237e1d9433e88ef11c221142db9141024a31545cb970f17621b74c57422f8f5e0f1c2fa877f0e421c9c20490e332d259d4b37879d03d64b9437193ad045e311c28c949d08a149ae93486f1171a323c57952698de22d62930c6f116cd494619583d105c2591cc6a5237813212349ab51ff89fa62744f4872f13713e4615893191f064ea494e497b802625ea61bc4fd0afa122c999893f03d6539a4bdd1ff186e25ec8f588ed212a23bc42b873f242a0f447c891bf066e095433e88e10656531c17082a3220a4896641857318f53e4657f8bed17e633548c297b91f222f2290ad1eb11de1bc439f8b59174246fc19b867d11c215cc5cb51ff986e25ec7538ec1a3d623b484a88ef115a1cfc61d8b07187e461430286f50f120f744aa8c351236303261bd1eb11da425447788570e7e1d8427e91ff186e15f4999893f1d8217fc0b3866b0f12459c1ee86f512aa1bacc4c92e30546421424586dd0fe652cc6064c37a3fe485427e91eb11de226442292250e5e62745588bc9325230da912d1eb11da425447788570e7e24fc99a81670bfe474c3c4916707ba1bd44aa8b11179257fc6375215960e2f046478c2aa3ff48543358ec10afa47fa90ac5ef23d623b484a873f0f0225b4397865f0ce219cc49f93350bfe1e241ee91ff1d4e47ac4768b230bde23bc42286f11eaa3a145ac961f078e0614a4c89e5009a45028ffcea723d623bc42286f118ae2d624bdd7af12f547ee5f696bd17b147c62be8ec1a95e4cd437a9744956347ac47788571d82441437a8ab092f725ec37891eb11de21145b18b590b6a315a383c2b1094a1c1c35951b786725d9a8d9c4ed253141761a8905c8fdf0f743f7498f87ba263a8d6c8ef11f2211442b886f323145ce48595b8a2af0d2c8a2514b8f4e51dc3ad83690f3651cc312928494931d6c3818a49050e1b641e45145a632452ca63513f823a0d84343913ea25b19aca52512b8db2292288cc93101894426151973ca1df1b24b6997b72c2e2ec286acbb72c2e314a864c287286142ce1988329281a033a82ec67331ad0dee2be905c8303005c0c041fd87b207f217dc34505f5002e1bd800a851319bc14446ef8ce21bba492c67112493cae3388f2a9c7f1d2471f406580b2019207fc05b01fd1c363ac870ca1471ea4b72506bacfe579a1ebc3d72365419e0099260a0cb0bfca1749c3808645ca0c0c0bd0301252e7ac894a9373270c4dc506383a246b217dc07d32bd002e17d800a876301f41d84485899a121282dc0e92a093f2e1588eab2a591f2ea1485f70c3e1f2a2f9c7390be53e7e15889e92fe225542a396f29f3b0ac498d90df11b666ea7c8c3dd0dea25527bed39126d53d6603e80810bc93d1e33098f29e5b0f34b2d4f298b0254ca792c0d923e13c86099930a9d8709fcc6b4e9b87961064a4c99009ac3342c15195ca90a703344294d53843e11526a8d06b028535062fd801702825d1a69fc5fb27a10a261a6828892cb089c2fb97a512c9297e14b8a5f02c934de51382969a5f38c48ee931724fe010c07c81d3306134b615b93d299e735647a48d229987320c7a48c6e99532e347a48ba099475bbc5ec4c8f823a5084acf876299130474b6b891298af2e344898af2989b4544a728339181930de88d835d2b3a30aa5b4d90d17b12b669f88abf2ee2112a52ac16b17d928c627e94af0bde6274c6e854d019641e2501d20524f5277e3be82e884c30bd413049bd83d6033a4b6c4fd295e637434289598a826532481c4e70b81205668e8d030936334a3f9d31707560cfc5e0467f8efe071411087b08ba71ebc9fc459188424a122c0c0b72d0510de8b891b70c05107e9b894790dd50f3e2a0853f0f410f263358a30870f13dc0674129825204e40184373812614341b486ea80231184008954486df524cb81870330e10da63858709019d0d8e3ac94490f3a1aec0f8974c827f1d64381813f31bd0d263d487590e06637c08d879d0a8a104c317413f827e43721a3c4fd0bde24fc2f2872f0f1a52ba1a1c91b186909b61368c370e9a3132136c74f0ea234fa09fc5d32b6504c620981868027004c09f83c9068a09b40988013027e0d149b4873b12da2b6486a426d850e605cb0d413f80260f3c39d813f02620d0c3ae82872c36634c679903102b260e421489bd2a06033418987f30d7904fe009813f07aa4f8cae898de827f315400940c58f4e1c0ca5b811b018a0aac20f40138026) (q (ReplayFast.packedGroup 6 0x26e44808b9131fe2e8a341d4292a5633a42af929d17a919e637880c50f5e42942e9ce851d4e2ac45db44a587a6354a1b9d1e52d964b121a1c9ed27bd08be1b4973e830315f4a128739078e0dcc99a893f0ba608bc0c290b701d62792062c013018905a623d8688818b03140c08343094a05a4503838282d312941a181690d9e0494b0b8af3172e55b42db8b8c894b05a406281812e3e24c4934434382d203140c097b70de224c45b1418182d2060406286c9158e1d84b9183430cf2218c48783370d060f2c1588abd1e560954b078843109a0e1425297c5163e0d4c38344a585760cdc1f59277122a447cb60884703961bd4179853901c21294568916e8d071bc45d08b970cea1a0c57c490f830205a40628ac72e3e1bc40fb8b5890c705a40c080c5158e5edc37881f716c519e61a181690d9e049406284fd23fe0dcc33c8a5512f6218c97886f52b72447c482825d108a315a33cc0c523fe3a9a1b9c5b1186d0d0e0b480c50d922b1c0c08cc70de22df40fbc3cb05622af43838f2b14d103161b9874502d21b3cc5686c7030207dc1a1949331be339c938943f054613f40628271092619e4487898f210e502cbe9498f990631ec8da8c86921f442c5884679996232d4ccb9692868716dc4c741f786860dcc3a281690d9e62b40c0890f15ca19ac57081f716060f7c33c9023141d2c0e64186750d0631ec57cc573295907de33594af312e1bd41518af9210e07dc42c85b721fa244c6914af9a12e3262570cc61199a2b841f98cb5295e625c37a82a32a992b960c0837302d21b24be698e91af10dce1b98168921f05a41b9818116a22c4458d86798d92243a0fbcb1503ee52ba1b9c6c703020dcc58397b7181a1c0c3358ce7295e031461a8c3b17ea30fa1b9c6cf315a060460d8c53181a0f9461a95d90b7630fa1a1c1690d8e060457f8bc10e8a0dccb8f8bcf17920d0c938885904e2558a1b9c18102d21b245e08bcf1792243c5ff41f790ba1bd48b9416982d20dcc33c81f7237e09541c187450eca23bc42294e9022a1bc44bf8c57172e20ec6178ba0907715d42be93d913250dce0fb87450eca23bc42b883b0cf253a48df833703020dccc638ae5195a4892572ccb50ae632c21b9c1f70e8a1d9447b88bf11de19e48df94e9107605a40c089b10bde215c12a811d066e1d1433e88e10ada4cd449f97b30bfe18ac3148167180a44e44738c61194e2ae498b989905460dcc171483b8cf207dc3a281810eca1bc48df88ef04b2215c3a28b1b1622421c1ef95390f8a038441d493b84aa0e0a33cc1f70e8a06043b288f911de22640b4867915fe295437889af179e2d6415883831e5624ec5f9960114d30d4c58f493b8de22d641e5893b23f63e8a52ac6f123fe2d6233cc18103ee2bfc3a2876511de215c1a1cbcf17922c5452a993083ef2f040b481f706850e0e1e582b129e202640498f2b00f64d54a4484ab194a0da427b86ea83ef06043788b0718362d8c0fb83cb126230ec625960511de211444c913f185624ec61f8201233630d21a1c1691782060460d81f718765df46068b0702d646dc0c0876522a223bc08e8857115a30ac96285b5068631720fbcb07136213f461f977d2bfe08046158a692bc105a60c0816903ee19e41c191bf04aa2af451c4383830205a40fb86790e8a06043b288ed109a0cdc1c286f111f221bc84a91bf04aa2af456b8b7d12fa0e0a55ec3cb0562531ca788f2b00f602649aa9489197e416a33ccaff17fe1d143b288f910de23b484a926905762f3c4d689a907075504b8095b9326a2af20fbcc53030205a45e08b07183647ac47788f9108a21bc75381f7023a30ac8ff85b51d8107de1ae8361066a09548a24169830219e415d8ae515f21d1419b94e90eca23bc47688f910ae4254426886f160605a46568c990e8a0e14b8095b9157a550487580e105de14e40fb89ff22dd05a63a2876511de23b442694e9237e096412f8c61199a215ca9a83370e8a0fcc558910523a65a541c1865f0c0605a447080ff10652c0e0c087450eca23e443788ef10ae46fc5818b1b086a10cc0708b1125b2421a57ccae515f22c1c6068c53235a47aa57cc18118352b960c08bc30eca23bc42b8bc115ca35445e4993114aa2bfa572cbd1178a2ef457c8ab102ce630a33cc1810cf21d9447788f9108a215c4378f230de22b94a748b7d16b62bcc656921516ed2d6e58a8e8495cb2d9c5728b5d32322d6a791c1810cf21d94477885717823e0457c8bc91e4664c27c0c85711ce354658a8bc899e753c48a2809926a9330e879851f189b02642484c2f8ae65c1257ccaf917a1300e15886b296bf0cdc330994296132d54b5e8b5693db0adca4446818bfe668a33cc73f0e8a4982117c57d13da43ca0c0c0132efa19e436786c7045e0f4409285bb03021ea4cb5898f0e0619aca578362830319e436781250b76060461b862d18fe1b3c092848b0d0240e20c0c6790d9e08bc5638125131e19ac0c08a8105623e44795835326aa026458f94f095031d9c47786810d0622646798ca33182330a0c0c66b0bde47fc91b84fd2fbe64dc9789897055e00c40c088db26c658724c7c6c92b6108be33c898f045e1b1c36781130f5229ec43183638e0619ac1b14a7b89fa637c877422f8d9e044c3648ac70d8e08bc673971f19262d2c69e8e411805263e4c790d517fd) (ReplayFast.packedGroup 6 0x1892124c94b018a06443b082490f620dbc15d809b2156283e6cb921d1b0d18961e682090e5e18921b7c24912961da447690950de2239c7538a390b2a594c5cb4249818a17f43b08249026e16dc58a83d90136283c0e198df18d60dba58ac0c50bfa09242db9403026e15d45af8b150eb21c0ca4998df18aa0f24696830909ee0f349ed96ce96bf1ce42be941909fa4cec49f933502f620c4a57879333392c5612485b7024a1bc49348ea70b2a3d545d08b5f172d283e36e809b05761b12124c24932f1281e3788ba12d7a2e323f9c5fd079a1fccb06820890c7263c5ad89c08493031412482bb0136283c362ce7b14063c22124c0c510c6092436287f382fa0d1a362c76911de226437892691d4e32a434391be8493218c3f984fd31c609243628243048e54f49ab47f38ed21fcc477424998aa5fd4124486390c6095493491bf1d4d218e0628b150ed223bc5038fed2fea1fce3f98862962b0f34a3587270e463824bc496f709ce050c1b48386940f252c3b488ef1132215c37888e71d4e1a1c7428b1519510926c31829d0492564a4a5c01300c51a362f8972b1295050e2b2915880c7031410f80630d1a281a031c0c500c6050cb91876711de226436781250b6e17f4b90811516ce53645ec914917c92d9ebb191491869050e10f8ac70285281e2fe809b1c9227b619589ed140d187e395861e96bb033427b8ab1279d2d6e0bc8127037d2d1e31497c2961317f457cc3d324b23924093976a956313dc2a09844828717f41e987a92cfa1dfc2278455214a429c182841302862be401581272fa213dc92441438f52429487c822f249d018e06280632f82031410f80630b6a050a202c6dd3051050e06283d300c6052cc12840502860d0c2bf84892cf5052e0a096ce82872ac403180c5304a17f41e9876911de23b44228857168e49640df809102ce050c584850d25e2236c0f5890f0b2619ac37682a325e21bd439c8589032266740a58a3922ce3d9418c8bdf1a5e31d2584c143018a0f4c2fe8b472d9e018c202982514d21674b21872b019632742fe85b7315a2c2c25885191d1a2a1435586e325ba0a54a424143818a0f4c2fe8b47037e5b3c92c8ab100c61ce43b488ef115a215cc1287610ebe2c242868143333a6374065979c8287059c418817b1d0a3a9c8e98142961303141e98b4700c632745848a68968f018c09b80c48f2f2a1426f879696131d842db98ad0dba12d45858e8c960742344c54a698bfa29a40df440580c60314c1285fd07a604dc2db8d3f131e06fcb328091080a2c0c0bc99a113712c0e06283d30bfa018c09b9665037e34fc558842d2f3a16742869936880b2ac406283d30bfa018c09b81bf23b6263c2db8b0302f21014cd099ba96072ac406283d30bfa018c09b81bf23b6599469f842d2f3a0c4c2ce850d0dd52ac60318599018913fe69384fe94d35e7480b4063818a018c5728ab08d1b17f4a0883d30f5255ec86e87270d1a4294856809b272e39240818af914d2114257cd76b295e1e6499a468d8f520f4c20496f72cea59bc346879c95cb1ea4252c32b09492ac6062821f15612b86570919d1e9d2b860e881d51ee92b6607280dd1ced2ac60318ab1018a2b6420990b306621024c0687a9214a08ba56cc0630f5212940624ab180c653040624a69aaf61e7c3ce81eb060e478ca5d909a80c7031410f80c500c6026c2fe8e4914d2476c195928c94d3281c0314a559f3e485a507c4e709d2529a503c32b089527b68ed928c9383533c37482b7006126e646d8386931f04ccb6745d389fa02449a69357168e5402031c0c5043e174c06285fd07a6018c39887230ce619acc758327087a0a5caf4826e922b13dc94e432787a61cc4bc486730ce2548c9ef832700a24962193c6730ce21cc42fe99672a461b94290420989fa5c72031c5d3064e03142fe83d30c4a018c0ba81bf022a03143b488ef113222b45b490d50de22e345d382091741018e06283d3064e174c31285fd0ed223bc44c86f1122a02e405d809121f20cc48358063089603cc08a813323b61594cd999bb024a621c58482550d8524562e986f1064e1da4477889911da03149fb83d30c4a0e1c37a88db24d2245422583dd084e49845d18bb31e8e2e4248ac64f105a13dcc22847b19510e1e37486e7056a0e1a312c5fd09fa52bc9898c191381174e06286250ba619acb45876711de2454b4588638de23a14934889910c5245639784fd266a24fc0d293572a02138c85c4625864e03142fe83d3122a470c2e9872f0e461ca43358abf2d16499c3b286eb11de13f4312497b89fa52bc48788db31b9245606286830ee6608419385fd07a624542e9872f0e5219cc335844b15b24e4c37594db037e61f4093823e922b031419385fd07a6174c397866b266a5a2c3b2862511dd243e2fe84fd02ee1792312d68b018a49a445688990de21894431d42d0d0e32a22e9c6f10ba51a0e1e9844e8cf318ec702462596da2dbc5bb820916d50c9e06285fd044e19e4312809b2c22392434181eb064e33644b24625818a089c3d785fd07a61dfc853872122621a0c31286272166282c9ae995301222592341d4292a5633a42af8f508cf35ebc33c4327844e17f404d8e4903d650a419385dd251a282c1858c468cf3031411387af0bfa0f4c853876911de226445686f10cf21a0c2ff8bd507ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x329454f4a4587ba044c67c83e5193e26045e987ad27fa16e45228cda9c83327c1f28c6699eb1d2c1c09737225d31061ee98a1193d29166698e41164907760ee91cc9197004c5e94415822633e439f81f90eca23bc465841519e9232e08981f919f21cfc3b288ef19e22f4c3788b83148a19ac04d88cb04aa5cbc3618c67022a32947c1921725c24e5a20accf10cc2044c67c8bd30de22e0c0fc88c511960954b9791c10d861a246338335022a11ec98c841503f9232e04d81130ec2298ca7882a32ade65da3e2c899108a44fa364c3e50d9247bcad786f1084e24043e280e1039e0be446542198cd60864620527781ee541a937c60b293d49aec5f9244a4cb038c2aa526180be01e429787e4974b33045a282011abd2dee5d2820116f5497639c933b2259442673a8fcb9cf2171c7264d6399fa252c556caad1ac634ea121c243002609ba518c3cb0f52102452a8fca921717bc518896c8e274d3c398989c8d671c6c88487128c8f242c8e64209879a17c427e820926263064392872f0c8e1aca7b3d0cf1ece5c3c28c5255ad5212c2924c90f018548962629026a43b1aa49eb51fb81ae65627d7c52711f525ae25e896a84f33ef406f82351f5e3f0c17e91fb0d1609e28fdc25509c24e8c9b88fbf1f7647ecb8780791f7a14ac01c8fb721c248bccb698610f9a181c90ac87129f547ee138829705fa3f0c2a5925d0c9e438408944a18fea21dc2d2853509420c828edc03b00d248bc06d8fac955b358c55651c383c60794ae951b585560b9a1e4c70307913a0626784c31d014676bca9482a2e7005c980516d860a444a62cc0cf24a6078c62c515180b2017c73951458a7214dc82151318f4a490a892d8b12319447e9d193d70f3543be72b8a031dad438e38886e8a1ab1bac868c5410e2142ce3ba93f2a15b00ac00b826ea0b73fdc29a8ffca04707e42134fcf8c0a45b27d1c62f0f352eee7d1936a88532eec2144faba94e55444cf4fa3a24a509a252c7ad09493e7e2a098dc9f031cdc7c04f858a8a19727c0c7a521552bb65768aeb0c2a2bda7b2ca411ece5c3cc224f47adfe1e1a791c5ef09fa5f6276cd58d12113b0e3d68ed9089d2d265a48ec317f13b660b083929d87047468d4ec1a792147a753c1a905c9396648591de9cab4fbc90045698ad25e726a9d4a72e8611ec276958a9aa35e0c9b74a858e062a126a0c3d1145d04b61a59319186e4d3c20a8d2f1f3a0cb40964d2f8ce205e44188b1f012a53c24acc0bb09ee25649e74b878696100c1e38b869a275c6c3c44ce998ee18bca094c2f869a30ba66cc48d012e4d5a656c34d04fe43449f8993e980b18045f646bd850e3014a9283310d7932a61e9821f131d32961a5931898f715bc3a6943a98eb433ca7f852098bb1a1495340239cb23b647d58fc500463f3a35ec66b0d79315e2bf8b5a932f0f2c4cb4c378696106498c4c2f84c6652a4dfc5f9137e60d2606d335295e625c49f934903d654ca602c6d930551eee0ab87ba97eb4cd427e824897bf0a1cb0d4bcb881e31dca3b924b18d12f160c9920091b7013c13746bd8eba0a1c36c88db0d792f0e27b93ce977b0d2c7614b678e7215f45b38bbd2bee515cadb4bbd8e7215f45b393d90696646a5d9c333216253125d1c2af0d192dbe2b38093065a65ea5b6c0951a812dae01a8a2096d3005401484912f692d9e39c857d2fbe515cadb8f8496cb026409d848f00a92d6e24494cf09f66642540c5f91e56122427d82d70a4129ee210950e885310a462c4a398bea5ecca8580ce941f0f34b2589db0685281e27d84873089218e1e685fd10c5276e24484fb3089275e914806e92f71244cd596ce86e7211442b8372860717f404b956a80af015c2da80c50606015ca1989d701360f6415d81910b7625ec50794d493af085432c974309ee495455c82ab251925ee2fe90c70a464bb427d99aa8d9f09bc12192648d67431c37386ed012254ca181c057018a0c0c4ed85b509fa50cc50989d70abe159c359866b140e4bc44bd862311b51ace02b894b018a049436787610dba12d42da89d70abe50cc27e86b30cae19241e69335121e1cac39793ad152265f24ebc4fd13ad284e6898c9c940f2a9c11085fd18aa637ca4983cd16b613ec15b898f0061276e02b85b506060494367805724de1d8c4778899140d1ace110898f29aa1244312ce1f1c2e13046c843258e5e20c40bd893e860716ec02b424996ca1b9a02bc0c50606026c00982490d9e049402b84fd17964d5a02bc0c50026092436781250b6e0c0c04d83d9158e1894335977d0ece23bc42286b300ae026c12a82631472485cc4e832513b51ace5ec8bf32e124cda02bc09b14c6127cc449431055e276cba197330aba015c243848d0d65276e04d83d909ee13ec9ed8ab9131e1aceba580308c4b5c7c50997b686c713ec0184303818a252c00982490d8e43bc335830314f613f4a5798970c4a672c850829b13b65e5ca8043039296031400982490d9e0494877977d0b6e2b1c36383030d661ddc1e6836315011ace5b3866b0bfa1acc13780170266263c6709747042226e2359c5fd005639541408245048649c414f86b32f0e0cca5b3c66b13b654f4140829e860719ac2fe829d2c8e0c0c14089db01da159467081432f5a502409393c8962b5a84248412f84c609ac0978b1e947346dc1ad436f8fe6) (q (ReplayFast.packedGroup 6 0x413481f87b5014a0e3c7fc40ad843e281c48b806f0fa6207421781910202028431c8205015a07240e687cd10e24624011832b0722118405280b5034e18b21c8c639014a0dd405a81ff0c6a15248138f951c020e3c1c8946f157e3fdc8b890068203087c4658fbb043e281c48b806f0f9e1f6c0c893c1020224642a6924b00f63b5a48cc21f1f8504060c8821f140e245c03787cf0fb64f040808fb91dae152403d924a820301bc3e68877043e11843da93a71f520a4c7e040a582025f52011ca071196087c01180a501b6034c06f8fd51dc201ec92585490a9a3f4c7ec846129ee473c9d38fad05263f5a011c21f02ca281c4658191066201bc3e687cf10ee1f6c011891912da01f40d4924b104229142a48fbb27823b7423087b5274e3b4c1498ee292db2464011806f0f9e1f6c3e688cb043e06441958329149a38e454b8b25154625b2592d3c11d792a8e522880100b207440b69305073e0be412893c11da92a5e10f8fba949b246403787d7112a1f3440087f5043e281c46585ff032201ec92585250a9229347ea8f871eba3f442aa81d101fa399c0b785a32afd293610f806f0f9a21c40de8fb8923301bc3e9881d032210bc102984903923d3c03787d3103a0644217984900461f3c3ed87cd10ee087c0b28a0711960cc403e81a9249620842a48f7127823aec75a84610f6a4e9c75782931d71008e03787d3103a1f3c3ed87cd10ee087c0b28a0711960f4c0c88331065210bc5ea94c3089e1dd4a4885490a9a246454b81a9004661240e693c11d65008e522802303ae25b69e08eac80473f1c7e2802308c24e9c1498fcc9233530c1948a0706622f5410f83d3089e1dd4a48854d0a92149403787d3103a1f3c3ed87cd10e205944658191085e081448c81a9148a25b47e381bd1f8929169e08ee492db016417f94cd260a3b7a48cc06f0fa620740c8842f040a530c1948a0706622f5410f83d3089e1dd4a48854d0a9214943eb88950fa201644658a4512da24647af98671ec129162ab8fc8940f232c10f8191085e032c0e381f103d607bca6198452a5e245c03787d3103a08147da842f00de1f4c40e82050f9a21dc3e88059065225b47ae89191ebe3d6cc338a7f30b23d824b6c42f00de1f4c40e82050f9a20043fa87d11f723eec7bf926123160fc40b6491781b6037c7de48cb8102151492581f117aa530c27e862c90bf31443fec06318891ebe2e1862c8cbb01f4060924e8893492c14b4403989e253a193c3270816103c0ff97af08060304040807f25364f3a201c22d2f5e0c9c206840b081e1ebc0ff8403089242cc9e787fd0cba153494d871127aa621a3fed3cf0a82033c34299cb310d1126193840d2496100c11697af08161ebc0ff93cf0bea1122201c327081a100c11690b30f5e102c20793ad0cba1514bd34403864e103446543278f5e07fc8b29315122e08b4634877d0652100c5e5832702b2492c22493cf234a3e12224c82d0a9a1972201c01300fa009c03f801500f6020456386ed04de623c14983a12f22258a1fec6dd19de3d12193c1ff07265eacc7c8a2683ff0f1c2018917059a0ff41e3834b303228bc0ff9399056a0adc2018b87043e32a419393df0dce43445078a070b810b3620182cd0896114c1fe83c70696606451781ff27320ad4b0c87fd0dce1ca42248a4d249a5404073994c8ffb4344342994c859b58645c38bb5059a0cc41fe83c7069660645179399056a5864b0487fd25ee478c31685d532991ff60fc960908064154149839310be568a166c3fd078e582420185ff059a0a3c1c98c5f2b4617843ba8161089d0b362ff96192c12100c3fe81df12da07e442f95a303120e4c00b829328ce3fb478482cd0d89217e1fe83c70696606451781ff10bd25b61a585ff07fa0f1cc0c8a2f03fe2e1c67e885f8bde112448547fd8bfe0cc41fe83c70696606451781ff27320ad4b0c8403089e1dd422486e721a26532224c72f0e52178452643fd878e0d2cc0c8a2f03fe4e64b0c960908062e1c1cf842f0dca1b8c52287750f5e536c5928c23170611241fe87fd1706308c1a598192c12100c55147fd86ea0a4c5da81f920b240bc7e08e7b12da076c91680db2b4621843fe8f7687fb0dd481690571fd63efc0e682ff07fa217c3e8882729e63ff414990551cf207e4b4880392df92e0eb049399056a100c5c14c2388065a5cb048175069660649cc86e30dca0cc41c34b25948a1dd49cc9619078e2c9461184492bd2090a611cb2508065a5a592d60927320ad42018b251707112c11484f717c12c961a598192c12100c1478aa3872655a4ad185012495291620183c7089e5824226834b3032077c465c4f724951bf617f8539245a1e0c37e4141828242322f9c25531b11056164843a824b291467b85f3164a0494a9f84148be7232c2f98cf0953f44748f245f38322291467b80c5022607e467c91eb11da425454f8ceb0be65be48a986f50bfe668c6718ce48be72914089819119ee031467c81f923d623bc3e28cd30de22e0c1ee85f3194a390254fca450226064467b80c519f207e48f588f7117e23b484a86f117062a7c1ee8ca518ce0f9464f832b0896336c0fa935a953f291467b96f922a61bd42ff860533463392522c11319f216f46758a450b72336c71f8cd2948b2a8c0898cf9148a308c1f58c40948b0f745228c6719e2) (ReplayFast.packedGroup 6 0x149c2aa86390e064d2267bc5d9217a1602678cac32a5e3fd41238ffb0106376c05d83151cc203cc672864d2186497c2968ff9200229042ec86b099d71384c5293a29587091c7fd80bb016e02e47fe852b158618ec7d492571cc23bc4672ca97048e3fec06893b91ef5338e633888899a7224c654ca9718cd327e371900095872b0c7fe4c69a0021b8c7f74c678fa23dea561c2471ff614ac54b8c6711261f446348ff101d22b0c7784c69952e642c7304c67952e091c7fd80d10aa9310602c8e6098473cc430e8ff897eb21c4c2e4a97952e02ec5fa92fb1fe92fd61238ffb1547132c7304a97b166091e0758ef11cc249ec12390011cc203bc7d480eb1de203c47f880d10f9a1f3c3e888710fb62a8c25d8b8317963cc45fa8ffd152e30647fa84cd1ffe1aa4a7c937108ae3fe460ec53109dd30662cd846733552a5e7308059006a2a3482d805123f63fbc54b8243057602225face61006a2fd45468051007e02247ed82bb057e090c7f74bf5897654bc7fa921d099a3ffa30ec191032a3e24081861c9547091c80080ef1f5203ac77880f117062f2c7988aa309ba487414f4bcb8f9e2e8e3ed945a9707073c0e68ffd30a63fca551cff70fa6207412390011cc201640778fa901d63bc40788ff101a22a8c297905b1ff21924c298c6b1fe63e2421892b495471f3403998571fe6614c7fe8a4d8942057c7b142479cc203ac778803501a2091c5c18a8d00d22e0c7fb8537149a3ff40788ff105e6398402c80eb1de201cc0778fa901a21f3455188c103923e225c1ca4d1ffa03c47f882f31cc201640758ef1006a03bc7d484dd219e3fe429990bf1f122a8c93d4a4d81e23fc41798e6101d63bc401a807301de3ea40688a4c95873dec7304aa38f9e1f6c3e680f11fe20bcc730805901d63bc401a807301de3ea40688aa330ae23047f981cb1ec604245614b2587723fba561c089010e0afc0c893e11fdd2a8e05b80b9016614cc7fc85dd275a160254bc03f1fb5091e54b8ff70a6e03c47f882f31cc203ac778803500e6034490d80ef1f5203ac07880b71bb6073c0e681c903963ff47f98f891ec61924c3793a5269217542ed928b02be106497197851e3e091c14b4a9781e23fc41798e6101d63bc401a807301de3ea4068952f1ffa293629c81cf243529166d4877e94271cdc3d2946a8ba71ea450984fd0ba6492485290a70dce1bb4b9c95328ba7088c2e9487f81364d5c0bd84fd295e3d34375872f0e621c8c39482ab127e21fc9d782e8940f070c15195c28f7705f415887ba8c1f0ce43b48e312b2e183c47c49f180262f5a4dad1e51086471419c83d914c6127c1518315075656140b381f5182125b61ef84b8925307e4480417b82f6161449f491987b20ba417080951745245e87497e317c9004602f80790021232eab28bfc90ff17f4ba192470bc120de4188bf48fc717e4b2147bb93e254da32ed5192eee1baa307c25510de5a3a25cc4b9022a47944218845238a21a47ab927e897317f404d83d9272e070c0fa9944888715f479143b18c1e20da1c8c3d126320ac44aa89e91d563cac39683c12752151c7a8864f076109ee9c297b884f304dc801834f0f75094660e8057299504061889085337502d62b8909311de22644569149158643a2033c03501a6019a056c45b00cf4efcb6d8086801f164c24840078e825a7cb0240058a6e1a6c0039289001e001491a84a280474ef401784b88003087c1948023097602b40008067052a0a4c87094e31f4e395c13c8fa880cf000410f8fc10652087c01184bb015a00040338101016a131c2618e5c816b3f4c2678e5a80cf087c5638fc080030ca4198821f004612ec056832b0002245c033854902024d74a1489b480cf008c194821f097602b467f96fb000217f421e40018652087c01184bb015a064421782510a4a15242a6827b00b2036c1c881cd040a019c40b800111820bfc05a439184f609442a4821f0652008c25d80ad244a40aa13dce6f04a215242178329043e232c01184bb015a15341c880e3032207348ba881722a239f473a827b26090e4610f8329004612ec0568e7684f70bf417f8e811cc60a4c2214251843e008c25d83d3089e530c5ea89290f5a170205ad0531cfa131482340ad8a7e02d45ea99568047232c10f83d303220cac1988329085e008c923853f016a2f54a61844f216e1dd4ce38ca9249e01ec0f784dd038e13a4316973918321cacae7823310e6434412880ad014a39bc7228e691c9a03f43f140ad843e02d45ea90b71f7602b47e140b583e2197486540ad843e395c92383d3089e671c2898fb70076116c26e84e900da3ee47e087cd10ee4e9a052c0db24124882011c0a50046087c72b40a58046087c0528e730a92040403e807b017a50a49fb8e49016a17c431940a5815a008c0c8842f072202ac53f80a510fa207473b9175039a39ba055ce7d0d1e1a6c73d82931cc102960f880ad004606442178a7f10fa21fc40e9177015639dc8ba81cb014a3912055c0ab22ea39da055c3750156072c13d850b9c8a0e3c730439187221a2c53f8879110e142a48bc82100f638e21c8d3932502530a080c8cb043e0f4c2a4924b03e2113c3ba952f0a3102b601188cb1ce9008e465821f03220cc4194842f140e008c48b806f0fa620740808205039a07240568f97205201f495888210a92))) (q (ReplayFast.packedGroup 6 0x6a41b3cef1010e1f743e882b91ef50d961b39514869b00842e042b980ce3fd40448aa3151a66d47fd406785723fdc32085051ff211842898ef10a2200840af8f631cc217041a680511bb666ac2ad8ffd0b4a336c2638fff0ede1db43bf91f706ca051c0c881ab00ce3e222adc55b0c8300840b18fa902be3d8c73085c105723fdc7fd98b311be16947fe99ab022611ac2368c0d306518760b18fa88b0339842898ef10a0a3fe42978461211649ea2adc089216d0ede9548ef0869b00848b942b980a2008490142458fa6036c90f8fda804316dc1228ffb0b363fd455185891cc200ec91787cf10ea0084240824f9fee116c123d0cf1ff109160b18fa90b1202242cd8e611fea036c1228247336a2a32123c0db048a00ec03487cf10ea00842408ff708ae49e2122c03b097613740348ff70f9e21d4010420da5c20a7a0eac1611ec505be296852b20024e847fe40899cc205bc7fe80891f52091c7fd8a9711e64882059c059039e14accac87d1244102260b78ffd0ab602ec05b80b924ae03b47788ff101663cc4106880501120aec15f8cd31fde3e240ea824f0572065c07c9262811308343ee80b7017202ec92b8ef11cc200d40688088841b02dc05c80bb24ae3bc46548e60816702cc0b78ffd2e1a3e240ea855b041a091405b80b90176495c77880731cc200d40768ff1048e3fec0b78ffd0a562a5c7bd91290f9e0bc417687db1fe63fbc1da82b905762362106c0b7017202ec92b8ef11cc203b47f88a971fb6082e7bd82c7240902ce2e1820b041a3e240598ef1032a065c7d48f3101da0d340278296869b156c2e1820b041a3e240598ef1032e3cc4082816f0c822b0a059c16f0ab61ccc2e1820d0c8217a47c4820b032202cc0738fa903263cc40828049307e140c9db420d841606441238ffb02de3ff4295855b016e043c1db81871fe60eec0ed8fef041a3bc407480e71cc23fc47d491af0c7610c440e9714841b156c1058191021e02dc0c383bb1fde01dc1db8ff305ee05bc7fe81db1cc2091c7fd816f1ffa14ac54b803530c1082e54b820b1de208347d48e61069a05847b1861d1cca16047c4461d98ce20122c0c0ed1fe2398454b8cd311c90d360b78ffd0ab607540ec81db1f123d8c7f9838b274908360b78ffd039e091c7fd863b01a20834103420b848e3fec0b78ffd0a56156c54b80d101d2039c7308ff11f52016431d834d2dce3fcc225843105e2082c40b8a0d311a16ec50e434d848e3fec0b78ffd01ce3ea431d80d11ec662e4106c81b0fa231a20b7c55b152e091c7fd80d119d63ea4678834d1fea39848ed803b0f9a1f3c3e988010fb620746728f89041a551c8e482071de218e407485811fe2170c218816f1fe603f4611420d869a3fd454b824719d639848ed87d7112a1f4c40e855b1f5233c47fd80d10c3a3bc40748ff113f6160431c98ab041a4004218986d1fe527ee30e8ef119d63ea46728f8903263cc4024855b020a0d347fa89fb152e091c73091db0f9a21c467b8ffb0166170ca7d8ff908de4edcc87983e99cb0d347fa8a97048e33ac73091db0f9a21c467b855b1ff602dc08781892a86339230ec34d1fea2a5c1238ceb1cc2476c3e6887119ee3ea42ad8ffb016e065430e8f891ff2043c0c48da98b8653ea67bc191069a3fd41238ffb1cc24abc0488ef0869b0d347304cf1839a072c7f98c23adce3d8a30ec1990c391bfe3f68f88869b33ac7d4834d1ec6072c02c855b048e3fec068952f1fee14a437f80e91fe2308c3e899591fde093c678807900ea3fe47c4810f2a3933c62ad8ceb1f5254bc7fb86ff01d23fc402c834d1ec6072c1238ffb0a52034461187d132b23fbc1278733016e33c47f9987720020ed4c05810f28c24e72678cceb1f5254bc7fb86ff01d23fc41238ffb0a520164c2b87cd18d10d3602c8ceb1f52156c54b82471ff6034405b96e70216056c7f9834d02be3cc401b952f00d23fdc3e685290dfe03a4a8e8ff11ff201e4c2b4ceb99d63fd405980bb01724cac7f880b724ae3bc47308a971ef61f3c3ed855b0e5a1ccc6ed93ff007e0aec7ed805320cd33ae05980bb01724cac7f880b724ae3bc4730855b0e5a1ccc54b82471ff6376c6758f89255e4ffc0cb82bb058e3cc47ed804f20cd33ae05b80b90176495c77882471ff602cc9958ff11cc2334c46c87d910e219342c08c6b19cb170c6724cd38ab61cc439687330172376c15d82bf19a53396a7d8ff899a753f47f74c699cc2308e54b9220958706440098146910b149c7fc461d8c3a3cc22adc55b1de2091c7fd8cd31fee14a46728e608dff3bc47308035048e3fec2948a9701a232a43ee88891126155431c85810b86034405b945b010e5514611455b952e039c7308fa92442091c7fd8ac319a63fdc0738fa913f63fd40748ff10a522a5c06880bb0f9a1f543eb8885107e22542ad863918d23ffc4758ff3313e1e043cc900115121bfa634ca9709ce0492506c3dd0862615c2258a0c93f739847fb8a9701a200ec03487d70fa222541238ffb01ce3ea40748ff10a52017c54b80d113f6156c7fc863918d63e2403a81c930ee65646344cd3958602ec6ed8ceb19a63bc4074829e99a7376c05d8ac32a5e2a5c1238ffb01a233c47f88e6119a633e48008cf72d621e4c3274cf98a5a155a67bc2471ff6020c5618a9701a2376c3588cf71ff2) (q (ReplayFast.packedGroup 6 0x68e0108f31278a2e8c3fb419580423cc4284815da8b63bc2056c0ad09b204a42fa8c748253119c02684908167008479881ef03ca07ac7b18fa91f12064cc5c40ad9fea18e47fd8e61010a06b47fc4085a45e48a47d740418a92433c52085dd09c249c431b4021834605740d58085004239840598ef1006a034c31c81291ff619643248fa91ffa073c0d98ff90a62116c0568f8903725c540208195111101062178ff9008213cc2e1975d03d23fcc2188d5b1fe106e640d81958fa249ea056c195015906ce0d1815d219d04a60ae81a31cc204a42938246810b02cc7788e610576021425d93fe810b02147fc90cf034502160428ffb0576008473080b31de200d40d186390a4e3c9409484bb035730647fa4085857600840208e6101663bc401a81a30c72376c32c86530c92195c26e8fa91ffa073c0429331032a3e248679279020611c4c5440b3811200840208e611bb6595c0598fdb007206ac7fd86590c921424a6a8fa91ffa3fe416e82d901b6073c29880791fe23fbc176921a835700842fa81a30a9e06ac2d8859b31f906ae2a780210bea068c0d58519035b16ec86741ab8092068c23384d9092102ce0108089008217d4b2b81a31cc2376c8dc82d705be06ac9368ff11fde53547fe865b23ce3fec2958fa9025202cc7fa84cf0b3648e47ff41a38042398431c8ff703463fecc59852901be15540d3889283571914325926c83473fdc0d185811fe9068e01086591f5219247fe8e6101b63fdc260803b00d229343e6415d8b760082094c0210c7248bc91488fa8083008431c819100823bc40d981a91f523e240e481291fea05747fd80e3040e05b640d87d1245e39820aec0411de206e40d1412980823bc40dc802102da010477881b31f5206a47c481c90322008431c8ffb01c6081c40d87d102523984c599220825339840208ef103663ea40d48f890392008431c81911ff6038c103881b0fa204a491041398a1a22142aa412980823bc40d98fa903523e240e480210c7206447fd80e3040e20742678fff0b3648e41224041804217dc0c8808300823fd473081291f5205747fd8139097653fcc59415d82ba3e240d581a3804205b66ed94d482bb04a47d48e61006a034c01081910c724a4cc00412980823fd40c88021034608541138f89025205747b141298cb23984069805900e63fec0948fff035a05b429485271fee3fe426d90ce835b398401a80d3254905b60e887f5100223048c5816d05d60fc41ba839f08463fca094c035099e0d02020c04100cf034c73040418042057c7b18041032218e473092af1ff619647d492933171008603384bb025206b47fa82b9004206442848ef1008239841a0cf7b01a64aaa010c2b9025214247308067025213a4778802102063e2403384bb1ef61f3c3ed80d3035a3fd40208087032a1872010c021053a004ca8a42b985723fe217dc53f00763fdc563805b0112036c0e58acd00d64bac3e68a8910022304c2982eb1fe6033c1f081eb02da3e2215cc12900ce13747fb852f035a3fd4730803b08b612ec845824f80da39820d6c12909c6019a09cc0e3006a4ab209ac0e313ad04a67fd8067097602240b1815f1f5239847b181291fee13642708ff51ffe48bc56387cd0faa1f44438883f035a3ff409c8f89026a3fc44758ff32a36208480041ada45e1f5c44a863b0a5623ea09cc54918d607ac7fc8da90c5d04d691787cf10ea1f343fa8ac700763fdc0e5805901c602246ed807501fa399c8c58751026a4acc4608ffd0a5a149c8008ff910424b442378ff306ee04e43db82330062013ca6e8fda8273117422f9226826b48bc3e687f523161f5c44a803b01120bac05781351fe6499431d8ffd0a923daa09ac08907ce0bdc5668191032a3bc416996568253058c7d4815f1ec6072c73080591ff6038c03384bb0a52237c2d28ffd0252139c7ff8ac702723e2403a81a70fba1f940d68ff1026a0eda0d6c08930ee0bc480088211fe504d6033812909ce0a7402891b905b604d428686ce834f483473041399ffe398403384bb18d607ac7fc920d158e0224449926105d6033c2a68cf9200104a60af8f6302c63ea47fd8e6111be16947fe85290926038c0338ff509d600ec917845925d61b1c3e687cf0fa21fd40948f89035a31ac28c412991be168c2d381cb00b2038c03a80fd23161edc1a0866911c24be442798670701019e30e82b902be3d8c66d811300ce3fd40948459049d04a62ad81391cc2019c7fa803b01b601a43e788750f9a21c41b38115090215bc2c6889721fe04a47fb90cf1ff20d347c482fb09f2309c29881a689f33fdc6ed8ffd2ffa4e8c948873d0d62435c336434d90e21fd48c593bf0ea25ff2094ce6100ce3fd401d80db00d21f34438855b069a12847fe98330b8617bcaa297751ff231ac27c8f89025201d407e823300c9156e1b38e6101b6019c7fa803b069a0084c9c815f1ec6072c2ad92791fee2a340348cdb0f9a169440088711ffa044cbbc983303d6170c7c48e652a8a06547fc85091de1156e73080db00ce3fd47fd922f0f9a1f5c44a8bf51ff2433c4b58ff686cf019c7fa83671ff62a8c09243678112398406d855b1f120d9c32087cd10e242dc2b585091ffa14f47fc88e91fed19060338ff51cc200ec15c806886cf019c7fa8e61007606441b3455b80ce3fd4730803b0322) (ReplayFast.packedGroup 6 0x1184297806b30a23fea035cff7007a3ea40208ff90c26170c289954519c63bc2033c0211e62398401b8f6301ee01047fc8ff70a5e00f47d48ff5151a08547fe80671ff6184c2e1954511121f4403640678082497c7fc404590fa220486c87d706f25d9201ecc4100ce01147fd863b01c601047fc8531039e01e42ac80a31fea01ac055813923ae4004179803d1fe104e602298b30fa201147fd80e3300502ae02280671ff618ec07180411ff2224c860403d85d6011401e8ef101463fd40448ddb05fe0be47f98fef05a6145c21e833280d7028c0358ff4814701047fc8067008a3fec31d80851cc101ae25d8045007a3bc40338ffb0c76038c0d388930271011603381cf00823fe40108f3100d63fd402280a3015612ec26e8e611fee036c03487d124c102ae051806700823fe40108f3101563bc406a945b0fb231049f340ab80d605747fb8a8d015505760ae816c8157028c0108f3100d63fd40228067039e01047fc80ab24c21f440e4415d808202246ed927908e2006c016853d0a2a10e43bb81af02b905b60208ff900d63fd422d806700423cc47c485c7088a202444793be82bb62a4998809c8157036c73040a39cc2028c0108f3100d63fd402280411ff2019c298816d097601a43e684dd1fee4bac2508f6309d202ac0ae8fff1fe22b1c4168a8882db01ac7fa8041024a13345468fff0a7a12dc35492f082bb01047fc81e7122206e2055c08905e20bb41798ff31fde400403f91bc80d705747b180670156068c03540ab8b4a02aa0aec0411ff2019c29881cf00f200847988e61006e036c0ae8f8903ce05b42e1818f243601f404482eb019e150480082ff05f22c947f9416d95263fdc73080211e6201047fc995d0f9a21c4aa2415d9cc2008479880411ff2200c03340ab95263fda035c5131de1019e7fe8067015662cc7fe806b01b30224bf740ab9ffa008479880ab1cc200dc06d80690f9e1f6c06c851302b903667fe8ffb00ce3fdc0108f311cc200dc06d80690fae22540208ff90a5e155a01ec0211e62066401e40ab80d601047fc80671fee1184297816d094605bc0d680d901b603847f898b1015503660208ff900ce3fdc297846100d63fd40b780d90f9e00847988045039301a473041ad80823fe40338ff70a5e11840358ff502de03643e781f523b639820b7c0410c924b1a0b6c06b00823fe40338ff708c214bc43c887b1126036431c864924ca3fea06cc88700823fe406c84f2826b221ca7d80d98b86044c316406b80d612ec0208ff900ce3fdc230852f00be01e40108f310112138c2738ffb1cc23ffc071803700d22b1c0d387cd100a21dc3fa84a3151220847f981cd30ae61547f7953303d607bc7c48f6301f2064c8628acd10ce053a035c4bb00823fe40338ff70a5e017c03c80211e6202247fa80d90a7e13a47308fff01b64bac0358ac715121f345c188c105d6033c0f581ef1f123d8c0c982fa81b33fd40208ff900ce3fdc230852f01b23fea033c0411ff20224a978ff508b6019c7fd852701b33984845922e8167471c31640678a921924911404180423cc40338fa900823bc40cc803d30ca010477880671f5200847988199035a3fd402280d91cc101062848ffb00ce3ea40208ffd0c7614ac071816f026901060b68ff700ce3ea42848ffb01c6008479890cf008212ec2708a411f1239843f685c3016618e4938862c808307ac020416d80ce3ea41228f89039201d40ea816d0a123fec0d68ff50102022412382eb019e07c41068ff2848f12f4294805f01c61f82122c1d50a1e376c12281af0efe192c635424582da022404081d503d6033c2ee95432bba005c04e82a9083618da0eac5091ff606b47fa84bd0a52019c7d480e31ffa18ec09ac555026a39820b6c5091ff606b47fa84bd0a52019c7d480e300423cc42a284f51ffa05b40e7863b040e15540c8819311223e2425095a31ec505b60d6816d1fe905be0d68ff5097612f48678ff680cf019c7788509035a3fd404080891ff6398402c80df245e1f340ea8ff70a8605bc0678d2717c2078c7fe8f891fe614ac8d8820d85fe327c17b416f81023fec0ea8ff70a86433c27081611ec606b47fa8e61245e1f440648ffb1cc2037c02c8089041a3fcc0eb829f02de4904c2a8fee83ab07542948197035a3fd4730922f0f9a1fd43e880df00b202241908ffd0c9a31ac6938f8905d601d40e887e4832f008479880f703a90366546834080cf06b403384bb219e2a32033c021035a3cc40338f89032e39847fa80450681019e03980211e6205847b180f72d923ff40ec80d911ba0bacc328ff720b61694033919e81b305847b196c91ffa07640108f3101ee016c03981ad1fea01140448ffb01b209142958ff70a86433c5f084bb05d646441274245897a14a410ac3210b4a1ffc4409296835b0084798850d1de206b47fb85051ff600f406c8199032e3ea47c48e61316665c43e681611ec61284b648ffc83c303e40c992952189065600b8353269e0272059c54908de02040108f310112433c95b84bb03c202cc0f581e503e2206440b881f1f123ea47f987db112a064c0ca82a71ff63fbc37185550a5a40020f0c66b019e18bc31b82c126065f2a0dcc0211e6207840f386ff1f5106ce0699218807b3fec06c80211e6200f490c8e60835b136486741ab88ce17042c9990f0e69)))) (q (q (ReplayFast.packedGroup 6 0x243c4d84041808250ac09097bb0ace0da2115c4e90db9068e14697188083188402089ab0f4e648c2cf87a10e5628a49cf86e88263387c2608e168243048411586210f4e1e84a8b872b1452077ca158368824308aca15812127ba569c2a585bb0b7a3192090c1e30242106c2cf872b145217ac31085e11482584c2da822111a619642dd81130dba45cc74641218b3e1cac51c4041845a26c4bdd86210f4e010450595170f420c1c07881a280835eec020812126ba03c44cd41218242157cbdd41218f4e032c05d80cd0c4204842f5822720f2151c27f87a10e4210fa020c62102421e9c2f58279049e04c42f080410a7608b4bdd40418bd618843d3812104f2093c09885e128560f443bf87210f3e01042cf957d288e1b8c1978e932f75093e13c862128260484a15952b02ee093c20882a728b2266a153c5eb0c3e5e7a098c72b0b0a04c43cf42798f4e17ac514872521b5093e3d38a0b079e5162126c0cf26c646ea123c36922650916ab787b0842b1524cd8420d8f52526a0eac1ff129506e62d29954835b2dd45dc83e516fd06ae3bf87270779069e6678d6d04022d4a0d1c72b0f9506662ef9090832f3b64b2941178b8e617431e40b5822e02d45fb8be500c62f6484988ef113243a427e847b2e6649a208bc0b5022e2f3c5f2806317b2424c477889911ee22fc57f891708f6065c0d68bf2832f2fdc5f2806317b2424c47788992ae2049457f891708f602d42b190f2816b2fdc5f2806317b2424c477889900ae23dc45f88ad17da5af409286f116b202d40dc85bb17e5045e5f2806317b210bc0cc8bf3022e06440cb8c050aed045e5fb8be500c62f6484988ef113206645f9914900ae0dd447b88bf11da43fc3a1856f135a2bfc08b81a317fe182c18c95d926b65ff42d582ff0a6e075c4a841a397ee015c4d78d4124d1065e0318bd917ca424c4778899033243a423d8bf3085e22b40c8836f19f6065c2e98bfe83332fdc5f2806317b2424c47788990b7655c45e9419782ba026c9ab8bec80c7018c0d18199259e065a031c1a317ee26bc5ff81a717e606ac1e9806303fe07e48f581c911da23dc5f69095117e42ec8c2936b0de2153c37a81f516b2276cb258c111e9a4e5c0818d7a83572ffc0d381a317ee1d843d892cf24d1069e4d781a30ec21ce487b81a703922fb48f588ed21fe42545fb8057179e2f940d588b90c2a158c5e4890107ba283a0e4c57d02f647c499d883083572f945e98bcf0e7e22e4ba48bc917f60d2c14381c8834706ac0d141c98eba2f940fc83c90ec62ffca5588ec83572fdc06281ab17da07e43b488ef11ee22b445f8be5037318e457f96b3123608045e482cd179d06ae2be87390ec226bc93480c523fe4cd41bd98990916123ca97912d0dba2fec5e981f9315e2f920d1c5b517e506663d387a917e62f3c0d581a303f21da447b88bf03322bfc89c85ff17ca18045f6857d266906660d581a303f21d6c0cc41ab835623bc3b4908f03f22f020d5cbd903722fb40d58899115a05740cb41b983561ea45e781b91782423c3f998e311de296c5e441b983561e9c5ec8bf30eee26bc0fc876909fa0d1c5f281773206024404b8369064a1b9a0d5c7a717b21ea45e78bf30eea1e0457f81ab17ca424c3e388f708f622fc0d6d9a529d906ae5e78aff040226a44d68bed03460dd40fc876928ba23bc47b88f9101a226445f886f194653b489c843b08f6153c29580e50c0e0bc429187e901062184200819c83331e9c5f9819917c9069e5fe81f9034506660cc81a380ae2fda0ccc7a9179e1ddc3ba819907ba1e44210841928ba07d409b8fdd037e29a40b3850d261a4ccc5f641998eee1dd44d7819903ea052c09b8575037e4dec0b3930d17da15f497a8279049a0e520ccc9af23362fb42be933b266a1e3419294ae832f49a45fb416d95ca05b20b8cd1123b22cf20b7d5ff166505b61e8821f0bfa026c4f681c082bb15c4c84413990ae04d62fe83d90136281c53140d98e82233434f40ad805e006c13740abada62ff2051c09505c90226beb8e7c80d70f9481140678be21eea022c3eb29410106310859f0626545a01ec0b9060e5a8a010c0211cc201140208ff909ba13647fd925f1fe900860108ffb00ce00f47d48089246100860208ff900423fd473084cb245e02143e687cf0c7221c409a811329f6337c7fe406780423fd4730804500823fe429e85491ff63ff4265922f010a336c3e6860124290086022846700ce12c4b33970f007a3ea40cb8161008a15247fe8e6115263fec06f90010a4a1a2c0108f31006e01047fc80791ec60764051806b1fe20bcc90d40a383b2398406f900100b201047fc80791fde0be4a34920f116a221c380861509e101ae02285491ffa3d8c0ec8e6101be400406580cd00b200f47d480411ff201e40108f3100d61f343e887f51002619c93b8ff306ea1104c38842302e23e22035ce6101be00849d88f3080cf01ac02280671bb65c3c35686a50dae06aa035c06b008a16d4056406b95260112033c04500ce2a4c7fd40679ffe39842678cda808b00f47d481611ec63fdc0208ff900423cc4730803700ce01ac022871880d700847988f6301ee01047fc8ff708c214bc25d98b301b23ff419087bf0fed019e0338e611ec63fdc01e8fa90b4a3ff403584bb217262ca035c0211e6200dc0208ff91fee) (q (ReplayFast.packedGroup 6 0x1dc0b98adf144a27fc8fa8749150505ce03080a902e62b7c3058a8282e741dc4ba40a9815205cc0c796130dc6070a0c7c0a900c205cc0c781c380ea01dc7c6418faaea1d4c39b86e3222607c455f85d90c5d05ce054875300c21cdc0b986e32c26444caad8abe82e7063c03980771de902a63d28737015205cc03c80751f2d063e3d2873702e706bc0d8877e815301cc03c8f0280c301e4030807301360c343528ecd031e3adc0f28f1b00ee3bdc1ec85fd1f02147cb99979b1e1e1a5454985a51e29018627b809b00c229440388a63251a2ae40b984fb163d01860f286a5061a026c03986e32c2601843ab8755084a2b445209085038602a40c786ac80c30794352830d0dc6584c39b8061267a070c9da94e13249070e0f296130d4a0c3404d807500e63b3c76886331d8d01860f286a50dc6584c04d83d900e201d40398f4d0bfa533cbcd81df1d9e3b440e18ec70f060454030866883bf17f41ec94cf1e9a0794b0986a5061a026c03881df02e649641eb8031022a10e4334844d09391ab6356869500e618cc78c85a51d751ab60398f111e1a3acc2d28a771516181453946338f061a5455d86011549079631981eb03ca3092319c30d01363e0431985450a7e5022352c09b0d4a01c41588f831a5e2942352c071242e0ac45288175157119a65048705136d0c3604d86a502ee3e041ec807100f201cc03b84fd10fe502477b830d0a823e2c41682af019e4d2433446a589fa3b3234aca1515160f944f74599a69e0ac41a983c1083a091a24ec07500f201dc50e8a8f190e3444ad6935e889b01d403c8077144a2b7c4ff8a9b22224d7a1a6c34d3139081642e8e5881533bcc78e869b1e2d029ec9889888013002404fc5bd15b5002603a807900e61ac437f844d1542127453593071166204c3528a050012004c20489b32646530c4a940098d621bfc2268ae3150e1bfc358844d0d4a28142cc807900ea2a8424e8a6b260e22b445d88b3102622bc453889b0ae210bc04f80090152029c03993c30e92443c8748bef2d66629cb5b8115097a5db44d99323040a206c43d91a10946238c34a96e08d4b01e403a86b10dfe1134550849d14d64c1c459885d2a6a1ab22ccc6b10dfe11345508601150d127635886ff089a2a8403a807900e61a94571859912a612740d08573150d127637f86b1089a2a8403c81f5093a420c543449d8d621bfc22686a515c612744d988b310ba54d4b3e8a048d4b1ac437f844d093a26cc550807500f24d0430288b3116221744849535140a07fc4ee874b2f721e141ee86f512aa1a92226c01308991c169a89534889b01c42df85b90e0a26845398a3314a615bc226949713e654d442c889b2c5e2a52226c5b914a616fc5198a730f5a1cdc0398077154a18b4305958d10b62424a9a962323be27cc37a83dd078e2e1ca35844d089e5a744e4894102c2665408e987f1e691c162dc85bf0f5a1cdc03a80730e0222cc409885d0e3254d4382878d149e4c8ca35893c8f1b01c43d685bf0b721c04459885d2a6a1c14a4b83c7115a22ec03a878d14de3df4b68478d8ae61eb42df85b90e0222cc42e95350e0a204c457889b00ea01cc99187370f1a51ac499478dac5e51ac4a347198e0222bc44d899d132a26642b9962f13491c1638088af113627ac4f385712c5e27e2380c07500f24c1c8418a4e8dff1ac455b8a8f14ee15cc038807500f2004c2e78bf311662174a9a8c87292e2aec53b807500f24d9c457889b0b7e16e451b8d112ae22aa2358cadb0d6217bc4b946cb8b723442358c7ad0e6e27fc00986b10d6716e453246b180ea01cc4d695353012216c992894c8d5b004c4d946a593061bc4565468d8de2251a336c66d0a1a2514a78466d856227a4389975b0dd519a61ec85f1123257a43464495892a223232dc0cd1785195e2fe98450a46025c1b1465391b60a82326d169089515662ac8bf28c97026c4cf94a68c8b4844174464186560a5a31bc35b07d90d8e04083628c431b74150461f887a5eaa30ed019204e10c47dc43a1958e01ec03f807d0742257c4b146138f520cc4b3546079b4a1dfa2e9c0b9242516c6248804d05d10a6625a84b7005e0a622d3cb4d023a347a2cfcbbf023a2c122c0d2e12b7515de36581248abf1d6c1e5965d0832596cafc81eb1e521e722adc01307d915668f28c868aab1aa494196128a970c1c8b64543a3ba321a298d2c50326479227cc1791e5651ac41894892eb61ba227acbc52d65136e38b84d983f21d92240c4fd01664cd223ac201023a4524450886f1026212c21d84352b2a469c1b0446ba83a446a22ec3cf2139116e3a2969881470f64051400f88d6003a21cc3d916d90d9e3398bbc86cb032c1b34105820a0d920e8c1d11cc90826104836e880317bc5a3426d986609b21f6c0b517f90f3e3829880876f01fc69643818092465a1bdd17319ad0de601c921a86cf0334bcf434d8cd611d20a6c75102990d1e08e857102d65a941f686a68683271c482867b26c90cbe1f286b2864b07e43b4432183f247aa18cc3cb29690bee90b829529e10bde3a9944285bf47f4652415d913222b40ae42cd8796300a160c40f2c410ae638194ce855315f448f9357313206a449f42a7a1e603ac9ab42798eee1dd45d9424f87e65b4208dcd7d07ca332a020c0410c421e9c08d41218bd64eea020c6210082) (ReplayFast.packedGroup 6 0x18409089eb23fe02a452e4121aa6a0f5a054c061013e23e44378a5307ae22b4422807500f2077c12a95bd06b5018604f88f910de22b4406807500f201cc03b9307036202a4009806102424c8c158894101363bd2054c2550152004c0d040a9a3fe13f442b8845118a00241ab835b015205cc02b871b2e6607e40b441b180f201d4456930703622a540ef801300c1077e004814106ae04848ab8056836301e403984fd23fe004c0d080a901363c0a0d0c0b50011027e56281a1158a1bc404f807900ea22b4983897110ae2034039953526462584104892083431bc44b4419f802626220a0c009144a067c4a58141211e27420cfc009064a050651288ef10ae0502054c857101a01d403995350151065e4e8960f134905cea9d89a4824322b442b807500f201840b99535024105ce456885713d654d4030414180121d8456281d513fe54d42ad4121a60e27ca030c07500f20182054d323125901864cc93071341002600480611449027e009895a80c30184054897c80c3004c4d6809f1566018456d9311101e43f40908361023a1aca090c0612622204443682010829018603080a90d1a2482054cadb0b72027c009812100c2002403a807900e602a44d08991124e2fcc1eb857104020682054c173013e2b6c05481210012065c0a0819f023a44d438289f2832f05cc04f81210012065c0cfca531a22284438088ab2621065e03a8073264644d440789c921fa244a0b9c0a9013e2b6c090806100ea01e44a08937260e22bc45990fd10ba54d44968141125624ecb0741418f4a157a054cadb015205042de8aba828302a404f8121028205cc1868d1082e72a3c0048adb00ea01e40398589260e127445988132646067ccbf8bf2828305cc458814082e70484030894100ea01e49b3893c82830184054894315b6216c18c817281530484030800900ea01e403b8639028224bc4ab894103ca4d0430280a9116624ac42e817306960ac498c865d20190506004812100ea01e40398141154a28ac10081a10ae62a2a0a0c01300ea01e40a09311101644349a08121153505060908adb001201d403c8073132228649a088b3102606c2090c14102420f540908adb00c200240098041124e264413e8bf28243077c56d800900ea01cc21c83a902421e940cb89e30796468c5089323023a55820cbc439032e2b6c090827da62208044098811118621b421a83dd04f9065e56d812100820ea421c807500e611344248811032d113602089130d9504861d4843902822b6c0048a2b089a048455d444da622203c87e89130b7229ba1d4c1df02820ea48ff8a088243077c0a08a090796048456d43a983be2b6c39b80410f4a0ea464389cf0796113499843a995b616e421c81df00120ea44f189eb26220474407889b229227ba1d4cadb0f4a0ea2226d65d0baa57e221cc0610282255c56d87a503be24b41d4c7370bde4cc20efc06103be004c493830d126e54d442c889b00c201d403b9579127a43a43438946861b16e456d41df95b616e40ef807500e60c34009804117e657bc688430d828201d40398a6f061a216c408932307a90c360a0953507a9077e0a081df15b601d403b931110164714a9a83a907ba0c321ebc01313310c3618683d5802626da186d3111026230c13ed45f2ba5077e56d8061001201d4039892f0026077c4c841418012289403a8077028209f4988880b238a4d7c8ff89fe84fb47fc030830d0281079603083d50796079413e830d925a05cc49e885d0c8d09f603a80772622202c40991c511864d7ca8689ee83cb2b6c030800900ea01cc497899113c6077ea9a885b102206c699185b91421050656d873700c2002403a8073028224bc50e87ab0bd64cc413e89e3132254d442d8811264616cc5084141a3fe2b6c0a085bd190d050603a807702824d7a0cbd3230d95050642d881115b605040cb89ad2db22aca0cbcadb00c201d4039894d15664c8c2d98a6482e70184004807500ee24b49af892e82831eac559406195b600242de806081530fac05440618b720182054c07500f24d048f497b880c302a439b80610ed651aa030c061144a02a41e6873702e60f740a0872f0e6259c488989d907d62b7a0b9c06103be289405485bf142601d40b98abb151e5b4453b417380ea05cc5298a6f2da2293a0b9c07500f205cc9839589115e229c0cb89e11516292c30087512ffa12f4b36419780ea5b44b6f89c482e727245528a73032e28ca0a0c06100ea01e40a08f9700f201cc9d28f03035206940b2414189f602a439b83cd03be05041a8835300e200c4b28835100e601dc0ba8c6b07765564a918c7f1df1050639a83bf08ee04442c3406183ca1cdc054834b0eae018423b85b903be05cc37285872c75018603c80731e0605cc054830d0772050415a8a2500c20f3439b8079036206943bf8279078740a47dd843120350c3603a80791f2e01d40398ec503ca1cdc054834b0eae11dc0b982b700e2025c01841e58152077c1e6807502f259743168c7f1f35050605481df028201d403c80731f2e3c0c0ba88a4828302a40b982b706961d5c0ef873700e211dc372963b020e05042c341738152077c1a583cd07863cb403c807300ee402477a9777034a403403b8079201201cc77a850902e62aec547861514ed077e10480a8831f1bc45624173992a402a054c0a900ea))) (q (ReplayFast.packedGroup 6 0xe861939527081e0f1c00a802900f60204b1b83a131621474c0f84908baf11741e3c76b078e1b1c3c18aa70e1a175c62a470d92961ea41e8938331965e2c0fa870d289217fcaf08d5e8f070f1c2eb876b0eb2004cbd797830a36428c3bd925515091dae9f483c78ec21b721afcbbf17d62bec5e3833f02d64742063d1dd23c23022061c0c300fa01fcc6240c381860d7c314862b24961ea427e83c70452514c1b480c6878f1ea49c1844b08221e649e740c38f520d7c1e3879f0826030a1e3c72b26690d7e1e387a906be102456987090ed652a4b3e476ba496522a1e4c75907911d7e08f94d88ea30cdca0f474b83c65c1a38cc74d270d0f861f0844c8e2f02f406086348ba307642e84705864a5c2a2a1c54317e5105e1e58cdd29022f84118919d082e0efa380c16b1ca9183eadc95410a720fac19b886f10961f2421984352c1e43ac07081cf0c1d1bfe08e846a86870f341a146fd955625da004c00924e5120e00484828d930024364437980120de2332c0090cc9019600480648dcb00248c046cb8012591235ac00920c91ace004988a8d63002483d46ad8012615a352c00930ed1a5600489c28d1b002490d46698012618207fc00901fd197600487bc8c8f00248c3463380124402317c0091081183e00494868bd70024a3445d580124f922e8c009233d16ce00492ee81630024058459d80121eda2afc0090f65136e00487ea89b300243f3449d8012483a245c009118111e600487e488ef00243f4447580121ee2228c00923291136004916e8873002447e441f8a9a1e64c4f43d7a076638482243d5891e42321d4d0d10a821414cbe439197e649f4643435fa642445a1a0c11d283a0d7a190d37925c6059218cc85d22090c36acc844a85130fcc19f874b0ade182c1a091de840b081493f427dacb2246a0d8c7810361090e0f481eb2ba507ce416918c83cb508c48941df9a9e06c60d885bd1a9506c66ac801317da06c42dc8d0b0de22e847c08b3b08ea34aa0d8c1b10de22e820d8ccb51ab2004c5f68a9d1a8230ec19b81a10b72342c23f96611aaa19843a79709287506866ac81a11aae16fc09241a1834206c409241c3abfe342a0d8c01317da06c40e18b3b2bfe16dc68541c3953a28ea0d8c94b1a9d06860d0811300262fb46a78c83196a067c02b81f90b6e342caff860f167506860cf8d4f186e015a0cfcba10de2353a0cbc409031f1ea498a40a78812029c4988390826b04d442a961482ff1bc45f541738e3a56fa0b4c92331360b0c7f041418a7e26f206cc40702ea2432054c74b2a9d029e20483d30f5228c4158952d12aa023c1e081eb06d1027e08a813480ef4c6415883dd2c0262ea03ac15d1aa622ec99c40718316032406590e280c31d7c1b499ad03e500beb139891013a4bfc07484508013002401788ef064a05ca017c01300ee00bc004807100c230dc19084d90e862a2a030c06104aa01dc0388141085e01ce1c18abc80e3215c0a0807500e201cc053898c80e701c40178857001254d484789ba80e300bc42b800909b21d0c4ce953513dd01860388073108a0182039c077005e21140048c370642136484489b680e300bc004807110ae21140a0807500e501c603884d880ef004c03b897d135a09745624077831e00bc422800912b6583c1ad84db12b901ce03999312a6a067a039c98d2c1e26ea038c857108a01d403b871707560d6c4c640618012015c0cb402f8026068401788572a6a27fa017c0a906ae01840398077005e01c424786cf0486143477a407180c22114017825506c204541ad871d0152247c038407989ee2ac4373402f80c217e40548845005e123c8a0809f09fa01c6456807500f201c204fc5f9108a123c8a088ad00ea01e4c1a8049123e01c604f86f10b9e25c2017c071108a018409085f901521ce406c802f005a15fca6784fb0ce2122423c8b03137e146435a84dd1ec903660388061001217e405488572a6a22b4462807500f201cc0b4871b0e3a0cdc06c82b7211a05fcb2181df08f607e44c981b11d4a0d643448eed1d7e2a5437183b90ba23bbc37e8eea836317e403880d9056e06c4b21417f81b201c415b95b681b30cdc38d817f00e2077c06c80310206070a0efc1e5001105fe19b871b0bf20024038817f03be1434b2180d903cb015c4e841df80f201dc7ef83591e6505fe03980771dce0d6475240d9801207e4038802b20ba19cc14489c104e22b4437a80d882d301840388169211a0d9c0b9c00900ae2b120b4c061108a0d7408a80710bf202a42ce8169056e00c40bf8172836301c415b803102ff14340a0807500f23e5ca3383b902f252741e1417380e20adc01882b50bf22114004835d022a16744c981210e7201d403c80731e063b1437186e509ee4bec1d983b902f205fc0848f0b0e6a033c780996b1dfa3ac43c58f070f0616940b9805714f905cec808a8a82d301842fc884506ba04542ce848b015223b403980771dea0024038807500f201dc28685131f1e1bb480a94670cbe19ac4188fb115a2107c084874120263da43e08e6b0b46237a090c733066a0d7408a857527b24d52054c14100c223e4437884500e20ac47958cf3079617e40a082b100f201dc12a836106b6045419a934f263212ac1ee8435086607d418a9397242e63342ce850d2011027e03a80790b9e2a52030c857013e) (q (ReplayFast.packedGroup 6 0x5ce3b0801307da0c944778857108a0894009817304aa0fa43518c87013e15621f4c013005e08940b98255064a23e443788ef2b42045420883d9013605749cb961507d2505c8da93db196a15b42004411802600bc11295a1022a05cc12a85fd064a23bc44c841108f6162c237807f00f652fc0b4943488df0c944778899044a11ec2c5856d0ec217f4030846f13aa04f428d93db019e024483585c102ca1dec24681571315146e3848bc288df0c94477889908f63d243938731333a13f40cf4411993a17f4bda8b5d0822611c9bd44118bfa5ed4112876113aa04f406781430b810fa60fc95c082e70c9447788450a860c94477884523ba07e4742835b07b2026c0b9430d9a225af46a542258b760c34112841103f21d841f48112882300bc186822508221e9c2fb90a922321d842dd86dd1c11104601791191fc50fa61ec93fb09761e9c1f48e0921550fa6a3b87a700821b74ca494751aa10f1e42b884d10de0982112c3c707d2004c05a802f044a015c207cc8d175a3114660840f237d0fa60178013016a08943638ce72fc2015cbdb8bad082233021e3c22500ae0c341e383cd28665c4469c87270e46458cb7b8221022a218c976809106d10f1e68b8057044b0c343d3832511de22b411295f9079a59742ff8167078e172c89085711a050f1e020819e844b004c19288ef115a2114a3b830d0f4e010405a8e852866452c8f280b9017608942b38091022a515462381bb0bfe13b40b385cd033d0c36109832511de004c18680b514862b5c37887c51719009e013801504dd0c36a19821316de452a109c0c502df004c521406180c21d4c2ad40618e4201841e3802f061a1e9c020875b0e7a0fa415d90ab042603140b7846f1966305c37f8b1688df0314849956d11da2c1458686f3109a442c41786032fa505be062816e87d31c8403083c7005e0c343d3875b0eb2015c1f48b95186232bc2378b33023a5f24a74446fa8d631e4208d1e1081f0b1488543e9878e1d6c02b8c45078e0c34390875b00c21cf43d3805707d2424c47c886f11da2134477885723c21d7c207946b1d0a0986885861104c25f4a207c3c70eb61d4c02b801332390fa60178cc0878f0fa43a987591aee044c8578cef078e01842fa84099ece62ba1f4c5bb00c10f1e3a98d42861b0f1c3a98759061a35dc03080411a1a1d6c6168d0500262f6c68c866107d2210c5c743c780261d4c0308041061a58cc39e8bdb0eb630b419b8d0d1a321d646bb866111aa21643d38721042631c41af8b2f02d664c4bd78ca686bf17dc854430d8eb6015c68b42bdb1ea0f7c3088b2909722e22030c75b0eb21cf4030802f00ae0c346888ca70ece23bc47688f7108a22b442688bf06be30a468a8d012236583c02182bd1a121804b59920107d215cc45181e10d325f4a1afc061061a1d6c02b89f0861b1d6c030805700261d4c39e830d0ae21d9c47788f7113222b445f858b08f6357c69c98f132390c3615e8d4e80c30af403042138e521cb410940618ea658cc18687591aee1d6c39e872906be35a456e8c511a8635cc6ab83370cc21804b6696d52876650c96088af113e22a423d812509da48048a485ab0dce059cab281490f261c24385814327b601821afc7531a410c363a9801317f90af6394872b295e1e4c99a4213a6321e5498d419796821bfc6a6418fa9621aaca934169924605a415e8efa81b3323c7a48b3a8187032c117402f8f5200bc1e985fd2af600bc06182130bfa0f4c05b80bd01963d440f581bf022a004c0c7894b0f520364bc581970ecd088e0e094150389030e01785fd0f520f4c3bf8721214a0c34061835f08125fec3418223078d0d7e01785fd0f520f4c3bf8721214a0d7c186818f0186146c1e3822301222be430943c78f520da41178fa287431e7c2a6879c86bf2b94017430d805e17dca1483d30f520c3405b80cb0c4e55ec7a8430d805e089c06187a90d0650a42088409275a2594a9580912c69063e19288f7117e504c2ff802f081e0f4c3d4948d145e113c5ea938f0df900be0618013031e00bc192941311de23dc2ff8845117e0c9ca4680b51d0a1a8c8f2863f022a07d40b2815919d1065e47795ed016900be01785b70026252c521418f88125feca45937d2cfa0cc41948729295208bc067402f831e065c017418f802600bc3d483d132d6063ca93894b0bae1d84677820d968a02d46478d16831f00bc195802f061a0f44a0d818f2172150407795992c223d420c7c02f291a175c9eb85d7005e1ea41e8996b0ec233bc1e3818f07a2044c00987951c12083474f430d805e1ea49c1420d948e031eb1685b0805f031c017894b0bae1d846778b45002602d46479192818f1d842e081130bae031c3d483c70bf21ce41948331289625642b5820c818f00bc4a58d5f078e175c08980c72916083664e91d519fd031e017894b0bae310c186876311ee22fc2a7864303ea112c061802f1296175c6218013061a07d4106876311de215c42283dd06be031c742853124fe0b14577430d8ec233ba017c327074200bc2078c77061911968fb8464805f103c63b85d7078e1ea43c1801b0ed611bc92d802f0a391e0e1e385d718ee12cc3b5ccff02250e8619385d70ec207fc1d08c77003612cca9398b118c91c36386924a87430c9c1d09413081e1d6c0618c9d26f633a4386c1ef072d) (ReplayFast.packedGroup 6 0x2340098113016a563c58841138ec20c944778845002647741f640e7864a23bc42280b523ba3a1206cc6dd0d89023619288ef108a00bc0098225004a09542a18019012a0232012c02f003202541128013004a3444046cca7064a23e443788ef108a203447681f9016a347468b8b2d18de1d04330912304024774ac097db05e22bc42b6819d02ce05ac49f8d0a804b1d8419288ef113221140fc8019002600943998335069e3c8c05a991d0c6e1a1c06c4025844a00bc00c8013011a01f400a802500f65bc40a38402811b0704397832511de22b444c81f9012a0064112802f0ec201843c089d5027a044c04684010a36062c2e0872f09764d8c0d08247284e026408a994110610236397832511de226400c8781019e084c25d9363048e039c0468321106224fcca099a70341091e28e950108f63d240d04213844a65e2089c13d13aa19c4391872f09da13dc27e86df019e062c10981130dba12cc67f850507ad084e3c084bb0342509c95e81150bfe65043d192cb13161dd467041c18ec207e400c8095002607046e58e090dba139c10686871bfd070603087350ada0c9447788990b16163442281f90032004c1068687016a4774c9441a38086098204ac0950226006403f81f9064a23bc44c816f02f6068c23f96bf01b1068e0bd86f1064a23bc42b80190e0619ac5c68b2d186e1ba4b5f8d6118dd05ee00980b482df00640b741739852167cad04143b24e2c0204ad12b00ff084c00cc2250f0205cc02b807f011e1fcc0a181a100321c0c97884ed2f161d9c35188ef1a2e34e445686012579006603f81730fe61e040a181a1044a015c0478013188602543b280b50d4623bc47b8899115a22fc00c82691e92197c2b8847b2c5663c46184019802605cc03f81430fe61e040d08095300a006204ac05718861d84bdb8c132da6025423591e1066e15c447788ed023e0464470884d047245841c2845f090500660b98057188601fc04787f30f02050c0d085fd00320f343b288ef113209a47a4942708f604540e08079037e4f6c108870b070d050e25d85fd003201fc1e6822502860ae458a82b9079e19ac2fe9403079a09340e089b90ad61074a918522828712ec0a1817300fe0f3400c8225011e00bc3b082472ca20f340e085fd28061b74126817b005a0d4c1a198eb0836068a0e0c5fd01225a340e0417b8bfa500c41889c10e1605ea126c351333d05ee2fe9403106201e40bd856b0cad091e25d814302e61d8403f80190bfa1b7404783cd005e5a84248982f22e62494a67817b051a068e199829a828717f400c807f011e0f3400990e72fe609ba04ac05718861d9a00cc0950036006403f817502f205f40b9808f079a00bc3b08247049a12344bd81a305660ad420d81428567006c246897b00a2025c2fe90b105660f3c83542b380320a3436e9070834700bc3b0870b0e0642c40d1424d82fa091c1e683e9131d050e0a186e8848f025c2fe817502f205f403e83cd00a60c0caf485212d1a23741b482b508360e1c0a1c7310789025603f817502f205f40b3807d02e6089402b808f0ec2004c3c08831012a09544e083690d9e13b42e084bb0286068423d80b523c256246144095805e004c112817300fe023c03e8179106205d41e6876100c2270438587090e060da4048809502f6417412390b105264964704811518265684b6942478b824f6c126417b81220d8c14694092f2e1594b8c40958bfa05e403e83cd09f20adc1dd84650061023e15883cd011e0b9c90b832d04d6025438980810b31025615883cd011e0b9c1359217065a01f40bd408f879a01ec04780950b3205ee0bc8175048d01fe017822502e6015c159806109fa5afc0bd8c430ece23dc45f836b0bfe18a41d283c70dce1bac39787310e4601fc4c5809719b215aca8043c78c5218ac38580cf2a6601f4c6243a580ae13f43b08091054e540423d854f0aca18f46778d11297234c21b5c4fd0be201847ac93353346243c2c1870b15220da43bb8091054e5404a20856512f50ace1b5817300ae00bc1598ca7182e103c4b742b38a620dac0b9805700260f6415983a511de423c3b38bbf2f6e5d8ca1083cf022a17f404d906a874b14c41b5817300ae00bc00983a510d623c484784112ec50e9602b83c7074914c61b5817300ae00bc009876911de23e443783a5081e0f1e1e3841182ba30e2207c15d19690f1e42296dd02ba2faa1d2c84500ae329c61496dd17ad0dae3b0802f02e6015c009878106d61b1c6738c4319de5edc60996d32fc212ec0d0876708d6478447788ed11f2239c08f83c686d7004c017817300ae103c05a42b380261c2c1d2841100c214c4159836a8a6305cc009870b074a1044a4986e90cbe067c3b085312f6e304cb6985712c5514c602b8c430eca02d474288ed2fb615c4134446f860609ba208cf4d05564a34a538a6300a6544a1d2c70b019a02e4112856b074a0aacc7d43a58f0212ec0d0854f00c21e5c11286a302e6015c6218013005e01843b390f111de17fc30080b51d0a239c134884510ae1e8cad0859723ba0ce41ee8b61058a0e920b9c32511de22b444c82250ec205cc796834b2c6e0f34b2e96f7186e199c15a81670bfa09a4b8485c1033e173c2c593632d4d0fa60d2970d00a905ce017801302e6329c134832511f221bc4778845016a31bc8ee96ab23c9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c0c1800524f2006c078877919da31d404e81910c7206740cb82271b7d065e0788196833b03c456a842f032f084c1994183807600e46e740a581e2007c00281250ef61dcc39c81452df60c1c41697970a8262c410d844f0c724ac40f8929d03d2059464e99ab014a36746bf84c11b35029639c8c9d3356391c0e381250e4614248b597d1032208cc0528d8b1ba2370c6108db0814b060c6c28d891b1e36046c18459008e03f405241838982373ca6f8dc0828b0514289816f8c4a01b603684bf098e36220a2cda31b3a131c6bf40659c0a008c0328005024a0514c1d8005024a1cdc14982310db905160028779219e54a428c4065800a04943bc8d9f18ea36742628d7e8047008c15d8064810b13342648d8c80db38442668d8a80cb019404180050ef231d470040658106001409287790926361c06984c7098213140328e271baa0a4c28f921f0f9a4624371808480cb0c0400f80050ef21dec3b9873901e2019419996fb105a1504c58821b0dc6113c29092b1080e01b2032c0651c2d02962d2800880db5694b0599aa80cb03c400f80050e461dec3b98739305e1414bb886e7028a20b4bcb98b1253a086c22740239b960b0c6f2401f800a1ce43bc8b68800b06740118293003e01b401184bb0ef61dcc39b873900ca113c2dd8183014a240c27084e9000902166ef816f28fe38a2002cd871b7e00846ff8e011c0a001470592810a8e381c701863b0109060e03680230b760a5403284bb0e6e1ce448184e1032d019636c8022803f008c14a82930db201b425d87370e7216ec48184e109d2060c0cb801f1b7e00846c38dcb1bfa380470281cd0a521aca00fcdbf0042361c6e58dff1c02381411a8459003e14a4caa80651c1603d4915815b1c0e16946d741978ef21c8c39087270ef61dcc3928375072a0e648188dbf0042361c6e58dff1c02057c06d82350346116400f860705ea01947058de501f24a043718db325460ee4bb541838e421c9c0cb8395030607bc0f580211b9636cc6fe86511b5d065e25d81ed032d060e0c18e0680db06e401184bb05260a546c380211b9608d401c806d0f9a46240e081e31bfa61ac0b08dae83c703b4391830525c25cd47c192cc838303b439187210ee6160410984ff04c906e611682170e42503c220802309761de439387251bfa361c1498295072a00846e58235007201b43e6918930d636bc9d297610c5a091c7034145819602ec06687233381008e01182150e42307c06580bb019a1de439183330aba08bccdd84f705a6147a011c5bb0e6e008c55c8145176a1ce400c87230e4a303463f414580461ce40a280190c6a381a0a2c02315720702011c2150ef21c8439387370e4a032401193ed02b22754704839703f207c40a28cfd1c0d008e05b80c9042a1de439087730e6e1c9401181e30b024cac5f085e3051a08e2011c1c7042a12ec39087270ef61dcc39b87390372079c0c1823900321e7c3ce81ef25ee07ac6c38dbf1c0a37f46d78db301b648848bf80fd0f9a00843fa828f0046053c6e58e01007214a433483f107ce318a11cc7270ef61cdc6fe8e0725ee09420c1c7210e4e1dec3b987370bfe1e7c11c8dfd14ae0efc0c1828d99fa015c55642398cf236fa0f3c4bb1c12361c6df8dfd01b648843e687f503ce07bc0f581651b5e36cc26e84e3022a45fc07e918b1cce38046ff802106fa0ddc2d1803b08b20a3c3198dcb047250e424241e79bfa1c84393877b0ee61cdc3cf8e07051a079c1df8250851b12ec6d784dd094238020dcc0b7019212ec95881f1032e13742718d871b5e381c7008dff0a6a06e20cbc1f103d21de439285e30e6e1ce439d8d871b7e36bc7038db31c0a036c910863b0f9a1f4c5f98d110fea4aec8c58e67032255b40cb421589761dec3b982152496085c227840d0b76029210ac5bb1c120cac391877b0e6e0a3451786bd03fe07e410a8d771c021a4c5138020851b032c198832b06521de439087730e4a0a3410a82b3105a46948f1879b056908563bc87210e4a290410a8549056b178463f8e068567361c25d8e05253e1f5c44a87cd01be032c70084eb056600ac0ad8daf19f21284705854d1c0d0ace39d89f530c50a3606587790e461c84392868b095a1b04b12828f105a153438791990bc2091c6c78e2b1c3a375c7128c0b1c410296198832b065210bc3bc87210ef61dcc392924b20ea071c10b844f313e4ac40f481650bc6091c6e28d8f1b6e029449c819107023682123c7371ac508c63458d870042372c06f84c5243e38043e686a9231251fc705422581da08c2109c7232ee5070639b8bb4834708d48bd92d2833b1c8cc02416f9bbe38a434d8e1a829b38142628e00827b0aacbb982e480eb181403a4135822a04d2089c3eb109e21a448290eb029a10ccaa095b905fa038430d86e4812b433ca98866b31cd023639f832511da4254477884503f2477472595af00d61b2412c83b080ff15c43028ace804b035c163831a8033004c012807f186e05bc934801900fe009461b95ff04d100660b7807f004a30dc00c8ad6804b00bc00c8095044a004c012876102260234bde95ff1825023608980c518861d9406288ef108a57ac0a1975111f221bc476884d10ae023465382bd1851044e0628bc7177e2fc4aea8bcc811b0314aff95a102865d4458281a3162d009600c802504aa) (q (ReplayFast.packedGroup 6 0x9608e8b44803f006c702801f000a006c6c38df5004a0a8439b86dd097600146f68dcb05924b4c3eb8895007200146f68a21015e155a00fcd87004a006c00280471bda0a44704801f0506579412080051bea01b415d8083291a019403482d71bfa365c1788b6a81070aec39d87370156095439197c533760ac415182d7192e365cb9883231ef501b63bc873b13ea54f4291406985461cec39b80ab04aa0f74034841924fa325a034c2a30e6e332c6b9873b01560954be29731192e0ac49e640658522382439b801f1aee542439d80ab0506095439199bb0e6e35cc330877b2cb6325c8ee88430e32350a023c0250e46421450b86e8804b361c00d80250d5e011a012c0251c11011e36c814d024900960028ded0d16361c00d8025050e12ec02386d300ae1b42023c8d10fae642a012c739024a021426384cf1c36384c90186b92a52014c7148d9f1baa0bcc578401f8e461ce400c81f9020265ca00dc01b0d8e01b200dc01b09d2382200dc01f000a1cdc3108025003617fc6c38083003e00146e58dbf1bda4184705803901b6073c17991450d1900960238025003e00142a0988724cd011e00d85ff003e001439087730e6e1e6c15098870db9006e0128d87003e1dec39b873900ca01a40238019003614fc324856b2aa22ed200dc125000a1c843b987371c56375c3cd8df70dba006c355868b1c3a378426088251c2a144c6d04069804a007c002873701720334185830f0ad60a6c32486dd1bae37dc6f08de90d16235a032c01f000a0a84b968296808f020c0028ee91c0e07c421540259b0e011c34580050e461c8403280690976137427184e90d82387cb128e171bf20c4422c80dd25a61f343ea8877107e128c53f85351c4638ac040924d004a371a036c01f000a0a82034c065008e007c034806d02ca020e39b87390cb21702036c163000a41840028125310e01b42608e0080db00140418df300da3842041c005010637bc6de8dfb1b5a14dc17f8438810701649fa87cd00da38346e08e190a6e1ab2036c7390e7645cc289983d03224fd43e787db007220ac6cc92df1b2501a609280650072011c00f800502c24184c4380691c0213047068df11c3237040e686ca80d31c8c8694065808e007c0028dc91bb2373427482f1024a01946e884c11b9e14142898dd31b2a14bc0348dab02c253340e68dba80d300146e482f103ae5332032c00520c1011e02380a51c1e158c3bc86591ece371c6c8801f1bb200e470f808300c9011e3b98721008e1e7c00f80050ef601a4174850900d901a63b98721008e1e7c00f87790ef601a404e81ab31b604c425d84e9000a36446fc8dd91c1e38ac71680dd00720bc40ed85390c5d04c6023801f000a1cdc2b586dd01a203ac6c88df91bb2383c7158da31c5a016401c82f103b60b1caa9409d80d21dcc39080470f3e1c8c39b98dd193a141404e81250dba4754312409d8e461dcc39080470f3e01a4c6e8509003e001425d84e91b2237e46ec820b1b4501a6023801f000a1cdc292853d0aba049436e81451b2237e46ec8e0f1c5600d406b82c700b20bc40ed8b42808f1c8cc0285ff003e001404e8047014a385c6c88df91bb2383c06e82f1026242e425d80690f9a1f3c3e8887710e21f6c01f8da30a12388c26e8e1f24c24b9c53f954503ae074c3a696b6826300140528df91b22007c6ec80dd1c1e02740238dc700ca04c43ea883f004a0a6a098c06909764e8a012c0051bf2383c21882f10e4e1dec7bc87f9004a37ac15d8da3061242840758141077d01960e680051bf20bc406e8e1f00ca01a431787d50a6e14bc41f8e2d1c463de43718dea814b1cdc1154047830636240238d84813b1cdc318809d09ca1b7204ec01f000a36446fc8dd91c1e387c06e8039010642e425d80690a261f3cc728da28107364401c80051bf20bc46e381cd010614bc2828e22810736440028df901ba1a32036c7231f3e1b9a00fc01f1b0e37fc029806d052238240418e01098e138c09240838e72135c901406d803e37fc6c380050e721cec14f84e52c5a01b405680238576280a00fc01f000a37b46c38e0b0046382497984cd0f9a049443b984109ba3802011cd870076007c70580051bda1cdc39c82910042008c26f90cf0b82380c32486590a66381c6df81cf0d61008e0028ded01ba382c39187210e6e5ca470084bb0f69007e0028023053e007c6c38e01098213a409240238e461cec12080232a7a0b5c28486ec80470a4400280230dc637b46c38e091b2e379415f82ed1079008e23d87790a41007e002873700360a7c35c8e0909ba33ba00dc73709be61d2002cd87014a0014092809d099a008c867877918ea54a428c9279005a1c940419733003e14f455c872705a6437cc5482db03061ce400d873b028e115c7b3868b0ef61dcc90e86b91bc629146dc8b271bd502760118005219e1de463a95290a3249e4016872501065ccc00f853d15721c9c16990df31520b6c0c1873900361cec0a384571ece1a2c0528de71b4e36d435c80f9139a3772041c023000a433c3bc8c752a52146493c80830e7602b404e40a580460014867931e804738040028125098a381400281250982008c501806d9bfe144c6cb406580da04c2011c005024a1c8c39087390e760aec01180ad2c5a0a541479669096a05ba011c2bb004601946c3809d814a) (ReplayFast.packedGroup 6 0x400d984f0e7e051402a8605066e42ec3b3915f22ba15442a988ef11da23dc1fc83fb113222b442688bf070a13648c794011a2d006e00285f50002252c050802f00aa260406381392e4604f45a4801b23c21d9c47788ed1942211442b90950286474c882991102d60b1457640a18b6a028209ec76129b2217a07bc16b0d4d028600080c7027226044a5802f2e4601543fe94d90ece1a8c47788f7115a22fc5a284f51a71000609c894b005e2604217819107a6087c2fe813d0b1216d409b81bf02ce4e940008055155a18b43fe8f751f7e4784a6c804301ee048c8bc87f710324f1498680a0800334fc09b85b5043e0dbc48f850d26660004cb1844a827b252c0178d75000a252c092873f1a2e1d9c87b88f71abe563469c40c7930204e4bd7816d027a0514017894b309e1cfc195814d018e47fc22990b300aa0f747e740c7827a0f44195941b02da04e40178981029a485c158809301323cac51f80c7019a0f3c27b90d50a3105363b0802f12960f4442f91e129b2613c89e825511de0b844228857054644140a14145929605c461e413d92965ebc6af8125029a051409e8054828b05341e8832b28361d844a581391302051442f414d805e252c6ba41458afa44f4476909511de211488d8b23022a15d49ec8145107631e20a2d1df07ba5344646413da27a23dc45f88ed212a1cfc15d894b0c0a4dac85d91850f12038c2a882ff039a2b0424586f2827326044a58bf6826b4394cdd4131a7660492052c1f71f064c6c09e871080ab02942df80a50b7a353c0928131000a02940d8813500aa1dbc37890ab174104d631699c2826302942de8d4b036235642dc8d0b1a5631fc23f93470e92576a090c3e50971040619b83eb2bb25684a0295cd212e457408c82030a721742057c339010902960cf801317da029465a8d57153a01540578325025a23bc641884506720d6c12a8064815f355c02b8d4e814b355c0178d59014a02bc640819f0202004c5f58d491aae04840fc8c3907e6576469441219aae01548f595ab2e5e23bc08a8255027104060578101064e30e2080c055044e17dc05280af1902004c5f58d57005e356439f83d307e60dcc8a640dd879e17f41e9828724ba15a4a908c5f21f206fc2059252815f1bc45d080a500aa0cac04d821f16125a5a055c1152b9102960cf832b00aa0ac4946409d879a0d2c8fe83bd2eb21682032c135136901560328d570b7a0152041c47f0249019604e8065064a020c59d88ef1a9e1f14685409d80262fb2042c8f910de23bc42b975f23f2610cb9e40838b6a015203bd4c707960e0c1588abd2bea2ae2036c0e10899015602a801300da352c65a8bed16762a64641820100ee355c0cf8d4f0576031419288f711f246b469588bf10de06841ce8643224610ec30686090aa60f8203bc01317da320c02a8cb5167608040ef939b023a0212036cd4b00262fb403b81df0f02020c59d805500da32cc5568eda80db02743c08083066e2cec036805504020fac42386f104aa2af45d0409d80aa32d2042c5b91a15020e0368c3a80ef01540368c3b008a355a036c19f069601b45ef95a3269d01b60368d591aaa1d1c02a8cb51a962cec1a58c7f00ed01b6036878103be355a036c06d186e067a036c19f000a01543b087b11676004c99880b50bf2070a02ac06d1a960c9c02a406f800a63da036c63900da355c0178c7f00aa01b46ab81f9005e35648b3892905fe020c03782bb064a23dc45f88ef10ae1cfc0098bed19062cec54c83392b565cbc1fb96392bc228d40c980e3046e0eaa041c1ff00a901be02a81ff002601bc5d0805500da355c19288f7117e23bc42b802f1ab207e43788c81167234a419c95ab2e5e4d6c0c982c5075501be0bf8b5680db004c5f685b90b7e049402a8b8719062cec685992d1a9d01a6030937c80ab01546ab8065818a353a02ac01317da01540328d2b1876079459d40658b72342202ac5b91a1616fc092847f16765cec19b8c3a808b0dd406280451981011e339802b056e0d4412698972be501160238019008a1a2c3b080550b6e1b7202ac375008a011c02a8019002601942db80c517c617e43458409024901961ba80c51a72011c0228055003253a408a85750d1616dc09284b5315d015600c86cd0b6e0492022c375018a01146ba80550d8e011403298df287e433c2db801880cb0dd40628d7100321d842db8cee80ab0dd4062817b1ade0dd48df825529d204543a280c50eca23bc4568857108a011c00c94932d7e637c15184ed210e01546408e8518f244648418c8680ab0014a498759154e19ac09082b70e6a42342c985b731be049486780550a124eca023c375018a35d4022c0452e024ca44354045808a0fac847909722ba573447682f3039e14e4070884d0df6219445a84db0bd601741bf404586ea011c34583eb0e8a1d840098065008a5c0443588f110a247ac34896950155019600983eb0e8a16ec09286cd084e240499686f90dee073c0708375018a1d8456083ed089a0b248df4047818a2e94ae6401f835264e200dc59f1851001639b873b07da001400d8d871bea01940928047003e1ce414b829f04aa1b1c36c802105de01bc3e687d5231220fc18f96b5003246fc13b8705229e08f2032cd870036381426284cb00ca57946ff873924723802032c01f000a0a5a023c0051bd9))) (q (ReplayFast.packedGroup 6 0x8cc9cb821f038d08de9cb821f0bfa0f6404d81c68467001c2db801902f6015c19288ef01361d8408a86c304aa05fc2dd8244827b07d418a813d0876329a113c5630bea13ec48e4213855e564a0f7c7290eb6242a07dc5f92c910316c08812c815f0c94476909503f2408c8a995870dea08ca013c3d30bfa03fa003c6f1004e00bc5db873f12f225fc3b0801307da252c19288f5119e23bc42b884511da07e4217832703aa2e9c5b98a7123ba010c12c80af04e242841418287144e2ec432f87310e52001c35097db0dea1be407d84630dd62f0c2af847509fa20e44198055063a0a943029587200a40341ee870c815f010c1ba8021086e4c5c93f816701f20f7432e8c5f0cc624fcbed857900a902b62f08054804f1bc447380ad004e16d400c4027804e3a1405680af00aa006402b8013004e15f4a12875b16be13f499a893f07b64b24971983732d61e441cb40af815a165400c80570026009c07392690cfa16dc19c812514922ec4ca18b96815b015c1928013004e039c7429269015e2eda024c61705e61132013c23706da089c01380c5069607e43b085f90b6e04942da86f1015a01243ad841928ea0d9c7b386dd072e055c0f7848f07ad012611380c50b6a1bc405685b7042615f48d48b6713ca20ec024883684271bc409280c5064a23dc45f88ed21fe425447788ad03f208ec1098bab15ee44e45c0421380aa08ec8a9916705fe084c5758b7922722e4a109c573314e451c24a9080815b17e40fc9637284a1bf4c0e8985047664aa013c6f1042616d411380c50026009c05690ad0b6e08f4143875d28ea0f3c3358b67176e31fc25896e8847b089c0628013015a07e43b085b7024a12d47aa86dd315e2e5a11dc05517361814b7642138026089c0628255064a23bc11b86f116aa2ba410986c2844f089c11b836c844f16d402b8227047316dc092834b03f20f342fd81372cfe1d843ad965b08325974a3a82b702f21b740e181ef072e058479083d6846f08dc062832511de2264422817b227e2b5a11bc58900320f34104805700aa0c941a586f1046e2eda113c761044d08de2c78b9684671a0402a423189fa52bc37590a1311d08be4aa82b10dd64ea448a422d8ae6588c9e1890502ce22b48d987128457088461242278f6205b210dcd2f3139085681c90350b8e3e4a0d8c00f0361084e5ac811d1719082e72785c71d15080e3a98013330e490c0f0409fa3ba479412a809e8083010402a4005800a11920f8c00506bd07be0028b0283cf001430f41e3800a42a20f0c00524a9077e00293ca83b7001465641d3800a44b20e8c0052e4d071e002867e827f001409f41c3800a5baa0e0c00521ad06e60029822836b0014c8d41b1800a419a0d5c00523e5068e002928a8343001489d419f800a10f20cec0053145065e0029872832700149d74183800a291a0c0c0051c8505fe00290aa82e700140da4171800a10fa0b7c005251d041e002810682db0014a35415d800a4cc20a8c005265d05360029444828b00149d54143800a49b209ec005088d047e00291f68203001486e40ff800a1dfa07ec0050e6902c62e5965f0c7d01b663a853d2ced019e5ee8b312b9631ca004c5ef00a9000602b8001198231140008125008a1d140c8800900ce0f7c3b3910b180e575447788ed11f2016c0e58857109a21bc1d397d3086603f4177823b0c0603844198835239646848c781d102a202c424c969280cf0024000806d00261d143b388f910de23bc422804500ce2dc4b6e8bc680cf023c5d640098e8a0004009806700121d9c47c886f11de215c422806d01fe0e7c308975100c503fe02282bb1abe162407f8055284a2d7a07fc0b51a7253648f0825b23360784986406d9aea3114009806700da028447688f9212a213407f406d87d62fccaec8be280cf16d4004c001024a004c00480452f25002600c806d194e287c60b8bcd198a0cdc05094d911de23b408c811f108a2264426806729965a548ae9099280a08f42ff81d90011019e05088ef00ce239a004c6f502023d2430a847d00110406cd1805480db064400c806d13462efc5fc83eb211e4f1c8ae909911da23e40e78539212a21bcb8080e105e61b94b298be280db00640368101014223bc47688f9212a213462288ad11320e7c00c8745066e53648f08385008603fc68d8baf0232095c10480550ae23d2423e847505922014444920b218a4c1c60e85ca81ff53648f08043066e1d141c2886f2b9a425c1f5915d280a183cb8090eb0a720bcc0e7869704e6038423c80ff2c5504060368191018f0064a6580a111de23b447c884510ae213443797512bd6010c1ac80c71892513c60440c7886a10cc07080190e8a116cb4a838503960bbc1308c6d1922040484b915d0a721b92036c01905760f6403694cb014223bc47688f9108a215c84a884d10de5d442198255062a0b84151927f181227dc648860f2d2a457413a866480db0aec00c80a111de23b447c9095109a21bc0338c2914b2346c19b93590c1e5c04adc95cd2a8243ac0ec82750dee01b2033c06702ba0152050d13d3099006e00290f6800302842da801b014215f42f780c7000200bc0c08481027303344ac40a1827202843a2894b00021d9c47788451a2e244c5a240a19302252c00081730271006e4c0894b000204e40508173024a00bc4a581390142) (q (ReplayFast.packedGroup 6 0x39a03fc071003217e42db940280e316d400c4025804a011607a8018804b0064be08c2f02f6011412a832511de215c42280190b6e2d940388024808b0c9447788450032004c01291dd00c500960038c8c803301fc022802502f600643b095a1022a08da022c07f004a05ec0038045013a000492882550142478458240a180fe011404e8001004a494412a958f02f5011603f804502f65e3c0fc8013000e083204ec007168a07e4647817a80ff001c68b402584d201fc09e807f064e00940038cc0804b0094742817b003204dc19288ef108a477447c886f03f247e4ad7984323dd0096012807f0442009403f83cd3026028408a832511de22642fb8e3d037e071402a81790ae25b3c0488831013a162c23d807881430c9447788452a9605ea03fc14500fe009408a97d50d46064400c80072e46031c1e680a103ea0844b2085ff155a4d0c39997ce818f05ec00c80072996031c18b40a1800e00643b080a111ee22fc47788ad113204541cf8e3d00aa0a340998f491cfe045c31f9183218901fe08a8019000e35d419288f7117e23bc45688990032001c01286a3015e01fc0b883dd00aa08c437a9975203d05c62fe832511ee22fc47788ad000e0f3410480550ae22ab4058402582f6001c0128145ab4205ea09ec5bb000104de0038d748267015455685cb22422e7a096cd07044e4dea08cd7bf165903d62db8000811b001c3b08b4507da46b46604077864a23b487f88f5119e07e41ba849b228e1a7435085ad05fa09dc3fd927680cf05140e94057ab6e04940a28f6700931b741eb40118bf247b2003c011000e09ac02b8c2f02e204940fc832511de05ec12a8e3308fe11ec3618115108a47740248c6f14021f8a024c171024a015c0fc832511de05ec00882551c6611fc23d86c3022a23e44378007057660441e5834b186e07548ff82b1269e3294096805509560f748489017194e348c21a8433204624a430c80e114c20122008c17102f6015c19288ef03f2001c3b081c70022019c046834b23fe265c03b408d838e05ec033801100ae001c0b8832511de215c42281f90ec230bc5b2807100ee0454095835d066a2804042c031106242340da8b5a80ef2d9461785f90b120dd42ba80770b6a00c4846964301ea055cca081d308f61b747b38e332c6241147bb825f04b255547e083fd00be22dc4718f090fee14342ce8461209501de2fc8c8480e3479408a806b80e26014a12872f00d501c62ba803126f642340ab994100d6074c0b381ef32664b12035c5750bf24f642da940303a600c49bd81573282059c0c5931713aa07a415197ab00e1019e0088057000e071c0bd832511f221bc4778857108a026c04f94f118c204dcb0a401182f6015c19288ef10ae211400387610032501c033809f14c604b411b82af024e04cc637801131d9019e0038019280e071c0b8812500ae07e43b0806707960d2c8ff82b1269e01dc79584ab031213dc1e791730dd61b74a3c85411d3d019e0e38171024a05ec02b800700d6019c6178011194e001c02b81f9064a23bc476909502f6004404684fd0032501c0b8808508f64d5c15380992b9e5fbc2f0408d8032215c02a8c6f1a460ce439f977b2b5e392c19785c50745021600c801102f6015c19288ef03f238cc6378339010a348a008c54f02e204940bd8057064a23d444188ef113221140fc8007057611fcb5e8e3309a2135402a825f04b2280c27e808d00220cf408c835c811b40d42898f0280cf015c0bd8171024a071c033806b80320c944778899000e0aec2fa85ef00aa5af45308c6f1a460c340468ca680cf071c0bd8357003205c40928057064a23bc44c8857108a001c0f380552d7a329c63791e5022a04f4a678f2b0dea0a8c0358066827b015c0038019280e05c419288f910de07e415d8761042613dc11986c50dba0a1c14b8ab9027a05640b2423389ee30bc09280990a1a0d8c9bd815717be1b742598e8c8427147c626851883cf5f7c27e8cc2838f001c1e8832b05c20aac02b9551005e1d84a038171130e033c1e7862082e305ec02b832511de226442285b702e204548f281e7038e01540ea942718dd071e0038057064a23bc0bd8171022a1b0c12a81e707a2505c0e3923723fe084a0f3c171038e16dc00c800703ce08cca039237042713f410995cf2d0908ce2f785b700321d840ae821f8b761ec20f3c057064a23bc4228171022a05ec1ae833500aa16dc00386c323ca071c44c86872f46265c6374171838e16dc00c8057000e087c03d8099012608cc12a823b048217bc27e82132b9e5f7c97e97d9266a074c9718249047a079cbd5817114bd090602b821f00f6001c049823304aa05ec12f85b7097607e412083d10b760cac52f864105c2261c0fa82830f864d8c29280190c5a31fc8278e79286e51ea120c057038e087c03d8007012608cc12a85b70032026461790c9047a0d8c41880310492121c1138c7f0d0e40e211ec15702ca16ecaaa948119ba3164ca0423b800e0d2c9a781d523fe0b7cad181650b765202119c007043e024c0e385b70032015c119834b269e07548ff95a3069616ec20b81648467015c19288ef02f61b0c42291dd038e16dc1ab9928843f015c0fc80070576087c2f786c509d2316a10fc5b70032001c15d85bb0c5a31fc7838a031cf1071e2db8019000e1d842fe83d90136) (ReplayFast.packedGroup 6 0x4fc1a441e98b9622cc458885d12125e320f3c11d226d044e1f58869022610d20eacb0f15fa2c640ea9274832b004c0c1849080f30ce419b807880230f2c0238081013214340188011020606520eac857108a47745f4927e83931814107409f908a215c04f41c7920a1e22000c0011ae5046e000811a835b00040d641a78002069a0e2c001119506fe0008d76836b00045da419b80025ad20c4c0012aad05ee000993c82e30004b7a4151800259320a5c001219905160008adc827b00046a1413b800231f209bc0011a6904ce0008c62825f000465e412b8002332a08bc001168103d60008b4e81cf000457a40dd800230b206bc0011751031e0008b7e816b00045dc40b1800235a2057c001199d02860008d7c813b000464d40978002351a048c0011ad902360008d24810b00045ba407f8002325a03cc001181d01de0008c0080e30004628406380022c7202bc001162501260008b52805f00045cc402580022cda00cc0011a41001e1dc95c68003012402b802f00c6015400c8025000e00042da86a3174a466c69c40638032509407a834b0b6e20ec1b3812b0276021202bc013016a006407a832511ee22fc0128001009200bc02b80710d46239c03b806318fe44e203bc34b320210643ad89d50eee5a043cf4063800e00045a2405784aa006407a832511de21141b081150092509441d4049803203d40128007064a23e44378001005e004c1ed804911ce039c0d58ba5082a2eb2024c025064a00bc0008013026e0234742402f805e09ac131801901ea07e42db85f90ec201248468079069601dc03f816700c6166c02b4077803203d403c834b009216d40178255064a23bc42285b7024a004c0038bf31a620d841ad8743022a1c6c38e833b0aea01dc58f8d5d02ae2f7a03fc09100f20124012802f000e00642da800101ea098c1358255064a23dc45f88ef115a2114406807f022a15d458f8e9b2352015455684f5227232c2048c079009200642da802f04aa03d419288ef115a21140008013000e2bec59e8b3306c2480408a80550aea46a458f4079809200642da800101ea16dc017826304d6095419288ef108a049415d8013000e150c03c857500c64dec0b392e317be024457d91dd16190246003847300260c9447788450a8623e443788f7117e20340fc807f012247741ad8c7919161c6c38e833b00ed024601280070002004c4d18bcd17e22f1c21d945d0c864c3c06b82f107c61544226407f804a004c003836103362f3203cc01901ea0c944778845101a00040128013000e0454adb83612fbe2f3457d8bc7305a0152031c02f04d6098c00c8049211a03d42ba9941163d012600c85b501ea00bc12a832511de211400080250026001c03e807b1292269c1b096f11d4500be00c8b65003217e42db80f5005e3d9c15d807904fe0124008807f0526018a024c01901ea07e42db81250ec2166c024407f803216dc01787610c4101e600c85b7005e1d8436e829c805f006407a832511de21140fc80250026001c1438aa7005e0cd403c937b0aea04540af829706ba0e4c18a87ef179901e65b28018805f00645b2801901ea16dc2fc802f050e1d742da961b2062500c0af95030aea0a5c96b825305a265aa017c01901ea16dcc0d802f091e12249bd80790eba0a1c007903102a101e600c85f90b6e3d9c01782bb0ec21b74031c01901ea07e42db812519fe144c362402f803200bc00c80f5004a1d8452480710f6100be2db85f90ec23d9c36e801901ea07e42db83d702490006017800103f2001c3b080630e561ca43ad875d00e230343168aad0dba4152031c01900c6164c00c8063091200bc00081f90ec201e415d83d901365e6492e80d880f30064017800103b6018c244848f0ec201fc9bd80fd173a00640318489091e4f4c03c80c7005e00040fc801301ce0b148074079803200bc000848f09124dec9e990a121ea0e52031c07100c66114276809732a2006401780012cf6592c846827f0e661cbc395915932a200bc00080790b220e52031c07100c6028400c802f00021d84b3d85fb0122148427680971492027439780250d6e188204bc019005e59ec2be80550ada001c000832511de22b455685c881230f3400c85fb2f6a00bc04e87330e56000404b80910a12423413f8395290a0e6418591bd279d028600c85fb2f6a00bc3b0967b0e5e009407f80a101221ec4061856a81430064b3d85fb01fe15fc2be85210a76006401780010bf600943b087b116165664111814b076e3cb204ec3d901363eaa035c57d00a9018e03880190bf65ed4031812f0afe59ea031c25500c61a8c04e8055000e00642fd802f00020c9447b88bf11de22b4422817b22826414c7895df047234ea031d8cf003101161a580fc805f16dc00c4025804a07fc0224025803200bc022807100c60f4c0038025002601fc19288ef108a07e43b080e7016a3a1435185b7193a479408a80dd23aa1b748228d7500be00642db8125064a23bc42291e5008604542fd88f7117e22b40fc8007039202bcc5a805507ee0fd430290bb175a35bc058855304ae125c2bd864680c7018c02a8025008a0c9447797df003216dc42b80130552110c05a8e85297a123c015806a80c700940638025008a0c94477801310ae0064003806301420b1474295cb1689031e0038bac8143009404ec0450026)))) (q (q (ReplayFast.packedGroup 6 0x107c056411186ea028408880b1051201fc00b822d0dea08ba088c0a10bea05340378251061201fc084d99301e9041600c801307da07141f740f387da071454f406f802e1e9c03740a38146098411c803081a3080402b40b780120402052c65507421eba04cd0cf00da1462046c2ed22120adc045d0431f2a171c81f407780e61b5c029875700ee1cc42dc816e80ef01cc14880210282004c3ab980501160aec13182fb163e01dc0c98945091212941e88a2f130e3b0caeb983d306e637412496e7001214948848ae10119022e0298757036101de1678013300a01cc1488021028209542de83750576098c17d8b1f086e251424494cf1e560b5404585fd00121444c1e818d00ee29ec1b486ef01e619540b095d305da2b841ee8391057a4424046d8bf14061ac477d40778b7a63741248853290201da045c0ff0a3e1e941d44077989e0bb458d861d07860adc7e540738b7a52c487685b900e639ec03b90450572019c81d85131e12022c0119021011a3fb4282962d08da0ea43734023b2ae03c40668022811b0234784408b80e639ec03b9045057240ec2de936d0eea500c2dc808b2fd9023616386c4811745cc02995032c0501de9b687750b7216f4867806d20a20ad403b903a80e74db43ba85b900e6019c0458e731cee433c15380771ce1022e9b687750b720a6c15990372082433c03bc1290a3d01ce9b687750b7a52c4039806d1ce60a6c81985131e02022c06680bb00ee008e011833281170a6c81985131e02655c03bd0190596280a039c5bd21da2c2cbbc8ac7054a0aa47388e790a26141471a8e7500e6022c69e80770b4a5514722888f02be05843ef8e3b28b6395a045c68f0d2639f4010831121a101de69e86151acd01ce2828e751cf21d5c335868b08c214d402f849316161b0435d82710516150441694410ad639b472b80d109de073c4448887093a21ec17884a70a1639ba033c06705520b0c73b406785ca39ea027c04f1ce20adc819404f858a0ad4739404b86063cea023c0090a3d005e00e804b06964d3c00b94f100ce040c027804680cf005c90b82b10796012cb1f94f10696501c033816501da3e7414797dc80cf005ca78804b06964d3c00e810904d6011e1a5934f05620f2cb1f95f5280e20c41a699bb0332019a00bd4070096011c016834b269e044400b81d3030a32940b383dd05620f2c00e809323fa13dc375854100e617e42fa817102a2172c45788b111362424689808d0026025c03b914880e703fc28c87b1043e534a023c2b1003a0f2c0238f2b02a9012e04580990562501c1e58073298e012c7959355059a082418986eb0a12143c28680ff0f6216ec1064073811600748dc80728117026400e808b056253c490b82212e0e437c0f6810502c902664f489550dbe0294158998f06a20d4c4f4809906c5022e1589407079606e439883530dda071c1e081d1002202dc0458ac9049a4d520e8c731014b501c1e580a4838f0ac40dc87310dda501c1e59717002202920dcc2b1059a4c6486f80b92e0e0c4c90b86eb002313ec008419f84aa0d020bcc00904b614620bbcfa520fe171c83e41759d32171c74e40dda06e39dc15c904081b318140f4915b0e2a071a032c5fd028a023c03f801307da0f640dc80b105460aac09e80d90202019400c83ef022a28f206cc167262e216c4589201046e05dc067824504b2099439780ac80cb0f640dc85fd0026051415780dd02560fb415d808f00fe05144b68065013616dc99d80711502074c67780d881bb16dc1ea864a818b0a3488140a384760934130408f803a06d2002c5fd01360ab4bfb83cd184a57a41dd800527bd0076047819f03a207e40ba817901ba001c0f880c5003a5c1c3c780a282fb001458f40dd833e074406e81f902f205d400e85f7079a0ac41de91ab0e661cc41a581f11f0608ac336963d2c862ae475340dda632067c0fc834b02fa059c0e8801d061622bc483821b12aa13b437a9307011a329cadc80dc861743f41a283ed066a57f4115c09b29e107e6115819e8147028c899419f8562026c2fe816d251a1ec40cf81f885db0bb482443098f0201fc08d8013025612e41f64307a07a0ae482343039c760ae479e401b8b7a006a180c083222901de03b811d0091006e2da801b0026071217acea11d06394a176d04f0b8e3e62087c23304c2043c5364233846602b2173d717197e15aa172c2b720a10b8629f865482a305440488601012d0b7e004825b00a90b6e3848259048a61a2092c4d302490b4e268812485a3125c09242c989320492162c4bd02490b0e2618124857f154c09242bd8aa2049215cc4c102490ade2628124856b132c09242b3899e0492154c4c702490a9e2648124854b12fc092429b899a0492146c49b024909d62e185868317170c0c542738b86426a0c6c5c3031901562f2805484c3179c02a425f8bd2015212dc4fd00a90966280805482ef05dc02a42578bbe0152129c5d900a909362818054848f188c02a42458c520152120c5dd00a908f62ed8054830b061402a417d82fa015211dc58300a908e62c28054846f17c402a42338bda0152118c6d50aa900f6064803c844719c462b420992620822061d80501850886220874a841f14f496141418eae40c203ec07d028108362028124807b02fc01e420987961c1a0fcd7fb14a907bec0c8f90827f) (q (ReplayFast.packedGroup 6 0x24050c2db2cf1027e3a387491a79027636d8000812f272c00040938b7e0002048d661000101fe03f801317ed023e2de800080ff00042df807e81170bdc000407f8002004c2de8bf300922f64041808b0dae000400985bd17e601245ec808317ca15bc2c5889d119e220c463807f17f61d34146866122060b4c092869d0d421a24304860d057e00e417e868c81170004024801317b22f943d690ed14f21dc45ff8bfb0e7a021630580c480ff000400986c70aee29e45fd407d9c760adc79e4079a16659e2038d1250001019e03382b3054e0b0c744406780ce3a441628e9680d701ac038807900fa0a6c0ba8e5080fb41bc2e38fa080f30acc153820a80e301c415982a71d1d01c674e829b20e501ae17a89fd056a05da033c2b5056e41b200cc0190429018e85b93a3026101860338e73004b019c012904480bf12d409840578012575a024c5b90001010e69c8ba5271901060048260805f4b8c4698164804f2c2c84f8caa804b0acc8204019a2120ae404540179522029491d865480231b5c000c0010022005c02f8017008600640cd80e68033005c04f8071003200bc0008093033602d406b950d291e629a00bc04300e2004400b8025004e0184020804907ca015a030c09707ca04ea020c01100e2005c0138025013e00640a88043005e15cc0208091013a069c380404187ca1d246438be72a19009e04f807100320544021802f002232c403180af025e04cc2b9874904fa16a2012c01100e2005c00c8043004a32c403180af332604ca012c01100e2005c021801307da027c00c8151004a0184020813b004e04da030c011013a069c0b586768083664c3a48c8700824e2a012c01100e2005c021801307da027c00c8151000200940248057022e15cc3a48339239a271c482867b0cea19f47194019803201c40088061002e01ac04f80430bf2096c03c8261269201d403e994c80c306d404f807100220284051813c8087156c0da804300c204840584061811e01c400880af06120044000805f8de2031a017c07100c200bc04f8019002217ec3d881e28087023c03f402f80021bc40088061011e156c0388191003206b40638085005e02d402185b501ad010e02f80190b12077493791cd040a07ec0708905108a215c8ee91e5258a010c07c85b702460b243f89958814f0bc4072926080c301840da40938de200ba030c0190b6e124c0388011002e024c3638cef015201c4050801100e2005c00c85b7027a33bc03f87490ab603d419c999300c1024e05380ab012600440388017003216dc058801307da0ce436e80f5016601ac2fc866b00c2096c39e810f01f902cecc9813c816301c405040ab814e01c4008811a814f01c4008801700fd024e03884930022005c04981bf014e02a61ee97ff04a1029e2498093037e006405382bb0b6e3a1c15c82b714063c4c82f851320d1029e0088071002e601c2124093803216dc0534071803216dc03881bf014e01c400c85b70dba33bc2fc8f67208901c609e8759003216dc2fc8071036a026c63a845d0cd61c0c1e497290526127a038c011013e02c40c498df09da343c12d4011803200442fc81010369004600c85b5027a02840088093015606d4058807119aa072412781f502ce309407a4011802201fa049c09300320f3c05440118126006404781b50bf216dca0185b70cd60ac47c1989d03de3cac9d493550022065c07d40ab836a024c14380190bf216dca01875d2a4a40c41e7844915022c7a049c0190b6e024a054c5f900d6096c05980788127024c25a81bf19de1b7482280a7851a04f203cc25b00f1027e2da8018812700642db822280f301ac11940758192450a037c3d1282e5164ac1406584b6147a030c25b0cd64bc437686f505463d1a020c0d1190d009e0b580d8803b13b4ac5825a8033009c0208001003206d4041806113020fb4032807f003a03cc07a974100e101960208001036a01844c083ed0032020c19c880701ea02aca0f4061802606d401380a1002e0c2407a807f0082000400c8083100e0fb2013c0410002004c1f68019036a020c013812b00c203d4047807f0672027ca0f8869022a4e5c0fa821d00c9018640394ef127601fa013c0410002004c1f68019036a020c0a2948d0f52029c0138079038a507a020c0010de201bc009806107da051400c813d036a15bc02080b100ea523405b87a9014e009c09f826d00e2180403f80f51d2a06fa03ac06f00260fb400c81b5027a01d403f801d186e0714acd807080eb01bc009812b07da00640da813d07de04540e29397013e07d410e886900cb01947a9843a808306ac3d3804102f60d1c0a5406f8002006409e81b50142024c03880f300fe01d42fa814d00de0c2408d810880eb06d409e801901620414305807504b602a2079c1ff002d02a6ba197330a9e11ec89340a380fe02c4095830903120772037c00104b6002409e8749036a00640a2814d0ac6089c683812d00de431c095830900fe0f9407a80a30dea1e1c48287c504ce0fb2051c1451e9a1bac051803105460b6416b810306e203ca049c13d01421d242b781450222002412d8129029a158c03790c7025601fc049833f01524bc437581bf05460c6438f40a9867e1bd4adc80a9120a059c47080550cbe091ca9986ec8253096c00480a1027a02c4144807f002e08bcc4e89e90e5e) (ReplayFast.packedGroup 6 0x5840b180ed00aa3dcc7a099810d2a40aa03cc0cb012901be73b90492082118429780db2116491202fc001006209c404090cf00be1d4c3d295751cee0a5c09885810a1a11a47de8f05297a015c7a0405fa19e3fa4018823504e2017c14b801b219e410473b81310a1a3c14501927b05761f3462e91892512414a02fc0010eaa1b5c9434031804200047f485b91cee016402f876d05261b5c80e8ad927ea1f343e788710fb601bc820813122e660bc01f8f0500f6013428680312092115c29784ee80df4f5c86782990386414c824828304960e2417993051ee6075c815405f800239dc2dc807320a2009414d8299206e1d549018771009a1dd463a4055800239dc0c880550ede05cc0d98f0480ab000473b819121da0094c3c81b31e0a14340db81a500a9015e06d80371796491202ac2ed00a9013e7dc8e5705723eda023cd03005e023c023801b1a22329c9c48c2a808f00042df801b0002348c653808f1a22080468b90ed0dae011a017c0010b7a006c000802f194e344410085bf1a4644c468b8047b30e20543788fb919ba52048e192571ce6280c780402f8036329c68882011a06077463780011a22340c2df800100360d2c3058749194e08043ab950d271a22f41ee88a7072e581c0a488150b5d006e00085bf0002012404780470036344402f81f50f5a340c6918d17271a1bc41ee93151719006e000806f00be07d40478097003634cc0548057009d006e037805f03ea025c03f856f0036182c31f88bb113243a4ab980831689006e017808f012201fc00d8d5f187e35942c69577112d015e5dd805680df00bc048804700fe314c6bc8d751a8a0cdc3a780830cc224d202fc05f00de020c04b802f00fe2d1462281e51a7101be00080490f5a4e0c134405f80021eb49c1804904d2000402f8091008e025c037807914ea1cf40558b4b166a02145a840ab8002017c037807914ea1cf40178091008e01fcc90833718a6312c0428c3480f300bc03f86c700f20474c9088c90e360cdc3448c4480f301240488047012e01e45a5406f8002017c3d69383009202440238097002601bc41180798232225c87f8b350ade1d34146996f0b5101be000807f023a507c38e97e31142212c48988970f5a4e0c017809100de311202fc0010f5a4e0c04786a2809f3d2c69c402f8002025c3d6842f170e5fac03c805f015e00bc0278fbd1cee0594903995a809f000402787ad2fd62e1c03c802f0eae023c04880970452085c03180dd096a4dc40e18471306e0bb412f404f80021eb4bf5804f07a2575c195851700ee0ba2027c0010f5a5fac5c38079005e0244b879041015e025c03f8049102a047499f402f800202bc00d87ad170e02440238097015202ac01781f502c24e341ee931507265eac513402f8002017c04b80af0f5a5fac5c38049009e45cc017982f00264e0c4fa8a5f066251f4751933e809f00043d697eb009e0004057801b0f5a5fac05580970152182c04893a320720ad473c40af8002017c3d697eb170e01e47a080af1e760ad471d40af80021eb4bf58b8700f2017c7a080912e1e01f202fc0010f5a5fac5c38079012e004c0249939335600042df8091012e004c024993900bd01a67f2847b1cbe01a415a820f1fd102ae023809700fe0124691811d16a102a6024807f166a0474681401b8036025c03f80491a22047459f408b9e823d0c9d1807c80f301e407786590ad6150432d800100f219640778097217215ac585853d0a76575c28880090316006203cc08f000201e428885131616575c05499570896025c0249173305e061c87a808a8153000404b80790a22575c09c408b812e004c0249173305e60f44fa8c4f02d22bca03cc0012cc2022c29e8ced26e201e2045c0010152011c055808b0eae267c078864c8117022c055cb0b012e141c00490b3031623fc00c408b812e02a4585854f008e14844cf90b5017203c434290fb04b60004023842d07ba1eb422a84ed270602ac0c080af00021eb43b8829100420dd49c18047012e01fc009804903b6236c045804b167e02c4765901116421a6c2b893450b4d02c621b8ae715ee081457540af80021eb49c1804700920a5c0b4923f170a059408a80af268a2e9a057c07f00922ddc8aa8b9081571cbc09a8d3681532c2c04b85150a1203acb3c90b70a7a4b6c051c01900a9022e2b08ea9057238ba034cfe71fca0ae472f4047811601a4024804704d101a6000807f015243b4363804900d20474a1080a30e361c7419a8339236e1634a9382c1113a1bd4138818f119e1a7c64940a380fe02a408e973b06ba020c424889f229234e2037c25d176255dc5b14047815602a4024806900fe028c03d8081017a02fc0608a671402011c0378339033d028e05b80010ea60f44aae83dd015e01fc02480691a8246dc051993a815f028c054804900d201fc63780f7016d028e00083d100fe02a4051804900d21d4c04b8013325204745338d031a82557405b8c2b07ba05ac3008cd08157000487685bd09d2575c28889d31a8200043a983d12aba104c02480690b7a1eb40f983652b3228b2054c0970152022c5a2800100922cb42b7894f0b7a01fc04190e9112e1bc45798d41027e2c1cabb8b4a8153025c59a40a3800243b436d85bd009201a46438097167e00042de80491a221d4c03f87ad068e201c23d817904b6))) (q (q (ReplayFast.packedGroup 6 0x359461f83370602357a012c0250c16010c14691032ffa020c4548c451212594a021cd6f0ade004c04190e9112e22845fd80431895009601280970c160a3402380b2804b02e405880250101011e041910280874254abb860e803700f4024808f016a34440098d030c1630ac5ec8121003500f6024803d008e024c0098be5186a340c69c83370de2020c5cb973b02122cd201ec093008e02f40478013009201b40378b0b02ca010c01e807985c200ea01ec047007a0014049806d01f20a34037808f002602f402481650086045473980d7208615042b5803b01d618047808bf31a22050c3788a0280df024c023800501f201b40248047017a024c0098165008604c2036c04900da024c023800501f200f41468e73020a031405e808f0026043c08c80f501ee04cc0989257305e3c042548a03052e0aec4fa406d808e0414049800501f2031405e808f01ce005c85c8245026260bc0ca84a9002a014c2c08296808f35140248c531a46011c19b8093007a0c046ba404780262ffa01ec093007a0014036806f1a7a011c625406f80262fea023c049018a35bc02380831a39011e19b86f1008e507c08a806e808f2e2c0bf804680df1bc419b90e92e762284437884b2c1e09545a59615176101b60028d78807b02dc0028013012a00f403780a900f20cdc3308093009202d40418c7a807b001404b80cd013a012405a8025016500ee00480c504b60282012c56f0026198404190e90156587c44b40058126001200dc33707d65b04a5185f319e90016024808f003600142a78025002602fc00880910eea500c3bb803d131e01b409e826f010a0264150877501f600ec08b80af2466049c76091588133004414e408580220a14b3986be80db480c04c403d817e0044009821d042201b401d80f3247a00f414e866f08dd01b60088013053e0a84140846e804b529cba1982f22e6251453186e30049001600d808f017e00440488775280603340058b0b0ba604dc042806d000a0f3c55c4005813602fc00880910eee1dd4009849f251a191413580f1272e0014093835502f903c605f8163288207f4c0a816e810b002c04785d300fe2c2c05f801101221dd4a01806d027a02141e780ce810b004c077865302c901fe07880ae803701fc008801b010901ee03d934717ca2cd4ba08c3480f72d4403d8bff156a3512042c0cd01ca012404240e5822602ca042c0310026020c0428b5117fe2edc12e94ee810b00c400986f116b22e5c042814515e5006e03f8011019a023c095810701ca006c6ba4107809204ac03f80bf002202443ba80cd0026041c2a780310106051c276801d04b62d44c838c98828f14640c18212820f023c0058119017e00440488777002619ac60f856b2aa2059413581068257023c05f801101221dd4a0180cd0255044e5a28c451a724e246ba407f811e004406680930092344461f801317e6051c688811d1ad60cdc557807f1abe34cc04193650225051e0098bf30286020c3a88c3e828b08040f34143987a566c6984107820e051a090c03117b2345c3788b8d0242026c17d8c6e828301d49b940ed87320e4c1a580ec80cb0024032413f9cae0adc7dc4047808e2caa09ec0bf002221ca09dd957052d04e6c9c99aa808701448b98147021e065200dc01b008501de00d9980804f006c01340178036005a000c077000104de00d82e68047006c011407380e6000209ac01b03a904ce00d8224825f080c000412d8a960002095c01b03ed04a61218000824b288c00041238036214a003c01b000d046e11880008233006c84f4117803609e2088c01b16f5043e509800082133e040004105a3860002081c01b0851040600d88e681f7006c6ad40f9b30e000207bc01b290103d600d8cdc81e7006c85840ed80365cd2073c01b1521039600d94ca81bb006cae240dbad72000206cd5750001035eb09800081a3574c00040cda1da0002064d1130001031e00d83da818b1e9400040c18eae000205fc755000102f63a980008173006c65c40b7803632c205ac01b194d02ce00d8cc08163006c65b40af80360cca055c01b179d02a600d8bd0812f006c66340958036306a048c7710001021600d8b7c8103006c60a407f803632ea03dc01b199901e600d8cc480df006c664405f8ede000201dc01b26e900c60238b2c804b0864000400b800216fc00080130b7200c4005803b004a01cc06e876f305e27d403b8517028500ee73b8001004a407456c805f00420bbc00580310b7201cc36b9239096e4e8c81b8525209e00ec34681d9039e01ba005c001004a002c02f80310b72004c73b829f0ede1db436b84b70262077cc17962d13ea5fa415d815d1406145c7824025800200c42dc82951cee4144012829b206e119cb16400b8036000429280cb019a00c42dc8013203a002c8158cbf08461d4c3d290ed0dae447c098982f13ea077c0ae83b5220d002e56c805f00420bbc02e8079091611e43e6800b1ee6057c0b08e771e8265747de407983ae0734037cf7302c23ef202fc001003600c473b805900721a2c143828f203a2b6414890ed20a2009414d99a9206e414cc3d94c9197e413c35a902a8073000401c829100e500e614c8291004900c6000803104e20a7436b934b0071015605d80788073000400d803104e23fa473b8039052e017c82485bd208204c4230806f1f7a) (ReplayFast.packedGroup 6 0xbac3fa88710e22053c2a3800d09de40fa003c0930006012400d801d004245ccc17970f00160adc00980070bfe1ebc0048023006600dc01a8491001e4f240458f01003e0982011c003000a024c00d801d00425c3c00387af001614b415b8f6f01be0dd4922917d0f9a3e5443894db09e240fa003c00b0a5a001404982b71ede037c024837520860764011802522fa1a347ca82f9000e401a012d173305e002c15b8013006600dc01a8491001e4f2403e8f01003e005a011c00b0a5a037c04982b7000a0e4c813803905fe0de47f340218016037c04982b5000a01cc06081311eda12dc90e81c32746149481e834b2072048c0ec8393204a00e417f837900d1007600d80050126000c039805f0182083c2e98b0b2ef2434400e8307004600842848515014603fc0d792db06960ebc1cb4023a28a0164011803501a649ec3e687cf0fa21fd43ed80870322046402780251ede410c80c81d90d4900960028375057240e47b685a5301d008677f82b91e010076049800500e6017c28985050a2203fc0108eb11e02001458597791e0e07641ba801d0b4a38dc4444021812614142898b0b0ba600140118a0300020aec0b480250dce0eb4bd5401b800a024c001807300be05640af81610036083c2e9977921a2008428985050a22666cc5f926b01fe1f343e788710fb6009c00e80231406021c00082bb02d2313c14b83b32141007600e81bd1e05009e79e8fb900ae3c02010c01b000a024c2e990d102b25de4107816102be055c001807300be013c025995d0f9a1f3c43887db28b6007401090331e021424c2d903e80430ae477f85090a2a40d405180ff2a8a06bc564401d8a4a45142b580eb1e15006e0b0815f0006024c00280c100160ad406f801b02623cec7db84b703864e8ccae8525071a5b9c81c87d100421754812401b8006024c00582b702c2057c002815702b20124060970f027e01f4cae80570f9a3c04438804d0a1a1244007816f207e115c1a5852709e61ebc00d4003800a03040248093003a1ebc03a93492746050485b800b004e032c2a280731ce6018c73a805f00125514444888b111e46848c787df0006057c0b08e3b1cae1114a2d8e4d1c6a01340b780ff069606bcc1b400381260014039805f0182000c07b80ed02e60a441498e351cbe00fc7364003800a0dd4722918b1c9a024c02480131cae059407181cb335664e40a781910352000c0438e34804f024c0029349216e002c38b8075019e4facc4f815903d600141ba8e7d1cae39bc7228e4d0a5a038c17f9062803b00140248093004e1a149eb8e790056057c0b08e3b003a00b42b5871131b6193c0988283052e60bcc47805306f500b673c8e57039e39cc29a8049002615042a3800b12ce39d40718bf31a22118408e84ef1d92081a00ec16101264f5c02480050182499cb738541026205bc026801c8057024c9eb80051ce614d41ba8e4503b216940a98d3d0fee4684168888700565d3c2778e748057001404980731cde0e4c141829321a21c44736800b0a8e029c73a40278056001404980731cf239f414882951cda009c002802105de017406090311cfa39e429c809306ea05640b08e5701c2073c24e8451110e022486784b5038639d422b834b09e609cc7e5402b800a024c1ba802b00e6397c73c8e7d00be0a4c29c802100ba08d417e82771052209c86c802d02c2395c0e7847901c603540058e350ba6145403f82dd01fd00b600280c106ea3914bee95210726462c022830501ba3932015ce7d0126001406083751cf20a5c736853905e6009c0b0838d071e395c0e18e6f01c2073c8a8843108ee21841ff402781263914013934b000a39c40ec805b0a720dd40988e7308b216940a987f72342221ca3884ef1c6a142473a402783b2016c1798539000a0dd4b878e730b4a054c8d0947108f238d42898ad8804b0014060810303010076049800b027e007415b8e7912ce286c71a401da0863c0431d8a1a8037005c97182730bfa02b200bc08d04bd00160498005003a031405e97530036056c01693a502160094941804922e6023c9a78017007604c2012c0bd018a4d3c073401d811e006c002815f02c24e9400e83d9257d007600293a50092024c00d8013004a433c00e80bf004e00acc2f815b019627a40f0402ba19e00b4085810d22e64a0c12f81c100d5009e002815f24f200b401340258092024c015801300620094041807b0026010a015c00502be0124049801300620094041803d0056010e5f98d33167e30fc2b78c88807b004c5ff8b51023a01f2015c049006200140a48013005600f4a6b8be4807b1d242b7860b292900ae002815f00f900960728d5e803b12d425b802d0196056a00dc08f0036027400e801b13a600140098011004a04c458585d302b601fc01590ad2abd009602a84b6803b0014024917302b6032c97d800502c2012408086a322e6617c0ad9511161603ec0058967056e187200dc01b012600140098049003a056c856917300ce002c2e9807f054100765858060803700149d28093019a433ca03805509624bec016847102b6544412f8b0b00d500160478005007a024c00d80251a6634e469e80b7013e004c0418661186a2f9437883eb066e00745cb827b2876507cb9d80090ada045459a80ad272e42e4ba14025811e00f400d8005013e024c009802517e6)) (q (ReplayFast.packedGroup 5 0x57c005800f001a16040968ab9019e03a40dd8c4f267d000600280092a42000c0098421000e2924b87800b001e0034047801500821954046851300e2000409d4015801a002c0048003000a004c2c88007009245ccc1780c501822514a3282970b020592004c003000a004c210800b001e001c024808f01820e240b7819d009a005406b865502ca002485c801704a6147a00bc00904b6098200ac01300061e6400780070092001452482df01820e240ce811f2e1e45cc13a816501fa1b7c00a401380060014003804922e660bc00680c50182004c1cb83930696645c00b816500a204e40bf823e802f000c068800b011e031400280c1020a42e492b80a500c90056005800f011e566400b400b8092000c04780150a7e002c2a680072a5e001406d841907ba036405d800f22e600340098a490cb6030ca67883102122c7c09c8213009a01dc0b2877d13be313c1c78315026a022415b8026802b0494001400f800e01248b98003002a003c1228124801f000c0948007009245cc0628005001e0064afc81868033000c0078007009245cc00a8009305e03140b6817f003202b439797d08033001c024800322e6005412d400f8006001c0249173002a08f40074015825209cc0878ac8801f001ca9780090482003c0028049000e454406080030e6205bc02681df033a04a48b9800d011e0dd428f80712b3204ec0b2838f01921b84171816921de00440c88111030e0e7c00a8f3d1e723cfc79b852f0b6500560c88005005e004c08e92688023004400a8e6f00ae3bf200ac0192a3e005472f40199cda015c77d4015aa3e0e6c71a40119e723cbc7528f2707363cda007c049000609040039173305e031400280c1008a29b40bf97d0801b001c00a802900921242003c08f13a6000c06680c5000a003c20c800701f2046c257812e800f0014001800f0842023c0988071000e02ec07780eb001a004417080d702760e3c13f8165022a00644ef85210dc60b8a00cc049000a000c20c80d7336e05a47428013171a45545ac40118262000c047803a801b001409880070176000c047800f0842003432a803a801b0014098800701d6030400180cd001e0a4481880ef011e1064210804901ae00ec139801909f61b7c58f801104ea0682003c00d000a04c40078003011e16440318006802300140018419009203140098165034609d400480ff0a42031c12b81ba801f000c06680c9243a04c400180d1011e2c2c03c400d8006292400240078a82035a001c08f000a000c049801100e5000e002837501260124001801b003a002c15b80df00425c3c7b78007208e050482180250a560764922868d0f9a) (ReplayFast.packedGroup 2 0x6033404e800b000e00040af800f009200140608009052e0e341c7816f009a058462780111f4e3b5c87782c71f65002e00180c5000a03040009753001e001c0249173305e00340478193128a1ccc1c58041014a0342004c003018a001406080012ea6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42683 : (runProg 6 (evenMask 217) (s42683,get4 s42683 0) p42683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h92 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R (R Z7596 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z774,(R (R Z4412 u56 56) u120 120),Z774,Z774⟩,⟨Z1579,Z5417,Z1579,Z1579⟩,⟨Z2402,(R (R Z6542 u28 28) u92 92),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z947 84),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1734 u38 38),(R Z5560 u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 Z2572 54),(R Z6849 u68 68),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z4952,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1911 117),(R (R Z5755 u107 107) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2851 u53 53),(R (R Z6994 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z638,Z4246,Z638,Z638⟩,⟨(R Z1363 u28 28),Z5246,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R Z5962 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7695 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R Z4446 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1598,Z5446,Z1598,Z1598⟩,⟨Z2430,Z6662,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z304 7),Z3715,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),Z4643,(R (R u84 (R Z1022 u68 68) 84) u92 92),(R (R u84 (R Z1022 u68 68) 84) u92 92)⟩,⟨Z1787,Z5597,Z1787,Z1787⟩,⟨Z2637,(R Z6881 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R Z461 u12 12),Z4055,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4992,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5786 u56 56) u120 120),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2949 121),Z7059,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4283,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R (R Z5289 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2202,Z6090,Z2202,Z2202⟩,⟨(R Z3261 u125 125),Z7372,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R (R Z7749 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z4502 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z5493,Z1640,Z1640⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6745 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3763,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1080 54),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1822,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1822,Z1822⟩,⟨Z2663,Z6919,Z2663,Z2663⟩⟩,⟨⟨Z484,Z4091,Z484,Z484⟩,⟨(R u57 Z1250 57),Z5040,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2013 71),(R Z5810 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z7132 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z702,Z4330,Z702,Z702⟩,⟨(R Z1497 u125 125),(R (R Z5324 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z6318,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3327,(R (R Z7451 u28 28) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,Z7777,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z4577 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R (R (R Z6808 u28 28) u68 68) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3835,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),Z4730,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z1852 108),Z5680,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u117 Z2758 117),Z6941,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4199,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5216 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2061,(R Z5841 u114 114),Z2061,Z2061⟩,⟨Z3071,Z7201,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),Z4367,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1555,(R Z5383 u107 107),Z1555,Z1555⟩,⟨(R Z2342 u125 125),Z6438,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R (R Z7512 u28 28) u92 92),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,(R (R Z7646 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R Z781 u12 12),Z4419,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1583,(R Z5425 u114 114),Z1583,Z1583⟩,⟨Z2406,(R (R Z6562 u28 28) u92 92),Z2406,Z2406⟩⟩,⟨⟨(R Z270 u38 38),Z3665,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z958,(R Z4618 u107 107),Z958,Z958⟩,⟨(R u102 Z1743 102),Z5571,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2584 u58 58),(R Z6856 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z4965,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1954 102),(R Z5762 u114 114),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2865 117),(R (R Z6999 u28 28) u92 92),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z647,Z4255,Z647,Z647⟩,⟨Z1378,(R Z5271 u114 114),Z1378,Z1378⟩,⟨Z2136,(R Z5998 u68 68),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7322 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R (R Z7735 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R u76 Z801 76),Z4466,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1603,(R Z5467 u114 114),Z1603,Z1603⟩,⟨Z2441,Z6686,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z310 7),Z3722,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1051,(R Z4651 u114 114),Z1051,Z1051⟩,⟨Z1792,Z5615,Z1792,Z1792⟩,⟨Z2645,Z6894,Z2645,Z2645⟩⟩,⟨⟨(R u76 Z469 76),Z4062,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1213 84),(R Z5015 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1984 7),(R (R Z5790 u107 107) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7073,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z683,(R (R Z4301 u56 56) u120 120),Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z5296,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),Z6162,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3294 126),(R (R Z7413 u28 28) u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R (R Z7754 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,(R Z5498 u114 114),Z1652,Z1652⟩,⟨(R u108 Z2485 108),(R Z6761 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z330 71),Z3782,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),(R Z4686 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1830,Z5646,Z1830,Z1830⟩,⟨Z2668,Z6924,Z2668,Z2668⟩⟩,⟨⟨Z493,(R Z4100 u114 114),Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5046 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2021 71),(R Z5817 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z7145,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4339,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),(R (R Z5337 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6358,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7456,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3615,Z7789,(R Z163 u12 12)⟩,⟨(R u84 Z901 84),Z4582,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),Z5531,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R (R (R Z6819 u28 28) u68 68) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3841,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),Z4927,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z1861 108),Z5686,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6949 u28 28) u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z602,Z4215,Z602,Z602⟩,⟨Z1331,Z5222,Z1331,Z1331⟩,⟨Z2074,(R (R Z5850 u56 56) u120 120),Z2074,Z2074⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7232,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4382,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,Z5390,Z1559,Z1559⟩,⟨(R Z2347 u125 125),Z6482,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R (R Z7526 u28 28) u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R Z7651 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),Z4431,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1588,Z5431,Z1588,Z1588⟩,⟨Z2411,Z6602,Z2411,Z2411⟩⟩,⟨⟨(R u102 Z288 102),Z3689,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1000 84),Z4624,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1762 u114 114),(R Z5576 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2620,(R Z6861 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z3915,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z4976 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1961 102),(R (R Z5771 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2876 u120 120),Z7006,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z652,Z4263,Z652,Z652⟩,⟨Z1386,Z5276,Z1386,Z1386⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6022 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3247,(R (R Z7353 u28 28) u92 92),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R (R Z7740 u28 28) u92 92),(R u65 Z34 65)⟩,⟨Z808,Z4482,Z808,Z808⟩,⟨Z1614,(R (R Z5475 u107 107) u114 114),Z1614,Z1614⟩,⟨(R Z2450 u107 107),(R Z6715 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),Z3739,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),(R (R Z4662 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1813 u107 107),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2651,(R (R Z6907 u28 28) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z476,Z4074,Z476,Z476⟩,⟨(R u84 Z1225 84),Z5020,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z687,Z4306,Z687,Z687⟩,⟨Z1479,(R (R Z5304 u56 56) u120 120),Z1479,Z1479⟩,⟨(R u108 Z2279 108),Z6206,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3315 u120 120),Z7428,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R (R Z7761 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4558,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1656,(R (R Z5506 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2489,(R Z6774 u68 68),Z2489,Z2489⟩⟩,⟨⟨Z334,Z3800,Z334,Z334⟩,⟨Z1104,(R (R Z4699 u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z1839 u44 44),(R Z5666 u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6931,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R Z515 u12 12),Z4114,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5055 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,(R Z5826 u114 114),Z2035,Z2035⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4347 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5351,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2321 u61 61),Z6374,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7468,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z194,Z3620,Z7806,Z194⟩,⟨Z917,(R Z4590 u107 107),Z917,Z917⟩,⟨(R u65 Z1700 65),Z5549,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6840 u28 28) u68 68) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3860,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z4932,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R (R Z5695 u56 56) u114 114) u120 120),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6961 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z625,Z4223,Z625,Z625⟩,⟨Z1339,(R Z5229 u114 114),Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R Z5856 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3119 u92 92),(R (R Z7251 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u71 Z751 71),Z4390,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1564,(R Z5397 u114 114),Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z6502,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R (R Z7578 u28 28) u92 92),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R (R Z7690 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u76 Z791 76),Z4439,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1592,Z5438,Z1592,Z1592⟩,⟨Z2417,Z6626,Z2417,Z2417⟩⟩,⟨⟨(R u102 Z292 102),Z3708,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4637 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1770,(R (R Z5585 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2629,(R Z6869 u68 68),Z2629,Z2629⟩⟩,⟨⟨Z450,(R Z3939 u107 107),Z450,Z450⟩,⟨Z1196,Z4986,Z1196,Z1196⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5777 u114 114),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2945 57),Z7021,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,Z4275,Z663,Z663⟩,⟨(R Z1391 u92 92),(R Z5283 u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2175 108),Z6066,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3257,(R (R Z7357 u28 28) u92 92),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R (R Z7745 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),(R Z4490 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5482 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R Z6733 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z321 71),Z3758,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,Z4670,Z1070,Z1070⟩,⟨(R Z1817 u107 107),Z5633,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2658,Z6915,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z480 76),Z4084,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1242 57),(R Z5030 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7128 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z695,Z4314,Z695,Z695⟩,⟨Z1487,Z5312,Z1487,Z1487⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6286,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3321,(R (R Z7446 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R (R Z7768 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,(R Z4565 u114 114),Z873,Z873⟩,⟨(R u1 Z1663 1),Z5511,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2498 108),(R Z6784 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3824,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,(R (R Z4722 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u108 Z1846 108),(R Z5673 u107 107),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2702 84),Z6937,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u76 Z525 76),Z4120,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1296,(R (R Z5205 u56 56) u120 120),Z1296,Z1296⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5836 u56 56) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3055 121),Z7193,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4359 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R (R Z5379 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,Z6394,Z2332,Z2332⟩,⟨Z3372,Z7482,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,Z7825,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R Z4596 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,(R (R Z5553 u107 107) u114 114),Z1706,Z1706⟩,⟨Z2564,(R (R (R Z6845 u28 28) u68 68) u92 92),Z2564,Z2564⟩⟩,⟨⟨(R u1 Z392 1),Z3864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z4939,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1902 102),(R (R Z5706 u56 56) u120 120),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2843,Z6979,Z2843,Z2843⟩⟩,⟨⟨Z631,(R (R Z4241 u56 56) u120 120),Z631,Z631⟩,⟨Z1355,(R Z5238 u107 107),Z1355,Z1355⟩,⟨(R u57 Z2100 57),(R (R Z5867 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),(R (R Z7256 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z762,(R Z4399 u114 114),Z762,Z762⟩,⟨Z1571,(R Z5407 u114 114),Z1571,Z1571⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6526,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3425,(R (R Z7591 u28 28) u92 92),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7602,(R u1 Z5 1)⟩,⟨Z778,Z4414,Z778,Z778⟩,⟨Z1580,Z5419,Z1580,Z1580⟩,⟨Z2403,(R (R Z6546 u28 28) u92 92),Z2403,Z2403⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨(R u84 Z948 84),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1735 u38 38),(R (R Z5563 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u54 Z2573 54),(R Z6851 u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1914 117),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2862 117),(R (R Z6995 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z641,Z4247,Z641,Z641⟩,⟨(R Z1364 u28 28),(R (R Z5255 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5966 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7299,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R (R Z7696 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z798,(R (R Z4458 u56 56) u120 120),Z798,Z798⟩,⟨Z1600,(R (R Z5451 u56 56) u120 120),Z1600,Z1600⟩,⟨Z2431,Z6666,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z305 7),Z3716,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z4646,Z1023,Z1023⟩,⟨Z1788,(R Z5608 u107 107),Z1788,Z1788⟩,⟨Z2640,(R Z6882 u68 68),Z2640,Z2640⟩⟩,⟨⟨(R Z462 u12 12),Z4056,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z4996 u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z5787 u56 56) u120 120),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2951 121),Z7060,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z679,(R Z4289 u114 114),Z679,Z679⟩,⟨Z1464,Z5291,Z1464,Z1464⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨(R Z3263 u125 125),Z7375,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R (R Z7751 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R (R Z4503 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R Z5494 u114 114),Z1641,Z1641⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6751 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3764,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R (R (R Z4682 u56 56) u114 114) u120 120),Z1082,Z1082⟩,⟨Z1824,(R Z5641 u114 114),Z1824,Z1824⟩,⟨Z2664,Z6920,Z2664,Z2664⟩⟩,⟨⟨Z485,Z4095,Z485,Z485⟩,⟨(R u121 Z1265 121),(R Z5042 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R (R Z7134 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z703,(R Z4334 u107 107),Z703,Z703⟩,⟨(R Z1498 u125 125),Z5326,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,⟨Z3328,(R (R Z7452 u28 28) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3612,Z7779,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z4578 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z5519,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),(R Z6809 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),Z4731,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z1855 108),(R Z5681 u114 114),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u117 Z2761 117),Z6944,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4200,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1319,(R (R Z5219 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u102 Z2067 102),(R Z5842 u114 114),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7217 u28 28) u92 92),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4371,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1556,(R (R Z5384 u107 107) u114 114),Z1556,Z1556⟩,⟨(R Z2344 u125 125),Z6442,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R (R Z7522 u28 28) u92 92),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,(R (R Z7647 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z782,Z4422,Z782,Z782⟩,⟨Z1584,Z5426,Z1584,Z1584⟩,⟨Z2407,(R (R Z6566 u28 28) u92 92),Z2407,Z2407⟩⟩,⟨⟨Z285,Z3666,Z285,Z285⟩,⟨Z961,(R Z4619 u107 107),Z961,Z961⟩,⟨(R u102 Z1749 102),(R Z5572 u114 114),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2613,(R Z6857 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z4966,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1955 102),(R (R Z5765 u56 56) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2866 117),(R (R Z7000 u28 28) u92 92),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z649,Z4258,Z649,Z649⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6002 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3243,Z7329,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R (R Z7736 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u76 Z802 76),Z4467,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1604,(R (R Z5470 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2443,Z6702,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z314 7),Z3733,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1053 117),(R Z4652 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1794,Z5616,Z1794,Z1794⟩,⟨Z2646,Z6901,Z2646,Z2646⟩⟩,⟨⟨(R u76 Z470 76),Z4063,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1219 84),Z5016,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7074,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z684,(R (R Z4302 u56 56) u120 120),Z684,Z684⟩,⟨(R (R Z1472 u30 30) u61 61),Z5297,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),Z6178,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),Z7414,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R (R Z7757 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1653 u92 92),(R (R Z5500 u56 56) u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u108 Z2486 108),(R Z6764 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3783,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),(R Z4687 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1831,(R (R Z5650 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2669,Z6925,Z2669,Z2669⟩⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,⟨(R u121 Z1274 121),(R (R Z5048 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),(R (R Z5820 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4340,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z5344,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6362 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,Z7798,(R Z164 u20 20)⟩,⟨(R u84 Z902 84),Z4583,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6823 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z4928 u107 107),Z1129,Z1129⟩,⟨(R Z1867 u68 68),(R (R Z5690 u56 56) u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6950,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z609,Z4216,Z609,Z609⟩,⟨(R Z1336 u92 92),Z5225,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2081 u120 120),(R (R Z5851 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u108 Z3103 108),(R (R Z7248 u28 28) u92 92),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z746 71),Z4383,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R Z5391 u114 114),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z6486,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R (R Z7528 u28 28) u92 92),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7667,(R u65 Z19 65)⟩,⟨Z787,(R Z4434 u107 107),Z787,Z787⟩,⟨Z1589,Z5433,Z1589,Z1589⟩,⟨Z2412,Z6610,Z2412,Z2412⟩⟩,⟨⟨(R u102 Z289 102),Z3691,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1003 84),(R Z4626 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1765,(R (R Z5578 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2623,(R Z6864 u68 68),Z2623,Z2623⟩⟩,⟨⟨Z436,Z3919,Z436,Z436⟩,⟨(R u71 Z1175 71),Z4977,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1963 102),Z5772,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2939 57),Z7007,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4266,Z653,Z653⟩,⟨(R Z1388 u92 92),(R Z5278 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2164 108),Z6042,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3254,(R (R Z7354 u28 28) u92 92),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R (R Z7741 u28 28) u92 92),Z35⟩,⟨Z811,Z4483,Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6716 u68 68),Z2451,Z2451⟩⟩,⟨⟨(R u71 Z318 71),Z3741,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1062 117),(R (R Z4663 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1814,(R Z5626 u114 114),Z1814,Z1814⟩,⟨Z2652,Z6908,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z477 76),Z4075,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1232 u120 120),(R (R Z5023 u107 107) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z7112,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,Z4307,Z689,Z689⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨(R u108 Z2280 108),(R (R Z6254 u28 28) u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3317,(R (R Z7434 u28 28) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R (R Z7762 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z859,Z4559,Z859,Z859⟩,⟨(R Z1657 u92 92),(R (R Z5507 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u108 Z2491 108),(R Z6777 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z335 7),Z3810,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R (R Z4700 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1842 u44 44),(R (R Z5669 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6933,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z518 u12 12),Z4115,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5056,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2048,(R Z5827 u114 114),Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z7182,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4348 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),(R (R Z5360 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,Z6378,Z2323,Z2323⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3632,Z7809,(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R Z4591 u107 107),Z932,Z932⟩,⟨(R u65 Z1701 65),Z5550,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6841 u28 28) u68 68) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z386 u68 68),Z3861,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u7 Z1139 7),(R (R Z4934 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1897 u53 53),(R Z5696 u114 114),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),Z6968,(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56)⟩⟩,⟨⟨Z626,Z4224,Z626,Z626⟩,⟨(R Z1340 u92 92),(R (R Z5232 u56 56) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u57 Z2095 57),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R (R Z7252 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z754,Z4391,Z754,Z754⟩,⟨Z1566,(R (R Z5400 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,(R (R Z7588 u28 28) u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R (R Z7691 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z794,Z4442,Z794,Z794⟩,⟨Z1594,(R (R Z5440 u56 56) u120 120),Z1594,Z1594⟩,⟨Z2418,Z6634,Z2418,Z2418⟩⟩,⟨⟨(R u102 Z293 102),Z3710,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z4639 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1773,Z5586,Z1773,Z1773⟩,⟨Z2632,(R Z6872 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z457,Z3943,Z457,Z457⟩,⟨(R Z1203 u20 20),(R (R Z4988 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z1972 102),(R Z5778 u114 114),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u57 Z2946 57),Z7024,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4278 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1392 u92 92),(R Z5284 u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2177 108),Z6070,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3258 u125 125),(R (R Z7359 u28 28) u92 92),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R (R Z7746 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4492 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5485 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R (R Z6738 u28 28) u68 68) u92 92),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z322 71),Z3759,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z4671,Z1076,Z1076⟩,⟨Z1818,(R (R Z5635 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2660,Z6916,Z2660,Z2660⟩⟩,⟨⟨(R u76 Z481 76),(R Z4086 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),(R (R Z5033 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2007 71),(R (R Z5806 u107 107) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7129 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z699,Z4315,Z699,Z699⟩,⟨Z1490,Z5313,Z1490,Z1490⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6294,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3323,(R (R Z7447 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,(R Z4566 u114 114),Z881,Z881⟩,⟨(R u1 Z1666 1),Z5514,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2499 108),(R Z6786 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u7 Z339 7),Z3825,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R (R Z4723 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1847,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1847,Z1847⟩,⟨(R u84 Z2712 84),Z6938,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z545 u107 107),Z4191,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5208,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2055 u56 56),Z5837,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z7195,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4362,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1547,Z5380,Z1547,Z1547⟩,⟨Z2334,(R (R Z6410 u28 28) u92 92),Z2334,Z2334⟩,⟨Z3373,(R (R Z7491 u28 28) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,Z7830,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4598 u107 107) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1712,Z1712⟩,⟨(R u54 Z2566 54),(R (R (R Z6846 u28 28) u68 68) u92 92),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z396 1),Z3866,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),(R Z4946 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5707,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6982 u28 28) u92 92),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z632,(R (R Z4242 u56 56) u120 120),Z632,Z632⟩,⟨Z1358,(R Z5241 u114 114),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z5868,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3206 126),Z7262,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z768,Z4402,Z768,Z768⟩,⟨Z1572,(R (R Z5409 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u126 Z2393 126),Z6530,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R (R Z7592 u28 28) u92 92),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R (R Z7633 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z4415,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1581,Z5421,Z1581,Z1581⟩,⟨Z2404,(R (R Z6550 u28 28) u92 92),Z2404,Z2404⟩⟩,⟨⟨Z268,Z3661,Z268,Z268⟩,⟨(R u84 Z950 84),(R Z4614 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1736,(R Z5566 u114 114),Z1736,Z1736⟩,⟨Z2576,(R Z6853 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z4960 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1951 102),(R Z5759 u107 107),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2863 117),(R (R Z6996 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z644,Z4252,Z644,Z644⟩,⟨(R Z1365 u28 28),(R Z5268 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5974 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7300,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R (R Z7733 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z799,(R (R Z4459 u56 56) u120 120),Z799,Z799⟩,⟨Z1601,Z5452,Z1601,Z1601⟩,⟨Z2435,Z6678,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z306 7),Z3718,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1046 u53 53),Z4647,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1790,Z5609,Z1790,Z1790⟩,⟨Z2642,(R (R Z6891 u28 28) u92 92),Z2642,Z2642⟩⟩,⟨⟨(R Z464 u12 12),Z4058,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1209 84),(R (R Z4999 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z680,(R Z4291 u114 114),Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5292 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2207,(R (R Z6130 u28 28) u92 92),Z2207,Z2207⟩,⟨(R u126 Z3291 126),Z7390,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R Z7752 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R (R Z4504 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1642,(R (R (R Z5496 u56 56) u114 114) u120 120),Z1642,Z1642⟩,⟨(R u108 Z2481 108),(R (R (R Z6754 u28 28) u68 68) u92 92),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u54 Z1083 54),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1825,(R Z5642 u114 114),Z1825,Z1825⟩,⟨Z2665,(R (R Z6922 u28 28) u92 92),Z2665,Z2665⟩⟩,⟨⟨Z486,Z4096,Z486,Z486⟩,⟨(R u121 Z1268 121),(R (R (R Z5044 u56 56) u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2018 71),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7135 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z704,(R Z4335 u107 107),Z704,Z704⟩,⟨(R Z1499 u125 125),Z5327,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2308,Z6338,Z2308,Z2308⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,Z7780,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z4579 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1675 1),(R Z5523 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2516 57),(R Z6811 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),Z4922,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1856,(R (R Z5684 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u117 Z2764 117),Z6945,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4208,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1320,Z5220,Z1320,Z1320⟩,⟨(R u102 Z2069 102),(R (R Z5844 u56 56) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7224,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4374,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R (R (R Z5387 u56 56) u107 107) u120 120),Z1557,Z1557⟩,⟨(R Z2345 u125 125),(R (R Z6454 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R (R Z7523 u28 28) u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3452,(R (R Z7649 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),Z4423,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1585,(R (R Z5428 u56 56) u120 120),Z1585,Z1585⟩,⟨Z2408,Z6570,Z2408,Z2408⟩⟩,⟨⟨(R u102 Z286 102),Z3668,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z969,(R Z4620 u107 107),Z969,Z969⟩,⟨(R u102 Z1751 102),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2616,(R Z6858 u68 68),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z428 65),Z3899,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z4973 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1957 102),Z5766,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2868,Z7002,Z2868,Z2868⟩⟩,⟨⟨Z650,Z4259,Z650,Z650⟩,⟨Z1381,(R (R Z5274 u56 56) u120 120),Z1381,Z1381⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6010 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3245,(R (R Z7333 u28 28) u92 92),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R Z7738 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u76 Z803 76),Z4474,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1605,Z5471,Z1605,Z1605⟩,⟨(R Z2448 u107 107),Z6710,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z4654,Z1054,Z1054⟩,⟨Z1797,(R Z5617 u107 107),Z1797,Z1797⟩,⟨Z2647,Z6902,Z2647,Z2647⟩⟩,⟨⟨Z472,Z4067,Z472,Z472⟩,⟨(R u84 Z1220 84),(R (R Z5018 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7075,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z685,(R (R Z4303 u56 56) u120 120),Z685,Z685⟩,⟨Z1475,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1475,Z1475⟩,⟨(R Z2213 u44 44),Z6190,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3303 126),Z7418,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z7758 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),(R Z4554 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u92 92),Z5501,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u108 Z2487 108),(R (R (R Z6769 u28 28) u68 68) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3784,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),(R Z4690 u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1834,(R (R Z5651 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2674,Z6926,Z2674,Z2674⟩⟩,⟨⟨Z512,(R (R Z4111 u56 56) u120 120),Z512,Z512⟩,⟨(R u121 Z1276 121),Z5050,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2023 71),Z5821,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7173,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4342,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1536 126),(R Z5346 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6366,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7459,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3618,Z7801,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z904 84),Z4586,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),(R Z5545 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R (R (R Z6829 u28 28) u68 68) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z4929,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6953,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z620,(R Z4218 u107 107),Z620,Z620⟩,⟨(R Z1337 u92 92),Z5227,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨(R u108 Z3105 108),(R (R Z7249 u28 28) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4386 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1562,(R (R Z5394 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u126 Z2380 126),(R (R Z6494 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R (R Z7529 u28 28) u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7673,(R u65 Z20 65)⟩,⟨Z788,(R Z4435 u107 107),Z788,Z788⟩,⟨Z1590,Z5436,Z1590,Z1590⟩,⟨Z2413,Z6618,Z2413,Z2413⟩⟩,⟨⟨Z290,Z3696,Z290,Z290⟩,⟨(R u84 Z1009 84),(R Z4627 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1767,Z5580,Z1767,Z1767⟩,⟨Z2625,(R Z6866 u68 68),Z2625,Z2625⟩⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,⟨Z1182,Z4978,Z1182,Z1182⟩,⟨(R u102 Z1965 102),(R Z5774 u114 114),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2940 57),Z7016,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,Z4267,Z654,Z654⟩,⟨(R Z1389 u92 92),(R (R Z5279 u107 107) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2166 108),Z6046,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3255,(R (R Z7355 u28 28) u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R (R Z7742 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z4486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5478 u56 56) u107 107) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R (R (R Z6721 u28 28) u68 68) u92 92),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),Z3756,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),Z4666,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1815 u107 107),(R (R Z5629 u56 56) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2656,Z6910,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z478 76),Z4082,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R Z5800 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7115,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z692,Z4310,Z692,Z692⟩,⟨Z1484,(R (R Z5310 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6262,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3318,(R (R Z7444 u28 28) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3589,(R (R Z7766 u28 28) u92 92),(R Z87 u68 68)⟩,⟨Z864,Z4560,Z864,Z864⟩,⟨(R Z1658 u92 92),Z5508,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u108 Z2493 108),(R Z6780 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 Z336 7),Z3818,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,Z4702,Z1107,Z1107⟩,⟨(R Z1844 u44 44),Z5670,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2700,Z6934,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z520 76),Z4118,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1282,Z5198,Z1282,Z1282⟩,⟨(R Z2052 u38 38),(R (R Z5829 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3046 121),Z7185,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4350,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5375,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2325,Z6382,Z2325,Z2325⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3633,Z7810,(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R Z4592 u107 107),Z935,Z935⟩,⟨(R u65 Z1703 65),(R Z5551 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2561 54),(R (R (R Z6842 u28 28) u68 68) u92 92),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1899 102),(R (R Z5699 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2825,(R (R Z6972 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨Z628,Z4227,Z628,Z628⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R u57 Z2097 57),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3202 126),(R (R Z7254 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z758,Z4394,Z758,Z758⟩,⟨Z1568,Z5402,Z1568,Z1568⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6514,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3422,(R (R Z7589 u28 28) u92 92),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R (R Z7692 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),Z4443,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1595,Z5441,Z1595,Z1595⟩,⟨Z2426,Z6642,Z2426,Z2426⟩⟩,⟨⟨Z294,Z3712,Z294,Z294⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R Z4640 u56 56) u120 120),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z1779,(R Z5589 u107 107),Z1779,Z1779⟩,⟨Z2634,(R Z6875 u68 68),Z2634,Z2634⟩⟩,⟨⟨Z459,(R (R Z3963 u56 56) u120 120),Z459,Z459⟩,⟨(R (R Z1204 u20 20) u56 56),Z4989,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5780 u56 56) u120 120),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4279 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1393,Z5285,Z1393,Z1393⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨(R Z3259 u125 125),(R (R Z7360 u28 28) u92 92),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R (R Z7747 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z4494,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1634,(R Z5488 u114 114),Z1634,Z1634⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6740 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3760,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,Z4672,Z1077,Z1077⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨Z2661,Z6917,Z2661,Z2661⟩⟩,⟨⟨(R u76 Z482 76),(R Z4087 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1245 57),(R Z5036 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2010 71),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R (R Z7130 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z700,Z4318,Z700,Z700⟩,⟨(R Z1495 u125 125),Z5314,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6306,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3325,(R (R Z7448 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,Z7771,(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z4567 u114 114),Z882,Z882⟩,⟨(R u1 Z1668 1),(R Z5515 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2504,(R Z6788 u68 68),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,(R (R Z4724 u56 56) u120 120),Z1116,Z1116⟩,⟨(R u108 Z1849 108),(R Z5678 u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6939,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u76 Z573 76),Z4195,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2057 102),(R Z5838 u114 114),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3059 121),Z7196,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z728,Z4363,Z728,Z728⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3375,(R (R Z7502 u28 28) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,Z7835,(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R Z4599 u107 107) u114 114),Z943,Z943⟩,⟨Z1714,(R Z5557 u107 107),Z1714,Z1714⟩,⟨(R u54 Z2567 54),(R (R (R Z6847 u28 28) u68 68) u92 92),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z4947,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5753 u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z6992 u28 28) u92 92),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z635,(R (R Z4243 u56 56) u120 120),Z635,Z635⟩,⟨Z1360,(R (R Z5244 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u121 Z2115 121),(R (R Z5872 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),Z7275,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z772,(R (R Z4410 u56 56) u120 120),Z772,Z772⟩,⟨Z1574,(R (R Z5415 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6534 u28 28) u92 92),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3428,(R (R Z7594 u28 28) u92 92),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R (R Z7645 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z4418,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1582,Z5424,Z1582,Z1582⟩,⟨Z2405,(R (R Z6558 u28 28) u92 92),Z2405,Z2405⟩⟩,⟨⟨(R Z269 u38 38),Z3663,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z952 84),(R Z4615 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1739 102),(R (R Z5569 u56 56) u120 120),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u54 Z2579 54),(R Z6854 u68 68),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z4963 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1952 102),Z5761,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2864 117),(R (R Z6998 u28 28) u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z646,Z4254,Z646,Z646⟩,⟨(R Z1366 u28 28),Z5270,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2131 u107 107),(R (R (R Z5990 u28 28) u68 68) u92 92),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7301,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R (R Z7734 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z800,Z4462,Z800,Z800⟩,⟨Z1602,Z5453,Z1602,Z1602⟩,⟨Z2437,Z6682,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z308 7),Z3719,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1049 u53 53),Z4648,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1791,(R (R Z5614 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2644,Z6892,Z2644,Z2644⟩⟩,⟨⟨(R u76 Z467 76),Z4059,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1210,(R Z5012 u107 107),Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R Z5789 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z681,(R Z4292 u114 114),Z681,Z681⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5295 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨(R u126 Z3293 126),(R (R Z7401 u28 28) u92 92),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R (R Z7753 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,(R Z5497 u114 114),Z1646,Z1646⟩,⟨Z2482,(R Z6757 u68 68),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z329 71),Z3780,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R (R (R Z4684 u56 56) u114 114) u120 120),Z1088,Z1088⟩,⟨Z1828,(R (R Z5644 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2666,Z6923,Z2666,Z2666⟩⟩,⟨⟨Z491,(R Z4099 u114 114),Z491,Z491⟩,⟨(R u121 Z1270 121),(R Z5045 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),(R Z5816 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7142,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z705,Z4338,Z705,Z705⟩,⟨(R u126 Z1530 126),(R Z5334 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z6342,Z2310,Z2310⟩,⟨Z3337,Z7455,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3614,Z7788,(R (R Z162 u12 12) u20 20)⟩,⟨Z895,(R (R Z4580 u56 56) u120 120),Z895,Z895⟩,⟨(R u65 Z1689 65),(R (R Z5529 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),(R Z6815 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3840,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),Z4923,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z1858 108),Z5685,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6947,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z599,Z4214,Z599,Z599⟩,⟨Z1322,Z5221,Z1322,Z1322⟩,⟨(R u102 Z2071 102),Z5846,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7225,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4375,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,(R Z5389 u107 107),Z1558,Z1558⟩,⟨(R Z2346 u125 125),Z6462,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R (R Z7524 u28 28) u92 92),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,(R (R Z7650 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R Z784 u12 12),Z4430,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1586,Z5429,Z1586,Z1586⟩,⟨Z2409,Z6594,Z2409,Z2409⟩⟩,⟨⟨Z287,Z3670,Z287,Z287⟩,⟨(R u84 Z997 84),Z4623,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1756 102),(R Z5575 u114 114),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2619,(R Z6860 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z3911,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z4974,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1959 102),(R Z5768 u114 114),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2869,Z7003,Z2869,Z2869⟩⟩,⟨⟨Z651,Z4262,Z651,Z651⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6018 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3246,Z7337,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R (R Z7739 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z804,(R Z4478 u107 107),Z804,Z804⟩,⟨Z1606,Z5472,Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R Z6713 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 Z316 7),Z3737,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R (R Z4661 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1803,(R (R Z5619 u107 107) u114 114),Z1803,Z1803⟩,⟨Z2649,Z6904,Z2649,Z2649⟩⟩,⟨⟨Z473,Z4071,Z473,Z473⟩,⟨Z1222,Z5019,Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z5795 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z686,(R (R Z4304 u56 56) u120 120),Z686,Z686⟩,⟨Z1476,(R Z5302 u114 114),Z1476,Z1476⟩,⟨(R Z2214 u44 44),(R (R Z6194 u28 28) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3306 126),(R (R Z7424 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R (R Z7760 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R Z4555 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1655 u92 92),Z5502,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2488,(R Z6771 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z333 71),Z3789,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z4698 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1837,Z5652,Z1837,Z1837⟩,⟨Z2680,Z6929,Z2680,Z2680⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4112 u56 56) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5054 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R (R Z7178 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4343,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),(R (R Z5349 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6370,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7460,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3619,Z7803,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z915 u114 114),Z4587,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1698 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R (R Z6839 u28 28) u68 68) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3859,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z4931 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5693 u114 114),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6958,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z621,(R Z4220 u107 107),Z621,Z621⟩,⟨(R Z1338 u92 92),Z5228,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u57 Z2086 57),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u108 Z3114 108),(R (R Z7250 u28 28) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4387 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,Z5396,Z1563,Z1563⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6498,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3413,(R (R Z7568 u28 28) u92 92),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R (R Z7689 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),Z4438,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1591,(R Z5437 u114 114),Z1591,Z1591⟩,⟨Z2415,Z6622,Z2415,Z2415⟩⟩,⟨⟨(R u102 Z291 102),Z3707,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z4630,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1768,(R (R Z5584 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2626,(R Z6867 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z447,Z3935,Z447,Z447⟩,⟨Z1184,(R Z4985 u114 114),Z1184,Z1184⟩,⟨(R u102 Z1968 102),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2941 57),Z7019,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,Z4274,Z657,Z657⟩,⟨(R Z1390 u92 92),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2173 108),(R (R Z6062 u28 28) u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3256,(R (R Z7356 u28 28) u92 92),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R Z7743 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4487,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5479 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z6732 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z3757,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),Z4667,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u107 107),(R Z5632 u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2657,Z6911,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z479 76),Z4083,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5027 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R (R Z5802 u107 107) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7118 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z693,Z4311,Z693,Z693⟩,⟨Z1485,(R (R Z5311 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6282,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3319,(R (R Z7445 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R Z7767 u28 28) u92 92),Z88⟩,⟨Z869,Z4564,Z869,Z869⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨(R u108 Z2497 108),(R (R (R Z6783 u28 28) u68 68) u92 92),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z337 7),Z3823,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z4706,Z1108,Z1108⟩,⟨Z1845,(R Z5672 u107 107),Z1845,Z1845⟩,⟨(R u84 Z2701 84),(R (R Z6936 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z522 76),Z4119,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,Z5200,Z1288,Z1288⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5835 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),(R (R Z7192 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4358 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R Z5376 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2330,Z6390,Z2330,Z2330⟩,⟨Z3359,Z7481,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,Z7815,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),(R Z4595 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5552 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,(R (R (R Z6843 u28 28) u68 68) u92 92),Z2563,Z2563⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z4936,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5705 u56 56) u120 120),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2842,Z6976,Z2842,Z2842⟩⟩,⟨⟨Z629,Z4228,Z629,Z629⟩,⟨Z1353,Z5234,Z1353,Z1353⟩,⟨(R u57 Z2099 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),(R (R Z7255 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z761,(R Z4397 u114 114),Z761,Z761⟩,⟨Z1569,(R (R (R Z5405 u56 56) u114 114) u120 120),Z1569,Z1569⟩,⟨(R u126 Z2390 126),Z6522,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R (R Z7590 u28 28) u92 92),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R (R Z7694 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R Z4445 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1597,(R Z5445 u107 107),Z1597,Z1597⟩,⟨Z2429,Z6646,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z302 7),Z3713,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),Z4642,(R (R u84 (R Z1021 u68 68) 84) u92 92),(R (R u84 (R Z1021 u68 68) 84) u92 92)⟩,⟨Z1782,(R (R Z5595 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2635,(R Z6876 u68 68),Z2635,Z2635⟩⟩,⟨⟨Z460,Z3967,Z460,Z460⟩,⟨(R (R Z1205 u20 20) u56 56),Z4990,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5782,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7058 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4282,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,(R Z5286 u114 114),Z1447,Z1447⟩,⟨Z2200,Z6082,Z2200,Z2200⟩,⟨(R Z3260 u125 125),Z7367,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R (R Z7748 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R (R Z4501 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1635,(R (R Z5491 u56 56) u120 120),Z1635,Z1635⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6741 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z3762,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z4674 u114 114),Z1079,Z1079⟩,⟨Z1821,Z5637,Z1821,Z1821⟩,⟨Z2662,Z6918,Z2662,Z2662⟩⟩,⟨⟨Z483,Z4090,Z483,Z483⟩,⟨(R u57 Z1248 57),(R (R Z5039 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),(R Z5809 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R (R Z7131 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z701,Z4322,Z701,Z701⟩,⟨(R Z1496 u125 125),(R Z5321 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z6310 u28 28) u92 92),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3326,(R (R Z7450 u28 28) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,Z7774,(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z4570,Z884,Z884⟩,⟨(R u1 Z1669 1),Z5516,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2507,(R (R (R Z6796 u28 28) u68 68) u92 92),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z341 7),Z3833,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1119,(R (R Z4727 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1850,(R Z5679 u107 107),Z1850,Z1850⟩,⟨(R u117 Z2757 117),Z6940,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4196,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5213 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u102 Z2058 102),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3069 u107 107),Z7197,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z733 71),Z4366,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,(R Z5382 u107 107),Z1554,Z1554⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,Z7846,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),(R Z4602 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1726,Z5559,Z1726,Z1726⟩,⟨Z2570,(R Z6848 u68 68),Z2570,Z2570⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),(R (R Z4949 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1909 117),(R Z5754 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2850 u56 56),(R (R Z6993 u28 28) u92 92),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z637,(R (R Z4244 u56 56) u120 120),Z637,Z637⟩,⟨(R Z1362 u28 28),Z5245,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5954 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7297 u28 28) u92 92),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z773,(R (R Z4411 u56 56) u120 120),Z773,Z773⟩,⟨Z1578,(R (R Z5416 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2401,(R (R Z6538 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3430,(R (R Z7595 u28 28) u92 92),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42683 ok42683)
