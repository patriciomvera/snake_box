import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880637963) (lf 7453340371076686266388) (lf 57349)) (node (lf 3288702989) (lf 9371954881531346681884) (lf 3288702989) (lf 3288702989)) (node (lf 53331750412361) (lf 8412697187890150195264) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 1130507971483648042) (lf 16712130791) (lf 16712130791))) (node (node (lf 112161729912964) (lf 136347495776267) (lf 999883786651680794) (lf 112161729912964)) (node (lf 11437512784544503578662) (lf 8412697176895033917484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1144026463994724428) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1103496271471706186) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 14630469690) (lf 7305766428382346068006) (lf 1269787)) (node (lf 106115557105825) (lf 1008906378532044854) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821457) (lf 1103463281961631756) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 855785093397463048) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454621) (lf 16643981418) (lf 7674728344649111994430) (lf 123708011454621)) (node (lf 127008023044291) (lf 117653516124218) (lf 127008023044291) (lf 127008023044291)) (node (lf 876621) (lf 1130496975293464602) (lf 876621) (lf 876621)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 999880488116797460) (lf 1335443)) (node (lf 4228243499) (lf 7527091331768779194412) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 1144019866924957760) (lf 6107586579) (lf 6107586579)) (node (lf 17249018041) (lf 1130517867491098672) (lf 17249018041) (lf 17249018041))) (node (node (lf 3288604689) (lf 136349911810076) (lf 101165808025632) (lf 3288604689)) (node (lf 16711622839) (lf 819754093060210740) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 9371927891819419615318) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 5682227753418909384712) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 139650862661696) (lf 101166479114282) (lf 18143888236557)) (node (lf 13356277955) (lf 918834384642572342) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1130512367516958732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923200854310916) (lf 9371756723147742019612) (lf 7674737355146901635140) (lf 10773348923200854310916)) (node (lf 12101532530700077023300) (lf 1026938369496236090) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503584176538181550126) (lf 1130500274231050272) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391859) (lf 7453340366678639755276) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 981890277923356683) (lf 7453376400973216923670) (lf 10000343173)) (node (lf 1581233) (lf 864785691287486508) (lf 1581233) (lf 1581233)) (node (lf 186922681532436) (lf 1008926169741606984) (lf 186922681532436) (lf 186922681532436)) (node (lf 1720444884563640414) (lf 16845832296) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 139649520484396) (lf 999887085186564128) (lf 14161240211)) (node (lf 12685058205) (lf 963869282075738164) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 9371981937213971415130) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 8191020976244990836744) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 139651667968076) (lf 7453376415266868084784) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 8043744286519220420662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 666609713080860684) (lf 3424585) (lf 3424585))) (node (node (lf 12416508041) (lf 1144000075715264540) (lf 936859780147445834) (lf 12416508041)) (node (lf 14631403723) (lf 1144039658134208570) (lf 14631403723) (lf 14631403723)) (node (lf 1666396739890462770) (lf 134701583253540) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3383707) (lf 7674521155976508391444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122436) (lf 1117009263874179083) (lf 909828290133966874) (lf 1122436)) (node (lf 29140480991253) (lf 7896125292435443646508) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 963882477557563468) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 1130514570298343492) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136348821) (lf 105565330604086) (lf 936856480001851428) (lf 117110136348821)) (node (lf 11732696719620923899950) (lf 9150566944242804670516) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 17114587351) (lf 137997836386312) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 7453205256490795139080) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 126458467762266) (lf 107764488405060) (lf 1826971)) (node (lf 1026937276964839556) (lf 1116992771199942710) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500755045) (lf 1130496975025029142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 7453160222693544607756) (lf 3424599) (lf 3424599))) (node (node (lf 90068884532266470469812234) (lf 9150503880653881835548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990906280989769924) (lf 8412634137495366893632) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224480056518695862450) (lf 1130496976098770982) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 15033171975) (lf 909808493555646484) (lf 15033171975) (lf 15033171975))))) (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 7674728321559367811092) (lf 548869)) (node (lf 103915460059277) (lf 9371972895929856196636) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 8412724209487914467392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783959) (lf 1130517867088445482) (lf 17114783959) (lf 17114783959))) (node (node (lf 647185) (lf 100066027552796) (lf 7305658338692754096160) (lf 647185)) (node (lf 105015777091735) (lf 8412724198492798189612) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 8265123246295321624660) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 138002266128458) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 868410) (lf 7453367402570055188518) (lf 50031738707987)) (node (lf 7121298999747529801888) (lf 1116992771199549494) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397716005126304) (lf 1130491476795719692) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 936849886690279432) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 7527046286976412385308) (lf 7674737351848366751806) (lf 2885984291)) (node (lf 15436792007) (lf 139646433034298) (lf 15436792007) (lf 15436792007)) (node (lf 630829) (lf 1103489671180615706) (lf 630829) (lf 630829)) (node (lf 3342697) (lf 8191120057635816423436) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 1026920777309929483) (lf 7453205264187376533526) (lf 1089541)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1117004865827602504) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 138000521297968) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 11543199788) (lf 7305793446681575456800) (lf 1543675923)) (node (lf 1116998273120780468) (lf 819754095341912116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832804045) (lf 1026938369899003990) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 6493884492663606050824) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305635340) (lf 15033172040) (lf 891806191687614506) (lf 1279039888305635340)) (node (lf 13624729795) (lf 100062672257078) (lf 13624729795) (lf 13624729795)) (node (lf 7047258149) (lf 1130525561656688652) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 8191246156226359771144) (lf 3506497) (lf 3506497))) (node (node (lf 10846928735012479320070) (lf 7527091322972686172188) (lf 909834883848290372) (lf 10846928735012479320070)) (node (lf 58829174317131) (lf 1026940568519524410) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248690353) (lf 1130511269347491872) (lf 17248690353) (lf 17248690353)) (node (lf 3252619) (lf 7674728317161321299980) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 105560230330379) (lf 909809595080851478) (lf 13221666949)) (node (lf 3557187619) (lf 8043645201829859950636) (lf 3557187619) (lf 3557187619)) (node (lf 14832804037) (lf 123152416637000) (lf 14832804037) (lf 14832804037)) (node (lf 9445881521099734106334) (lf 1103490773108179006) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46732801122323) (lf 12080185396) (lf 909820588183601188) (lf 46732801122323)) (node (lf 35738356244535) (lf 1144013269854912564) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932669026382) (lf 9371981940512506298464) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3490077) (lf 675614717875765256) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 125358553464916) (lf 8191264192615101841456) (lf 6936696433977169445004)) (node (lf 117111747289283) (lf 8265123229802647207990) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260747) (lf 828743704692031500) (lf 3260747) (lf 3260747))) (node (node (lf 11812520072) (lf 8265006121918684200988) (lf 11812520072) (lf 11812520072)) (node (lf 44535388921869) (lf 139646433312826) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 16845832228) (lf 2007251) (lf 2007251)) (node (lf 3539327) (lf 7453178241490100633620) (lf 3539327) (lf 3539327)))) (node (node (node (lf 614411) (lf 1144031961552699403) (lf 7305793443383040573466) (lf 614411)) (node (lf 169328347742228) (lf 8486421102795223040044) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430036119) (lf 9150566957436944203852) (lf 14430036119) (lf 14430036119)) (node (lf 3219847) (lf 1130525565414785092) (lf 3219847) (lf 3219847))) (node (node (lf 954862087519248530) (lf 119858981978166) (lf 108858631045156) (lf 954862087519248530)) (node (lf 17114325175) (lf 8486529193584326639668) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818512) (lf 138001058430984) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 792708304429416456) (lf 3260715) (lf 3260715))) (node (node (lf 999903581619568790) (lf 125359358771296) (lf 108864000032838) (lf 999903581619568790)) (node (lf 47834058006599) (lf 918839882200645690) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598311524) (lf 1130511268676403222) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440987) (lf 7305604284502109274124) (lf 3440987) (lf 3440987))) (node (node (lf 1409195) (lf 954848890023739420) (lf 1409195) (lf 1409195)) (node (lf 5436465227) (lf 9371864829330008408128) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 1130511269750145062) (lf 2007221) (lf 2007221)) (node (lf 15435874315) (lf 6494019607249497178132) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548875) (lf 1116987273641295883) (lf 891794097059708948) (lf 548875)) (node (lf 846773498580123788) (lf 810742495758942252) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15034097868) (lf 9371954901322555981888) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 138001058758704) (lf 16577650871) (lf 16577650871))) (node (node (lf 9961593105863934033926) (lf 112160655638556) (lf 7010555469509138186272) (lf 9961593105863934033926)) (node (lf 9076653869361651925142) (lf 1026915280154820652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 8486529211176512684116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 138002668781648) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426299748362) (lf 116561118134336) (lf 909818391173873702) (lf 10404369013426299748362)) (node (lf 9445602264933327044768) (lf 7896071254737473241142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806339) (lf 1103475376589717516) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7453340364479616499720) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 6715425576528734748700) (lf 7674755366246876266558) (lf 15235080355)) (node (lf 40136939708425) (lf 112157300195386) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 1130514567479771162) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342701) (lf 7305703363693911605260) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630585349) (lf 117653516009483) (lf 7453232285785140805654) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 864785690750566444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 116555346772040) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 134703329247300) (lf 2105565) (lf 2105565))) (node (node (lf 5570224147) (lf 116559775957036) (lf 7453376406470775062560) (lf 5570224147)) (node (lf 1414164371814629418) (lf 1026919677798334516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 5534689829625983565832) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 16643981384) (lf 8781559999676346351658) (lf 88521223397517)) (node (lf 15235375299) (lf 8486421108292781178934) (lf 15235375299) (lf 15235375299)) (node (lf 16376439010) (lf 1130485979774369812) (lf 16376439010) (lf 16376439010)) (node (lf 3195205) (lf 909801898499457032) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 819740901202378780) (lf 7674755370644922777670) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1144034160575987770) (lf 58829979607107) (lf 58829979607107)) (node (lf 140753461969072) (lf 1130514567882424352) (lf 140753461969072) (lf 140753461969072)) (node (lf 3449251) (lf 891789699013197836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 116553870278667) (lf 7453205266386399789082) (lf 319495)) (node (lf 3959840787) (lf 9371810775139363586092) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 136347495776328) (lf 1761367) (lf 1761367)) (node (lf 2105599) (lf 1103496270666399806) (lf 2105599) (lf 2105599))) (node (node (lf 10182836931262867980292) (lf 119858847760436) (lf 909823886718533668) (lf 10182836931262867980292)) (node (lf 69823350956087) (lf 918833287144243252) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 1117018059967381604) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 7305604282303086018568) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 139652204838996) (lf 891817192172601406) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 1103496267847827476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 7453151215494289850380) (lf 3342673) (lf 3342673))) (node (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 963875879145504832) (lf 5436448781) (lf 5436448781)) (node (lf 2023635) (lf 138001997414436) (lf 2023635) (lf 2023635)) (node (lf 12080021511) (lf 7231844334202947633172) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 81000833945388945089052676) (lf 1144034160575987723) (lf 7453376403172240179226) (lf 81000833945388945089052676)) (node (lf 1098979476296319124) (lf 8412670155297269645356) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950551) (lf 9150593979034708475980) (lf 16711950551) (lf 16711950551)) (node (lf 3285391) (lf 1130514570432561222) (lf 3285391) (lf 3285391))) (node (node (lf 47832446984211) (lf 12214681654) (lf 114356189265956) (lf 47832446984211)) (node (lf 1441187619047604256) (lf 1144013269855191092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556703776) (lf 1103490769484300296) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211569) (lf 7453232278088559411208) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293649) (lf 139653010145376) (lf 111063023288394) (lf 53330676293649)) (node (lf 56630151012419) (lf 1008911876090232890) (lf 56630151012419) (lf 56630151012419)) (node (lf 7449960491) (lf 1130517865746268182) (lf 7449960491) (lf 7449960491)) (node (lf 3244383) (lf 7453205258689818394636) (lf 3244383) (lf 3244383))) (node (node (lf 26941055131685) (lf 963856089278496796) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8412670166292385923136) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1130517866820010022) (lf 8121147479) (lf 8121147479)) (node (lf 17046683659) (lf 7453277320681902964756) (lf 17046683659) (lf 17046683659))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833285130780683) (lf 8781559987581718446100) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 810742498040643628) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 9371972915721065496640) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161192) (lf 1103490772168654896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5435957261) (lf 123155772080156) (lf 882806692772347936) (lf 5435957261)) (node (lf 12416639157) (lf 1116987273641803820) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 1144030862041235540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 1130534363252768862) (lf 3211535) (lf 3211535))) (node (node (lf 14698111123) (lf 125357211287616) (lf 7453277332776530870314) (lf 14698111123)) (node (lf 5033730115) (lf 8486367065097252634678) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 138001058463756) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 8781505937789120135176) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275619) (lf 7527082315773431414812) (lf 936853183077679166) (lf 55528894275619)) (node (lf 57729796874309) (lf 116555346772026) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 1130534358689366042) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 891813890684928012) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483200005) (lf 136347495383051) (lf 909828289865531414) (lf 2483200005)) (node (lf 1369129474381414416) (lf 1026915279751823404) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 46734814781461) (lf 1035945568885194824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1810621) (lf 138002266783818) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 125355869110316) (lf 7674755349754201849888) (lf 14161191059)) (node (lf 12953559221) (lf 8412580087702768582708) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001999) (lf 9371954915616207143002) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 828743704423596040) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 125358016593996) (lf 7305793455477668479024) (lf 103914386186389)) (node (lf 46734412161093) (lf 8412670160794827784246) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 137998641692692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 999873891047030792) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298467) (lf 981870486714007580) (lf 8191291226307494019142) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1144037459110920250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 134700912672800) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 936825695286984716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 1144026463994478603) (lf 7453232287984164061210) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 1026915279751938092) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 954875278302806092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 1130534361105285182) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670547) (lf 12080463924) (lf 909831583300042788) (lf 117108525670547)) (node (lf 69823216705583) (lf 9150539922645040398388) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603743) (lf 1130484879457419272) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 828750301493461000) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 14362165334) (lf 104465953521726) (lf 1564833)) (node (lf 954875284410613892) (lf 1026920777712959542) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 1130488178931875862) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473749) (lf 8781316788803793485836) (lf 3473749) (lf 3473749))) (node (node (lf 58827831894059) (lf 1026906483658915868) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301381) (lf 105560230395968) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 134705073340452) (lf 2056371) (lf 2056371)) (node (lf 14227767307) (lf 720657311219318804) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 112711552835717) (lf 1144037459110920203) (lf 8191264180520473935898) (lf 112711552835717)) (node (lf 30239992635415) (lf 8412679162496524402732) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983060) (lf 9371972922318135263308) (lf 136354475983060) (lf 136354475983060)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044238822162438) (lf 589882) (lf 891813892429758502) (lf 10256777044238822162438)) (node (lf 106115691421873) (lf 918834384642457654) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 1130525561388253192) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 765686710423339016) (lf 3326257) (lf 3326257))) (node (node (lf 1297089473536073744) (lf 139653278580836) (lf 122058139566174) (lf 1297089473536073744)) (node (lf 98531217785703672605851654) (lf 1116998268757737530) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 1130534358420930582) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375457) (lf 891789696731217932) (lf 3375457) (lf 3375457))) (node (node (lf 3020251173) (lf 981870487788011548) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 9371900858127027437632) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1130534359494672422) (lf 8523800631) (lf 8523800631)) (node (lf 954848888546885643) (lf 891813891221798932) (lf 954848888546885643) (lf 954848888546885643)))))) (node (node (node (node (node (lf 90117) (lf 1026906483658555403) (lf 7674701299961603538964) (lf 90117)) (node (lf 3020201997) (lf 8486529180390187106332) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395977) (lf 981890278997311552) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 1130511270018580522) (lf 16712130775) (lf 16712130775))) (node (node (lf 112161730035853) (lf 139646433312779) (lf 891800691847495712) (lf 112161730035853)) (node (lf 11437512784544503578646) (lf 981879283881033772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 9372062994310682837068) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 1130517869235929162) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397651) (lf 15033172026) (lf 7453340380972290916390) (lf 32437539397651)) (node (lf 106115288670369) (lf 1026920777309962294) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 1130484879725854732) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 882806691161735176) (lf 3522869) (lf 3522869))) (node (node (lf 123158188531868) (lf 17046683754) (lf 8191237178713918963774) (lf 123158188531868)) (node (lf 14362927298) (lf 125351037042746) (lf 14362927298) (lf 14362927298)) (node (lf 876589) (lf 1130500273828397082) (lf 876589) (lf 876589)) (node (lf 3539297) (lf 7010528436916257636364) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 1144013269854748683) (lf 5903651740395191353366) (lf 1597587)) (node (lf 7449468971) (lf 7822239236948668891180) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 9372062987713613070400) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284664) (lf 1103503966308384816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5436088337) (lf 139648446742556) (lf 7231979448788838760480) (lf 5436088337)) (node (lf 12953526453) (lf 7527091336166825705524) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 8412724221582542372950) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 5903588682303826657288) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 13690830920) (lf 7453340383171314171946) (lf 15944730714125)) (node (lf 13624713411) (lf 954863182198407222) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 882780300735184904) (lf 3375425) (lf 3375425))) (node (node (lf 10773348927598900822020) (lf 819740897981153308) (lf 8191246189211708604484) (lf 10773348927598900822020)) (node (lf 12101532526851584983048) (lf 117654858416186) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114718439) (lf 138001058627616) (lf 17114718439) (lf 17114718439)) (node (lf 3424627) (lf 855760901994168332) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221568645) (lf 1008911876090232843) (lf 891795196571336726) (lf 13221568645)) (node (lf 1466419) (lf 7527136367765052981292) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 119853881704520) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640382) (lf 138004682702958) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 909818389160312868) (lf 7748434236364146507923)) (node (lf 12684992669) (lf 1026919677798449204) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 1117012562409242714) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 666607518621007880) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 117661971955796) (lf 7674737344151785357360) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8412679167994082541622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1130500273425743892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 6124985642184786214924) (lf 3457353) (lf 3457353))) (node (node (lf 12416589961) (lf 7527136358968959959068) (lf 999910174930747466) (lf 12416589961)) (node (lf 14631395522) (lf 126450951569466) (lf 14631395522) (lf 14631395522)) (node (lf 2023669) (lf 138000118136868) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 675621314945531924) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 1144030862041055243) (lf 936849887898239002) (lf 106507)) (node (lf 169328347856932) (lf 8043699245025388494892) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038151) (lf 9371909871923351961676) (lf 14967038151) (lf 14967038151)) (node (lf 3162371) (lf 1103496271069052996) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 112162400469046) (lf 107759119400996) (lf 117110136283269)) (node (lf 12953575607) (lf 9371927873127721943092) (lf 12953575607) (lf 12953575607)) (node (lf 1144037465621479638) (lf 1130494775062216712) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162411) (lf 7674566185375712411656) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 14630600794) (lf 909835988728627270) (lf 1564823)) (node (lf 1630279) (lf 1144014369366818870) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1130500273559961622) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 675616916899020812) (lf 3490135) (lf 3490135))) (node (node (lf 90068884532267569981440010) (lf 8265096193911231774748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769868) (lf 8486421113790339317824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2040053) (lf 1130500274633703462) (lf 2040053) (lf 2040053)) (node (lf 15033171979) (lf 936830091722522644) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 286727) (lf 1144000075715018763) (lf 882786897804951572) (lf 286727)) (node (lf 103915728511117) (lf 9371981903129110954012) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502292496) (lf 8486511185782886891584) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 1130525563669954602) (lf 17114783927) (lf 17114783927))) (node (node (lf 385035) (lf 10469457948) (lf 7453232291282698944544) (lf 385035)) (node (lf 101717107859607) (lf 8486511174787770613804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 8412697198885266473044) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 1130534361910591562) (lf 3326217) (lf 3326217))) (node (node (lf 10404224881745549475850) (lf 16643981370) (lf 7453376409769309945894) (lf 10404224881745549475850)) (node (lf 9445602264933595545776) (lf 1144014369366425654) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 134699569938444) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 101164197412872) (lf 3473719) (lf 3473719))) (node (node (lf 2886000675) (lf 7895981168451274506268) (lf 8191246185913173721150) (lf 2886000675)) (node (lf 126458200121538) (lf 981896874993221690) (lf 126458200121538) (lf 126458200121538)) (node (lf 1639368545190641708) (lf 1130511268944838682) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 3391851) (lf 765688909446594572) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 105557411708939) (lf 720658410730946582) (lf 872488965)) (node (lf 1450033) (lf 8486322023603420708908) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1144026463994478664) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 1130534360165761072) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 105564659515436) (lf 7453367399271520305184) (lf 1812111379)) (node (lf 34638576115755) (lf 98960878813236) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 9371972927815693402198) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 828739306377019400) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 15301640264) (lf 7674755355251759988778) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1116992771199664182) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 134699570495500) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 891787499989942280) (lf 3522881) (lf 3522881))) (node (node (lf 10847144907794593103878) (lf 8264961085922410414108) (lf 8191291225207982391364) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 1035947767908483130) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181819088) (lf 1103490771094913056) (lf 17181819088) (lf 17181819088)) (node (lf 3375481) (lf 882782499758440460) (lf 3375481) (lf 3375481)))) (node (node (node (lf 882786900221427845) (lf 1116998268757737483) (lf 8781559988681230073878) (lf 882786900221427845)) (node (lf 3557187603) (lf 8412580083304722071596) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 1144037459110920264) (lf 14832803989) (lf 14832803989)) (node (lf 9445881521099734106302) (lf 1130512370872401982) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29139004465157) (lf 112162266251316) (lf 93465468026916) (lf 29139004465157)) (node (lf 35738356244527) (lf 7896125296833490157620) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357932668993614) (lf 1117015860944126048) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3522845) (lf 5903651732698609958920) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 126458065109076) (lf 909823888732012592) (lf 8117288054694580748428)) (node (lf 125907840311491) (lf 8486484158687564480566) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1103490770289606676) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293515) (lf 7010429357724455305228) (lf 3293515) (lf 3293515))) (node (node (lf 12349390984) (lf 8412580074508629049372) (lf 12349390984) (lf 12349390984)) (node (lf 42336231399437) (lf 1144050653250650170) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 138001460477988) (lf 2007219) (lf 2007219)) (node (lf 10469212167) (lf 7674539170375017906196) (lf 10469212167) (lf 10469212167)))) (node (node (node (lf 1155085) (lf 1008926169741606923) (lf 7453367395972985421850) (lf 1155085)) (node (lf 103915996995733) (lf 918828889097732140) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 9371927886321861476428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 134703328591940) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 123157516910646) (lf 936859778536783908) (lf 954862087049461892)) (node (lf 139650863194294) (lf 1026919678201331764) (lf 139650863194294) (lf 139650863194294)) (node (lf 193520556818464) (lf 1130507969201946632) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 891787497707962376) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 126458870415456) (lf 1071965575314260038) (lf 1318945)) (node (lf 56630151028807) (lf 954868679756480570) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621353597059760200) (lf 1130512368188047382) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490139) (lf 7453178237092054122508) (lf 3490139) (lf 3490139))) (node (node (lf 11544125602) (lf 9150539909450900865052) (lf 11544125602) (lf 11544125602)) (node (lf 5436465223) (lf 7896161332227578953792) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 1130512369261789222) (lf 2023543) (lf 2023543)) (node (lf 868363) (lf 7453250299084138692628) (lf 868363) (lf 868363))))) (node (node (node (node (lf 286739) (lf 1144008871808172043) (lf 7674755343157132083220) (lf 286739)) (node (lf 103365704237196) (lf 7527082324569524437036) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 9372063017957162926262) (lf 1130507971886301232) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1140957193) (lf 116558702215196) (lf 7305703374689027883040) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 1026937270387376212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 1130534362313244752) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 117660629778496) (lf 8781559997477323096102) (lf 10537361555)) (node (lf 9445602263833815416992) (lf 8043645207327418089526) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 1130496974353940492) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7674701293364533772296) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 810733698726395932) (lf 909831585313407038) (lf 12013887651)) (node (lf 57729796874311) (lf 1117004865827602490) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833839) (lf 1130517866014703642) (lf 61030076833839) (lf 61030076833839)) (node (lf 3211631) (lf 7453277316283856453644) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1409392645) (lf 119852807700491) (lf 7453250300183650320406) (lf 1409392645)) (node (lf 1369121227842879504) (lf 94562832302124) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569875) (lf 1117009263874179144) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 138001864130628) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 117659287601196) (lf 7674737335355692335136) (lf 10134659219)) (node (lf 1414164371814629402) (lf 1116991671687921716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 8486511200076538052698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 5682263782215928414216) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638235) (lf 17046683720) (lf 855785096081817648) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 918834386655871030) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370116) (lf 1130488178797658132) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227973) (lf 8781559980984648679432) (lf 3227973) (lf 3227973))) (node (node (lf 12282290339) (lf 9371765730346996776988) (lf 8191264204709729747014) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 1026943867054456890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181573296) (lf 1103496268653133856) (lf 17181573296) (lf 17181573296)) (node (lf 3473785) (lf 7674755338759085572108) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 954875276826345483) (lf 720660609754202138) (lf 581639)) (node (lf 12282405043) (lf 954857684640268332) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 8265096220299510841420) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067233) (lf 1130517868430622782) (lf 17249067233) (lf 17249067233))) (node (node (lf 10182981046450943836164) (lf 123157382692916) (lf 96764002959396) (lf 10182981046450943836164)) (node (lf 69823350956079) (lf 9150503893848021368884) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321435) (lf 1144039658134257764) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7453178234893030866952) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615890572) (lf 119861129461846) (lf 909831590682116158) (lf 8117414157133615890572)) (node (lf 125907840311429) (lf 1008906379203444790) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 1130517865612050452) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 7674512144379207122956) (lf 3375445) (lf 3375445))) (node (node (lf 32438747504683) (lf 9371810766343270563868) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 981890277923422272) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 138002265882660) (lf 2023603) (lf 2023603)) (node (lf 475147) (lf 7305631310497920057364) (lf 475147) (lf 475147)))) (node (node (node (lf 81000834017446539126980612) (lf 1026943867054456843) (lf 7674737332057157451802) (lf 81000834017446539126980612)) (node (lf 1098981675319574676) (lf 954857686116761644) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950549) (lf 8486529206778466173004) (lf 16711950549) (lf 16711950549)) (node (lf 3293443) (lf 1103496271203270726) (lf 3293443) (lf 3293443))) (node (node (lf 1252030384766599174) (lf 136351656640566) (lf 122052770775076) (lf 1252030384766599174)) (node (lf 175926223028272) (lf 9372062981116543303732) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321437) (lf 1130512367248523272) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 6494019600652427411464) (lf 3244337) (lf 3244337))) (node (node (lf 1297071879269613584) (lf 126459138850916) (lf 1071967774337515594) (lf 1297071879269613584)) (node (lf 56630687883331) (lf 1026926274868150330) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181459531) (lf 1130525562327777302) (lf 7181459531) (lf 7181459531)) (node (lf 3277151) (lf 8191075021639542636556) (lf 3277151) (lf 3277151))) (node (node (lf 26941055131661) (lf 8265123215508996046876) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 8486457142587358347328) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 1130525563401519142) (lf 8121147447) (lf 8121147447)) (node (lf 810733698323546123) (lf 7674638249566820237332) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1204357) (lf 981883680853491723) (lf 8191291198819703324692) (lf 1204357)) (node (lf 4228259887) (lf 819749694074175532) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1035933474525855808) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 1130512369932877872) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731785) (lf 125354795368476) (lf 891813892027105312) (lf 2214731785)) (node (lf 136901614297269) (lf 1144008871808679980) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305051) (lf 8412697199984778100822) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 134706147213416) (lf 3244303) (lf 3244303))) (node (node (lf 119857237680274) (lf 126456722931776) (lf 792726999885283370) (lf 119857237680274)) (node (lf 5033746499) (lf 864791191127326774) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130507969470382092) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 7305793433487435923464) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 7822230220953321111580) (lf 999903577860980798) (lf 55528894341157)) (node (lf 44535120437257) (lf 1144030862041055290) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 137999446999072) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342703) (lf 909828289194442764) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 139646432919563) (lf 7453340372176197894166) (lf 4630683653)) (node (lf 12953460909) (lf 1035922479140782124) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 117654858416200) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058959936684220) (lf 138002669437008) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12013723795) (lf 126455380754476) (lf 8191264183819008819232) (lf 12013723795)) (node (lf 12953559213) (lf 864790091615698996) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 1026940568922259546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7305577260705321746440) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 126457528238156) (lf 7453367408067613327408) (lf 103914386186381)) (node (lf 55530505183301) (lf 8486457137089800208438) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 1103473178103300116) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 5534689831825006821388) (lf 3260743) (lf 3260743))) (node (node (lf 126456052375714) (lf 1026906483658801180) (lf 936857581124190278) (lf 126456052375714)) (node (lf 120410282221763) (lf 1035953265466703930) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 137999447556128) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 999876090070286348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 963886874261880843) (lf 7453250302382673575962) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 94565114118188) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 9150539935839179931724) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018049) (lf 1103490773510832196) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136283283) (lf 136351522422836) (lf 104460584468516) (lf 117110136283283)) (node (lf 69823216672815) (lf 9371900851529957670964) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 1130485978969063432) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 7010483398720960593928) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 139652339056726) (lf 891820490707484740) (lf 1826977)) (node (lf 1026932878448541828) (lf 9371972910223507357750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108012517094375590) (lf 1130491477466808342) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 5903633720499123699724) (lf 3490133) (lf 3490133))) (node (node (lf 90067113590792198824411146) (lf 1035913683047874588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1144019866924679232) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 138003608223780) (lf 1859795) (lf 1859795)) (node (lf 14362001419) (lf 765693303332306964) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 112711552966797) (lf 125351439925259) (lf 909811794104107034) (lf 112711552966797)) (node (lf 34638307581975) (lf 8486466138791496826924) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644751572) (lf 1035940071595622476) (lf 16644751572) (lf 16644751572)) (node (lf 3514795) (lf 134703462809670) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 13690830906) (lf 909828290939273254) (lf 118209782145171)) (node (lf 106115691389105) (lf 954863182198292534) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 134699302060040) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 7305703361494888349704) (lf 3375413) (lf 3375413))) (node (node (lf 12953329821) (lf 15435907174) (lf 130854232637544) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 1144019866924613690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 1130491477735243802) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 909804095509135372) (lf 3408225) (lf 3408225))) (node (node (lf 3020251149) (lf 9150566931048665137180) (lf 3020251149) (lf 3020251149)) (node (lf 7449862223) (lf 8412679173491640680512) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1103478677137915946) (lf 7986798679) (lf 7986798679)) (node (lf 963856087935844363) (lf 909828289731313684) (lf 963856087935844363) (lf 963856087935844363)))))) (node (node (node (node (node (lf 155653) (lf 85769020735495) (lf 855765300040679444) (lf 155653)) (node (lf 103915728511147) (lf 1026906484061798428) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 9150566950839874437184) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 1130512369530224682) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 94568469331996) (lf 909815090625413152) (lf 139275)) (node (lf 101717107957911) (lf 9150566939844758159404) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 8043744303011894837332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 1103503968053215306) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 15301640250) (lf 855775195645329446) (lf 50029725442067)) (node (lf 141300197695649) (lf 1035927976698921014) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821409) (lf 1130485979237498892) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 891813890416492552) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 139654620758136) (lf 882809987549134910) (lf 1335331)) (node (lf 15436669122) (lf 7114129466) (lf 15436669122) (lf 15436669122)) (node (lf 827469) (lf 138001058578458) (lf 827469) (lf 827469)) (node (lf 3457383) (lf 7305676342096147333132) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 100059450884107) (lf 7453178242589612261398) (lf 1597603)) (node (lf 4228243495) (lf 7896026213243641315372) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 963882476215304264) (lf 14698586323) (lf 14698586323)) (node (lf 2089211) (lf 1130525564072607792) (lf 2089211) (lf 2089211))) (node (node (lf 5436219409) (lf 98967589650476) (lf 7453340377673756033056) (lf 5436219409)) (node (lf 16711622837) (lf 8264961099116549947444) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 9371954913417183887446) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 630578717038575624) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 14227767368) (lf 7453367404769078444074) (lf 18143888187405)) (node (lf 14161584323) (lf 981884780365283382) (lf 14161584323) (lf 14161584323)) (node (lf 6778806309) (lf 1103496267310956556) (lf 6778806309) (lf 6778806309)) (node (lf 3408193) (lf 7453376393276635529224) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 7084369465202851627036) (lf 891820485338775620) (lf 1368103)) (node (lf 1663051) (lf 1144031961552699450) (lf 1663051) (lf 1663051)) (node (lf 17047609574) (lf 1130507970812559392) (lf 17047609574) (lf 17047609574)) (node (lf 3473779) (lf 7305793435686459179020) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000375941) (lf 1026926274868150283) (lf 7674755344256643710998) (lf 10000375941)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 1117012562409111624) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563509310) (lf 1103489673596534846) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 12080070708) (lf 101166478606372) (lf 1220629)) (node (lf 864795044384964764) (lf 1035926877187407924) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825364418639) (lf 1144034160576118874) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 7305586267904576503816) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 119860995244116) (lf 891809490222497840) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 8486466144289054965814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 6272559594774731063308) (lf 3490121) (lf 3490121))) (node (node (lf 101166882275464) (lf 7822284264148849655836) (lf 1071967769371410506) (lf 101166882275464)) (node (lf 1679437) (lf 1144040757645852730) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 134701985955876) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 828747003763834900) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 1008923970718318603) (lf 7453340374375221149722) (lf 221195)) (node (lf 169328347856916) (lf 8265060173910305767468) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038103) (lf 8412697194487219961932) (lf 14967038103) (lf 14967038103)) (node (lf 3187075) (lf 1130517868833275972) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 116560447045686) (lf 909835981346619428) (lf 810733704834072708)) (node (lf 140200686117047) (lf 9150593965840568942644) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 1130496974085505032) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 720650714149552136) (lf 3195179) (lf 3195179))) (node (node (lf 1826967) (lf 136354072559706) (lf 936857586492899398) (lf 1826967)) (node (lf 47833655337027) (lf 9372062982216054931510) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 138001058545686) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 6272586616372495335436) (lf 3359067) (lf 3359067))) (node (node (lf 11544125602) (lf 8412670146501176623132) (lf 11544125602) (lf 11544125602)) (node (lf 990904631520952460) (lf 918839884214009920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 138001058676774) (lf 2007269) (lf 2007269)) (node (lf 15301640199) (lf 7453232284685629177876) (lf 15301640199) (lf 15301640199))))) (node (node (node (node (lf 155659) (lf 94561892663303) (lf 7453376399873705295892) (lf 155659)) (node (lf 103365905588394) (lf 1116978477548781596) (lf 103365905588394) (lf 103365905588394)) (node (lf 12396644407632502259728) (lf 1008911876761583680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 138000118644778) (lf 16577781975) (lf 16577781975))) (node (node (lf 647179) (lf 105563585773596) (lf 747685506053357600) (lf 647179)) (node (lf 7010591510958326464662) (lf 1008900881645305900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 8412724220483030745172) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 1130525566220091472) (lf 3178765) (lf 3178765))) (node (node (lf 10404368996933625331722) (lf 17046683706) (lf 7674755353052736733222) (lf 10404368996933625331722)) (node (lf 9445602264933595545760) (lf 864791188845625398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 137998104821772) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7231979435594699227144) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 8043555121041219354652) (lf 891817186803892286) (lf 11476983971)) (node (lf 44535120453701) (lf 1008918473160097850) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1130512368456482842) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 828759097855049740) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 112155286781959) (lf 909809593067274262) (lf 1409359877)) (node (lf 35737416622125) (lf 819749697295401004) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 1026937269984591944) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 134702926594110) (lf 2056381) (lf 2056381))) (node (node (lf 5570207763) (lf 11543314476) (lf 7674728328156437577760) (lf 5570207763)) (node (lf 34638576050203) (lf 918833285130829876) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1035945569153761366) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 7305541231908302716936) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 15435874376) (lf 8191264189316566958122) (lf 1279039888305586188)) (node (lf 15235342531) (lf 1144014369366540342) (lf 15235342531) (lf 15235342531)) (node (lf 6778560549) (lf 137998105378828) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 7674755336560062316552) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192639614982) (lf 8412535038512355262492) (lf 936856481612562500) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 119853881704506) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181819056) (lf 1130512368859136032) (lf 17181819056) (lf 17181819056)) (node (lf 3408249) (lf 7453376395475658784780) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 1144019866924613643) (lf 828750302701420570) (lf 73735)) (node (lf 3959873587) (lf 8486367059599694495788) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 125351439925320) (lf 14295802005) (lf 14295802005)) (node (lf 9445881521099733975230) (lf 1103492972131467326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801187861) (lf 116560312827956) (lf 101166881308708) (lf 46732801187861)) (node (lf 69823350956091) (lf 8043699249423435006004) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577635406) (lf 1144037459111002208) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178785) (lf 828747002958528520) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939732) (lf 14227947604) (lf 936845486496284720) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 981884781439172662) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1130512368053829652) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 7231790286609372577804) (lf 3178833) (lf 3178833))) (node (node (lf 101166882275464) (lf 8486367050803601473564) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167996941) (lf 918839882200711232) (lf 5167996941) (lf 5167996941)) (node (lf 2056439) (lf 138001863180324) (lf 2056439) (lf 2056439)) (node (lf 10469212171) (lf 828750302298767380) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 42334217805837) (lf 1026940568519524363) (lf 7674728324857902694426) (lf 42334217805837)) (node (lf 1098981675520925874) (lf 9150503889449974857772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255893) (lf 8412724216084984234060) (lf 15101255893) (lf 15101255893)) (node (lf 3252619) (lf 1130534361507938372) (lf 3252619) (lf 3252619))) (node (node (lf 954862087519248516) (lf 125356540198966) (lf 999910174259494948) (lf 954862087519248516)) (node (lf 1581121) (lf 9150611980239078457396) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 1103489669972656136) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326251) (lf 909801896485879816) (lf 3326251) (lf 3326251))) (node (node (lf 35736342732817) (lf 15033253984) (lf 936859785516154954) (lf 35736342732817)) (node (lf 56630687899719) (lf 963875879145439290) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843598295112) (lf 1103492969447112726) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3539291) (lf 828750301761896460) (lf 3539291) (lf 3539291))) (node (node (lf 1400994) (lf 8043744272225569259548) (lf 1400994) (lf 1400994)) (node (lf 6376005711) (lf 8043735284817523802176) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 1103492970520854566) (lf 8523817079) (lf 8523817079)) (node (lf 16643981319) (lf 7674611227969055965204) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 548883) (lf 98959939239947) (lf 8191264177221939052564) (lf 548883)) (node (lf 103365905588364) (lf 8412526040109193527340) (lf 103365905588364) (lf 103365905588364)) (node (lf 5839167571) (lf 1026926275271098432) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1103489672657010736) (lf 2039929) (lf 2039929))) (node (node (lf 2214731789) (lf 117658213859356) (lf 7453277327278972731424) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 9371972904725949218860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 9150611997831264501844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 134705073422430) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 119859653066816) (lf 828759099868315690) (lf 14698127515)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1103478675124649996) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 8191210127429340741640) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 7084360458003596869660) (lf 8781560010671462629438) (lf 15235113123)) (node (lf 44535120453641) (lf 1144026463994478650) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 1130525562596212762) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244399) (lf 792710507210866700) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483134469) (lf 125351036928011) (lf 7453277321781414592534) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 918828887084318764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8043744303020015894674) (lf 1144030862041055304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007261) (lf 138001998348358) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 119858310889516) (lf 8191246169420499304480) (lf 10403094675)) (node (lf 1414164371814563866) (lf 1144013269854797876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1008926170412744794) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 5903624711100845686792) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682651) (lf 116561923440716) (lf 7453340386469849055280) (lf 121506840682651)) (node (lf 1613893) (lf 9150503894947532996662) (lf 1613893) (lf 1613893)) (node (lf 16376438980) (lf 1130491477332590612) (lf 16376438980) (lf 16376438980)) (node (lf 3162439) (lf 8191291192222633558024) (lf 3162439) (lf 3162439))) (node (node (lf 15503515811) (lf 85766739279900) (lf 909835983359918150) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 1035951066443415610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1130517866417356832) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 8191264172823892541452) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 981896874993221643) (lf 909811792090529818) (lf 1122313)) (node (lf 12148170915) (lf 963864884029227052) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8412670172889455689804) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067201) (lf 1130525565012131902) (lf 17249067201) (lf 17249067201))) (node (node (lf 10182981059645553156114) (lf 125356405981236) (lf 104465953177636) (lf 10182981059645553156114)) (node (lf 34638576148527) (lf 9371864822732938641460) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 9372063008604333998182) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195173) (lf 7674539163777948139528) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 123159664394326) (lf 936853188446388286) (lf 1319067)) (node (lf 125908377182341) (lf 9371954895824997842998) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1130525562193559572) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391829) (lf 8191020978444014092300) (lf 3391829) (lf 3391829))) (node (node (lf 58827026571307) (lf 963856087936204828) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082829) (lf 1008911876090298432) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 134704133701668) (lf 2056419) (lf 2056419)) (node (lf 12885426183) (lf 7453205263087864905748) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 95118293049477) (lf 123152416636939) (lf 891797395594592282) (lf 95118293049477)) (node (lf 1098981675520925844) (lf 8043744281021662281772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 136354475983060) (lf 1026932872340865100) (lf 136354475983060) (lf 136354475983060)) (node (lf 3318163) (lf 1130517868967493702) (lf 3318163) (lf 3318163))) (node (node (lf 1252047976952643590) (lf 139650191573046) (lf 7453250308979743342630) (lf 1252047976952643590)) (node (lf 175926223028256) (lf 864791188308705334) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 1130514566271811592) (lf 15101321425) (lf 15101321425)) (node (lf 3260721) (lf 7305676339897124077576) (lf 3260721) (lf 3260721))) (node (node (lf 1297089471455658000) (lf 15301689444) (lf 999913478834339920) (lf 1297089471455658000)) (node (lf 56630687948871) (lf 1035933474257109050) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181459499) (lf 134700241584150) (lf 7181459499) (lf 7181459499)) (node (lf 3318163) (lf 720652913172807692) (lf 3318163) (lf 3318163))) (node (node (lf 3288703019) (lf 8412697168098940895260) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 954868681233039424) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 134701315325990) (lf 8523800679) (lf 8523800679)) (node (lf 85765799510027) (lf 855785094202769428) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1335429) (lf 1026919677798285319) (lf 936830093333495828) (lf 1335429)) (node (lf 7449485359) (lf 7084369473998944649260) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 9371981922920320254016) (lf 5839151171) (lf 5839151171)) (node (lf 25233924200) (lf 1130514568956166192) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288473609) (lf 126454307012636) (lf 909828290536620064) (lf 3288473609)) (node (lf 12953526455) (lf 819754092120686644) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 8486484176279750525014) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 138004682096744) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 12885770304) (lf 855785095679164458) (lf 1286173)) (node (lf 5570650179) (lf 9150449851752004452406) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1130511268005314572) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7453367386077380771848) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275589) (lf 8043591149838238384156) (lf 1071961172301643838) (lf 55528894275589)) (node (lf 57729259970569) (lf 981902372551442490) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 1130494776672829472) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3482023) (lf 936849886958714892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 954868679756480523) (lf 855766399552307222) (lf 4630814725)) (node (lf 1450157) (lf 94565114003500) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 1117010363385823304) (lf 186922681647124) (lf 186922681647124)) (node (lf 2089087) (lf 138003608961118) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 11543593004) (lf 909815092638990368) (lf 14161207443)) (node (lf 12953559197) (lf 9150449850652492824628) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 9150612001129799385178) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 7453151213295266594824) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 13691076684) (lf 7674728336952530599984) (lf 121506572230797)) (node (lf 55531042054213) (lf 954863183674900534) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1130494775867523092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 5682263784414951669772) (lf 3293511) (lf 3293511))) (node (node (lf 12416589991) (lf 85769020981276) (lf 999907975907491910) (lf 12416589991)) (node (lf 119860459299010) (lf 125351439925306) (lf 119860459299010) (lf 119860459299010)) (node (lf 811059) (lf 1130534359092019232) (lf 811059) (lf 811059)) (node (lf 3416479) (lf 828744804740546580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 1026937269984591883) (lf 7453277323980437848090) (lf 1188989884648439812)) (node (lf 819754100241744018) (lf 1144008871808401452) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967038163) (lf 8412679180088710447180) (lf 14967038163) (lf 14967038163)) (node (lf 2105569) (lf 1130512371275055172) (lf 2105569) (lf 2105569))) (node (node (lf 99516339626117) (lf 139650057355316) (lf 891820483057057828) (lf 99516339626117)) (node (lf 11732417495893935570990) (lf 8486466143189543338036) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14967070935) (lf 1130488177992351752) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 7231844327605877866504) (lf 3227943) (lf 3227943))) (node (node (lf 1269911) (lf 123159932829786) (lf 909834889216999492) (lf 1269911)) (node (lf 1026937276495052932) (lf 1035927976967716918) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 137998775910422) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 6272568601973985820684) (lf 3539285) (lf 3539285))) (node (node (lf 90068884478223274941366282) (lf 85769021095964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 7896125303430559924288) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 16442523684) (lf 1859763) (lf 1859763)) (node (lf 14630469639) (lf 792714901499183124) (lf 14630469639) (lf 14630469639)))) (node (node (node (lf 94568470126724) (lf 1117018059967332363) (lf 8781559990880253329434) (lf 94568470126724)) (node (lf 65425170161687) (lf 963864885371519020) (lf 65425170161687) (lf 65425170161687)) (node (lf 16644833494) (lf 9371981929517390020684) (lf 16644833494) (lf 16644833494)) (node (lf 3547567) (lf 138001997692998) (lf 3547567) (lf 3547567))) (node (node (lf 14429905047) (lf 14227767354) (lf 101166210678822) (lf 14429905047)) (node (lf 106115691389089) (lf 963870381587251254) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 137997836943368) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 7453277314084833198088) (lf 3391797) (lf 3391797))) (node (node (lf 15100813469) (lf 136354877866086) (lf 7305793463174249873470) (lf 15100813469)) (node (lf 98531217821735768226848774) (lf 112155286896698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 137999044345882) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3440993) (lf 76972793561100) (lf 3440993) (lf 3440993))) (node (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9371909865326282195008) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1130500274902138922) (lf 7986798647) (lf 7986798647)) (node (lf 981870486713761799) (lf 936849887495585812) (lf 981870486713761799) (lf 981870486713761799)))))) (node (node (node (node (node (lf 286725) (lf 85769020735499) (lf 7453367392674450538516) (lf 286725)) (node (lf 97318390292621) (lf 9150611967044938924060) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 9371927879724791709760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 1130514568553513002) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 98966515908636) (lf 87967909838880) (lf 385041)) (node (lf 105015777091751) (lf 9371927868729675431980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 8486466160781729382484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 1130525565817438282) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 15435874362) (lf 8781505954281794551846) (lf 50031738724379)) (node (lf 141300197630113) (lf 100062672142390) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408183) (lf 909828288926007304) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 774704902646890524) (lf 7453376422963449479230) (lf 2617548835)) (node (lf 126458200121538) (lf 136347495497786) (lf 126458200121538) (lf 126458200121538)) (node (lf 827437) (lf 1130507970409906202) (lf 827437) (lf 827437)) (node (lf 3309929) (lf 7453250294686092181516) (lf 3309929) (lf 3309929)))) (node (node (node (lf 106663500726404) (lf 864791188308672523) (lf 7305631311597431685142) (lf 106663500726404)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1035940071326974024) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 134701986414640) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 100067101294636) (lf 855771897110446112) (lf 1204243)) (node (lf 16711688377) (lf 8412535051706494795828) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8486529212276024311894) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 6272523563778688778248) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 14630469704) (lf 7453376411968333201450) (lf 1279039888305635348)) (node (lf 15235326147) (lf 1008906378532159542) (lf 15235326147) (lf 15235326147)) (node (lf 7047258181) (lf 1103503963892465676) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 7674737322161552801800) (lf 3440961) (lf 3440961))) (node (node (lf 56628540203047) (lf 819740898920677404) (lf 7674755369545411149892) (lf 56628540203047)) (node (lf 50033081294923) (lf 1008926169741606970) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040730801) (lf 1103489671583268896) (lf 16040730801) (lf 16040730801)) (node (lf 3506547) (lf 7453367388276404027404) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 105560230330375) (lf 8191264178321450680342) (lf 13221601413)) (node (lf 3959857203) (lf 7896071249239915102252) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1144034160575987784) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304358887615) (lf 1130511271360757822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 29139004465171) (lf 105565196386356) (lf 891806189405683748) (lf 29139004465171)) (node (lf 1564735) (lf 98963160629300) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 9150612004428334268512) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3473693) (lf 7453160220494521352200) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 123159530176596) (lf 7674755358550294872112) (lf 121506572181645)) (node (lf 97926681115943860034904068) (lf 9371909859828724056118) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214755541699262988326) (lf 138001058529300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 6493920523659648335884) (lf 3195211) (lf 3195211))) (node (node (lf 12349472934) (lf 8043645193033766928412) (lf 999913473465630800) (lf 12349472934)) (node (lf 44535388921925) (lf 136347495776314) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 138000520839204) (lf 2007267) (lf 2007267)) (node (lf 3506559) (lf 7305604288900155785236) (lf 3506559) (lf 3506559)))) (node (node (node (lf 352267) (lf 117654858416139) (lf 855768598575562778) (lf 352267)) (node (lf 1387137825643986964) (lf 8412634126500250615852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577650887) (lf 981896876067078220) (lf 16577650887) (lf 16577650887)) (node (lf 3195139) (lf 1103503967650562116) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 117659958689846) (lf 936857579513495588) (lf 954848892909928580)) (node (lf 17114341567) (lf 9371954894725486215220) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 1130500272620437512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 765686706262540296) (lf 3244331) (lf 3244331))) (node (node (lf 1827007) (lf 139652607492186) (lf 999907981276201030) (lf 1827007)) (node (lf 56629748359235) (lf 105557948629050) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 1130507970141470742) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 828747003226963980) (lf 3391835) (lf 3391835))) (node (node (lf 11544125602) (lf 8486457122796149047324) (lf 11544125602) (lf 11544125602)) (node (lf 990906280989720716) (lf 9150503900445091135552) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007253) (lf 1130507971215212582) (lf 2007253) (lf 2007253)) (node (lf 15301640203) (lf 7674593213570546450452) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 286731) (lf 981879282806915079) (lf 7674737328758622568468) (lf 286731)) (node (lf 96768634470540) (lf 1144000075715657756) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101206733) (lf 9150593972437638709312) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 1130534359763107882) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 10469572636) (lf 7453250305681208459296) (lf 647215)) (node (lf 9076653869361651925158) (lf 8486529189186280128556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 9371954912317672259668) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 134704133898320) (lf 3195149) (lf 3195149))) (node (node (lf 10404369013426366930954) (lf 12885491776) (lf 8191264187117543702566) (lf 10404369013426366930954)) (node (lf 9445602264933595480224) (lf 7822284278442500816950) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7305766411889671651336) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 774704904928591900) (lf 8781541996272953114686) (lf 12013854883)) (node (lf 57729259987013) (lf 1035940071326974010) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 1103492969715548186) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457387) (lf 7010555458514021908492) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 112155286781963) (lf 82470351699990) (lf 2483101701)) (node (lf 35737416605713) (lf 9371765739143089799212) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 1035944469373550664) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 138001461477438) (lf 2105589) (lf 2105589))) (node (node (lf 1812127763) (lf 112161729380396) (lf 882793494874718240) (lf 1812127763)) (node (lf 32439015923739) (lf 981883680853540916) (lf 32439015923739) (lf 32439015923739)) (node (lf 8265136760400524181660) (lf 9371981935014948159574) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227927) (lf 7453115184498247565320) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 868424) (lf 909820590197129258) (lf 88521223397525)) (node (lf 14161633475) (lf 8043699250522946633782) (lf 14161633475) (lf 14161633475)) (node (lf 134155788370116) (lf 1130534357749841932) (lf 134155788370116) (lf 134155788370116)) (node (lf 3178821) (lf 8191264170624869285896) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912193109417990) (lf 8486322014807327686684) (lf 999906876395864132) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 1117012562409111610) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973613744) (lf 1103492970118201376) (lf 15973613744) (lf 15973613744)) (node (lf 3424633) (lf 7674737324360576057356) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 116553870278663) (lf 7305631313796454940698) (lf 188423)) (node (lf 3959840803) (lf 864785693569187884) (lf 3959840803) (lf 3959840803)) (node (lf 9003002017000365523092) (lf 1117018059967332424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067257) (lf 1130514569895690302) (lf 17249067257) (lf 17249067257))) (node (node (lf 46732801122309) (lf 117659824472116) (lf 891809487940616228) (lf 46732801122309)) (node (lf 35738356211759) (lf 8412634130898297126964) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195735) (lf 1035953265735155812) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 7231817306008113594376) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939724) (lf 136353669906516) (lf 882809992917844030) (lf 8117414157133615939724)) (node (lf 125908377247941) (lf 9371927874227233570870) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 1130514567077117972) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 7305577262904345001996) (lf 3244369) (lf 3244369))) (node (node (lf 12349472904) (lf 864776897476165660) (lf 12349472904) (lf 12349472904)) (node (lf 44535388872717) (lf 954868679756546112) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 134703462531108) (lf 2023651) (lf 2023651)) (node (lf 11543085067) (lf 7010483405318030360596) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 80999653353768227677749252) (lf 119853881704459) (lf 882790196339834906) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 9371864818334892130348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868629) (lf 1008918473831350348) (lf 16711868629) (lf 16711868629)) (node (lf 3260675) (lf 1103492972668338246) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 126456051843126) (lf 111057654333476) (lf 1237015)) (node (lf 35738356162593) (lf 9371972909123995729972) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1130511267736879112) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7010510420318724866056) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293661) (lf 136354475212896) (lf 999910180299456586) (lf 53330676293661)) (node (lf 47834057990211) (lf 981890277923356730) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449960523) (lf 1130514567211335702) (lf 7449960523) (lf 7449960523)) (node (lf 3162463) (lf 7305631306099873546252) (lf 3162463) (lf 3162463))) (node (node (lf 1417261) (lf 8486466129995403804700) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8265096213702441074752) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 1130514568285077542) (lf 8121147495) (lf 8121147495)) (node (lf 16643981323) (lf 7010555462912068419604) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 548899) (lf 864790088797028363) (lf 909808495569223700) (lf 548899)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9150611986836148224064) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 1130511270421233712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473613) (lf 119857237147676) (lf 855785095008075808) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1035922479409578028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 9371972926716181774420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 138003608305758) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 123158187999296) (lf 7305703380186586021930) (lf 120407060603027)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130500272888872972) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 855758702970912776) (lf 3506491) (lf 3506491))) (node (node (lf 1017911383730471075) (lf 810733699665920028) (lf 8191291221909447508030) (lf 1017911383730471075)) (node (lf 57729259986953) (lf 981901273039798330) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324271) (lf 137999044902938) (lf 69826438324271) (lf 69826438324271)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 855785094336987158) (lf 4630618117)) (node (lf 1369129474381430800) (lf 981879282807029804) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 1026938369496236104) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 134703731900490) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 123156845821996) (lf 891800694129475616) (lf 12013707411)) (node (lf 1414162721943142426) (lf 8043645206227906461748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 9150593986731289870426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 6124985639985762959368) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 117661435084876) (lf 855780693203468336) (lf 86322065875085)) (node (lf 46734143692867) (lf 8265096208204882935862) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 134700106809364) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 936823496263729160) (lf 3211591) (lf 3211591))) (node (node (lf 15503646887) (lf 918820090991296540) (lf 8781560015069509140550) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 123152416636986) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 1130525562998865952) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 909804097522712588) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188959098322862084) (lf 1117004865827602443) (lf 84669374955546) (lf 1188959098322862084)) (node (lf 12148170899) (lf 981879282807144492) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 8486457149184428113996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105593) (lf 138001460822078) (lf 2105593) (lf 2105593))) (node (node (lf 99516339626131) (lf 126455917625396) (lf 111063023042596) (lf 99516339626131)) (node (lf 69823216705591) (lf 8412670159695316156468) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 1130480481410842632) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 693629116385280008) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 125358687682646) (lf 999903583229689918) (lf 1319063)) (node (lf 1026937276964839618) (lf 8486529194683838267446) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720846502) (lf 1130534358286712852) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424597) (lf 666609717644263436) (lf 3424597) (lf 3424597))) (node (node (lf 58827831877675) (lf 1008892084880998428) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1026926274868215872) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 138002668584996) (lf 2056403) (lf 2056403)) (node (lf 12885426187) (lf 7674566191972782178324) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 112710479093893) (lf 1117015860944044043) (lf 7674755346455666966554) (lf 112710479093893)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 15034138836) (lf 9150611993433217990732) (lf 15034138836) (lf 15034138836)) (node (lf 3350935) (lf 1103503967784779846) (lf 3350935) (lf 3350935))) (node (node (lf 1252047979033059334) (lf 12885426234) (lf 7453277330577507614758) (lf 1252047979033059334)) (node (lf 175926222913568) (lf 100060390441014) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1130517864806744072) (lf 15101321377) (lf 15101321377)) (node (lf 3309873) (lf 7453250292487068925960) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207516209168) (lf 136354743648356) (lf 114361558171728) (lf 10625756967207516209168)) (node (lf 98530627489893313900199942) (lf 105560230330426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 137998776467478) (lf 7181262891) (lf 7181262891)) (node (lf 3342687) (lf 101164465291276) (lf 3342687) (lf 3342687))) (node (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 137999850209318) (lf 8523800663) (lf 8523800663)) (node (lf 864776894657298443) (lf 882806691967041556) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1597573) (lf 1026919677798285323) (lf 8781587009179482718228) (lf 1597573)) (node (lf 3154468903) (lf 819749695013699628) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1116998268758081600) (lf 6107586627) (lf 6107586627)) (node (lf 16712130745) (lf 1103496269726875696) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957257) (lf 10469851164) (lf 936849888300892192) (lf 5435957257)) (node (lf 136902151184567) (lf 7084369478396991160372) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 981902373625217110) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 5460866824533992112136) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 136352327729216) (lf 909828291207708714) (lf 18143888236565)) (node (lf 6644392003) (lf 9371810780636921724982) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 1103490769752735756) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7674728314962298044424) (lf 3277119) (lf 3277119))) (node (node (lf 10773132750418740527108) (lf 9150395794262824747036) (lf 7453376426261984362564) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 1008923970718318650) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538449985582) (lf 1130496975696117792) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359091) (lf 7305766414088694906892) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 963875879145439243) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 12953460909) (lf 1144008871808286764) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 1144031961552699464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 16443179112) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 136350985551916) (lf 936836690403262496) (lf 12013756563)) (node (lf 12685058221) (lf 9371810779537410097204) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 9371972930014716657754) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 7674512142180183867400) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 136353133035596) (lf 882802290967740464) (lf 88521223348365)) (node (lf 55531042086981) (lf 9371900852629469298742) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 1130496974890811412) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 5903624713299868942348) (lf 3342663) (lf 3342663))) (node (node (lf 11879637129) (lf 1116978477548388380) (lf 8191291228506517274698) (lf 11879637129)) (node (lf 13691871426) (lf 1117018059967332410) (lf 13691871426) (lf 13691871426)) (node (lf 679987) (lf 137999849668644) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 7453160227091591118868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1188989885118226438) (lf 116555346771979) (lf 891813891624452122) (lf 1188989885118226438)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 8486466156383682871372) (lf 14430134471) (lf 14430134471)) (node (lf 2105537) (lf 1103492972534120516) (lf 2105537) (lf 2105537))) (node (node (lf 117108525670533) (lf 12214288438) (lf 909834881834975268) (lf 117108525670533)) (node (lf 11732696719620923932718) (lf 8412697181293080428596) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 17114587355) (lf 1130491476527284232) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 7305631303900850290696) (lf 3260711) (lf 3260711))) (node (node (lf 1564827) (lf 125358956118106) (lf 936856486981271620) (lf 1564827)) (node (lf 8412670172895966150788) (lf 9371981917422762115126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1130494776001740822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 7305586270103599759372) (lf 3359063) (lf 3359063))) (node (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 8043699256020504772672) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 138004682096676) (lf 1728691) (lf 1728691)) (node (lf 14630469643) (lf 891794094777729044) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 112160656171140) (lf 1144039658134208523) (lf 936833391868379162) (lf 112160656171140)) (node (lf 65424633159703) (lf 9371909854331165917228) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833492) (lf 1117004865827848268) (lf 16644833492) (lf 16644833492)) (node (lf 3383707) (lf 1130534361642156102) (lf 3383707) (lf 3383707))) (node (node (lf 117659959222418) (lf 14362001466) (lf 1071957877524906022) (lf 117659959222418)) (node (lf 141300197744817) (lf 981884780365168694) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709890896033) (lf 1130534357481406472) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 792708308187611144) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 139653412798566) (lf 7453367415764194721854) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 116553870278714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 1130494776270176282) (lf 876645) (lf 876645)) (node (lf 3490145) (lf 7453232280287582666764) (lf 3490145) (lf 3490145))) (node (node (lf 3288703013) (lf 1008892085552283676) (lf 3288703013) (lf 3288703013)) (node (lf 53331750412365) (lf 8265123235300205346880) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 138001058709546) (lf 17114800375) (lf 17114800375)) (node (lf 981870486713761803) (lf 101165002719252) (lf 981870486713761803) (lf 981870486713761803)))))))
set_option maxRecDepth 524288 in
private def p35775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c6bf8d910a82483c6c6531d9bd614e46fb531b8d2e024298cc06700a2062c979931783ba1b6c98ac7bb0dc94b4696886dca6270604189531180a24bca987c121012201c4986c6970f721a32985c09703fa08ca984c03f00f94c1e03093058c5a18ac01f804102a14c0e1fa83f91ce119de39f80910cee1a82980c69b012119b604886970d36199433686810e724b36966805aa5ff02441bc869b25fb1ea439c52fb8cea08ca97cc05100a637aa97bc1ab25eb06140f652f3831606aa947c627251d4bc618d845506fd4bbe2a08378a5db189c1fa83f91c3a483c70d52eb8af60c6c24283b8a5d3024434b86650dde08ca973d20f1cf14b9635780f2a5c702bc0af8d80a5c336349078d90a5bf015c00280f2a5bb01bc11892db8d1e4b663dd86f0a5af4b4c04852cfa59e024296ac7a90d5d4b4e35792d18f521a6a967c69d23fe03ca33ac6750ded4b360048378a59715ec6b752c980ca019c6c052c5a58a3722963c13f25054b160f88dfea5871ee43554d39823a047c03e80451a7119a60278668a583013c017809b0e93015c04887490d014aee3cb86bca52318a42d64dcd9b9a33841c88dd08ce318b4338929125764afe10692bd831a07b295dd291256a390a95cc18900ce0f6c1ea8e6d1d1600f418c8018a56f14dc1bf52b58c4a0bec955c28705d54a466fc92b51c564adc33892ab040e383c10f806700a218940b38e992502024434d866d0dba4a1c13b9290a56f4ad471581591b7a189404d8cff02c64adc948d29105d54ade2ec85cd03860a4a95acddf1bf2061c33881ef02be366403292b7256a02840ac8dbca56f4a040b38e98a56b0864028862501224a1434d82ed0cda0bac36e827703514ace17692b184ee0baa94ad2950db14a26942928125114abe3dc86d8a55719c431692ab04254ab63dd86b8a55734bc33881591b7a025403181ef0c4e07b46ef8025006a057c6cc812100de1a3433286b702ce058c1e18e991af23a2c057848502194aa63dc8734a54f0fac02980910d2e1a6c332866d0e9a1ce420384b306ed4a963dd86988ce319c472152a38d9a05d2338c1e91c1e18940ac8dbd0ce238ac17d82eb04ee0a241438d791bf2013c0c5821f038606a46ef8cff0db200bc04d92a18cca1a0402b467183d2383c33881f11bbd4a7e08e807c8cd302bc04886970d321a6c33286690cda1b3435c86af02ea043425980f4a53b06a494dc6b10f2e1b7a94cc0f300ae4a5e35592958f721a0253ac6cf13171eec35246719316189c40781e91c1e175c2e6816702c6057c0ac8e991af2366405786711d16483c53a5293807e018253fc241062529d673f846b08aa29d24c5c98b0c4e18942eb85cd02ce058c0af8e991af236642428e8b241e29fc73f529185f6390a53fc46b08aa29fa947c3d5078129de33a86e0931718b431586290c4e175c2e6816702c6057c0ac8e991b3236f426084b7090a355c745920f078211ac4c58a77029e0f54284528da41e11aa3c5c7bd0f154a2e37080910cea1a7a944c15b1d314a1e0c581a8a50b08c404886ef0e931ee434b46719b3236f46ab928100ca18b43158627090a2a0c51b81d9131a04340a7814d0d721af402280810cd219c41e286990e920ecc0488319014639b41ed8e929aaf047408f81211aae34bc941c04500f94a0631383f707e649fe73f920f1d1549f68eb8616a4f717542e681b70aad476e2f691daa4f318942d2470d8ca2168c325467d8cfa1c3293bc265247748ec387418f831e06442f052758bfe178c1539218a4e7498492452718bda49a4930d2610f7d491612087658cbe16ca33fd2450cfe1c3c3b2926f856616fc244526d8bde159430b526b820e049a33dc75b048e19ec3808264a4d317b4322522da45a1c3a933c26524cb1eb437ec7bd0df9498e3d6861aa4b717a492d46798f5e19e439382f2a4c319fc3d5861aa4bf08ac179525d8bf60db422b525b84a609ba92cc0c504c9495e2f186570c4549562df8264a4a717b430d525182de13aa927c67f0e451df627584150efa49363ab843ca497105c24452498bf21912923c67f248b1c8c17a52438e461c163e08704a4831d543de877aa47f05bc17a46ff8dfe0bd433c8726a47b1efc91dc7c10df548e61228264a46f127c31d47a38f4617023abc7b10ead48d631285ff0c9548ce3b587810e2d48c63a9922f8f821d92916c7c10f5548ae33c8709050548a622b87530ebf1f043af52278d8a48963d886fea44700840118520a3cf17542e391e6a4430af431d521f89d248763d787b10ef9486e2f2852ea433193c31152178bf20b441405215882a10ea909c01b00460d62908c3290779483e19483c2a41b17a415182b904d900060038001043206ac905c2330db248263dc86eea40f189432a9205857618ea901c3850c1a0e0a900c73b23ff1e5c35851fd894a0f8a205c3e9081547ee0ad91f28edf1ee43b751f9894a0f9a8fbc625179147d63dc874c8a0f141c27f863aa3e733d42428cf8a3e317a429a51ed864647b28f7c321070947b61e983bca3d712b4161863aa3d3175c2e491e7857a4796256863aa3c706340f251e1894a18ea8efc4c3091e0fd432051dd8aa2473a8edc61923b3190c8ebc7ab23ab1f043df51d38be6186a214c4270852009a8e8c24d05920ac28e7c18d0375473625991cb8836121a8e4c36d0741) (ReplayFast.packedGroup 6 0x7b47004aa982ba18b4314937526ee2aa49be53778c5a17642e6829705224af414e820d262d4dd631685d90b9a0bb498b9209257e0a5a904c2ed26ee4dd48fb46e38dc6482411853178c4a28f454d82cd149d2d8e98b928696a74e1c6c3937f03a618b43148b631afe4e24185830f053a2d4a5b1cd870c5a189431492bd16c64e3c51e8a9b059a293c14e830aa71f18b41064b639b0e18b41068b62a6fb4ddc5bb4b638c4a4df451e4b538c4e18940ab815b02fe35646ca827b16c62d3425b8b52a71b014494381a925ea36029c4d387271e4e249c6538f9afe361c2ec85cd1ab20a5c13d9377160d4e266bf805126fe360c9c38d870436074c31385d90b9a189417780a116ee21246018c2126ee4a1414b84c302ca36529c3d37f03a61894948815f1b064e1c6bf805104324e24175927904ee056429b8d7b035e02849055389a6fe074c0af8d83270e4a441768d7f04320144313815902ce35ec9b58d950142483c6c8806907e64a129c3c2390c5a4afa9bfc1d3047a22f29beca9b05ae28b29bbc62526ee0b2416b8c20a6ef18945b182cd1635493e927870ea6eb0b445834aa982aa0c3a391d26504c5074e0e989088557103c2d841d38556057c0e98d848d4b17dc25d864483a70aac0f781e915524ddc38787c10df6189c312815902c6057c0b38d7b1ab236049648d9503a64df466e898311e2258c14c84c311b24b0457842ab95520aac9bb870f0f821c8c35293751b960bcc9c85375855638ba352caa90556361c0ae8d6703de07a470081d326ee1c3c3e086fb03e207cc68d93791a9202a43528af1848e098a554c2ab03de2aa40af81e91c02074c0af81ef03d23804033815d1ace38bc6e581f103ee384c0e18ceb02c2055472a8da525820fcc1fb83ed266e393a55dce4f07ea3962554c24d04ee0aac9bb870f0f821bec0f786251b0e07a41758d811b0a0a8c17d8d8303e2098c46c42ab8c4a0aac55482d70592308431281ef0bb2483457881e90b8a175431293891b852aa615593770e1e1f0437d81ef15524dfc1668abb03d237fa55dc5c50baa4dd414e82991576098c298938ea6eb17142ea8b1b26ea4e1c1314aa985560b1c5545377a6ee0b1c15582b7049a2aa6123939302ba4dfc16685d90b9a4e549ba920d05222aa29cac62d0b8a176455d8b1b053209b29c9c1ef271707a46c042ab85564e2c9bf82cd2725199633286d8a72735f46c293918b8a1754298938f16362d640cd9374a71f0a7414c8abb033630529c6c1571af54e2e155862505ae0b2461085c50bb217543128d7d241a2bc49c4c19b0a62334a155c2c70c5a189431482ab05ae0b246108155270b09041874b618e061cb43db91d285570aac163937f059a057431685d90b9a18a45b0829116364e06120830a96c317645b08299241a2c6a5b0d37f0b8a17549c08aa916360a9c5b085ed270a4e1e0cd853116b14e1613193838e061cb43db861aa70317142ea829d0a62161c60a537f8b8a175431285310b0e334a9bbc2b3056a0944126824703a61a96352937702be33746c2937d8386360c0f88d7ca6ef07bc6c3937f1a3605746b393791a92013c07986ab0f721a8c9be80391b951a969bb8d870d4a05546d246a581364dec02681ef00ae1a0c3dd86a526fa346c9bfc1f71b954df631393791a92034408e811b003601f29bcc62726f14dee313802b005a346c6a49379816a04dc08d5377809a019c0af816302ce05646ac8d951af6026c07986ab0d621ee43cb86810d3a02441fb83f307da4d6c6c85375853a0a8c5545373849a0b5c159537187b602023dfc7c10f7e49a29b1cd810af636428f9d1f319b908e611c822b0c5a1894314936326ce0baa9b1c23926c617642e6936f82c60a4a9b5c5d50b9a18949b4c55b0b494d8e11592910c5a18a49b1936782b20c4a9b1c62505d606dc93c423983d208ac312862926c64a440ac816302be059c2d292c90b660ff49b381c1036e154499a82eb05da08e437987a90d0a4dac6b08cdb1ae6085c026936925d14dae99a804f26da085c97493691cf233e49b58e96a6db013c6728e0d1c0a4dae1cb805ea6d30fdc1f98cf326b639c29b3c6270baa17346af8de11b3a37cc2ad804f042e028490792e907e637ba9a3c3f707e64d1a699d3671a66340c08f8d069a6704940908d32a6cf34d46bd81231a114d960508d08a6c74d949b0815903d24d8c04b80a1252634229b2d36102b207a499a93638432069402885d50b9a18940b385a502be156c964836326c64ba49ac83f31c154d8e10c80510c4a169429b920b25e54d861159290a477091c91d535f80a21a7436f80910b3206c29aec1dd01224a9437253518f721b8a996d351265a344a9add3370056015a9acc6271c0e483c70253578c4e0f0499b83c526ab00ac03853538f521b729a8c1fd03e6370a9a7c6d1269b1ea4342534b8c4e33d49078cf2a693014499453479bde483c6f55345809e024496980f8a67302bc99c534381224d0634b86658cca1bbc11b523b84c648ec159533f8f821c3a99ec53b0a8239f299dc1e91c0d4ce60af8d7ea66f189c90783c11a420f5473a53358142027466f52d9a5b21a3a999c1dd26631b9496cd2d904654cbe08e810ca65b07c4686532b80820182994c02d00ad4c9e1239267a4ce1862992c0a125d14c8e6f785411ce14c863dd868ea63f)) (q (ReplayFast.packedGroup 6 0x4f04026806704421d22a02c02b005a343c9bc8d3ca7fb0134018839d00b14d1e3139346811b189c31292bd27fa02341f983fb07da0fdc94093590b4a15447388e7d1cea0f041e1933707a6169c011802b1cba386c08d839d03e604749d953fd82aa057c02693fd0e6a1ee43409405005e5034a088da4a81b501401793fd0e6a1ee434092bd02aa0134a068d9f2823026c02b540f8452383aa06d3fd0e721ea434d8155009a01540338221281a024404d9335037a3682a05c57b0b4e36f2a02d3fd0e721ea434d815502be0134a028dcb1b36019c110940aa81b01341108da32817026c0485409a57a18a42d685511c0a386c6d68e4b0442501e04e940385de08da9fed3dd27fa500c6e6c04d00aa189c6e9920f0786374418a832308aa37341bb5405a57a370aa01d3dd009a057c13b93fd256e4af431394051c0e4d641e184551c1a0c54a0152b78c4e393c90783c31c96009418a8455256e06eaa02c06727fa4f740aa804d0c4e08849608db1241e0f0c6dd8dad062a1154a01c39706ed500622a8ba4a7fb4af49ee810103a605540af806927fa15ec7008d9f04524ffe9608dc2a7fb4f7402693fd27fe14dc9788ddf0aa237429ffc6250b4a377a9fec069257a4f740aa815f0c4a4ffc2d28069257a013429b92f10aa2392c6d693fd1c094ffe72c8dbd1c1e4ff611092c0a7bb2c9c08081d302aa05840af815d009a357c6ad8d671ae64af404d93d91ac2019c11080910d2e1a6c3dc87a90d021ce49ee827727fa35bc2bd92cd1af14ff60268627241e0f0c6b58025062a0c8c0dd8d690a6e4f861c88378a7bb05740b08d7327b2057c6b38b271abe4af46b0822102aa356c04d804d00ce024434e87970e3e1a6c3d487390d2e1ee434092cd1af218fc17082ef1aca06f46b152cd809a18942d285510a6e35ac6bb839725994ca6273840c964f05540b0815f02ba01349948b271ab6359c6b9809b044a4f649f093dd01221a6c3d486dd27cb4a1c0d492f51ac14f860ae815f164e359c11281551ab6026c99485d90b9a069414b804d0c5a18a41878d6305de209c9f04b2782aa015459393e527f7026c99a8da0a7cb4ca49f293f9844a4fc29fbd28703524fd697a8d9ea7e3013496f87750dc206a4009800725312c9e9948161009a4f9411293f1164e4b7c3ba86e1250e06a49f9d2f51c154b7e02686890d664b7a9f8d3e5044a4ca40aa804d0136024c6849379040e34d46cf80a9250e4fbe94d80f2964f4f941129329009a189459387970d3a1b7c0d481af001e14dc04885a527db0fec9404b27a7ca4ca40ae815f0bb217340d282970202074c0aa93ed27ce2c9c11e93eea5a34b440d753ef8c4a2c2c0f48a2f03ae367a593d32902ba057c2ec85cd034a0a5c0aa81610c5618a431f84b71b7a169c6dd8db50a120e7c59353eda7ca4ca40ae815f0bb217340d282970c4e4fac1208b12a7cb4ca40ae815f0bb217340d2829702aa058402686270c4a4dec6d28e550136015c34086850d0e1ee43d487970d561b449f380f301ee2d3c05384bb27c94fae3138625169e0b3457f53e99b62483c6d653e78da61ac4026862701e603dc05384b327cb046c08e8174a7c70244170869d27af1e5c38f53d5809a189c0798173014e4f5a994d3d502aa057c0ae804d0c5a18943148d5b1ace026c1129329061e4f4c17793e110560b5c42653e182ba05546ad815f1ace0bbc0b08d7327b24d0a9efcd710b4e35e2994c15d2652341401581611ae64f640af8d67044a05546ad809b009a4f743a452a1a5421a5a994c15d02c235cc9ec815f1ace08940aa8d5b013601349ee80910d2e1ee43409379265234c29eec06700c635849edc2071a094f6631383f307ee35bc9078d6aa7ab05540af804d0c4e09ec9bd8da50136015c34086830f721eec34b86ab0d1e4f540458219043e384c70081e9040e07b40f78d1b004201bc9ebc11d02354f560af81551b4a026c0b08e55009a189c9ea8d49015203d422a8e4b241e393c03483f301214f560af81551b4a026c0b08e55009a189c9bc80b51a36046c031811d01220fcc1f683f726ae393a9e9ce1304f6358a9e8c0af00ce0ab413d810b275e4f3e96a86baa54b006404892a50ccd4f3634f81db0eea1baa9e5c28926fd4f266cc82ad1c1d4f1e1e18e1c8e671ea439953c58d420df439fc7210e7d081e10381e8a61b4c3404853c38d3202428fac091081a47d434b53c1813605546ce53bf815602a46bf815d1abd4ef66fe82ad1c254aae31292aaa7774e6c17b53b9a69e05ca9dbc10712bd4ed6156810aa7670134049806f00b24ec69a68690a75f02bc07953ad883612cc24453ab82aa054a9d4c2cd05e54e9e3e187118f7a1c429d2c04d013605cc07992d50da14e8e3cb86e8a74301bc9cfc6eb273b1dd434a539b8f5e1c9a9ccc8d9272f2534066889ea72b1bac00c93938eea19ca9c8c01b007e054c08d5387a43a13aa9bfc62505f60baa923c5ed0c311d9e3de87668e1f491c38747af8f621eba9bbc69f01212d4e6c3815d1acd1d563de87549553091c13241d38c4e074c9bf938716a605745548e131ace013c0aa8da50142058472a93771c0207b495e80251bce0f0c10c8e4f00d20fcc974537781421894033821726ee39642d2853725d24c641fb8de70aa2392a9bbc3fb26ed4e261e18e4ea6ef085c0339324a6eb) (ReplayFast.packedGroup 6 0x26c026817902e604749d286ab0f721a043778057005200ac0188e211c4a139c70b4e21843208da70bcd171c2e501471053a5813605e49c58167011a01346be80af01ea4e3c6ed538b90ca026c046804d14821a0434287b90f521aac36886f302f205cc9d28d83043208c40f781f127154e9608e8167015e047c09080f5271e38946948d55043208c40f79282a71f189c31284b30976259a432c86504ee059c04d808d009a4dfc6c28e3d00ca02bc6e4802f030e290434087b90cc61aac00c80f5062a114422a83831c6929060268a408d274a6404d808d009a4e3c3498d87015e4ebc9d286ab023a1ee49aa868128160162349d38f0d26026c9fc4693a71e05ac077808d02d24a6404d804d1afe379c05793af0d264e943578d0f023a047c3d48d3d0e3a4a0ca0f8de104424efe15682dca71f05ac077808d02d24a6404d804d277e35fc6f386931a1e506c08e811f1a7a4a0ca0f8de1055a4e3ca0688f6a83f07bc02682071bc636fc10d802f0462015ca0ed34d0de5506e3498d0f011a35fc94c809b009a05cc9f386d305aa0ab43cb8de10dea07a410381ef0462378a349c08d1afe019494c809b009a04840b993e70da60ab43cb8de10d2607a40f7802b00dd50361038de1055a4f9c08f8d3d047e4a0a9f3c0af00ca4dec08553bf82d6023404d804d0c5a18ac314827b1b0e4dd403280af281a04740a793bf02e60c3c36886d3040e1ea43cb8e010cd61a14357869d043e03d404884512816016400c8369062a4f9aa06c27b28194a6631282ed173e09dc175929904f64efca06d35526ea4feca05c02f1b954fee0468d87015e019404d804d0c4e016434087b90cc61aac00c80f5062a11441e18e4f06364f9e1c18e4aa7ab00a401580311a3650147235375830a062c9ba535582d603bc04681690c4e18949f38e5326aa391c1c88e4b08c64f529f3c39527ce118c7255355811a361c057806502d603bc0b4809b009a4fec07a86ab0f721a34366940b02ea139420883c507b64d5468d540b823e04846a48d1b008a50161ed807ea7f7189c312845127ab13d427153bf811a189413b82eb04f6361c057816b01de05a404d804d0c4e04749ea81750da21ea434286af277e03d422884e327ce13d472953e7872a0e6c7258e4727bb0c841c153d58c5a18ac0b5808d029e189413b82eb04f6361c05780ef02d2013431384e509c6114407a86ab0f721a049df84631c960e441ca8e471ca64f061ed8410a77f026c9d9c04d00bd4dee31386250d761ae43d487bb0d5e1b3c07a92e582ea4b5e22884e509c54a661768625173e09dc1758de705920b444864b9f8136023402688651afe4ebc35587b90d0236fc520c02f00ad03de01580f690cb02345208d7d013602340268625030e4fc496f82270eea36643708864964f026c10c93f0948301349d786b10f2e1b7c35587b90d02026c31293f100ae089c003802f1bbe21960d6868f8a6e169207bc12100dd03c62d28e2a811b189c2ec85cd02ba057c0b08155164e4f7404680f1052e4f046f38df31b3a5014a068de103d207b40f78021004a046c1e1811d1bde01a407b82ef27d6378c9f382070f2e343c349806e81ef50149e08173274a1b4c9df87971a7a1a4c9bc806f1a1d03c69ee815502c2057c0ae862d0c4e189431492bd01e2075407b83f307f60fb41fb928126b216942a88e7d1b5a392c73a8e710b4e0f0499b928f07a60c3c1088e1b1cba0bbc0f9839d1481075631586270b9a18a42eb806700c601a46cf8d131c0e4d64907928f08aa11ac2848e0909ce219207bc0f1257a02349ee815502c2057c0ae804d01ee38046cf809b0d1e024434d81d50f520014972468fa57a367c31585cd0c4a18a42eb82290436383c6fe85a50b4e15442848e0908d638142738455194a0b645cf41d582aa4af46cf809b0d1d03de0ea808d27ba057c02680f7000a4dec079822125ad03de0ea808d27ba013431380f70236029c94c41d582aa015404d9335012607546d040f782aa015407b93fb02be03dc69a92a1809a1d2269ac221042e384a07bc0f127ba04040e9815502c2057c0ae804d0c56173431286290bae03dc0ea868f0122088411181d91b4a39642d285a70aa21424729846b1c96139c22a8b9e8d1f0134950437b9a124de469a41d58202074c0aa809b013e36d4684928f281636c207bc11d0202074c026809301ee07543a440f7812603c404693dd02be013403786910d1e1ea43dd86af0d3203dc048845108aa08841118e4b1cb215441c440f1a57a02349ee815502c2057c0268e551b6e382c04d8067044203c404886970d361ee43d486cd0d5e4f541778e3d037a3892078d2bd02c2382c033862728323a1c90783c31cf2008c19183eb07f2046c7348e8d1d3204740188391251e34a42d393b303e63892046d3dd164e05540b0815f009a189c13b808d1be639546db92bd0136382c03382211bb600bc0c492c100ae1a043dc87350cc65064743920f078639e40128315064606ec00c8e690a6e03c41c8837aa83318941f883f51cf23a64a0bc5510b49505674c94118af63a1a046cb2702aa057c0268627011a4f046f38d9d268e5014a068de103d207b40f78021004a046c1e1811d1bde01a4a0887bb0d1e01bc68782071bc60bbca09c21b2509504634c86cf01220b3c0b9540d964e50149a3815f1bce))) (q (q (ReplayFast.packedGroup 6 0xfd404886970d321ee43dd868d0dca0c746b082ad0af6078a2c8c4c5011a35640328d5b0136359c026862d0c5208ac187937d273a35e42c89412898b06140c581ed1ac10bc6026800302ca059c6b3808d1ab2357c0ad8d5b01360bc411286d90f721bbc262823727a513160b2800302b6356c04d808d1ab201946af81671ace089402686e10eea1a7c04886dd0f521c7437386950c4e17542e68625063a35840c582ad05be078c2ca8d790b4a169c2ad8d71241e0fa46b7431d811a05946ac806502b6356c04d81e9040e07bc07b8d0485e30194112862727ca1b8436c86dd0eea1ee43d4869f0dde1c7404882dd055a35840f681e9004a07bc1e182311ade358c1fa83e927bd000e02685d90b9a03bc34986f505e20c74163822504f60a5c0018d3d098a024c70b815b16364fdc68486dd040e1ea46cf871d277d385e13d82c701de02340b48e17015e09ec112804d11be0ab458f81a9030a061c0f68dc2963f189c37086dd0eea1ea4359871d01f20b8425d84c1162605fc5a444c584f6000c0578065044a0b1c077808d009a4a340b48e17163e061c0d486e10dba1dd43d4869f0d661c7404880f9098a0b82946c27b044a000c057804d0c4e18940ad93f70dc21dd434486b301f211442718d9b09ea00bc6da805b073e36ea944c62707ea0fe49f44e17858e02340b48e3d1c4a0c0c589928d15e934f634986f505e20c7413d80ef0bb21734163829700060894026822b013a199469e8b1b25123a6258dc27b00060b1c316862902b60c3c5898e1716354a2603282250c4e18949448e0b055a2bfc5859299160d4a2631381ed03d200940f783c3250a0fd47434d3d809a089413d809d0cca000c032808d2716237c69e863f07f64f8a69ed289279207bc0f446658c4a169429b8665035d000e112808d1bca4e3437086d90dba1dd43dc87a90d3e1a24377871d05c218fc6cc80031b06027411b4003811a01342d38d931b2e027c1f6839f0122000c02d4b1f8c4a237c6e38dc906062c4c58f8107096e26940be8b14863b023469e8d870d26369437a937501de17642e68297063e4dfc178804d27f238bca06831d1cb24f549e9809d27394f5631285a50c4e17542e6855b241e393c2428b6f180608f40f48a4903ae380218ec08d1b0e01949ba80ef009a189c11383fb28264f4c18e81ab0dc21dd434f873d01224f540498e4f1a3612141038c030af63802a09c227009a02749a1540d811a361c0329375009a0c0c9e9809d04324e7472c83fb250a07bc0f4940b9c0207c46e5539d843218942d285370cca06aa69ec69305e21bd404681591af64e7469e8219043e36846cf93f5847e07a269ec04d0c4a368c17d8da1013a34f46de85a50a6e08dc37987a90dba06ac97993f4a74b07b46cf4d3d8b1a4a42178c693011a34f418f82f11b0e05646bd431f82b6059c6d242f181de1a4c69e937f05da1bd42ec85cd273a0a5c6d293f905e2086410f93a527a50bc69ba80af00ca0134313862505e2394c04f83ed01221a6434d87bb0f52199c35c87470dba06ac29b85a51cb21504725920f1c9e1214086811d063e0c541c2431f809a00641d9802900560f1403f8d1a85e336949fc827f04f24dd4057804d063e06ac37087750e7a4f5472783f3090a0bc29eac627241e0f0c725831508aa0fdc1bf431f8c4a14dc2d28e59063b14ec72b42f180ca013434f86730d7e0244086809d023a4f5417880190e4a0c7418f87a18f7a1e842e053f9a6ea02bc032804d0c4e18949f581a90dc21dd434f86b301f21154725920f1c9e0fcc2428091169e027c25d8e530a062d229f5c219043e384c9d2d38f1c014e7637a86930c4a056417582772716086410f8da11b3e4e3e11e81e8a71701349fb86e10eea1acc9d7537f9caa05646db4d3d8dea03bc2ec85cd058e0a5c69e5339813a4fc294cc627253206bc37087750d3e02441d785951d0e3a64907936aa533189429b858f0b4a3a62946c065044a013415681071c1607b40f48207030a07bc69481a9012600ac037939d0dc1385e13d82251c2d38860f781da9c2f056c0578065009a189c3128e211b5a385c6da84f509c6114407c86b10f2e1b7c9fb4e1782b6013404f83eb1c2d38860ad8065009a189c312920f08c636c427183af09ea36d404f8e1781221a6c3d486dd27ed37966ca815b1af534f613d862511be0b3447a46f58d2603bc04686270bb2173431285d71afe36740ac815b052e379c6f986f516f612146f7920f078637ac235802508aa07b46f082ad15fa0b445d24b7b8c4e18949f582c905a22ec237ac6931b3a056c6f9934701de05646f385d90b9a0a5c0468d7f00ca013431386f51bc207b40f4802503de0f0c6f78485162608fc6f1809d28252c4e31386251626301c16b8b6e8deb1a4c6ce815b1be603bc0ac8de7011a35fc31385cd0c4a175c15686f516f62dbc24284c11bde4a345b646f58d2636740ac8de70442056c6f993470dea378c5cfc3031bc91bd60468d7f00ca013404e928503e236fa349d2990d261bd469e8b9f04ee4dfc6f24d3d8d26059c94c86f51be64ce404d804d0baa17343128629252216946fb85b30ab6219402b93fd005200ac0168de91a1e34f41ed8321089a0d62432c6810d0a1ee43d486ab0da203d49c781788deb21949c58e170da61e5c37a8dc70136388270bc86502ce) (ReplayFast.packedGroup 6 0x6141e1871d00d23642973d2c91b02062c38e52e18c4e0fcc1fb92e0a51b1a4c31280f70b4a14dc18e8157009a189c032928d25324a9c38e83f307ee4fa2953c09d013e36842d38db4a53306140c593a4a51b019400186930c4a03dc2d28537009a189c2ea85cd0136156c1b1920f251a0614003818b03da4d641f98748a51b1c740d583ed07e61b6474187b90b4e1bbca018e1c96a70244177934080071a4c31280f70b4a14dc18e815702c60bc4001804d16a636949ba8e5500ca026c38e884d8c4e0fcc1fb8e4f241e392a349c31d02c61a4c11293ea8d270c740b18de70442086c6f0938f1bc503de18e816301ee16462c882270452379a2c8cdf9044a396207bc591063a055c0b182f1011a013431686270c5203dc6fc8d991b7a396474c928100ca024434d87a90dba1a4c70781ed004a06141e18e8b090a06a413b8b7b270a2c4a349c08d1b320194026928101221a643dd86e50d72189c156818b03b607bc6ab810b021e005400284851d16483c1e083c31cfe0f14191930f1cda34bc1c8928f254e3a4a07bc591063a058c178808d0c4e03dc6f98e551b2a1a4c70582ad109a0fd41fc928ba5ce3a1a426c6931c16062c0468d9500ca013431380910d321a6c3dd87a90dca1ce40f1857b1d0e483c1e18e79062a0c8c2a0871fa7c239a2349c08d1b2a0194026862703da00940c283c31d0e0fd438e85370a820e1473c40f78b220c740ab8163009a18b431386250c520fec07b830f0d26213403280910d361ea439c871f251636746f38def1bc618fc946528ba51618a4316816302ae0c3c3138625030a061c9ba81ed1b8e18fc6cf8e07251b0bbc2428c06a5170fec026806501221a6c3d486dd0d2e1ee437786290c5a058c0ab830f035209dc94c863f251a4a2c6d8848516f54a667008e1303d207bc119528d8c7e4a2c1778de916f54a2e03283fb0c4e189460394131bd3121470e484d8c5218b418e816302ae0c3c1fd808d0c4a35fc6c38d7b1b0618fc177884d28251a4e18e816302ae03dc1fd808d00ce1a4c6bf8d871af6360c177941281ef0fec2c8808d009a189c07b81d31afe37a49648d8126c602442bd920f07861a6c98f8d8d062a0c8c3d48d8b0e724f826f4c08d009a07b41038025030a341c031871d0a6e15041c28d8c81ef0fec2c8831d02ae058c026806501221a6c34e87a90f2e1ce436e87730d261c7c07b8d9d1b4a36c46cf863f090a07b4266802127ee114413b80fe81ef0fec2c8804d00ca024434d87a90e721a4c38f869d0f2e1dcc34b87b90d021a3418e81631bd24a3431f928b090a381c0f4820703de03dc691528d80ca38040f4820703de03dc68d528b8b220c740ab85d50b9a1334228928b1c0a155c1c4528b811a18b431586270c4a081c0a789fd024229046864de987f61644026806501221a6c3d487390d261c7c34c87bb0e8e0c740b185d50b9a0d8c2af8de91bde121418d8e178ade0ee26f4c3fb009a0194048869b0f521b742a092f71a7b189c3128e011c0e18fc2428cc08e3f013431383a50786009418a832303da380c6f08d3d26b11a4e1fd8591009a0194048869b0f521b7439c86990f761d1c37286970f721a3418e815702c6189c2ea85cd0d26483c1e083c30abe0f1418a871f06460ff49478e171bd24a2c690812126ad37a60328de91a1e00c40908070a51701342a092f29c2f01346ce8dad1b5234f62a093e08e3f189c18e816302ae0fec026806501221a643dd86e50e8e1a4c1e18315241e1a6c3d487390e3e36746da8dad072a4bba38fc2f1063a055c314862b0a12189c0b183fb009a019404886990f761b943a3869d0f2e1c7c34983c1078a483c34b87b90e9a1a343128d3d0c7e0ab416f8bc5177205bc27393570a8237c269ece531c96139c1ca84068d2701941fd8d3d1bce4dd472784850af61a4a69ec6250c7e0ab42b88bc8898b189c2628da4963715ec5d64591863a055c0b182f1011a189c04d809d0126027c6bd8da51b6e36f46d08d091b6a081c9478d9f098b36c4156857b090a2eb218ec2f1000602340268d591abe35cc03284c527b216446b08b1b1af2089c18e871d013a024c9ed8d629637000c0468d5905e235cc2c88d611abe07a49ec84c500ca013431285a50a6e1bd438e8219047a358a38ed28b0355164600182f11ae64f646af84c5011a3564032804d0c4a087c2c88d790b4a14dc0d586e10eea1a7c04886f5813a027c6b185a71ae116460018d5f043e0bc46b993d9098a02346ac8065009a189c31285911ade12142bd8cc50c7e359c0ac8d5b0136024434c87bb0dca1d1c349c1dd0b120eda2c8c4c5011a3564032804d0c4e483c1e083c31ad60f14011801f062a0c8c2a08d6900620e441bc87350e6e1ce43dc87bb0f521cbc333869b0682006404884370156026c0498d311ab6341409f80e685e3000c0b28d5f098a02346ac806502ce359c112815b1ab6026c2ec85cd052e013431385d50c4a0bc4177920916f6358c2c88d790b4a14dc2d381ab0ab635c4370920f0eea35bc34f83e901211646262808d1ab20194112809b009a164437087750d3e1a2404883af07de0fe49ad8d6e8b2308940d5831d8a7635da178c00302ca357c262808d1ab201940b38d67044a056c6ad809b0bb2173414b804d0c4e189417881ab0a6e16442d28d631af215046b5920f1ade)) (q (ReplayFast.packedGroup 6 0x47d207bc0f10006023407b8d87256a361207bc0f10c4a169c2d285370e6a395c748816302ce0e546bb80f71d2d1cd607886250b4e169429b808d00064af4964804d0c4e0e5c7148e2b23da369472981571ace02bc22a837d0e6a1cdc3dc87bb0e9a1ae4204840d078a13941e08e2f1c9e0c0c242932f030547b60788003256a05646d14e2b863e4dfa714c39701e218942d385a50a6e01343138e290962059c1788e53015e38ac1bc87350e761ee43cb874d0d62103496b80f49c57002400b93fa9c5303c40018e291caa4ad471e4e29872e03c431285a70b4a14dc0268e2b02c638a407bc0af01ed38ae3138e5309ce10343a787a90e720de418a831b271138a60b580f1000602340b489b5a56a359207bc04d136903c6001808d009a189407b8d8301e2384c0b181672522358c71285a5146602bc29b8e291c360e5c1fb89b588aa03d4900837c81e3000c95e80f71bfa02346c1862d0c5618a415680f125da38ac51985b31c52386c1cb83f707e2389470e815b251e36840a78d17024226d2078c003257a03dc6fe8221011a360c15692c9009a189c04886990f761ae4372874701e2386c9078e1d0cee28cc7158e5d8af637960ef8589076928ce31294168cef08841568015002e04441d881e281e3023400192bd259203dc6fe8221009a024434d87a90e72189c714839701e20de418a831b278d03c631285370a7203c21bfc4550c7e2e9207bc08d00064af4964804d0c4e189431480f72522169429b85510b660ff433b821b25c6055c0ad8a3301221a6c3d487391bca397474b8d7725e21154744837f062a0f0a72ec3970cd937960468003257a4b2410d804d01221a643dd86b91b1a39e47028d6b055a02bc08892e9090a07cc99b8e70946718a42d983fd00064af4046862d0c4e37946c68e791c0a39f41f982ad1ce24cdc94791ed03e6084472e839d1465379631485b300064af4046862d07ee0fc46f28e0b1d2e3a1c1568397251e34a410892cca5c719dc10d86290c4a4a4400185b30b4a154429b80f7011a4af4964862d1af6367c6dd8dad055a0e5c33683f11b624a3c1088d09259b07cc519466d809a19b233bd291000618942d285510a6e03dc04692bd2592013418f86771b3e36946dd8dad1b6e085c0b1839707ee356c0488455278919de07b831f2522000c31285a50aa214dc04692bd259201340ab81591ace1a4c72b8e4b1caa0e5c22a83f70cee0df2944c3f525111c7e02686271d0e483c1e18e79062a0c8c38f52898c4e4a241fd83f902b64a2a95bd20f1d0d4a060fa81de9a5b2134048869b0f521ce43138e4f256e483c13b8e4b08aa4d12432c003257a380404692c9009a189c01781890032077418a857b271103de31480f70b591bde9818e7f07e23a2a178ce5502ca359a07bc2f1011a000c95e92c9009a189431485a50aa216cc37b81ef10ca085c0f980f702ce3a5c6949281251e1a0474387b928324c6a07bc6f710ca07cc0f78629000616cc31285a50aa2023495e92c9009a4b349408e7d01ee34b41f8928f1d114b3637b886503e6085c31480030b6618942d2816b011a4af4964804d0d021a143dc87a90d2e1bcc048940928060fc468d92aba51e393a940c04d00be4ff402b83971cba00a49b88d2090cb000c31285a50aa20bc495e80551c16059c0b286931c023584a01941d26d91bde31480030b6618942d2855105e2023495e92c9009a18b44328211251e1bdc7058e051c0e059c1f8869325d11bde31480030b6618b495e886504224a3c31285a50aa20bc404692c9009a085c95581670dee4a041778d8d1b220fc494252ab800618942d28551011a4af4964804d1cf23a1c1f892e8a503085c31480030b6618b495e886504224a3c31285a50aa205ac04692c9009a189c18786f705de0ab4942823516de2ddc37986f1075e1ea43dd8e891ce21a14372839703b6001c02d4865800618942d2816b257a18b43148239061e1a4c37b82ef1462294416b81b714391bde00186250b4a15440268e571c960e5c11986f700be1dd4344431d85de0ab451842f182d6000c95e808d0c5a18ac31386250c520bc41f683fb07e60fdc970928126b216942a885b31ce239f494791ed266e053c1088e5d024207cc1ce898685e318a42d6808d00064af4964804d05e20c74349cd350436380218ec09125d21a5c3dc86ef2806502a178c0030c4a16942a8808d257a4b2402682f125560bb418e821726850c7600192ab05da058c95e804d00aa3584971886526d90bc6001862502c605ac95e862d0c520c4c175827705e2085c6ff42f1811a000c95e92c9009a024434b869b0f721ea434087390d5e4b349d78d8481ef4af4706821701221a5c3dc86ef280608dc72b82ed25563902001c08d009a0bc418e816302ae1a4c0018d7f1b3a379c6f9934700ca026c04886970f721bbc07b94031bc503de18e81570006367404d808d1afe0194349804d05e237cc9a380910d2e1ee43a680f70b4e37dc6f8928d89ce0e7c20640038d26189407b85a50a6e0c740ab82f1011a0134001928d1b2a36dc032809b25ee4c7c71282ef273a06140c592eea63f18942d286270baa17342d3855b1d1a483c1f48e86a5ef024434d87a90dba1c7497993f2a5df07b4705528d8d26189407b85a50a6e0c740ab808d009a189c9468d7b01364b8497381ed004a) (q (ReplayFast.packedGroup 6 0x113423f4737878a0f02336cd611a0a3574941834183123882199c04d01e90b6e0468003257a4b2416a804d01ee1cbc048869d0f2e1dcc34d87a90d5e1a643dd87470d2e1ee436683411bae0b6c7078e0706361cdc6cf8d1d0666346470584851c2d0cce34b87b90d02000c95e804d023a047c69f8dc3008a00bca02866d1c050b6e07b83411bae023400192bd25920b54026872f01221a643dd86e5055a0ccc0ed81ef05b50cce07b808d00064af496482d5009a1cbc04886970f721a04078800713820e5c02d42db85b603dc1a08dd7055a000c0788333072e27060de8e408667023400192bd25920b5402680f70e5e024434c87bb0d721a5c3dc868100b60014015802f0216366c69c8d0c85b703dc1a08dd7055a023400192bd25920b54026872f01221a6c3d487390d321eec3a386e50d72055c0ad82db066639a46b98e991d0e0c64057857b0216077c1da811d03de0f1403680831a510cce0268e290c7e39b47458d7907220c6422a837685b7056c0ab80f70682375c156808d00064af496482d5009a1cbc04886990f761ae433382db0052012402383331c5218fc7458d791bbe0c6c057818900310cce6b98d551a5202bc091810a85b7056c0ab80f70682375c156808d00064af496482d5009a1cbc04886990f761d1c37286b905b606140f19415055a2704714831b1ab10b6e0ad815701ee0d046eb82ad05b6023400192bd25920b54026872f01221a643dd86b9004e029c08883331c5212146acc63f1d150cce07b83411bae0ab40468003257a4b2416a804d0e5e024434c87bb0d720b6c01380a702160474a0287470dca39947438d29063647b216dc0f70682375c0468003257a4b2416a804d0e5e024434c87bb0e8e1b9435c83630baa175c00f83150666356415689c11cca0b6c0ad8e5c85b70ab40468003257a4b2402680910d321eec3a386e505b6059472ece5d1d0d0b6e156808d00064af4964804d01221a643dd87470dca0b1c0b482db1cba35ba16dc2ad011a000c95e92c9009a024434c87bb0e8e1b9435c80af02160474a0282db1a1236c48f6c57b03be01b41da42db81e2000c02682da9ccb0ab40788003009a3a640ad81651b7a35e416d93e7023a50124e0c2ad06c6189c2e685d7096227040ab846b1c5218fc6bc8e8b08aa12145ce4e298bae12c42e6836308d6189c3128bb1174a121422a8d6e9baf000c95e808d1aef074c9b18d9893830b1c4e0811d280a35dc09084c51b7935de6918d2f090a0ee62bd83b893830ab4316862b0c4a043c085848500263a2c0ed863f03de27049b8814e9ab317541b183410bae0ccc00f808d00064af496482d5009a03dc39780910d3a1e5c3b9869b0f521abc34b87b90d9a189c3128e0f1b02381c39b8d9f1a3a0f6c03f811d1a32382c31f8485198a16046354d19811a000c95e8d81009a346268ec003257a367c0468d81009a18b43158d13029e048439f8e0b1a3305946b093af27ce27f616481728e7f189c312863f090a27f239bc15702b6358470584550c7e1214266472f8442503a1a0c2d501ee023400192bd2592013431383c107860f4c94783c50682383c70182290e3e02421a0c315003e008c16a80f7011a000c95e92c9009a088404883410e3e39b46c58d1d0c7e0ab4015872f261e055c6d4472f89620d8c2e686250bae11aca008d688e3f1a5c3dc8681009a1c7a1a0c08d00064af496482d5009a088404886970f721a041a0815b0e3e39a21a0c08d00064af496482d5009a088404886970f721cbc346862d0c56053c39b8da91a1200c41c8834100e210dc0738d328e6f088416a808d00064af4964804d0e6e05946ca8e690e7e34a239bc221058e0b540468003257a4b2402681690e6e35a46828d590e7f00c49874737811a000c95e92c905aa013411080910d2e1ee434080f105b6362c38fc0310cdb0e4402c42db855a4f9c09081bd1a310b5607b836300064af4046804d07f20fdc1f586f71b32383c3388e991d264a3c72c815b02ca34bc1568dbd1af204849f340f781e2000c95e808d0b8a189c2ea85a701ee0fdc1f883eb1d1a38246c98e911d06059c1cb83c31ca60c8c156852f1cca2e0c2958dd681ef03c431285a70b4a14dc001808d257a4b24026862701ee0b547068e9104420e5404887370d3610243d483c50e720f041bc831b1d110b5607b80f10c4a169c2d28537011a000c95e92c9009a189c1cb87370cda1c7c16a837d06f2115418a831b078635bc0ab8db085ab4b2431386250e721cec3d487970d361ac404882211b3e36047048157081235841e280af08aa0f0407c8e0705b60b542428bb08e3f013400192bd011a4b2431285a50a6e03dc1cb873701e2169c39f815b1c161c7c746473f8cda013400192bd011a4b2431285a50a6e03dc1cb873701e2169c6cf8db50e3f0884206809109ca1a8439f871e8cdb013400192bd011a4b2431285a50a6e03dc1cb87370c4e35dc336840d09ca1c7c39c873b0f521e5c34d86b1012208846c08e0b02ca138c6b08451015e03d238fc04d0c4e18941be837908a20c6c271871e8cdb0e5c07b80f10c4a169c2d28537011a000c95e92c90cd935de0268003257a023496486250b4a14dc07b83970e6e03c42d393290cdb3824110866c8e6f189c3a787510f521c8439c86a106f2024418a831b04420f0c703473589ce) (ReplayFast.packedGroup 6 0x3962397d2bd1c023814519872e85e301b438f816502ce03dc0468003257a4b24026862701221a643dd86b90dca04149078a331a320bc40858013015e078c9658d7885e31c7c0368d190d361ea435786970f721b340b384b10c4e189408482ad05e2369268cc69b0f521abc34b87b90d9a059c00192bd1c0234646cf41059ad6381472580af276901b638f8165020e01b4047805f020a0e9e9448dbc820b000c95e80f70cda023c0828107023a0234964804d023e04841d383ef07ea4cdc6b78d4f1a4639c49418dd303de00bc0c481db0dce1ea433586af00320ccc18a8d2188a20e0a1d3c121011e041408386b11aae34bc1f483af074e07bc7498b9103be377c95c86e7136b1ea4335466da6b20fd4707405f81ee03c40468003257a4b240268a330b4e39f47028e75073e0d0437387a900bd01b638f816502ce000c95e89b500da0c7e3978e2080db1c7c0b38165136a041c08e80f7011a000c95e92c9009a189c04886970d321a6c3dc87bb0f521a0436686b90dca1d1c3578d2d0682483c3368dbd063e36c433b857b076a077c1e2806d03de020c684466d820a041c08e816502ce03dc0468003257a4b2402686270c4a047c090866d06664ebc228827709c613940bc8d210ae2023400192bd259201340f19209000e4d5402c4d2184ee39643588577241119b63368d30868304746d6811f02423534690928306823742696c08d00064af49648d9f27fe35824dac0f7011a000c95e92c9146636b46b58e051c9608849608dd08e3f03dc078808d00064af4964804d0c4a040c68e871f02d22704338822301221a5c34d87b90f521b3435789b51a5a35cc6b48db69a5b26d400192bd01ee040c046871f02d22704338822301e234749648627090a34b49078db10cd235ba696c0f7011a000c95e92c91b5a19a46b549b5811a000c95e92c901e203dc68e804d02061c7c0b489c10ce2088c04886990f761b94313811d020e34b44da8e789a5b041c08e808d00064af496480f101ee347402681030e3e05a44e086710446024434d87a90d5e1ce434c87bb0dca189c2428d2d241e36c46b7811f0242353c691928303de34fa696c485020a041c31586250c5236b46b58e710666048499b84b309820ff42848bb8938303c4001808d02d24ad407b8a331c69017e342805e8e3f000c07880f71a3a4af4081808d25920134313816305aa0ab411080910e3e1a5c34c87b90f761d3435c86e505b6042c002801303c6270473c8e99241e50424e0c08d00064af4964804d01221a7c3ba87990d2e1ee434080f701e217142ea8625090a1ac431f89c100b614c42d08563178134763138d1d27da39e4a0c92b69a3b28cc2d38e7907da39d238fc11d00064af407b810302c60b5411082ad011a4b24026862701221a5c34c87b90f761d3437282db0e3e39e474c89b59b6e483c08f81211d0e3554694857b250607bc0ef471f85aa0ab424286b10c7e189448646b18c4e49fa16dc0f701e2000c51985a71cf236b473e928d1ce90b563138e4b1caa483c2428e4e82074d642428e0a81ef023400192bd2592013407b82d5020636646c08d1d04460242081c2db01ee000c95e8627136a040c3588bad0e3e059c7008e591a5a21962bd8e4e8e3f189c4da81030d622eb43128bb11b9a03dc1b1808d0baa17340b486710b1e15545d546b1936a040c6e682db009a21943588167063e4f9c6b346b1936a373416a80f7011a000c95e92c9009a05a4338871f0122088c35880af1ac11c7e43289b50e3d21964da8dcd05aa03dc082886502ce1ac46c549b59b9a0b6c07b836300064af431385cd0bae05ac0ac815b1c56380472c8d2d1ace11ac22a8e4f0af6121464f41038206373416d82d501ee023400192bd2592013470b89b5012239741b186270b9a18942eb846b02d2370c33849b59b9a0b6c078808d00064af496486990f761ae408680af136a359a70bc1031b9a0b6c16a80f7011a000c95e92c9009a042470b80910d6239760b38e219c02088c72c46b180064af4046804d0c4e05a433882231ac2382c22a84850666381c35883c30f2e0c54191873b06ee0e447014e1785b6189c31286970d361ee43d486cd0d5e1c7c2588167063e0bc617892e506651c7e34d87a90d5e1a5c3dc86cd1b9a03c4001808d009a18940b492b51b461c7c6b4c17325664eba38fcdcd0c4e35cc2428d6f07861c7c1918d689b9b0b6c16a80f7011a000c95e92c9009a03bc0b182f11c02396411180910d321eec3a38d2d25d6393a696c08d00064af496482d5009a0b6c07b8e591c02088c048862707861c7c1918e4682070b6c07b8363011a000c95e92c9009a189c2e685d7020e040c6e6816b02ae05640ad8e2b1ace11ac7008e5908aa088c64f857b1a593736432816701ee2194338816306c6000c95e86270b9a18942eb846b1b16370e1118d611c16115464f85971941362e432816301e2000c95a82d5011a4af4964804d01221a6c3d486af1aca0ccc22a8e3c90cb047416d82d501ee023400192bd259201347008e591b4a088c08f81210122352468d869925061eec6e581ef0cce1b944324d598c56189c03e8083003e011c1e183e09a7f023400192bd2592076c0ef81891bbe376c2bd8dcc85b703dc16d86290b5534e604886970f721a0402d4d1d81ee02343138dd707861c7c1918d8a9a1b))))) (q (q (q (ReplayFast.packedGroup 6 0x17c04e809f01e20b540368e93020a2e7425d8503174d04160468003257a4b2407b806d02ae056416d805f013a027c07882d5020a1aec3d486af1af202bc026845101e90d0603681590006017c04e809f01e20b5416d82ad1cb2024c99b8e4f0af6346c72980f70c4e140c621841107b6391c1ce8e5685b7000c02f809d013e03c416a80f700da056c0ac92bd0c4e18947008e051c16383c31f82db188e0e0c1908e03073a383216dc00300be027404f80f105aa4af4707806d02b238040ad8e0b0c7e055c6b080af01ee02240268451099a1dc43d486af01e90b565198e1b0b4e39d207bc0f100da056c001805f013a024c04f80f70e3e056416a933705b63a1c31f8d231d064af408182ad0c4a140c5c4841107b639841ce8e8885b703c4036815b0006017c04e8093013e03dc38f92bd0206056416a82ad090a15ec02f809f02b63a340498d290a062e1420883db1cd20e7474b40f794660d0473a40f180da056c0ac815700be027c0498003257a189c2e686250bae0d8c23580f701e20b6c1d382ad175a2e745d883a90af618fc1d5837f1ae50ea674c84551af10e9e2eb85cd06c611ac3138e551ace39647298d1b08aa4a3c4328c9e85b7175c2e6836308d6189c3128e011ac2382c70784550c7e3282078c0f70bae01b40ad85cd02ae0d8c235815900be027c0498003257a0b6c1d383a9055a0dfc07883aa86ff0ecc1bf8d29251e3a321bfc62506fd0ece697928f1d250eae7458e870c7e38a2078c003257a017c049809f00da056c16d815907520ab40ab83a7015e03dc043808d25920c6c2428e990af603c46ed43a99caa394c68d848525550e9e39b8d05251e35c216dce0b1a263824242928f1c0d03de2eb806d02b617340ab836308d6056402f809f013a000c95e86270dea03dc16d83a90b4e4ef41d38e248753189c7298e8d055a0e9e22a8b9c85b7000c95e805f013a027c07b806d02b6056404983411ca60ab416d43418b4e345c712928f1bd10b6e036815700be1bd42eb815b0b9a0d8c235809f1d1a3a4422a8397170103de6fe85a71c1101b602f809d0136000c6d0806d256a368a036c05f0136024c684809f1b6a4a3c6d88003257a367c0368dbd0af6189c6d280f7055a0c645d68da907560f6c5c840f780be026c0498d09013e36d49478db100064af46cf806d1b7a15ec043808d2592369426282ad1b6e05946ad80af1b3603c6026802f03124e540f1406d80be026c953405f8006023431380f700be36349078a331bad017e07b80f1011a000c95e92c9009a01b402f815702b2056c3978d1d01221a643dd86b90dca1d1c16d8a330c4e0b6c9078341020a0ecc0578111055a393c2bd83b9076e005c2c481dc820b35e40828e588683189c3128e0126b2382c707863f0ade331216dcd6b1c0a392c082c0af055a044202fc06d01ee023400192bd25920134313862505b6059c0b2872f00be0d04082920f074e0ea435c87bb0d3202446a68abb055a2ec45d68d3f0b2a36f21d4c10d021e02bc1568d66874f000c07b81670e5e023495e92c9009a19b468c80908683017c16d816502ce01b407b808d00064af4964804d0c4e18941d3834107de483c6a68abb015e0ab45d88bad0222165435d8dbd0d621ea409083e9075219ac6978e9317164ae46ef43ef9cfe36b437b83ef02424cda1a0c11d074e017c00180f705b6059c397816500da023495e92c9009a189c04886970d321ee43dd86810d721b943a386a10682483c1d980af02220ab46d28e4f26aa0ee400480588767359c6b7867707710d0672582ad06810e9e02f800301ee0b6c0b3872f02ca4af43368d2c80bf000c07b82db02ce1cbc95e8a331c0a041472582ad00bd0b6e00192bd074e0b6c07b872f0ce2088c07892b51bfd0e9e16d800301e203dc68e806d011a4af4964804d01220e9c95a81630ce2023400192bd2592013404886990f761d1c036862707661dcc90789c1002a02bc1dc8d6e93831dcc1d98627241e023400192bd25920134048869b0f521abc34c87bb0e8e01b46b2833308a227041dc8e3893830c541c1477381ee38d21d9c003257a37fa1d3c6990f761d1c37286b92592189c1d3810f021a00541d982ad1c96396490783b91c9d0ece34e87970ee61a643dd87471c024d646cf8e0b1c1e0ecc31f83c50992139427384111c110e9e313811d074e1a844e08e4b1b4a483c08f81211c9e352468d857b008a0edc1e2807e9383189c31282ad06822ec45d6920f0c7e5042350cdbd1cb2355c15681ef0222004c0ed43a78c4e18947008e0b1c1e18fc4b342db800603c407b8d1d011a4af4964804d05b627043a881630e421cbc178c6a1012101b607b80f1011a000c95e92c9009a189c036815902b60b5439781031a3a024434c87bb0d721b943a382f1074e483c38f82ad1a9e3a1c31f857123ed353e1568d318af619dc6f247379ae612146b7471f9d32121435843a7837a38d2178c08d00064af496480f700da0564397804d01e2056c68e80910d2e1ee43a686271466169c73e8e791cea0e7c24284090e6e39c2036c0f70006189c38f816702ca01b439782f11a6204149078a3315760ab46a68d3f074d35366bc83f51add34fe02693e6820b05940b380f7011a000c95e92c9009a36b46b58105015e4dea698d2bd1c0a28cc336472f8e5e08841118e4b1466) (ReplayFast.packedGroup 6 0xedc2e6810305b617542ab86f588c60e22350c05127a1157e09089a2876f17642e683b7052e040c16d83630baa05a42af81ed004a155c1c2455f8abe0ab46ab86a08abf383c6f08d6104f635321dbc10305b60d8c0ab816507524c1c030801d007e07b4313855f055a1bd455d8b1b13720edc6de46f5890a1c7c6db8d290af604844de46a18c4e2c1c57f857b0e3d157e7078d131b3e1cfc70543a9800618b43158cff23e633e466f8b1b19ca081c0a7873f19ad040e16d80650c4a169c2d28537020637bc7448051044a0ea46b780af04f6157c0c593ef0361157e9c78e06876709ec057822500a2189c31282ad03162bfc58581b10982359c37043a99d060d8c0ab81651b6234fc743874701221a5c3dc874d26520e64730832108d20e0a081d38f0bb217341d482970c4a169429b85a700ca346c081815b0abe1a8415683b31abe37c46ce804f015e0fa405180910d321eec35c810b023a08f46ac43b382b6000c1d9827b1aca336a1d9c18b00a218942d285370b4e18ac31383b3160e2bfc0d883e1075e1b8402387750d3e02440308d3c8d43056c0328e091b3e37846b083e901461646028827b0ee5157e316862b07c6053c2c882ad07661a8413d8df11b3a157c68746a19ab635c42af8d048b2338246cf8de11a2635841e4812104f626a2081c5d90b9a0ea414b85a705b60d8c001816902061644589929323e516462d3817b047e3562081c62b0e6e0f8c08182ad0766355413d8b9e8207189c7048de11a26040c1e4827b165d0ea69c781650b4e055c16d836300ca346c1d48591055a0ee437a8df303161a8237ac1570c5a18a42428b1303860c32350c05102ca055c31285a50a6e169c98f8db71a923a322c8c6290c56142431386251c12367c0818e0b09ce2d2465c82d7174d157e09083c9136d0ee6314862b0a12000c31391f319f233dc66f84e7174d0ece3138b0715fe0eb457c43a982ca169c314862b02ae14242ec85cd01fa0a3c0e1800323e633e467282ad13810b6e16d83a78006310a16dc5cd26d617542af85d90c4a0e9c6f78e8b264634749b58e8b264617342ea855f0c5a18ac313862502ae0594743863f05b6330415681071c0e282c103814e874f4dac2c885cd0baa157c37b92f900ca18b431585d9173a0a5c1d3815b07520ecc0e8820703d207b40a781ef030a0ee43508deb1abe367437a8dbf063602bc0908035012a00644da806e8d4309ec6b58d5b1a0a150404a871c87730ee498e933d0773189c5828b4b020e26ba1d9c5cd0baa157c35083b31bd637846fb82ad0af60ee21d4c5cd0baa157c316862b0c4e37e46bc8e7f04f63a7429e8b0516964f240838207029e26ba1d3c5d90b9a2e7414b936b074e31ac1d481e8973b17349b5862d0bb218a40ab8165173a070c147830d1a622c4a68ec2971ade09ec5828b5f055a0b3470393f516310ece13d83b3055a3582350cd1d055a1a825cfcb9f162531ae69a8e0a87530ea46aa8c6a875317342ea855f0c4e0ea46fc8deb1be637dc242853916950ea62eb85cd08d6189c6978b4b16824cf41d48e7e9a5f121474c933d1a5d2e762e685d50abe000c313862519c633fc67991f3173a33e2635c23b162526d64da86908e6f18ac1f186270c4a1cdc6b88d0507922e2c63582d7165d35a698680729acf1dd435980f89acb070c6b24d579aaa2aec5898b1b0606390a6aac4850e6e09ec6f94c43988633aa1d9c27b1ad635e469683b29a9f061c0d44d4d8c4e189470581030c7e2d3a68ece0f0baa1734702855f1a3a34be2b78b5c9887070c7174bab8bb2173414b80030c4e338c66d8ceb23e6310a1dbc1211a5d0e9e1568625074e15ec5e4863f076d0e9e2e685d50abe39fc74c84850c4e0ab458d83a717553526051871c9a7f3a0c0518db09a7b000c66f80a319ed34d670785d50b9a38142af8d1d1a79346e68d8221043e379a68dcd1b1c0134c62428e3c8d531e5c3544d2d9a5a35e2349cd350d2637f2696c57b1ac1347670785411bc1346e1128de09a334aa43404ca185de2dba589cb7b1625327e1778b1298870ab413d8afe976307a47004b9d8c7e15046604b1b8c4e1894156863f17612aee3138e791c163a6490782ad16363a1a4e0c6270c4a2ec45d384bb1739219600380568ee74b440484771843e4a1a39fc1210e7d1d1e31383ed07d24a2a397c04d01221a5c3dc868100b6001c38e46f59bc2081c68743a7874e37e2358c09125a603d2350c57b160d168635c86e50e8e168233bc3fd0b6519c61778b768cdb103c2d943ef80ca0fba2d0c2ad0442019469844cd84f64fc202fc4cd00be3812266c36307e2017c70344c5843608946f143ef815e09ec9a243b98a722f0a1dbcdf31d3217542e68e790abe0ece2a08bc28757078c009810a874f14f474e437f8ce239621a0c02b00e50c76048869f0eea1e642d042db9d1617542e686250abe4c8c5e242d5a69a1b9a11cc6290b650416691821101ef07cc18e40f183e208e2046c1ed004a01b631383c280bf17542e68625257a4da2001c08d00be0274049809f0006360c6838d93251e169c6eb400380be027c049809d0006189c036815902b603c499b80f705aa0b6c0828e551d0e3a641568b1a820b0b6c07b805f0126027c078933700da0564313862506822eb45d881050c7e2192082c62501ee189c1a08bb10006)) (q (ReplayFast.packedGroup 6 0x4f4c0c3929d074d0ee60ae8d5b1ac6357405082ef250a07bc0f881e91ac10ea6034810103a60574001862d0bb217343148ceb19ce336c0aa821b009e0c3c99a8cdf07520bbc0f492bd03de0a5c94283af193d0ede95e8053108e35ac5198d2c875301a40ae800319ce4cd466d8cdf009e0bbc1d48cd90152058467c83f301221a5c34d87b90f521b34357817901e603d413b84b316250ea60018ce519ce18b49bc8cd7042207cc2bb9316874f02a407941038006040c0de81bf19d10c6e01c80188207017c0aa810282d3000c67441038006310c02f815d0bb2173414b810300c20104316862b0c4e4e42082c04f00a2357a081c10103a6057400186270c4a338c67a8cdf19b60144112806904f603dc67f83f50af633940f4820703de338466b8095006a35a41d68161169e18fc67c40f780d2014400185a719ee34f41f480910d361ea436e80f7036206140c581ed19c903de312868e80bf000c07b805f19ba07046c2405f81ee000c081805f01ee4af4316810502d20c6c0e0820d1c72056c15686271c2238f42428a3703e2372218dc169055a041402f80f7257a0c6c0018ce70c5a189c670820d074d0c6e00191fa82d303dc95e800319ca07046ff410581ee06fc00181bd19d1017e02f80f70006040e67581c11c5d017e314862d02060c3c07b92bd0006017c67a8db12526041202fc103252203dc08186290c5a0c3c0b492bd0d264b24519805f055a0c6c030431f8142025468b431b8c56189c020803f260a010c69983e5137226f41d689b680bf37f46cf805f1c0a02840298b5282d34af4001862719ca339c66f86f7055a05a41778a3316ee2dbc11c8cf3075a2da467e83db16ce0e3c677410381ee000c1db80f700060ea408180f7037e4af418f80030b8a175467f8ce507ea15ec15685a10f761e4c18d8cf30b3a33f429b91ef19de14bc670852b17790c6e1fa80030b3a14e467e410381ee000c1db80f70c4a040c2d285371466169c95e92c90c4e0c6c7038e831a7e39c4744822100a60fac1c980910d2e1a6c3dc87a90e9a1ce420692d706f90c6e07b86250b4a14dc51985a7257a4b240df800319ca34f467b8cf319fa08841f4805306360e4c97f410381ee000c08183b7837e33aa081c0f70006040c1d4c1bf19e9040e07b8103037e0ea2081c0f7257a169c0df800319ca0ab41dc40f78a66056c07b8d9100d2040c9488d871afe360c6ca92e1000633742628d7d0abe025c1db455f830e1c7a299c0f71afe01446c880690206361c2628d830c5a18a41878d7b014214cc6cc83f516a514ce0508d8705de35fc02881d30a660ebc64f82770cc914ce03480a100a22d4a07bc10301ee393c2af815b0a651c7e02886250d1e1c72299ce55090a000c67585c50baa19c472385330766372c709862d0c4e380410681f1150214ac72b4671808601822afc0f702064a447098da50142379c10c80510c4a372c0c385a50a6e06ac36c87b90dde08cc0f781f117610ece0f6801d00c10e9e0f88a3681ef040c07b929085b701440d541db8c5a08540f44169800633fc6728cdf0af60ab433840f7820603dc0f68169030a007426285d90b9a18940ab85a5052e14dc030815b02ae000c67191f319f2336c0288b7b035602bc13d8b1e82d303dc0f68185020605a40ed8dee82d3040c07b81e903da00940f785d50b9a18942d281690ab6118c1c141698c5218b4187801d098a01940b483a700c2000c67c83f305b50e9e01285d50b9a3894242855b162603f41c142db8006338c66f933500a20bbc94240f7820617642e686250b4a14dc07b8def1c0e0b6c0ab815b052e35bc1d98e8685b7381c0c581db80a238746d882ef01424e7207bc6250b4a040c2ec85cd01ee055c0ad829703b60b6c9498baa85b7056c0ab8537098a37847058d6100a21214057827b16f62c7c0d741db8206076c16d871e83b718b410885d90b9a0a5c3138dfd1bc2382c6b0848504f64cb451340f7820618b42ec85cd0c520c3c1d38165052e03dc0ed82ad2526000c6718ce719be336c177827b15e9076e0b2873e81ef18a43168103061e17642e686250b4a0e9c0b28297162614dc26280650c5608440a7873f055a157c0ed8d9d01ee343a0edc05125e6062c02886e10dba1dd43d4869f0dce078c0ed83af03e64d94048455f8bb2173414b8de31b424f4c2af8d168e7f13146fe8de11b3e358402882ef014209ec33246f78c5a08440018ce50dee339a39bc0a507da0242082ce071c3a18b408242db855a040c26280650c5a189c10882db03e6025c51b880d147a12141d78df30122062c9e6471f855a189c0ad80030c5a339c7128485041a371c51b81f72526345a37bc00319be03dc66b469d8d3a02421d3c6290c5a040c18783a7252618b43158211029e1bdc156871f0e6e12146db80f71a511cde3138b6f146e0bbc0f98d088e3f189c6d08d171c4a048424289b88def189c6fe8d131b3e382c09082ef090a271a1d3c0030c4e33946738cdf23e60ab465042db8c5a08443138d171a5212149968a368207040c6c382db271e35da16dcd7f044a01446c880690c4a169c2d28d930a6e0fa41d3820703da341c0c282da874f36442d38d9307d218942d285371afe000c66e83a701320ede9498d06874f089402892e68207040c1d342db81321c72081c103000633d40e18e388207) (q (ReplayFast.packedGroup 6 0xdee10d8ee10d3e3aba11bc065043643d4778908b1efe0ab404e8121005607cc1bd405b829606ac02d905d1dfa43dc88c8065055a0134112818b03c61b9437587bb0eea1a6435f8157212a026c04882371fe202cc07f816522920fdc2349140846f0194055811f0215016e0a581ab046e416c87a8ef700ca01440ab908f05de1a147f580b3008a0bbc10d80ff00b600bc8644685813a047c9dc934880b702742348465224e44b41fb8091250a1a5c0f787b901021a0402d8395072244ac1ed9124846f052c0d5868f0d72014411b8ed320a215ec7e480b301fe059483c809d00ce086c5a983f708d241c22bdc09d043615ec9a4423783160144033821b055a078c37287bb0d321bc434286bb016603fc0b286d9013a024411b82ef21760fdc23490b0846f086c11b46d982ca086c7708f2f014202441fb84691e491a1610d806703160ab40f186e70f521b74342866b00a202ac18d811f1dc2027401692f30032016c29b831506ce1b361c290b08d77086c033818b055a078c37287bb0de23af4a038fd48d73019c10d8ef120b2422c04e82ad05de1ae47f280b301fe059488786bb0d7b1eec37285328d77013434c809107ee11a488546b9823e0eac0b946b7813a4d22347c1570355052e0d5814b20ba43dc88c822503164a4c7c98157212a02541dbc1210d2607dc868414b8356086c1db868f20b601940ab908f01420bbc9498f8702421adc0304149829618e40a446b780521abe86481fd25b91a3e10d80670316055c949868f1ed641440f986ab83ba1b943dd86f104691a7e04b81f302421a4a34dc0a701660c6c34ac6950242047c7a846959ee2048c7ea468f8316199410d8067055a078c37287bb0de21b9c3d486d7046a3dc404b869302461a3c0208fd48d27019c15681e30dd61dd434a831b000a01ba11ac21b04691a3e08e8f7102463f5405980e504be421401a819e8ce7427408f8ffa846b028411a466583e607c47bd431b80ce0ab418d810a876f43d482c815721160bbc05082ad04360eda1d5c0670da61b3c3cb87bb0dd21ae41d543b780ce430c0c481f10dc6078a1bdd3a103bd06ae0d5837b220644d489183b720c9168610c9332876f4a4c7d0821900ca062c0f981dd0dca1eec37885a086f70dec82e90f7223240d403282ad044a062c0f186e70f521abc18f437b84364a4c1db837b20663e1c13d85c5a192025c028818703fa482c0d4437b8436019c0c5837b204a3d8415681e30dca1eec37881f30b43025c119437b84f6062c033805104360dec7b581f316c50dee13d818b00ce014410d82ad06f50ede10d90f520b240c47bf8067055a02bc0f981df0dd61dd435f810b02464cac7f2437f80a2353c864431f80a209ec9d7423585de08d20d5c1ab220644d483291231e2202740c5806504324ccc16fc1f121b106ae0d590f721ea3bc482c90310436019c156804d013a02bc1bf8111021612041db908b05de0c7c88785a10dce1b943d487bb0d5e1b3c38d833302f20b7c22884e50c7a138a2d0c09d009a019c10d81e3000e015c2bdc6850f521bcca01431f815e019c18f9280876f0474033821b0a660edc2afc15b221d0ede37287bb0e361a641db453380ce078c262c18921850c7e37386e50f521eec3578699063e03d21bfc09d009a0ab4033821b0d761af43d487970d0a1ba41bf440d809a015a1dcc09d009a0ab410d93af0d561ee4340804d00ce4b7c3ba86eb06ff21940f141ab80a208941bf827b204a40d4763903300ca0274156818b03c61b9c37287a90f761a1436e86990de206ac29b83b9208e056ca0190288773027404883f7208247bc81f803100b60e74824437f844a0dfc769905d267240921bfc22500a201941bf8225223240cc99c8ef6876f0274026821b01221cdc261910d05be0bb41d8c50303050dc618a83710753114429b838b22810dfe156818b06f7078c37387a90dba4a1a18fc4bf01210c6e0f18311a7461af2184c6310c720c2a103c3110c660c220edd0fb020709ec81c40f780be057c02f80f70c4a090417540f780be17342ec936f038609dc07b805f02ce000c31391f312c503de081805f02ce056403480f7040e07a40f781c30006337466f91f319c2335c057803502420254037810d0d1a04163dc86b681ef017c0ac81c30006338c672821f0af603dc67f410380be4f2c00181c319b5017e0828e390206055402f4103820a38bc02f8103020a01a408085d90b9a057414881d30c5218b41858b13075e076c95e869306361a4c7088da3009e028417792c525090c6e034815d1ab6358c1dc82ef076d076e02f810303b5041602f815500be040c082800319ea07046f78dd3030e393c262815d1ade013c13d81a90db21ee437785d90b9a0a5c70e810103a618b4314830f1b6202841778af50462075c0f7933a820b0ea40e0815502ba0414034862503b6379c6d28e131cae372c10c80a1030e058472a884d0e3a14dc29d85a506fd076e314862d061e057408285d90b9a0a5c1d480690202074c2628b13075e0ec41d683b903b636846ce8d9b04f64a649fb86e10eea1a7c3398091012e0dec054831a83b713140ae810503b64de420680a105de0244942869703de1ee498486cd023a05ca0edc31f03b614cc177932d250914ce68b8dc71bfa07dc01a8d688a5f00649c986e0881b04146f18d431b8e) (ReplayFast.packedGroup 6 0x16c949879121ee417488c8efd02b242541d48371228d213613186fd0e4a0bca1b8c09b00ca21944268065015e0dc2432c21f03160144014803122760f6c04081ef03ba1dd437393150a6e4d349e191ef27660dac8a04371843e062c028840d0d024b0c957872d0cc603d41b893108753026c1d4884d82c640d21d4c0af00ca0ea4018913b109a1a049d9839f2295213610f805125864abc39680f526220fac22885370f4645021d4c21f03160144206868125864abc396866301ea4c441f5831507511e46949805b0f2243d482d8ef70432019404e8163206602bc8648051030e290401786810d06199c96192af062a03d416d845106e614dc1c59126908f051c1ee807e8f230c9c0ef81f50f21203619083588f8300941ad47bd8c6616ca3ddc45501f11e4605087908f530fb43d447b9808a018225cc4b9096a1ec607a93cf02191ea60b38f2e8f4f404c1f6816720290a2613b82890f263b1a3d2c1631d8d1aa606986a900311e8e190838a8f3f14dc1c58fac83bf0c9c0ef809d03ea1e42188c10b0622078a20cc0d10832034a3ccc5e90bc60aa220ccaf10832199633786fa83bf0c9c0ef8799012e3abc3388fa70316085c3328f7b03ba00f437386d7034214ac7db41df83be4a4c770479da2e214f48b1479b8b3e3cca3ccc18b0f2f19943c747938dc64a6c370479183161e3e10b82dc8eb71d6c2e0478980de1a449a6840c8e370c841ae42d5831200bc0ee82d508190c9e0ef83268dcb00d40c4806f273e0772193d08b01420c9a1dcc4bf01e90c9e10b83b921850c9619383250bc11ade20692970dc1171638286fa8af7085c1dcc1f103120b7699881dc83bf056402d41778dae1b9a02dc05b03be05dc82e9119226a062c11082ad04ee0b7216fc76b09d10a5604b803503fa1e220bbc05b03be0a540bb82df1f0d0dfe28c802685bf09dc16f42e1a5b201ba16fc2190b890a560ef818b043205dc02d8277052a3dac0f981dd0dce4d4c37142958316086414a81e303ba0ab40f98fa082ef077c02d827707724a4c0ef805b05be416c8918ef700ca15ec84782ef0dca3fac13b8b2720660114891809d043201440b2912d06fe0bbc36f8a77255e1b4c9eb93770dde0b8411a84bd03de4a7c0bb457b843202740ab827727e240ca16fc1df04324a4c02d827703161adc2bd86e30db64c5416f81dc8af7062c033821900a209dc37186db0dbe29dc98a86d327ae078c0ee82ad03de3b4c828809d0af60bbc5938fc905c240949bb9283023a05dc25e816520f11ade0c5821904ee1c6c78886e30db629dc98a868903ba07bc96386b720011c6e13b81570316086437186db14ee4c540f182ad1da6409404e92de8d7b02ac18d43b9a26a417488c8221055a062c16ec1e3052b1b9c9a981a8851b0a342e9829483bf416488190f521ee0ab411082dd1efe07cc04b933103bd0b7682c910321ea088415690f700b609dc9498ef10772422c17782dd0d7a1c6a1dcd0590772055c818469384421a4a3c4c06325b91e1e0318d688e3b014438e478580a24e723c0c22726bd0c6e110831a8eff0fb499441d5896207523bbc21b28050fbe11283ee8683018c1a04775843e4c623b9c00323e50176026805c80b3013402c410b80ca042a0d4c051035101ce031807283c3019c0f041dd80ce0772086c06502190446032811086f3014c1bc406f80c601ba1dac06907690dde029837686fb014c1be410f80ca043a0d6c051035906c602881b0835f01440d740f9809e03e207ac04f01e901c6031807083c7019c0f141df80ce077a3b8c7b10f451d863d887608e831ec43a047098f621c22361c7bd0d8519ae3d4866a8daf1ea436b46a78f521a9a396c7b92635198e3dc86628e571cb439547198e5a1c62381c72d0e051b2e39686ca8ed71e043bf47638f021daa3adc7810ec51d463c0875a8e8b1e043a246c98f021b223a3c79d0f1d1d0e3ce87848e431e743a1466f8f8219ba2c5c7210b151cfe390879a8e731c843c447378e421dda398c7210ea11c7e3ba87988e1b1dd43c346d38f2e1b4a333c7bb0ccd1bde3dd87308dab1eec36a45c18f4e1702375c7a50b8119be3cf85c08b171e442c540198cde0062335c66b0031199e33380188cc7198c00c40578136013402b46e5809a0274016811f00ad1b8e02887708dc302bc079c04f01e51b7602394048db3189438646bb8bc64862298c5e50a6109c62f4827084e717a4139464b8c4a192a324c6250c911936312864c8927189c24944958c4e125224bc627092d124631384908a6b179429a444f8bce113a137c5e904dd09d62f4827484db17a413646238bc6188a24cc627093103de1d280f68d73000c9a546af86520e0a355c00319ed1a7e0018cf48d33000c6794697800633ba347c00319cd1a160018ce48b43000c67143b7800633821bdc00319bd08de0018cda8357000c66e414b800633aa048c00319f9016e0d5805b2206055c8529123226a0b7c83280a1031601942d0405b8356052c02d809120ba3bf487b91191f2608940c5809302ae0edc84a40918436055c04890591ed6416c828806303e6062c35540918436019411b80911dee3e1c847809d00560bbc09086ae80af4ee402b409180a2019410d82ad03161a6c0f180ff0dca05943dd86990de20dec04e8091013a1a140f982328d0b3ed41fb84691f59)))) (q (q (ReplayFast.packedGroup 6 0x42ea041c64703de01f40418047078a14d40d14647862242f20d1c0ab0316068c068819b1409068e08f81a3215514569418147028a047431d8daf1ada3a1425cc175015e12e21a3d0170f4e14ec2d3901885ab290420693b3005200c401682d521be3f848778321073e43ac22683db06b10b56872839721dd0886081822103c20b547b5821f03160abc0ee81f720a90b56832851520a2087c0c582d5068e1a0434392af26a21b4c37189fd03c50d1e520905485ab087c0c5811d20aa0b5452081ef0d06020c03e86d50dee0f1402280471f9241ac83d81a3805e14ac1ce81a3019a0d1a28ad065043e133420cc15720490ffe304865309aa19321b7cf7b02424212110c05b03c2040c1b7821f0316019c0288221055e078c1568fa10056103434086830d0e4abc39693210da64c440ab90a5024201c40ba83ff2322169c8ca853b23250abe10f806700a21b9c98a934d26a64f0c20693b3262200c4015836b0a6e3e9c8f78fac8443016c0f0810306de1a4c10f822102ae4294077822b06224004022807d023a106486c821f0316290434092af26a21b8c98881e30bfa0abc141924305e5106602b802f21b10c4610f818b00ce0144055802d023e103418886810d060abc957866313161b8c98885150bfa191c20c4693843e062c0338051055a078c3739315269a4d4c9e18a41081a4ecc988803106d614dc86f91ef21c90dbe10f818b06de40ec15681e30dce4d34520902c86df087c9f8827b015e436410f93f104f6062c0338051005e290434092c3255e1cb433180f526220c54228836f0b5314dc1c59186844307bc16a90d88207078402d8103044207ea16ec3fb07da41f42d39076844316a43d2821f04423abc0ac8ee102420b747764221843e019c0ac8ee10442059c79789c10cd108860ac8ee1043e062c0338051023a088408f81ef1d7a3bb40ee8045262a01fc9e187a91e5a0f6c78e803d02ee14a479845a98d2616a234ad2c325451a4e0ac821f03861a4c090909c8d270b7486b45a982b2058c4da81c3043e019c028879f0b5240a40b390470d264c049bb869d26a61c7c36986e302e605d413b82ed09ce0bac8b6863d0b4e167c825469382ce1a4a2d4c1c3043e019c84e816722de19a41fd83ed0b5245ca349d04707f60fb482585a98b4e45b2081c05b020607ee0fd8ed2898b01441d386b314ee1b8a0fdc1c320c1040e0f0818b00b6040c1d584c50b523c440fd86928b53087c16e81c321ad1316035821f0316047409086951dc2429402082ad03c61b9c96a86d7063e40a434d80e5210a097c01a81f7033d0eae10f810f8316268c4d4821f03160ab40f186e726a6055c0e181db0dc5040e0f0821f0316019c0288103098a16a47888ee1055a1a841d581e31d8e05d4374931525764f0c08784b502ca3cba2d4c05b252626d2262c10303c2131478886a110c9131608181e1098a3e8435085a8898b040c0f0805b0386131409f831ba2a6062c18d80ab1ff5040e02d81e1043e062c033805102063c4415681e30dce4c5496a93c3063e3b1c0b28f2f13830fb41fd8f2d1373169c7994103820626d60e18f9a8207047410f818b00ce014498481ef03ba4c549e181031353070c8a941038316087c08e930903de07743739353007e01fc08183db043e070c86b917122ba14ac01e81768207040c0b281c322de0fb48b641038dc6070c08149a39e220ab40f186e725aa0c7c432c1571d8d13160f0821f0316016c2628fa10dcb0ab40f186e725aa0c7c2d4c1571ec1131610f818b261207bc0ee86e725aa055c0e19153063e40e2110c11d261201f47708045023e3af20f0d05921ea1b9477881e11efe0884262809300561034341932103f601ba2afc5a90c751326049802b081913160908159211508863728ef103c23dfc04990f520b2440c264905921ea1b9477881e11efe024c015805b081a048484591030442024c02680650d021cb4262910d0b4e444c1fd855e898b0fb42af41e180b61b94778905921ea1314845809b03c213248818865005e430a432c09b081a1a0434392c3020a1b4c0ba8163206202bc199810d0966059c887464783f20b52299c4a90c7513262648681081a0014003831a89930ab4110810526a226a400981e283c3026c08e811f1fca430c0228189005e01f403f840d03de082c34082d525864d443b7808f0442088c0f091032226041c11d816702c6443c81886e1256237bc6f6863d0c8e132431d84e707ba4432262c9a321ea4164299813f1fca02ac262831b10c926a6156810a93470474299d05921ea1b94299886582b2440a299cef1218600bc11082ad0a661b9c9a6840d00ba027c8869111073a1b7488446e58dca43ea0bbc18903ba05dc0d0479f823a1e7a00cc1750da600623cfc23d26111dd618b83768dcb070c02d46cf843e1dd498881ef14ee01f4344802900b91a9e0ba807106e34c843674327864a0d72170c6a70d21077e9a7817480b7016c1b881df223205647c990f7043e417484a8121012a434416ec1f70dc9077e1b8832703be0b84050905b031608647b581f305b91e5e0b190328f23091c158437583160144206868125864abc396866306664c4418a845106ea1e7a170c0a10f223e1c09082e1006a4322170c219219207f41704791831602843cb41df80b6077c1d4c159211d0c9e19390f486e3) (ReplayFast.packedGroup 6 0x131632f8a7e8973197c31d4419875609921dcc0df089d0dfe28d837e875716e430d43a9887a10ec062833502a60f9c0b583fd09e10dd6212849086e7179431d4371881e16aa1b7c11509250d9e304815f0c990d1e9cd82f4863f0384139431b819a04aa188d33f0d810c2e12382b6860f08ec185430380ca018c180c16f02510b5638987af0c350ab620b848c8513014439e92fd14ee4c0400782da84ff127c24b42798e861baa130c04700fd082e1e083c3064647e20fdc4a702a5078e68c805883c3078477080931ee1078604d80951d5d076e01f807e80df01bc1b8817480af0bbc02b419f8856126c267849082834bec359410f828218ea085c10b07da0fdc8d8410ba37e0fac8d94103895618ea079c32d06561782041c2c104d9016e25283e08007078404180870006016c77b809b211e416c8648159030e448c04281572065021613d831f253606a202dc05b0206000e04181e100b6042c001809b013e024c0428d8f20a241dc7b580f31f920114963813f108e082c283810f030503ce0ac9065083209ec26240d1a53603ca042c0830216024c04d808703c202147b880d103161b92068c1591f410216041810b013e026c04281e100b603440cf8159217201144238daf0006058c8149085015e00bc0fd8260833f034402280830216027c04d800303c2062c043805b03b642946d790b9055a211c0f186e725aa1b5c18f90290166067c0fdc1450abd067e022807d01ca42140f7825f005e067a0edc18b258e04fc0f7820b03ba1b9c96a93530dc609dc0ab81fb04f2076c8a942798606060c3cc850683f7464418f904481a3020c08581e101a2027c04d8085010e05647ea90b9005a02ac85e8261023a058c81481fb0d021a8c02e80d3073a0e5c21b90ab2162011c1ed880c83f7062c02892c3255e198c07a9311062a11441b9853703f5098685e827904c2058c8144279873a1b7485542618316014402e86cf0d0214dc961866301ea0c54228837303f70e2c8584173864a0d62068c0830216026c0f0818b010a021c02880d1214a3f5415680ab005a078c373934d26a619ac18a805d26220d9c29b86cc81a3020c08581e101a2016a087c307060218ea068c157010e027c087808501a202ac0168173207643640c58085010e01448c981fb003e011c8bf839d00ba1a0496192af0cc603d4988831708a216a20fdce4d000607ec0a181410abd07ee043807d00fe07bc1ed81770a5645fa0b9c18b00a20ab40f186e7269a4b549a9866b00ba0c7c988831506ce14dc1c2904081a340040688fbe821f062c8c882ad03c61b9c96a831f02ae4112085c05b03f6020c0f0805b0216098408782791e0e058c76381591dc2028c79680af05f6021c14482eb02ce18f4797817325aa4d4c07a931108a2115429b83891e4909e60b1808702b2070c84e80a322da070c022884704fe059c0c5903922de02bc3c9827705d60b5437381dd03de4c240a2865104f10b5696a935301ea4c4422884550a6e0e248b1427f85f20bfc13cce391c6e18ea087c10f04c30984757809502b23b82130c1c302b23e6c04a909c821f043c75e8f07010a056477080a31e5a02ac0c5805105f6058c7638eed098a00e413b82eb02ce18f4797817325aa19ac07a831508a211541c18f2482e7022404387950b4e1e6a087c1590386058c0428089010e4274051916d21ae40e401f818b015e1e4c7fd82770072043c373879503ba07bc9848081095a053417c82eb0c7a169c2cf9172821f062c02893530cd64c4418a8537070a1e72085c0830216043c0b9932b1d5e02547704173821e042c0f08083010e016c3dc8ee101463cb40c58f11055a078c373935326223cc429d89b8821f016c0f08083010e043a085c1e100b6042c18d81e10316016c08581c31e221af475e410b82160eac339410b8216070c75e811f1dc1042e0ab81c31e223b1c068c27b0f25020e0f0808302e60b5482d80d102163e1c015840d0d064c84130806f0b1201c2130c1210751042e7f58163206602bc0328051008a43240c3802f14821adc34086830d0e09fc13c92c3020a198c36a86d301ea1074085810d02ce0564896908f096605d2085c11d00fa07bc0cf81a104ca144433240d1805a1034341898b20b602ac864831101a209843cb802d081a1a1c3698681020a4b0c05582c701ea042c08682b10e2e05643b1908f239a05d2188c11f07510b5604181e102e6016c89182d520b50b760c38a41252a06a216ac225099a40cc0328051219244bc0c38a410d024abc39682db0a7644c40b2912d07da169c89542af8b9e188a110c25304d905ce041805b1dee040e0e1911e8107078402d81030442020c82a821f00ce014452086810e5a0b740b390788107020c0b941a387da1cb20b9c16302b2062c10f82af03ba068c033805102e61a04343872d0da6059c842836f205a12e487641a3843e019c01781f71ec202bc1ba4173948210340158f7a8107056410f805100ce0b54340872d03164d440ee81ef0d0e1b4c95780030dc609dc041909d02e60c447fd417382c6011403e811d02e60bb417581670ca21452041c2d50d024abc3718277043e4c440c5935103ba07bc34386d30d061bdc36a898b00a2019c39681052586000c17d816305d6059c3288515068e00b40d1811d023e020c84241a38156043418890290772)) (q (ReplayFast.packedGroup 6 0xcc4191921a832b06542984e8583da00941e14e83a47a190a73fc61b1cf31eb437e87551c3939d6391861c8dff1bfc91c4e718c021552736c1c3042939a606688a29ccb10bc2f04e61885e03ec3c94e5d819a223272cc9fd05ed395e2bf8c089ca7170c31d49a98bc626a2727c36d0a853936289858f0af9392e19e92149c8708ec10a4d879b0e474a6f6c23f1bd90b562f682d49c7b033444c4e398e22474271bc0cd1b3f367c2204e2b82de049a714c57f17e938962ff864c9c430b5c9b993a70c85387692a843c87eb15fc55c43b587ea0ed24e0c5f9138101be04a806e9b6f02546db4009813e0022042c225010937f61fe8dfc9b4b00d46d24d7f872e35fa67cc5e719f1123e20d848e8eff028c3bf41d581de07523bbc0a10eed35ae2568d6a95ff027457f4d9185a24922372c2a30dc90e9e02783a68683024c1a04d8180ca01a46c88067011a360270dc6270236008c1e18e1782be017a703c6551c0d181e32886069c27193c91a4e11906a383e03280670615383623193dc9c1318046744e0785ca1d2a702c1f10469380e164816f1f9d380626d80ec9bff194c3264cd58bf617c42fb8cd49bfb0e5435a49d9958630b406689d88f1300ac3c44df9830e08940d44df7884a124a6f9c5e1064a37c628f80269bdf17b493e86409bdb197c2d8478981261e221a1c03d073214ac1a14deb894e0b0c3494de9808e01f26f3c065015e4a926f2c01f0705378e28685611b051b5e25681528d231a4436b81a09bc3140c6efc5e70bc611fa6edc4a9089d375e2e485c308d5374e20b843a8f3b105c3ce4dd1a4c219026dbc0331b6d373605086b09b970e448d64dc98136077e01681de9b8f17442ef82969b87115407a46b58d6a0e6c1ce91ba9b7f0e7472d4dbd8136077a280c4fb0a0136de09286a685c300cc04a82e09b6b486c6d8c5db089d157630b855d074536be23f847d1b5b12a4211844e8a03140431d4d7f872635fa0efc1df081936a6340840c9b4b07f403947378cba142235ad1a1073e4692263c4c70e6e1ad26c2cd85201d368e0c381a89b43075c8e84d9f8eba1c0c1344d9d9d723fe41ca8ffc9b37177c2e9846a9b33062c38e4cb9997249b26cac21f26211efe3df92469b271b543784d8f83fa4ba2078c0f10d0903de07b869e9b1b4e0c5544d8b83be29026c3c7ad0dfa48e26c2cebb073e40426c1c6170cde1eaa6bfc38f1e3d34c628b85308e8b17a4698455d8e8a1ed2266c225099915662ae85cf0ab135f690f861c9af70e448af42e1824a0b826bccd79209e048c7b74d79824a047c7b44d778ca218ea6b9c65106e535c621184a90f2935be2f686409adb197c9104d6b80f60f9a6b4c2cd24d1359e16582b09acb32e430e4d639ac63ad474f81211d65358e6b18ea302463b2a6b1c125023e3a82170c07105c2034a6afccdb1e09357628683769ab7144c1bb4cdb872a0e6c8ad429f8c0a0a7c66d4d59872a0e4c79c4d5794821a040d3872c909b09144264d55858e0a5a6a7c1b1253603e26a6c60124ad352632282df85be1f1a6a1c2d1249234fe1798d3d8e561f224dcc2c3137134d637e82649a6708ac0e44d31858247923adc4a10c751aee2ff86ba86ef17ec3ad925c80131a1c39d839506ee002402c4d2f8bb6177c0cb4d2d830e089c16d4d2986460ef23a5c60b0c951b9e33586e703b90ed61da859d0e3e1d2a68ec0af01f1346e2168d17866217823d8c0af023e1ec2687c3470c39342619883be9a0f05f46774d0591aa226c67fc0cd1291181e2d186070c9133f62f7861699f3108c67bc6110bc133d6330920499e716dc2dc8bb099df129c2844b9d8c160b945ce4ceb88561244423846a99d30a9c66d4ce78a2e486a12bc25701b609ca672c2d105e9338e16386d98c0e1b62670c1fd1f01337e301862299bb031421e4cdb8cb6188a2e0c5c10ea210ea66cc4ad07c5335e7e68fc502423d2265cc7ad0dfa2aa2650d38304c92d865b08aa8993f0b5c8ed4c6b8f5a1bf45784c43882e10f25d8c43d175709945cfc7030eb92e7632a864c8cfb17cc33e4b7ba4561f1233ec2830c3619f43db4b778856125a5b1c7710f890c4e15d831296a718243264b2f808e0202593c5b50b76115a0c9c193032a178258fc0af0d612c6e1df83c31627127c0764b0b80d20fcc3964aff812e028475147bf8f7e1eaa1e4c3c9078e3d3239fc34723a5078e0f183768ddb1cfc3764af98aa206ea57ac6590c752aee05480af1e7929fe39282f48d63013c3584a338c1e1782137c253058209ba513c46d06b1282e27b849293fb489439349c185ae49ca4dcc4ad00f6054a4dac76b0f8d0c4e11d83129353196c31d49a3894618ea076c42b092503a6076801b01d1219619a843a901b178c406484786520e121b0c07b04290d5e1ab801f06c1203632b863a8f73011c1eb832306b11ea62e785308f4f12dc27547a58f5a494a247c4c1091d1e7e20a879d8eaa10ea3cdc425089d1e5e16682b48f2b0d3c22747938c2211aa375c61105211ba632f82410b591b9615c82748dc7091416882828d9f176c29846cd84a609c235ec34f24351a86389922515511a6e25884928d27197431d46738eae1c4a186c1810619199628c921a8cc71dec2744647a43a186a2d4c51b004d167e31985aa8a2b12dc245451180ca01a41568417249a1da2283c5bf056d) (q (ReplayFast.packedGroup 6 0x183c2ad520986aa482290ec41124394a3602480ea96cb2d946114cd582b205223c4c7891e0132be66a8caea51707b41094e83859a3a0c5785289899e03b2527ca4f0b02290a943c3c100bd4a160f882f2a5070d34213844e972316242c18b90946b28f42c08a34a50307c43c851158b12160c5f24e658c1a3992862c63302a5338688a8ce1218949fe31985ac94370b441668a1aa4fb0b3415940f18d1e017c07883b6a323045c8c84cf7885633da899d1331f2e07f486a5273829e054c93180b502be012402f8323004d499605480f482170fcc08540f183d203c2931c02502be4986036805ea4bf1c443d0848305650a4e07e82928dc717e4371525988aa2c7a5b2cbcb05922d9292ac2cd05e949361df84968b8b345c2e286e2a47b10442d9520598a2160461451b3a366481291ac2cd15ed48ce8de8d59238d035e29885dd0a32146c13980d7004d4826160834d2411487e12c921ea457011c9b8522189ae1cda90fc25b004d48762d285aea4333b2422a8f2a958f17b45634dd18bda3742904c0e104ad48165bc82d71639480620184f0851f4dbc14751fb82b2057c0a642dd813e0b7212bc25704e609540134195832a07b28fbc113029147d620d84c124b91a4e2538692a3e70b341688afca3db0b3415851e58592243289ad13512ba13044aa51d992ce46fe259895a96d72dac16b8b0ea3670b441668b08a35b03f43c94c0f980a12dc60751a58e121f1257ac4a715e902e605b80b90bc14686123824516014656886880d09420ef28c8c433092532be2f78caea30f10c41df517f8c1a155a22cc5f708b143ee87d8616a2e70a8c262516f85a20bca8aec33f22b9458e69e8642952312c4548515d867a30a26f8c60d0bc2355628e8df098b3147c62c44598ebe475420d84c108b219140778d54a2a70d24227514b8cbe4e028a4c58318293346549858319a1451e0b386069533161c2bf8a98a0bb17cc82e46d780ee1b5a82ad05519a545062db8488a277364491e8d16a26b12dc25d8952a2630cf46e949fd93fa0992896c32f078510d60128434a2570a9435d4ac7a3b2186a05ec0bd01fd28465088583158d449606e8272a2470b1c712511f808e054288cc4a11019443e2fa8c38a21b12b44064c59836a156a354c4b10c99108620f84210d512cce59985890b0228b2599cb331443160c5104ad1a43e186a539cad10b1216045394ad198b2160c52f4a1394262b42884c08102a143b600e802506b12a3602181c88f3b1e745464a338bca145c5194a8da1da16042c18a6294cb29945464a85950a330a881c2450be60a0287dc5ed0be617bc5af4663a75a12cc33150f792b20eb449b50f587860f9253ac0d314ea05d263fc323077d2a6e2f68ca094df2a6c2c0858314dd2a6e54d8589190131d663a8c7ea1df183c0db85170aad43b6541858918cd434620985bf21a134fe69f8642a1bf13046b74a658b06160453250d98706156a86bce9905a234fa868d259089d3fc63278ff09dfb3bf41344ca99952161c53e50c992ea430e2c388bca17716342d64a8d98de162454650b98b0e293a855c51b2435429616886a4a12b100c274508f8a3614c2845c60d0bc142162dc8e74a0fb05bc672507b8482071a33cc6790c3116c62c6822b0b6141e690f9246909b0b44426502584564092835c58518cd419619e843aa0c3163c2fa8640a0bb09143d09262950b160c54250598b022b32632c58118c91bfe0b786fea0ab160c54a50518b1a16ba825c4551ea92eae5d58440a08f12ec320504586da159430d87b30e86150a814c57f2051410612285fd0cdd393e289858f1c9d40fe5fa8a458b0629122d4c5350a620d4c2d4503ba07640fc2c38c92a07f160c81dca710afe29ca4c3c9870b06277281ccd1703fe0bca81ad25f0b5940ce7ec838f1fa540c628b8ceaa05b066c391c72323a540a62c18a4a95d7195c7fd4a19881e142250aca151432161c575502582d60bda7fdc6050542188a50ac57f0b0628527f8c5ff0c913fae2c1858114bd3f961fe8fe18b1a16c24c4c58113113f560cd8d17848a098a197c32f1a2d31d62c0858314d9284e2c1858114252a460b5873694d708ac33b4a6794ce2a442c3858514d52a46548858918e93f3e2c489de98ff2a642c48c7e94cf16042bf858314cd2b4650c858915a13f361fd92e89f9308ac1064fc58ac233f27dfc0cd1cff33cc73f4fa7847a083237fc2d10dfd3dee7bd8cd09f4316042bf8c76954f15fc5534331866214827cdc1db04293e4e74383be9f0f09146504acf959e16045754f81a4aa10fa7bfc23d0b651df625d877c9ef7161463f4be18b022f827b0cf6115d616145684f6986520efa7b0c5810afe2b3a663c57f198d1c8e122872286230c6c1888e0e8a2303342884f338c4a18242f04f1f82de25a2788c23b00c20722721c2bb1c853c1e06c80269dfb499430e4ef782de227a1dcc4a906a20ee2778c29d051926a615d89a89ddb0b2439f4e258c9e3892765c2d10e7d074e08381d28cc71d9c3314eb582020c2a759c023003e03aa1d4c07b05860ea430e4aed8afe2bb257ac5e315e93a8e9dd861a9d4315fc65f4e9d847a085274cc5f905a2190a74bc5f30c313a4e062810102a10ea625687ad0f6a1d543b583a89b07144c2f78d829d230b34923922d0f213a3691982ac9d172aa493292469d0f) (ReplayFast.packedGroup 6 0x474c5ad4b15962a0b5c5b849d197ee27440668abc94db1614536537797fa25429bac01d00fe083a9b8c8b1110a0334452436f89420dba9b7c65126650f3e2bf889a87930f2480443c7878e404c1e58f52878f0f3c1e38f508af702842bd435f808e17942f3832306bd1c6e023871a89ff13fc2085299a532238291ac3971af12ff673488dc96030b341688b00974b226c2c2889097370b4491a4b3f967e2e6c1648bf8968f2e945a382c917f9443e2fb910ea48349046214b05859a2c12791c395071a3c8a9b6cf35072e46e29b5c16f24d548b68e9922d23a13f7630a847e9f8f11b49514ee99f8e3642754c1f703e63f72753c23d0b5935e6015856d22261ce639c868a93fb091c4fe46b5872e1ad2090cd7902413a967538ee91d4a07c47544ee983e607dc774452b9e8214ac7a65369889a0d72779c23d041d3b9e99f92e29d4f3a9c77381fd1de54d96012802304b94d8e0db823d03924a4c1d9c3b3041d36c6254834f1b621af213fc43104fd4d7e3138baca6b701fc1095359857e08328b1c2cd22c649529abc2cd25ce49529a5ccfb26963a3a1a0d3b10681373e1ca8dcea6ab230c47280cd11114d462f185e708f54d3e31785b2a6970e5473d5349830e4d1e10c82da9a33346402e435f87ae0d7a38dc5e50bce1c6a8ecc8cf112a03344a15135a26a47644b853438c1e0a5a9a0c38508d50a8e151914a860f0a9c1834e399c721c927e4c2c923a20bcc0e88fc88207179c1618102a67b118c357533b818a359213fc27f2673058424847c1803a1f0299bc9690afe25b2999c60909c21932998c2a9038d0bbe02682ee9d8b092413240f18c5a083407842ef809e014c762429585de086c14a52d18bce189c9684e139fe2059c7094d6f896e35ba53ac0a914e948a601f8080a38b4984191805ea09b485420a92289ecf0b5c12682b096eb2dd48268f66a36f07f404b920aa2831bcc1194c1d8956113a110c2990441016e207805a96eb04947b341af844a06ba58ccc1d16ea0b5c58c511381260162888c29d036e071a320c4b723aa48bc8a08640a2170b9c3264fc79a7a33927b6cf6d222246d42a091c49edb3db4885853922253db629e853b236d04867a78fd302423f1a7b3cf6d023e3d9a826c12320991a4601a81fd0d223692997c0af01e94cb605c80e4a04340741ca90109f873f0c810845520214ca61e98c7ea647064c0f2531b844a1cb200dc01b26354c7e12682b2a63b019c0328f64a637008c1ad5319804a008c12e8324a62f055c0a65311808203aa144c0ff0036018200bc3290715004614483790022005c38e4fcd842e3f32987c4bb261b244c0b78894a60f24844b8816f114519ae15d823b0419107696a866b083a4992982c49b09a2124a981c49d1c010abe1578530a5ff181414d9256a5f714741c0855aa5f3038413752e1849a4b848e94d098bb6342424b4b6396c6191288cc62722314bb63ae87550e561dec976427984f2150a6f6c58d1bd9448e298851722113e8615d823f0cbe0c3a7bdc4b122460bd22e2c5f90b8934e62a0853b22d12dee2fc8b7b24911be67d08f7a821f050c0874409809a34e2052c0a50466102439886f886870f1c1a152f781560432973d2e70e4937de24e8df6a5e71aa427552f1858e1aa2977c6510c991ba62c686e89537091c54d52ed85ee29ae53584f0a5d70b2497152e78e224b8a972c0cd24714b8e12382b2a5c348b415952df82024dca96ec65f047e16ca96cd38724d94b5e0668440a5a7091c33752d1893a18ea967c45500094b3612682c905014b2e32f823f0b594b2694785dd052d4a260c981ec8a5f061c2978df8821712c40855173857245ca892c2c1224935ce3128d729b4b025c6d2519189364a226c5c4a12321355e0288d568cd3013c96741e380ca19a2004c09b1b150016004839523fe0ccc00a800503c52c7e0328b1ea58f103c1df4e599cb22aa2962c23d039d4aae329849b25554ae6024921301cd4ade28e8382a28f451c36c52b5819a2aa2959c2bf0c750d660248358a44f489c5544347868e1862958c6530c4a18ea956c6530c4a268a955c4d10a1127f64fe9254a55316942d54d0d808e01240a441158bca045416091f10a6217542ee86931a1a09ca910c2c300f63a7208ac11525524aac1a79220a557197420785ab19ce1692910c115095a4aa4207847b02fa4882954c115254e12b4847847f069e4aaa953c3530a69045608a82c3032a3e9a951c60f036e436290ec519069a486a8fbc5350a6214641ac41159a6204548fb865d221216b42c68c7514de2b1c9518a4ea3ef045490e511586aa14d2884c5a50dd1045669881e9254e045428d81b304b2065a08ac535022a113429a9109165e04541aa834d004e05f48fb4a4fa22a293a884d2a703d204541a683552552442406c921f255a009a884c35509564422956c51b0366065a955d21b0bb61464783844ea5531694208859ea21302049d59108a54f090408a85350a620d5428d81bb05524a9603081ca822b045429a52a3859a28d65c88a348f3b4ab4341454f8a9e17820fdc2bd030207ea08ac47f165e4a8c25392130d9e4a343ce811502663e4c24b479d866a1e7208ac11502914a8e32e84a70bca18ec94fc5d50a614a76306847aa5330b3446f479d94de31d492987ad0f3a29ca94ad3ab02a14a4632f923ca51f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3600280071ea60e7c7ab4005800e3d4c00683e91ea20fb47aa8005267a3d3a006c0f51d3e00147a780071ea6004c79f800f1e96059c7aa84e7011e004400680871e8601847a0801f0086061c1c18f4d0e3a3d5c0d781a0801f001c7a9808f002203d474f80051e9e022c79d8469001d022e0438f43000e3d4c047800d044a1642006c0071ea6023c0028f4f010e3d0c034806501163d4479e832902ba057c79d8f4b1a42003207ac0131e7e001c7a9808f02223d549d9868b0e621dfa009c0071ea6023c00880871e86004c0aa81591d3e3cf47a58065044a1cba047c09f014603d2008c5370022023c74f41af800a3d3c19480871e8608947a5815f02ce2c6a0d0c0071ea63d441e38319080e1d3c39983431e81023e0028f4f00bb0e1400f8060802314dc0028f4f00ba0e1442383211ea23d34034801080bb021c7a18225034e3d2c1188de4802300c42044005800e3d4c0028f3b02ae3cfc051815d1e7a01940438f4300a2058c7a5822502ca3d540088e9f072a1cd2008c0871e8601440038f53000a3cec0ab8f3f01460fac0ae8f3d00ca058c7a5822526024d4c97e801100c209dc02182891e9a11441c68774800b001c7a983eb010e3d0c02e8f3f0146001422a8f5502ce05847a58f3d1576089413d80650cd1004604380111e8500160038f5300ba3cfc05183eb010e3d0c02881a11e96057c79e8065035e001498092fd26fa0df2002c0871e8608647a380071ea6017479f83eb0146001404741af810e4dec7a141a1800e3d4c02e8f3f07d6028c0438f43044a4dec006405d800e3d4c1f580871e86004c0aa815b02b23a7c79e8f551e96027c22a83ee800f01747a38007011f4d6474f405d800e3a7c7ab805d0ce214ac29a892a80bb001c74f86711eae14ac0438f431e82061c0038e9f062e3cfc05082191eae3d346a7803d071e3d147a78061003a007c1c2853705b61b6c36a81a103de0792008cdf91e81001e7ab80871e86004404d8f3f02ae05540ac8f3b1e7a3d2c13d86b7010a1acc8ff800714ee1a1c02e8537035d004604780871e8606c47a7853d072e00441128f4b1b5208c694b93b2836306c47a88069010e3d0c0888f55011e0e2c7ac873b010e3d0c0288681161608642d38f4683630ca40438f431a06340442386af240614dc0d88f4d00620e7402c8681255e36547a2920f08564a220d8c3d31ed1023e04481111eaa0fdc1f98f4f1ea20ca4047839d1e9a0f4c9638410811f02240888f5507ee3d3c047868107e63d441948059005200c47a686af07a6289c2084111810e3d0c0b281671e7613347a5408fa55e023c0438f43022214dc6ca82db25ea3d12088d2c30112021c7a181b11e9604447aa8165099a3cea0d8c16302be059c79d8abb1eaa0ccc1f98451002e3d42088c3f3108e3d42082c3d30821021e2b580870142027407acf3f062e3a7a043cf4903823a7c7a086e10d1219d407a8f4b010e3cec0ab8f3f1c0a08d47a281ef23c5021e7a481c101ea3d2c10d8e9f0dc21a2433a87bb1eaa4d3402681b11e82364c08292c3010e1cf47ac8f3f02aa044455d82311b8607c47a791dd1e8903d66c992c30362058c0af8da91e762aec7a7808701ea3d641bc8af88223055c0aa81590d6e3cec79e8abb1e960b3c16480f500ca044425f93009b53058c0af81671e762aec6e18f549b271a046d486e18ad6027439d405d80ba0e741cb8f4d23de3d3a0d8cf41036215aa35bc15702aa1b820d8c1b11d3e00bc13b809d081a1a049618de51e920a2c79d86b71b2537960b1815f0dc31b8479d47bb82ce056c3dd472d8946113a043c72d02b2021c79f4da983623a7a396c1b10e5a01946c9cf3d02aa1eee39e8f3e8e5b3a7c7a5873d1e7e1cb40178f408e5b056c7aa83fb0452013c3a4809d0ad71cb47a340878362059c7aa83fb02be3cf40328e9f013615ac0438f568dc31b8479e473d9d3e026c7a5872d1e8e1ddc379934d0e7729047a0472d837a3d222b5d2590e5a3d3a043ce9f010e088c1148f451e9606340b1815f02ce3cec79e8abb1eaa3d04017840d0d6e1a04344827725861c340dd83331b8614dc2288f4f27ba3d34295839d0ad51cb60328b1f2542114401893dd1e990e2e02682270a761c7439680071b510de61c5855106f10e2e228802507160de68258f4e862f004c0d8c1c11e91004e7a1801303623d3a009c01302ae3cea009cf431eae14f43388f4d071e0c5c0ad8f5507ee0de439e8a770e7647fc009827b02b23d2a009c1ad00261eea6a7c18b043e3d347a0852b007a07c494c8d93034106c60ac8f4b02ae08940aa8f3b1e7a09ec0d886b314ee368c7a041b19a3a1144007cde500c10036027827b001a4c049a29353002606c2006c00d001e353a9c0c1b12536347239ac3ed0e694dfe10d872ca6fb0e4c7ab537b8a7a3d5a825c16720954d660e18f48a68314f416d529983e208ca376c22303ba1bb42ce4d9980ce366266bc6a125c52f162c38b758b0a22ba58bcb1726e12d7e2119340963308f49ac4b178b0e3412582cb7519ad28c650d8a310b0e28fa528cb19178a0b245af4a3f96b630641648bc09463161c517ca2f162e0b5c5b94a2f85a20b345814a1d96320b44582446788ce117c2f04a1b9436287451882d714a1286e50d8a2f059228fa8f2c8f523ca248247ad29911e92d968d98b6496e3) (ReplayFast.packedGroup 6 0x2df69138126963b0b5c2fc93730e321f243218b0f8b1a1eea584c2bf058618c415d827d099e08f425882bb0c6611fc2d98dc307fa2c24274877923aa3d4c60c857f18412c2672b8c0c956b0aec31882c3057e274458e82470c7203b40809277263d269655a89a51f7e2c3a55ac5f30c3636343d687ab19aa1c448ea82d726e61a6c924427d8c72325c47b827d118a2a7648689fd11be240c37f888a84fb0bac23882a904fa2a7457d8b0914ef27f473f427d918a03a412289fd1f7a3fd413e82d1156a2f2a4fec88b019a23f24dbc2c9049a29dc6c8463188de18e431983670c7210ac31889fd136e10ac11e8ddb0c660f4c2d94aad83820a5a4fecf8b057e03144fe857f125e23644c089091306159c74549fd91aa25dc4bc8a9b120926de2378f8b0e7610ac16182bf057618e45d9846d0306320c22780c513fa24e44db930718562b542b390af0a5a3bf24dbc18324a61eb437e89b71552232a4dbcaad136e2df45b48b8d04d205bc2b3852d215d320e7c5863915a60f5c191835b00863bcc1028c71a57a0722569c42b0c6127f656989e117262f9c63889fd19053e2e26e8639192e14c42e79030970708640c391b700211cee2158639078a2e0c39d921d077e18c24b6cef712d91cee5c18535078a10ac1618639242631fc39d4f7d823e49527abc33504f5099e5cf82669c030b34938436789b60d9c7004c93992e33aa5c1c581057e23642c28b83057e0b0c7be8d0508e216047ab8e7f19253d5e5038c95177e3d5c6274f7d878a18cc7acc23d24793d5e19c827a93fb05bc4fe4c9788ca05740764a3f992e3efc5044a2f945e28fa5c1c2bf057618e45c1469b82021a6a5c1c585078a2e0c4bc8bb38856136c981860906ea05747b4846a970711bc236858512ee25a45c184b101da040446a858524a61eb43888bb3120a2f5e16692e29767161448c4b838b0a49c492987b50ed62e0c84a82cd17ad2e0e2c28b83212a2eca2ecc5d30b9617642ef9288956b328455a473b8e76125a7aac0bf0235115e20d84c108ad3d4e16b92489ea315fc5a14f4f8afe312265accb10afe32d2008c22500213c8e2fb904687770e4c791427f877609fa183c2bb060d154e2e385528cd3197c3344f4d8952454a015c02b22253d2e30692fa9e93047c97b4caf8c2a32ba1bac49d06e93d1e031931c9e8b059c02f40d78582035a7a1c5f12089379e0278de69bc717bc6f14f418c5a49ca67bc62719ed32be2f68cae898f131c9324d8f84324d0231fc2c303cd0f5e023832307ae0d6a17fc0971b1d0be617c82ff0c750ca6908832907064644208431d8c7e0c726afcd5f22c9154e2e785dd0baa154a79fc0df01b2355277bcef712393cf692a939b24a5352625d8d489e77180c26d8e2502c633aa783c34f243a486c2ed851b183a0ee47834ef18e120a024dac4bb214a26d49284ea18f5a1c4498f4e078b46381a74fc2bd0cbe05ec9c24e05896e35226bbc6251aed37e615e865f25a13796161880c9b8714d4698908f047a195c95493c1198906e60dc81969a7b17dc16693a91a7a19126d4c1b71de136660ac83fe8a57179c2954a198cba129450c4d93869e339a6a7c4d92551348628685630a85049e06681269a070d5c1ae804723f934062bf90b899ab2fe406689d2998308f48478cc10a6933160f6820e998307b4106820f05861b7265fcd310b49131615d914b02b21312659c44d0e6931ae033935c96ef01249b44b4f8a2e422a5a5d36501e51d6e313875a9693069411581c6965f069490b4b118092113490980ea9617091c1334ae38afe296a55dd24305012a1e12687a094ef2dec3e187c90dfa1c443958aa924aa1ec493e4a2798d6494a4d1c2cd0d4919ce33992e291eb0c7c2909223003a03923ddc6571d4d1dfe20084bd20f11d3e173936e8e7b49a43e187110ece49ba39dd33902351cd60248eb306b91cce03581f319c11cc607983828e5f007401080e68e3b008401290ed0b520d72370c89d0dab252c06688d6864f011c19346b785920b5c5ed468b8b0a1604669466985764b42318d33916ed1646022807e8ad716044c1429b8536496a2a9c0f3070d153e8f98b1086df134c1b7454b895220322a4c65d23c114ae32e89a2899b16142bf8c66897f108c21392a288130d446ed43ef8c620f9a190c3ef064217bc65986d90be60c845a482e907dd0c861f783210bd6194c26c8648880f0b0c0a643ef864217b41f78ae3080e32fc2f78cc10be62d3c6238567210a066c9b18a86880f17b42f98b4f0bde43bc66043218bde17b41908cc1198a34c42f68ea087df17cc2f68b4f053217b42f78cc10be62d3c2f583eb84a606dc147438b857e08821bec20f042a18e474283e286f30f9c1f1834386460f0a199c1d722410c862f885ef0be6168c5a58cb3193a0ba41ff431f8046007c072411182223e547be81f11f150c3633082bd06190c5e10f8d9884f7033433d8440846b189c24f82318bd24aca0f2c2c1063d06c60eb8f66835f009c21483491839068e47a91e505a20b5c47b41a1857a0c3a088c111223607dc869411183fa07cc86540f58c624312051c15f19a9023e1ea8081003e0efa045c0a30345021e04d92ce80270f5c597401184f606a2007c3c3077e127c249400d8a96154c2f040078a92153a002c00d1d3e00140038f5300c2010c7a683991ead)) (q (ReplayFast.packedGroup 6 0x5044b8914712d617bc2b2926d1cea1eb43d987110ece1d0c97182c70c9a1d2c258858d091216ec20f852f0a8905b600c89030586022415d88f7015223e431988df11162404308816f02ea12c425b890d0c0e193448382c702d905d696c9363120d05b62b28d0e81530b0c054888b057602a447b8277003218cc481816f0e7e0b1c99981a281ab34c45f840a981120aec16180a90be60afc06a816d138e265420b872320ba186c292850b0f5a272c3aa8865243505b60668ab7020e105c12685f30c361eb43888a87056e15d446c40d58032022415d82c3015217cc15f86390c66186c3d6876702da2a1c06a8bed138a041c246857317e9035631c82bb057e0b0c00c80a90c66022421180d5123905b620980d502da3bdc606416d8be6186c3da876b0f5a1c440b6931f26e60b1c999892082db05b44e489c7090613aa0b6c1071229035630a80c50be6186c3da876b0f5a1c442bf8581031603540b6810717da2f7c6b88c0082db09dc126931f056e4dcc163857702ea2fbc0b687d509d505d6227818305520d0c84e40d581aa0b1c16b8174831727144e58795138505d6999930681ab17cc446861b023e3a82054c24d0be611440f782c902ea474c39f867d0f5a1eac3db80a924ca1c443b387050e561ab435991d1263e0a041799315131619d4033811f0f62087c0c580a11b9a07741d78487082e4a6439180d482eb1144164824d23a61cfc33e87ad0f6e02a493287110e564b548e8931f05e61b440338217023e1ec40508dcd096a05d24c9c23d0a6a423c2d9894d8dba33123e8c2f52736491a39ec1db041d19ee570926b133d19ce5df857f178d130e2ee85db079b03ec06143ab97a6159c60043378afe236216cc107019a2df20b6cc07157e2fe466a82b08213251406688d081930f441f487868033139404482c3057e11c423682d9019218f40b683ab079a17b430d87ad0f6e225c449888b0f9a1f2c447894d0e221d5439582b11ba6033c12382cd144e3cf49d48109066e028400c43cd93f61cec4f582b1137d0eae4ce899f1336264c4cb85ed1e7a380430d816b09621eb43aa8dd3067228644cc416d81920b6423882bf08da022416181ef0756234446288db059a041c39e84c30bda0b343e88f3d0c362b1c0b687ad0e2249f415a824f044615c463543ab87561cec06689fd0282041c4a243ab8756253c54d88fc875739fc4b2890b1886091c0838753267e49f2064c46d08e2022416182bf0c6603241d583cd019a39fc4c2860909aa193416389651216310c0838672879b0f3416383ff12a10f364a2894f11fa2544492810709aa4b8c38992250f5e0f34554441985ea1c9439386fd0f5e10621d5c8cd07561cec5fe860909aa193446888c5058e041c17492e111850eae46288dd0c12135432682c711b6234462181070ea61d4499f87b507560aca064c2c3057e221c15f847105860b6423680890c66224c44b80c914ee26fa064c2b101921cea158c67b1885032612384e51cfe39a406780c90c12135432687cd0f96223c16383cd0f5a1edc37e87550e56098c6e982f505e60cdc050871100330ac40c48018879b49b430386e085b311b4238808905860afc15d82d9111a11b446383cd1f7e24424d0c57711b11f562588b52879b11b42388633180a2fdc39d8c2316f2310c30484d50c9a041c3a982c71dcd0b6615d82bf058607bc463891f111a17b448a87d5122223dc0838417019a10f43a9875d23aa48bc99f86cb0e0612348ef92e324d60c6c58582d9079a00d404a8786929b228c443814111151cee4a788a1019a236a318c0c31aa9133e04a8072898f0b2498f43d591264ddc488894706cf05bc92a42d5925609f62bf892e84f715fc4a6408989ba02220cfc33d04f5050616a8bd6801b18dc316800d052d0226044842b0c7203b40ae879309223da4318863315d611fc11e866c811318e431983670c620b0c15f82bb04fa26944d0808905920b344d98b3f165a09ec19a833d0a6a28ba044c1ef05760afc161873b0c6209f44d08247134a0bac31c8c970902114431989ab02d626dc2729191033e133c238850902020aa407492e3206e455c7fa871326ee131c6db87af01123e5c929814107aa2cd24dbc9ab05760b0c98389ab1342269415d82bf058618c413e842b0902114431c89d302de05c450092e30202124c25889b7111128060f782bb057e0b0c318827d1342091c4d284511112050638887250e321f243898709244a1b8c90b8e9904ca0bcc93282270281274e123848108a223ac4db84b101da040497587130e32489438487c904ca1b8c74c83fb098d26ae15d82bf058618c413e89a1048e2694215848108a218e417a87250e521bf4388876b04ca4b8c0809191092612c427589d3019a28044db89aa93a7323c4db8b3693430afc46182bb057e0b0c318827d1342274c46e49a1934a0aec15f82c30c6209f41758ab515b62684579847101d22ff40c18e0315cd2ad615f8ab508e2236a55ac2bf11a60afc161888711b626940b785f905760afc161863104fa2c3c8b149a585760afc4d288c693a717e416b863924e2186c25887ad01da1c4496f49a585760afc161863104fa10ac31c89a50576238415d82bf058618c413e8b0913a611c461191b31569274e31c8b0901da040415f82c30c620aec13e891f163a2fe44e98e69260e) (ReplayFast.packedGroup 6 0xace31c8378843f0afc15d8019096218cc005808915c22b9425b8af30c12193416382c3133e2af40b78a7f057e2acc161899f020e1c443b382b3056a16fc4d0848c8153002c00c8089057e0bfc10f8ae515c202a425884b70c0e2bca054c2bf00160bfc10f8ab301520224570810705762af400c8ae502de19fc5598abd058e0b3436c8af2843f006400582c301120bfc054860d057e0aec319842116f230141238107090627445fb84b505660b1c10f84b1181e193461144b58e261d5c62144838576002c17f8421183e15fc2c08c171b262f9a21dd22726d51086054808900160bfc4b2890b020e00644b7816f26ae062c671898485ff10ec21080a905fe0aec24184b5019a121a25ac2b1090f11bc488448385fe02a421d842100320b0c15d84831552041c37d8701267e1b245eb926b228e4c1a241c0a908420064066846f128e108405480cd05fe10ec083816f08de4d5c8a389508877108400c82c3057618cc47b846f228e3fec54e4421857e231415f82bb118e0afc00c80a905fe18cc7fd88d306fb041c0b788c306430b2438784c685ff02a404482bf1a6211bc468821b920225144af819f124d02a604482c30152225a0b6ca070afe2832054c2c30016228415d82c300322264446846f1a620b0c15d8633111e226c4498417067a10ec2bf8ef725d9002e16182bb015205b400582ff04360c841be8d311396159c6b2437d99722732190c08904360bfc0b6800b01520c846b282bb0aca159c2108483020e0df2241cd311801108616182bb0c66264c609437d857618cc6989147047a30642d985ad096e0ff42c684e90c821de2190c21b05fe002c0b680a90032022415d8bff020e0c842b28567181634c4604432197fe0c8430482470c662aa499386fb0b6e48bc99f848925e20aca190ce8b1821086e0b6800b048e02a400c80890c662aa437d922f267e0df4210821b1d16499c2db85eb0642041c159830b0912123416384b10aee1934666421b85fe15943198089015205b4005837d08422aa438187b70df64cfc91782470032363492985b70bd60c8408382b30616122424682c7096215dc326821b1991108655487010ed605bc5358e5886fb05b4054800b15521c0c3db82ff0586494c30e926d0ace22741618d31228e282217fc16d001602a404482c305fe0df45b0888f15521bf439287010ed61b24319816f247e0d9c9b582c7164a311c30892f2883338a45f8437d8576243a17fc01905762f540b6800b048e02a404482ff0832041c1be441980320b0c4eb42ff85fe05b4054800b048e02241bec32119410bfe0b680a900162aa437d933f048e0acc1638bd7061648bc00c86331896182432684b1091615dc624421b848e2f5c15982c70db2333201acda525b64c2a005c01912060aec47b82c3111602240b680a902de002c17b8ea30e4a16e469a400b82de18cc1158035001609a4380876b0cee13c2005c16f0832086c294837d0c3616e413287010d921dac096830324a213c41f683d105fe002c348437d8f5a1ed436186fd0ed604b476284f107a21a4201ac16f0832086c11581ef0c3a3bf43d687b50d861dac096925109e201ac01a809707fa0fb41e8878706fa20b220fcb9b17111006326876b03b9087e6219231249505b60b6801901120afc15d80a90c66231446888d3118e041c0b78e2b0d961b243c1872906ce0bd446e82c70c1219340eec4b124a105d61918b1a82db0afc161888681830564999400d82360304011800c815310040ba808905860afc0548109133902a615f82c3003205d446980a90c2205b415d88c7110e087c0b788dd03ba0afc20f914711ad107e15f82bb118e17bc2b08ea311aa08ac202ccc10f7902a60ba80a9057e230a200c62d0c720aec15f82c30032185406280a902ea0d0c200400d8c223d540ae8161235a057c0068384880323641eac57f11a90d0e211844f250635c41aa840103062a945508aa30552264454f816f0806104484f41758152031415d86390c5a05d41a183d50846113c941835511c21006211921f19f228cc1bf84c302c20e148d643d5857605d448882bb058605d472e434382ea0aec48c82bb02ea15fc48e42b7859a1f4210fc4b71c01077630e87b50ed618cc68792f109d5032612386c50d824894917933f15e2122424582b7083e15dc0c486e6813305bc39287290d861d9c3b58301091613b404c80c883174b9c17a4175858605d40b682470152031404482bf112e2224447818b11360774449821f1a621b8210fc4170aca360c44f41dd9ae222442c0889e83170b0c44787cb0f9a159c30e8e750f5a00e429681990eaa374c9b1889d0842378a0bac17502da02a406280890c6607bc066816f1e7a062c0ee821f11da25e430883430aca4b649788d0e868705bc79e8979228e25ca10fc0c5015205b40ba80cd03de02240c581dd02de0aec00c82c3057e18cc10f8d31018a1b546b8893b0b0225ea10fcf3d018a159493692d91a1e1ed43db84b1058e1dac3959201068635c4472821f07a90d0e4718941043f184432641dd925624946b889230b0224ba0c5c52305aa05bc12385670c3a39d468787ad0f6a1edc0cc857f05961b0c388876b0e560c0c27882f7080210143c792e90616041c3ee417582da091c054801901120b0c31988eb0fc21f8c4ae89291132184408380cb018e))) (q (q (ReplayFast.packedGroup 6 0x159c46a40c9a28e03240bb41ff8bda12dc56841779232159c48740c982ee07fc41692530f6e1cac32e80c9058e40d2077c22b0b5903260db80ef01921b620ffc58d11ca20b20bbc0ef0c1e06dc12180c90ab220b42348297058e2b1c92987b70e560bcc10e87ad0e2217b447182d5144e36343c88567007207fc2b88176848703bc0db858d105a2b1c16382430db303f49a1424381de17b40db8f4b0c2a177c121921f194203149b1847f0812299a1d5caab0ace2ac2077c88d11ee1b643f08865036e23f439892530f561d7c8ea88890bda183c56390df058e0eac077849b0922124c357815d259123f625887311ba123de36c882d11ca1cc62c6873091cb2b1c16688e3920a159c47c48e18c2a11ea398c1b70c1e49ec06485570ab2171c398488d8482444236cc2e90db1222e564856715dd1e7614c879c91132fec2b38bd090cb185423e482d92f2159c49947ed8afe25623f0cbdb0ace30623eecd010f951f562c388b28fa3036c01340ef8c1e104c2ed85df251e0a5c1b180ef08b51f2e8a48a4a8f3b06dc307828f84a60a3a133c415019a099c21e479b8366072a3cacc9115d21e3e7df8a028f0f3a642d8916e8ef710b46f842b980ea0d6a151c2b905451dd6161807b095a053a3b7c57f16511ade330818103410c5e16b824d0bda04648e98eed0f5a1eac3db89c10e221c1439583fb1ece0a049d480a1062d107e20f8b0d083e1adc5b3441f883e0b245cd8b2c8ebb006c1e544df89be38940af8df68e97042c23e474981861024013474582be4cca39fc15f03411c3e98c835a8dcf160c45646d5937240941b045b9858616e207ac0f501461932368c67103951ace0ae93168d234d9439844bf8bb612fa33fc67f111d1a3639782728b7f16fc561467f819a232219fc33f124519f60b1846a8cf713449829187092919de30582e91bfd19060628631858613a2219c4330bd7161c57145bf93b239fa14dccdd053516ee31287448b7301ec10945b78c161d2c2bac1670c9110d601084348ae746bc8d4848520dd14ce596902d14b914be619915d189d13b623d8609192513ae0ae8cea89d301ec25689b902aa0542267c661057a4c4a0f2c0e103ca177c60e44cb882a170225ac49d0f3512268ce91070a7a463a243c2c9250a4742241c2c304190d86161836088cb1974118443f8092447a21dc761164d0eee1dd8f371b9646ea219cc4d0b062962218c58517150eee6fe83bb1e5510860b281631c49042e174936e810f042c79891c1236a42f4043904887f307c47bb43df80c601a47b543cb8852113a1bcc6270bc210cc218802686ef176c318432187be098217fc44d01d10b667a4879d02e9016690c8f3880570164015802d00090b2e04e804d043a0fe43a4426f984e315c19e8c72843f179c2994119a3a6475c74c40ed82321374076421ba2f634e487e419f9d5200120c5c15b0c9905d6016809b081905b61c8877500623462096c06700c63e12094c09b01263dba093c4a5081e031a067c29904dd032e2ef81e48193174c2ee8556818f0f8c6f483e0815302a463b8589152502a62c38a6c81332a6466840978c663a9a00cc2c3003102261a78534806f106c2598376801b00dc161800b001a0066202816c801b00640058037001a25ba035ccc30b0231a2006c00d001600dc0448cc30afe101465e400d812e040410f800d019a0de40b7800b006e18e408380990eba1d54365877b025a01ac5c384eb240213c42588b9307fa0f8c0ba83e68133003410f80cd1885025e10f800d019a0de40b7800b011200dc09386c5244a1d5c62192b5175d0036006800b006e253a006c3790016022401b80cf001a025c0838964812f05bc19088f2801b033c211837902de006400582c3011200dc10f80a908a20aec31c863303de18440c1800d12ca1fb44be87ef1262041c21d80c50196031c227818b26ae0b1c16589850c9a47bc2588465209e032404c902306d604a417b80970d61033e01b800b121500de1bc821f08de00dc0cf821b019d0ac655d82f48437086c15880cd082e10f43ae86cb26d62bac46f42b195d6239210dc16f048a086c17f88fc8437105c0668bb0819f067c16180a908de0de410f81ef0436224c445889d111e105c2fe82b1019e0b643a9875d0e0a4cfc8208703259a474428685131a2e069c0bb42d9882e374c83283350a6a226a10dcaeb1111067e04482c3112e11bc04489450c6611bc10f803706f205bc044821b0a6a0cd497692d6806f022400c82c308de0de410f81ef006e27cc6448ba71882067c2108cb0806f11bc481803713c638f41584037928e041c2288417019a0b6495a86fb0e0248bc99f86c90ea20ab42448bd7063610fc1f983cb006e133c265876f0d190de604482bb0586087c0058379180a271c5b7846f17da120c600819f17a5120e1bc808905760b0c0058c0508de2fb45b789c7043e10867ab853486f30de4202c23d08090de6005837905760df660b857f183d0de61bc82bb090d0de615d82c3043e23dc72e82b086872e7c62142ff820e0c8210fc21f0032022416182bf0576231c469888711a22314575837c843f006404482bf0586002c15d86390c5a267c5728abd15c22acc0b78107043e236417f86c30e221d9c33d84c72496031456c834315d90bfe00582bf05760b0c00c821f157a267c572877b24a1) (ReplayFast.packedGroup 6 0x185416a800b022a14d4298908f0ca20cd428581bb20ba26bc3918a5316fe30c42cb8bce8e4717cc30d87ad0eaa1c8c16a8dd3082a27442d489a714ae295426dc4db1b15269e2c181f9170a48b45ec4987814a222e5948583143d20b60d881a1905a361c4c380cd034120b60528b231f7e269a0d8c565001620b4445881d211e02940058615022a06ec328856513161c8c4d785f30c361edc39587ad0e22272c4eb8a97147606c454549d78b06121c5e149cb9836160c52649af8a6214d412091e7151a47da4c5cb5d111b160c515488b8aca159c494482d8aca002c3ca881d91b2160c50b47958016159405287950dc2361a3cacb3b1f7e26ba374c5650ace1e52005cd3100151b9659485811641002e00582d4823f3bb408f92ea8db313440af8dfe8d6b47c4372920d069a095436c41b1a3a61edc39587ab0e0a17cc164922d1dda4b3417981d91b2a05c4905400b9a6206c4005866d8cba159c11e866d0fa114ce1188b19011a017a0dac177055233140da81c6801734c40d8800b07570afc2994211a52607220e6c6b51afe3c6c1cc8f2682ef0aa494981ce8017185423e85670362451c374823d0c2a02940bb800b084618341758a2f0bce0aa44768e2f0be64a2430d82110f564a4c38281cd034a440c140824d07551ba60d892dd0cd6390c2088079257a3c420d8cd310dd2451c2b38537014a23b42f985eb0c361eb438881b1062f0c5c48241b1949630540d88b728fa3262c4ba46e985461ba23e5c65f048219b42f9861b0f561c1435b82c7220606947c380c5039248a40fd46e98dd2090450a85f30cbe159c391861b0f5a1c448a385ad0b1a1f2c2c181f919a63d9c5de47cb952a28e416b8ac682ef34c40bb41a19862160c529411985a204640d092708edf1974336417782ee23822f5cc1919a62a545e0859783ae48b20bbd14702ed06862cb826482ef05dc0d0800b0a6708f458c8215252631c2132d1d30f6e1cac08c83fb1d964c948b74177905a06840bb89490bd608f43b788d524a61edc39587ab0e0a47543d686fd03de114413285331b211dbe30a84c505f63e840bf847e8bd70294476417782ee06820bdc17b1f4105de2f58615047a1dbc0bb81190b1a16b432e847e8edf494c3da876b0ace4b7426283fd05f63e840b584f10fa23d3a2f5c567014a1dba299c11907f63b2c8b780a1043a08cc37992d50a66207c40e92e88a6748e493286e284cb305492987ad0dfa4b944e5836117c106860d0826520a906860d082650a6e14cc151c88d054514ce05289d70a6617aa374c567014a275a2f5ca4b062e28e2299c583182a0c5c5de41a18342222c82a80a50ace14ca0d0c1a10a6e17ac13289e28bd70b1c3748ac684cb159c2f541a18f9614dc2f58ac3034209923e5c5370ace1f2c4f1ca1504cb029413289d68f97159c0d0ca15014a275c122865f048217b46508d0502f60682132d2530f561c148ea87ad0dfa1144122872304ca1f2c74c86e3242e499494d8d2c93af28a42c18b58814b275c05286150cee11f24eec15b040d276e7cd81c893b310147d345b78ca216da4ebc10b0149135626a850893a708ec26749c38a32146c36c47938b9e0a5a064c2c10d250296052865d13863dfc0648793014a44544e18615022a103c03f823d080a08524e1c793019202944e9865d255248744e149d3819202943c9840f243a270c4e4856513a326cc49749cd858a14aa4e4c9b3138b31ec2c48a969387145c7e347938192029432e8793137f32fc2d547938192029469888e101fa1e4a4d9c5810b0622ba4d0c39707263afa4a6d08f129a14d23c9c6cf09ea1e4c332c38523de1992375c0d91839130e11e840503da08321f6c535047a1014130821486031d542208a72814b03244d089b305fe0294499856512fd0bfe847829904a647c429882710a321b641ac40a58c2a032408a89a113660c0484783ed0dd63f7490e9115004e24b492987ab23aa17b430a847d0a6a14c41c282ff0986398408084b120c227740528c488dd72f342c08bd887db185406489a113660c04847856508fe487488a8429243e009c1f6861508fe48742f6847d0c2203ec4df82c7059a1bac14b81bd070a39842588dd10b1a16bc1fe8ad117690fb62b2891a87a322740b7896a8603197c120923c85a705bc9004201a57a071a052d2530f6e1cac3da876b0f5a1b0c0b7830124a248fc75184f107da0b4c10083d1014927064ed8c2f1f7e2b124dfd27109620e143c942fb8cbe0b1c17d90bb158d26e61aa837e936f0d2c90d45a98a6a0d2c2d449b38c2a03244d5c08908fd269625d9250934334c406440b9a44602e233bc4d90ced267e92987b70e561eb438882cd144e4a049d4499b94e2162462a48e58afe25ea064c8e50192159449540c9819223944b942438b4a090a4cccd2f0795265e2c18a8e932b1854085847493231604639498b8b0224e24a7cc130aca0b52494ca8f0b06333a490d25125e248fa47ec58112e923de45c858312e9239606485610ace24b2471c49b0c7522360ac91729113108c23547e191ea4cb23e8d2cb0b1a2b1c163817f1f411e7e2f38627084a17823c8c79f0f851a2e3458c788e63003410946d981c61f422acc161092d155e2ac92b70aad0c9e1f0832707c50dc62078d0300b5090e32e8370819306dc064829d20f50326064879d1192)) (q (ReplayFast.packedGroup 6 0x101428982d50866423c55581bb0da209ba219c597115910160e3800b0c2e1eb437e8a5b11b2161c91c8c4d018a36c44e842f7940610ca065c1d7023e06d400586150196247417b82a9123610141b6852b871245a2202c583148d0bde50181c58afe2462065c1b50c2a032c15489370c2a032c1548405132e144c0eb811f095604740da81c70016185c3db872b0f661d0c39087ad0dfa14ac1b68547034a15fc46a8d1704de0cd41d1847d00aa13940e2822b00120bda295c57f1421032e202899703ae047c0da8615019603841608a03183a1e8c23e857f0ce228441b686990a5528462c18a78932f10140eb811f036a18544cb82a9126e2842349d08f0d25265e501857f132d10160eb811f036a185420282a9218625d449bc531222a146c349c1bb254910162f38615019603841608c1d0f4611f4338897b140632a41b686990d250f3e31286510205075e08f82c3036a185411e8a07109d047e08f81d70d1a022459941d7823e075c20286e7079e047c0eb81b5001610142c08615055248740448387127645a41b68936942315fc4b9440591b222f48648d87018a36c42c4893c84df1eb437e87ab21a241020ebc11f080a15140eb8b3283eb160451041d783ea10142a2811f1422075c2c08bcc83af15140da800b0a62423c2a9858104de2da40f58a4317ba075c1b69128942316042a288fb0b2e22ba0fac405023e07d22a2c5450d7928261bf853083eb24740da81c70016185c3db872b0112270c164922d05e607d445e49c3972228f22a2c9c31b61101608f868d079f047c0da83cf2052002c0e386170f5a1c442bf88b91b4224121fac58314710f3e864811f836a185411e811f080a08543368176823f185423e811f05572074478411f8c2a0b5450482a9047a06d40e3800b14220f3c30b87ad0e220aac6c3857f120a047c48c42ab8c2e160411e87b30e86235c28982ab034a0714949820f03a20fd491688c4855719742a3854506da16341558aca9423197400586170f661d0c4ba895912f60db42c2893d1a42103c7f04a098c2a281e23e8533857e179c32e84a325620bac29944d58ca613523cdc2990f35115e2fb8456940748240f24a01881e47e213fc49f04fd0c1e32d830693fb18ac7a049b78a3226da1efc06507bd27ae2138f4c93c718b4315803f00824a5220ec0b10839015e10c91b6805f00bc02b473384561cca38ec01d0e39276e050937e932301b48ca41b5836a179c18b86150552002c720847d1bd626448a3811493af160c9b841b5836a23824e5c96d0afe271644d8f1f123106d630a847d062e06d430a82a90016128c4e28e410cba0b141b949c5938a06d44e4c57f0b0622e24e2c1b51a6243220dac3170c2a08f40da49c1808a43d24d7c01f00f2012487a4935a35e46f41c88f388f3b463478b839123090eae19e833b12690c5e1d58d310f3a0c5a4c8d1471321269e2ef827093230bac0058a3122b10c5e1518316931710b423543178a6e451c3ee868d062e17ae2bf90c2862f0c5c2f549878c6608324a7c5db0bba173c061892982ca058c32648518be617bc5ab484fa662473c106481d8afe23b23cac23d057e1e5458c47cba39e4dd40dd430996320c240f64795a39e276a3c7d2bf03911d9650e8a50838f17bc0e346eba22a176c375837e8bd717ac5ad47238482073a374c5e51ad91ad60de85ae863b0fec18e468d8d1a28a42bf8a2c8d1b160c2c38b588613095434641a1a6ce0c2208cca230b0e2ce2005c1190342002c35a86e7125d068600581190d6a068206bc0d70a62177489246b5814a19b615f8b19047a473c108c2110429071e2f885f3168906860058565014a19b40e3811903421ad43b2466d838e02240d045bf8b12160454b426f98f61c8c59841c78016071c2b289c8838f3f7400586150486136450c8d9908f5046613781190c2a19b425581c7058616fa336c119038e1ba413782d4838f09bc4e881c7086609be2b285670232002c30a866d095609bc161882d199e15942b3861509560b0c416922113211d964c589c50b021c8e5348be30b2e2e3a336c11904de002c33686e981120fb2336c5650ace25ca137c1a1001615944e481c7811204620d0c5650ace002c4944075858601d208cc26f034204640e382c30c2a129c2dfc82d05a9071e30a86e905a904660d0826f03de002c05281c7185e2c8c618884f10a2158461689930ca2197c61a8119179d071e0d0826f0016029430a89c10ac208f42df8405038d13a60668baa84df0684005861504de13a416184a7105a19b2274c65d0aca159c39184e913263242391c5650ace264c57444e98cba264c2b285670f1d09be0d085650ace002c13782c30eca13a43918ae88ecb0b0c2b2856719221c8e11e807586c2085403a91f689d3185427486e98bca0454312865123d63d62274c2c30aca159c0058ccf1cfe160406284e918e509be0d0800b014a18543748405047a071e29a8fa7042a473c36e81c70eca0aa20d8c33904dd06863918a1103620684391861505aa04544d389d083430684391c7230aca002c40e472383621e5439186150f96253c4c38114934f197420784d91a0d261e32e8d87018a14d429885cf02fa1364677922b01e9253e2b2856700162a3c6678bbb0b2e253a416cd7302291c8e2b2800b014a262a0d8c1b1142206c44168987014a) (q (ReplayFast.packedGroup 6 0x47c19fc2a306fa0644152833e86fb0df415182eb03220a942f487870c260afc11e82152526052c2a486f88acb070c2d9437d8546064415280c1130a0a8c0c882a5018216ec1be82a303220a9406085d30c260afc11e8b19042a07442b2807b0df1159606085648c270a8c0c882a50f41174e1518191054a0304339437d85460644152837c8acb22844798e3906cd135647d8b011629119e8108ec2888b314461483ad18890df6060837c84eb070c39e4271824a36f212ac275114106c6180879c832306c40c889970ce209c412a881c867f03045b241b1a3e206440d892570ba609c2180c3011e1a0e5c8be4301873a0e3c787426d924a0cfc49541b1854609b416082bf132e0c0434d82d50c7206c420791f9261213520d8c2d514620bac222914f067622bc2b281b0888b28c4175918505aa0eac446833912710c060c8826d0c7225ba0c8c191009209b44cb82c10d2609ae2268300832309b416081910e5e265c995881c832309b44cb862d0bd2038c0c8847308da184c9528061103a11140c741918546030413682c10306038c29a826b132e0bac31685e9254a01840e7881d004a0644237838705aa07340d185a70f3a1dec233896d260e163c1e84467a1460e7476d419183220bac16a8b6508fa119c3ce897d0ac625da4cbc26d0c660a0c15182bf1a621e824b7c9a7089d1aa676c86a9213124de2ec8b188ef746748c783971e3114e629d853922010eee3bd83bb22fa0e648c4477ba31a1dec8cc49118afe330a47dcbb918220b245aa454f8a9e2d1a471c5f90c863bc43e2454f8a9e0b5c8f98b6c91c34db41cf8d591e5122be2b28567192122364cd85850b0e297a3d8cf1723320e548c6433b86761ec464a484f967e2dac16682d115f520760dd81ca8f630ce419e8c7686770cec19e8c5a8f43030404c47878546030224cc00f093109d64b7816f123d080611e8201163109b613a826c8ef70e348c243bb87260e3c8c0426da58a0eec92b85d304d91b4631388e287770a8c1dd46a98722426a1ddc0c107751a6e23b847f0c06495a1e8c3d112350eee1dd89808cf726042c0893e8be715fc4bb45bb998e332a2cbcc8d067231b22c9c33b067a314a1f3c62b0c4e017c8e283e68343197c0d04577890a3cc2299d0bf072a42da26dc38503990f26732877b004d0f1e1e383c9200d13561f088470399131e25584ad06ad121e18482d488cb12a41f2445b88b614ec29e916a88b743e429c90fe84eb4cac13a443380920d721f3c3e707810ffe011801f01cd0eee2c188be82f3026c0bc41cd839a0eea184cd5f061235ec7844057830e015c9a34333893619ea184ccdb071a3c0a180c04916ee008c07342838c020a94311426f8786016a12bc40f049b136439b4177884a05dc1918496849707646b342498c164bba108c23d036e08420fac60b036e168c2ab41e597ae3df455441c78c124bba0dad2510d3638aa0bbc4252499049e2c088fa81c3189c24d846481a3397448840cb8ba237fa060c0c111e2032c07080d102ee06d407680c103e903b684784a5254e049c4db802701da0f0a0dac0c10d1a05de0bb80cb01a203842998308823f151423f40d1823e0ccc065800d01c2002c30a82a903060924698857f01a10386070811f8182047a070c0c101961854137881c8183002c2f981b50c2e1edc39587ab0e0a47543d687550e22032c22883ff0866092c0e380e103ca47c419a80c10602270c539824d0592131c7768dd30f620a0a0f2c00b0be6185c3db872b0f56475453380c18cba129420787871306030426a41c7819611b4070c0cb036a0384125800b0be6185c3db872b0f6a1dac4b68eed1d960bd416389bd176e260c92886090ca21aa2070c43307fe032c30a80e1038e06d41ff90c881c3108c0f280e114060b0453383b90692095a219c3ff001617cc0da86170f6e1cac3d687110dfa23641228263123a22f424389088613003418444058172039a1ffc17706670c5c33641778196003430a8176849724740dac24b036a0c5c33680cb066618542c18581115e11fc121840f094a0ffc0ac84d4866715144d9424b836a34c400581b50666092c8478615055206ec20280e913ae3ffa202d1152549092e0da80cb0c2a34c41254333836a18541998a03038f14c42ee81c68667185406581b504de423c0f5800b0552448417b857722e23e4c74392a70786136c01342f78c2a0452137cd3101ae092e0068248838b19442dd41b5939207148e987b70e561eb438880cb001a3f240da4249847a213a0ebc6250ca208c20bbc23d02ee0852065c0cb11c1071e160882d224a12b48fb41b58afe24120d4c583114903262f480c8823f160c45340d1938a4282065c11f0956002c30a80cb01a22ca416a8a0305520bdc50f908f06662bda068c00b036a047c065861504de0aa40eb843301a210140e3836d0351071e512908f06662bf20d4d21d070e45a2068c68d0c2a0aa40e3800b0c2e179c55380d10f4615fc5a1836d1c6a37ac23e40d18a2612ac3d5875f0f661d0c3d686fd21a21e8412582491ea20db47a1854708b6164c06881a88867032c47841d78196047c0da8b5d03ae1014446433383ce0cca202c4ab05ef1854161882c84df047c30a8a03140e1a320ebcb570afe2d72065c0cb121e18540da811f03ae032c17b82a90956071c0058617125a) (ReplayFast.packedGroup 6 0x27aa103c241040e452c2d2927e887f12ac06f843f18390ee619e83b88a8716342a145458ede0d5c0e643cd8f223c8a1dcc36d0bf64854826875909621d0c1dc86488327064c9ad43b98b1a34821aec42f0799081e10381571b510c6609f80c084df010c1ae4095812a1a9a09fc00b027d05ee18c8de6827f15140e9817b095a0af430a826f0302197c10f8df90aba47a41dc813f00c205a417e91c4827f12b46ed813f02ae0f9423e815b241e2222137c54502f6074c15e856b0cbe09bc10f456b81be1b5a2aec5cd1ca515167ee81d302f6060450c824102ce1ada0bdc17b03a60b9c74f438b8afe23c20bdcbc525960e2c2c681d323b60b1c0bd452fa31a150488241d383a603021e4c50d1e85074e0e9856704f9074e024857f0a5e0f2486181d30952179c903898283a718743d690c311b20f2429785450dfa15740e99397247115763aa86fd137a27a4578852d242a1d3c4f8454599320a94507452f8afe01242a288d90a5e0f242f592470f5647543d687110dfa197c11f81d325ca19ac0e88f67173219a45db82dd1759074e32f82bb1f7e2cf4334821f160e074c5a645458bd60f2411f876e8a5f26c42f592470f5a1c4433581d11ece26f2124c4b1058e092227cc44704960f2449c444784960f2447e44418f5a1edc37e87110e56079220fc00d058910762c8928a880b06dc2904269819a09a42968f8087ff1c1c37e85291a2d0f262c283c887d70ff46f643c98afe24f21c5c58512810dfe2c288ca86fb24e44a48339125509b61d5826c86ef2b5c91c8b3884af129412b4177893a05da0dcc51f03710d560ad81550ee50d064f58748863b013c20e431784520c72185c5f71a91012e227804b13310bde9db830a85bb35bc7f281fe857f164c2cb4299a6ca0cba125cd3101d9075e11e878e828306544ec40ed81da050414786150e9505060768677051d03b617b81d701da0a3c328800b0c3a1edc39587b50ed6182c15f82990282160c1254299851e03b40eb8651001618743db872b0f6a1dac30582bf0b12092e1f68a4f04960a620ebc0ed062e0afc02485e503ae4ab2125c92114c905063db872b0f6a1dac6378be51242277a076c14101da0afc14782770092002c29a8caf0c2e1ecc3a187210f5a1c4437e83350ad632045ca8ad518c631f45f48c2b15e2091c28991c906da092c2a382dd0ab9075e1f682c482830fb402482bf001603b46578317149e14c430b87ab0ebe1ecc3a187ad0e22075c24e8d090202050451a41d793a20d541a081d686ab16fc2c0858914fa47d454143418b0629847278a6883af31ec63391f518c103b607683ed14dd03b61f6828f057e002c298831708da293c29a83550c220dfc07d844906ee0d040768a65096e075a1bbcceb096203b21a0c0ed14ca16042c484b71505050616681410f2e476c2b888d8867f106c969431787da0c5a192c4411ba6042444b43178092002c5398a13054a0a642c18fce857f090415f42ff80be040a0dcc25903710b061e480270bbe0e0423542bf851e0afc8919291173a0b94103865509f216ca15fc29d051d0a960668cf31cf2185a14cc989131d0a3e06085351a62090484781bb03210a0e1a084c884a7153c20f836d0ec908868a89155072a3c02100c65d0da1075e531858318cd071633086d0828f073416a411f886a063a076c61d0f6a29944e8876b24a2425444840e7893e35da064c965075a24fa054c625251102662ee83768093012404c82a50506180432783eb023d026606480a9009234c41c58098815301248a3811e8107011c945404980922bac024912b023d012602482c10106088408f40838092071405440498106039c0a380ed023e18441298299015217a43668221051e18b431c81b306fa10141ff804881db047c14c838b015203b434d41478106039c054824308e9039e041811f015202241c58146809301244e0408381ce0804064809903ae02a404191f083af039c0a380a9254e1a4a073c2990cda039a0c8c6710391039e073814781920262073c0e701521514076847e81cf039c054c14703ae0644575814703ae06441c580a9028e075c17f819084e70cec29741d7828e0804064912b18e9051e0eb8937062e0a6408f81d7057e09cc11e8146862f075c14c8794852316044c0427f89ee038a090c121072e358a0ebc2a504fd051e0eb8147042909fe0648c7484d71f04192852081c7056432640db81b6247a054c0c9015103760af81610c99036e48582c911e50326064838b0f0d032618b80c901b61e1c14c80dd0a8a090c34d408385321b3402482530c16151404180e281cf151423d40db819247c43c382990d9a094c04192b901921e1c14c86cd0092036c50440dd819247c43c3825301920884316860b05321b34024808301ba038e07380b305d20a4206ec5e90092036c223837f0bc1033e0cf8fda81930c5c3c380a5067e299c2dd80c925f212a430882530bd21b3407180db265601f4067834907ca024468d40cf8f36009a064c7870b76299c052833f0ba609ac06780c901ba09be030809084d7094c2f486cd04d60ffc397827f04dd174e19f869a8b77299c43287870cee090a1beccf706622b4a13fc27f0a4233da19fc2a30532030208fc11f067e34c4336411f85460644152833f018234c408f824318e9047e0c882a50546030463a8191054a))))) (q (q (q (ReplayFast.packedGroup 6 0x234c19a812911a212dc6e9875323aa41842dc41298cae0cdc46a8627093e0dcc00681a882430a7c461411b91a6236419b88d5023623341ea88dd11b604542f6861b110e1eb43db87550b061cac452800d0a6a0cd41928627093e23141b983670cbe231a08dc3d511ba23642118d71069e12a423780c519ce236c08a88d70bda002c30d88870b1e1eb43da8def0d86160c3b584b7114a23440da8669118d04262c488a480df189432e84f50c0e01bc324864d0b4e4ac41738677058a042401fc5a7007e0eca084c7cb039101be2ff860908f500a6014849b0d9e01bc269849080df3a1c3d483be80b3016476f80a11df5016604e809b212500a60148530808f0a1407f402b8cfe1b841b691d880531ea429a867b08e211cc909802905c603fa014c02b0a6a19ec23987a90bca17542ee85cf02e6011c32e92130a320d6428b84710aa6146c30a88f311e21a9c272805900520014037811b1d823ac422a81210a7a042475b4121995a32741d68c5e8237148c91a406f89ca3aec7e98fdf0516002408e811b024100a627286a70f5223c4479867b08e2146c28b85350aa6173c28c847306b217942ea85dd02e600a4023802b00b2012430a852300dd04267fd81ba80df1e54145810900de0db44bd8961075a24ea037cead1dbe3bac092806f03de07dc0f38ef4821301a409481e1072e077c0bc8009023a04249cc83af02e905e61388f7882eb0e5c0ba800925821a043438121024a4b0c369815f1f3e0e9c167817883bf3d7c09281de8517249c49783ad1245078609481e1062e0a2c91a9026862f48d485a428b80d20fcc22a9083081a1a0434492c30e1a0e9c2b482771aae06ec84441e19ee607847b741298252026c0498f7303c311547ad40598f2a01647e1828b21823eec0f090f285170a2c22a8fb1216e0784874428b9ec640ac81781e1824a0022015c67b08e219742e78623009214d423987a90bca17542ee8173008e00a4909851906b2145c2a98d290c2a23cc47886a70a4613940f0828b0056405c8e190bd236a3edc30290488517011c0f0847102ba058c07f8d0d07be389414585a51eda1b8480a8ebd20024064026831680570784490802b023a23ec1cb90b1201a04947d6402b92560e5c01587390ad924ae6de90b0924307847708f2f1d7a3c947578ec70c0b1154302491f872e0e748cf48fb81d219fc0028d791d7919ee3d488fb0cf523f650689fb075a2782064c0c9130123ee3d4824a91e719c429a48f18cba13d46988d4e8f531a9c20787a9094a09323d4c65d081e26fa366c159238909f6175827d0a9e1b5a353c5030cba1ea42d541238d4e1b340918d9c8f5334c42d284d902b21ea46ff445b82b60554007421b88b6086a470c5e5169d22be120876e914311544594899a5264cac0a447b1a52602d236bc7b10dae46241cb8f12912b4884125440182de343c30e82c708021ed21eac8d907aa236432886ed035116e669888d686f312b4161807b06f216e2448c22b0b1a34fa446c10726e51efe32886ec8f4f0b3430b479d85a234fa3cdc1610186009a377c185004d1a563bb89db0ddd15662ac84e2890312041e1408189020f0201fc03f010237ac0ed40b380920392020c0b300821a523cad0f712a50a0e0fe82828f2302cc3a44695809203aa302c1250d2a49921bcc15103a23ad21a9c0a50f7d0d2e30285e319ce145c1a9834b211e0de23c3c601253919fe33f89248ddb48844c944bd897a1bb2189c2cd00f60c4c39286fd0e222aa474992e286274ea41158360853b0a74189473b9a0a0c6439d42df89760b7c7914759809223623a5cdeb0821030e2ed85dd01851d26226928c89d7127c2758b128e7b127c79d419f803a06ea067c19f019d175e30a80a5027e0aa21e6c3cd0bae0e5c1c98ee28baf42cc1cf8ede8b7f12042714533a1de0302183c5f90502469492442698eaa1bf4134427d8bae1cf41838c3d0a662f443a4865504fa30dc2df8992860f14cc5e8874905ce14cc1838bd08e9314cc5e8827d224630da39ec73d14a916fe11d85be8a671cf452a8533187e194413e8c3713261cf452a8533187e194461d862504fa30dc2f291eb0b02309239ec583187514ce5c08533221e091c166873d1d06190c3e187c90e221cac0f291ed275227540e8822b03e2120c52a473d8a6630e42c78c3a8ac30b342b082b71d22161c8ed87bf0cf202847e64703854e13122ebc049158114ce61d8d310afe30da213c5d108e6060c2558427084610942ed85d70886436487a8411101a18cc31181bd0f79079639587030e3207921e6c5331dc9054e44c889511460f34449414f8cae4aa205ac153029e02d498846eb8dd60e3c1ce8ede8e5f0bac02f46918d220e0a390c15902b63892383d30d12a91bae85483971db9052e31282eb00be0e940a582530d711b5e1cf83931e1d0ef62b18110865f0cbc1de46cd9d9a418c1ca905e8d4f3e6475583951f390b962d38e12840f0a74172820681db022407641a18c720682349cdb101d919ce14e82e48cdb2bac23e4617814a476a309c627093e26a22e9d2410f4d16fe1b0824a86bb178c312864f23d5096e12d835c85c719647fd420785c6081a2ddc58f11b10b9612082e513ba2e722cbc8e12465164e0fb91168ae326e4375434b86960d4c90f456b858644620cfc005033e07f47f4455d863e) (ReplayFast.packedGroup 6 0x17c28f8384816702cc30881d7052e059c44440af8422148202fc1d7009e33e40598611065a222402f8167052d017e2f3804f0896003431d92bd047a261a027c0b3001a0184226827708a20edc34b8237007a013c02f8025062a4a2c9bc8d810356347405786ad0cce061c0c485a1257a1a1202fc6270846017c0c9861116bd017e11b81690c4e184413b84510a6e0964235920f00be0a1c0af85a101ee06ac0c3868f04324e0212cc62703270f0c7a240b3801a082c05986270c56081400e89af083902ce10580fb0c22003421185e7032612a464b82590165064e0c9841c84b312a44d7423183ae4a7c67c851b098508862908193803a064a105c0df04130034102c23d00c21e3a0ebc259001a4a2c94981d683b74cac22741b3808a003474e418ba5261aa2091c73b1a8a351c31d4047817a011c2f040e580a24c6a06dc57f195901e60248adc809705640c540198c6618b408182bb0306055400c84f71bed0066319862d02060aec0aa81830c7208c4006807901b606cc15984f908e6006490281db040a012c00f838302b2055c0c18473039a4cac13a81bf07761cb41468b650ba209fa025c06100960f2c18f83830399012e010802501ca0e0c02581bd0245076e0c1847309f2083c0f690ab0df106ce319862d02060aec1d840db8c6618b408182bb0306140c06d419798e2083a06dc2bb0c6618b4081867100f205540c1820b056600349ee847309f20064902890b00d6041c0648ed320ee0e5483840798c6618b408182bb030618e400681b3032e01e42c8826100fe076c6da801f0a060e0c24340798c6618b408182bb0366065c0ac81830c7208c400686ed0aba0e0c94983c304121b7403c80c105aa036c1104209857618cc316810300b6060a0d9c2bb0c6618b408184730305065e319862d02060aec0ac815703060aa40cb84f90b22098403f81db0e5a007c6e381b704e248120cbc2bb0c6618b4081818300f318cc316810302aa128c118855d0a0613dc6fb82b3078601e410483e102ae487c0ac844d08860d040d98793032d0d0e5548902866f109425a83d7092d038e32984d901c60932180c885115605bc45b41758cae3dfa093caf1120500de19b82cf02ea24141428127120e012408d8aeb11be2424122846f11fe00a44818513006e2404313829f0601049e0ba8905066e364c0934337859e05d4482890900ea0c062c188a88553012415442cf82ea2414180890d12162424167802912050cce3208f8086030c040ba8904864b029430c4317814a1872180c3010f7e22a42c189088603092c48542f782ea00a448242cf859e15fc3d285830e22002c024811b0602491c3db872b062e241444d8e8b06ce33fc48c866b0cd2074417b43178afe01240058583059e0504180c11b117222a474580c5062e4dc2167c5830afe0b3c30a863d2442045445c42cf8b0215fc125893880df11bc336403f850a00fc037865908e222cc18088bb0712158c1b68e7d22d2203457582a7059e23042ff8473077222c2167c8ab114e22cc2fd82d1059e103c5ba4301807e11c44598285228e11cc46088bd116217dc287833d0996091457588a680df12945ba403f88e6178c291825f007e0b0c6f584a700de103c03d8d6b0e6a4a52037c2c30a460a141d583571c661a5c9498e6c807f196412f870305ce2bac11e87bb0b6613ec238852306ae0a141d585e300de068c17591850602391c01f43018d2e0c041c4854d0d210b9e11e876e850b24bc17382d5050a24cc312829f0dcd0a1616a8049023618f41428325121e0ccc2c78d3112590cce2fc82451d321e743e2822b0a6a1c245978190864b0b9c38186e685cf0b9c2c18581115a488449142e78092046c4478931066624cc192890f0cbe0b9a199c2d50ca20c2c37342e78b02248c7df8583124a22b416a82bb05ce087a192c88f0016491c22088f883531bac0d440bb868648e2023c0bb008d0b0630682c084ff141413f42e78c521bb2142c28505ce0b5218bcd310d250c2e376824a85cf14d40a0802913a20d3c575847e850b0b54173888b0a6217541f6829f050a030459542e7822a0b9c44580758cae1bb403a42e79e0e1b92171c0a5248d0b4e1ee8214859f167c44885b2853f195c4c986ed020601d2145c2850cbe077a142c65f0dd909c60c1850309b5077e11f923c80eb0fb411e80748197134430380ca836b3b3c1c78ed08197134406581df1c4a057c0da41df81964aac0ef84d1093613b41ba93290969077e06584d11432077c13886d9066509c6268849b0ba21244024831f077d077e0ef836e83c339ec1c88e6a83bf194c2e481df02721d6a0efc0cb036b134450c8332819713440aa815901964c120d4d0b7215e0e447724179878a111a093c127121105d62bf8908825315fc45e41218092046e0d481098212048419b88d5005211dc08d833702522352090c10902423d84094c0290251048646d833704962352084c1210212232a090c33701122352084c3c50212234c0148f6082130f1446488dd08060dfc46a8109022a11bc46788c506160b3416b8121118d042646483c506fe2354201810911b611bc4678d3105be16ec46b4109919217b4323888702120b4c84a88c7096e19a4468412991b211dc0ba812902f106a646c83d502f316044654175866e14d446a4129866e235446683d511ba)) (q (ReplayFast.packedGroup 6 0x3dc40d40d7809203243e681930fb1018e3f880d700c61f8a06ec8171c1e20aa031c0dd016603840318177005204aa0bbc06500d221bc156848f10be11b4433412b80ca01a42bf886d055a11cc42e40638166032403280630eda1b2c38c802902ee15fc0958473009234120bbc08d00ca019c42480f38f2e20da06bc0e10192019403480f310161ffc28a876d0e32035a079c0e1011a03cc18181ab0d81038601b80c90f9a038405981770312062c23988788317032c3f1418982ee019403181890092032c08d8311128d0626070806500c6218c0c587170d920c6c0c4418b81c2383c0c4417781c203cc059806500ce0c0c360933f1c1e0ad4163817703130124411417786061b2c3c181dd1c4903ce04687d681c307bc059808d00ca019c06e80f3106e21243cb87170d920c0c43a802901c221ec01f88d881e702cc046806500ce03cc0bb8657031620ac40b82b51ece4bfc0c4418b80ca019c3cb88150b0208d4417417781e6383c0bb857f106905de05980f31c1e023441580dd00d2019c014890306061b1c36485810e8e1ca44178e4d20fa1fa41a5882481e7037403480670e2a1c5c3a386c90afe39343f4817701e6046a0bbc08d1a62211418180e110e503ce059808d00ca018c18d8d31108a2174181847310e50376064806900ce201c06b87150e8e15fc72688031a621fa206bc0c9011a019403387f50f2e1fda059c0c91012023442580b310ee0c0c360933f01e620e2064c0c910720234064884b0092208406b88111c1e062c38880c50e4a1b5442b85811101035e06e80c9811a032406b81768313209c1668824827b44b49b283c2825b058409e40d781ae075409683df027a06242b580d7025a0f7c0ea806900c63ed40ef846f02aa10447b88fb309ce06cc43c41df81ae018c034812d0ad6075489a8fb4831301a4096806301ae348c161910c825b07542b580d703be3d1c096813d82be3892096c2c31e8e018c0338d1302be3e0c886806700c63d1c0ae8f5d1f12344c9088189025a115409e41df8ad63a120eac56b01ae0194031806702c20f7c7428f64827b20fc43482cd1061035e16185e301ae193c3ad80d70c9e012409e8d8100f60754081820503be161442a41df80ca01a40ef82ac840b161442941df83be161440c41df8eda1c647078585105d075606b864f009204f46c0806500d2075441a886d103e383c38b81030ec60ab442e41d5827a01ec847806500d2019c1e081ed20b5035e1619119027a360432b810300f6019403481d5107621c442c8863055a1db42c2871910fe383c06b882283ab0b0c88c813d1b02195c081807b036606ac3a981d510aa160443741d580ca01a428a84b70eda1d8c38c87c703aa20ac41e8e0f1ea6105c40b829b104d075603280690a2a1db438c80670f2e1f4a0d9c06500d2019c421886b1206251c7468796827b195c09e41ab80ca019c99f81ab108221c43cb883283574cfc917806500d2019c28a848d0a0e20ea0c4c15d2422178c3018d9b065d04f609e82c30bc6062431d40c981920b0c57a81899b02498c0aa81ed1b0205740338d6103aa058470540c98f9e161c01487e6811b03240c48473054606ac15e8181094e1ec4034806715ea1a14046869e835703240c482a30366046c0d586610f9e0aec2f186d10f9a075e28887de836703240c484730fb106ae23987d9054606ac0f784730f9a0af40c084a70f622bd403381e90d0906ae0c986c5244a1d5c08d80cd1c39064e03280630636046a0c4c0c9016702cc014887c81e7383c07940c98fc603243f7804900ca1f7c0c987d908de1f6c142841b09664eb43b4876124ba06220c9c11b00d20194156876d0e32383c3e9418b8d42383a07bce0f1065032607b80c8831338243f440f781ee06240c5861302ed062e3818a66831305dc11f894d25b905de3e781378b061faa07bc2bd0cb6178c3ad40c98c4e032440484a1110215fc374887c81930324079c04910410326064881101bb160c44040c9819219a443040c980ca018c18d86c1267e383c41c40b38afe2202057c365076901fe08d8aa9006d017e1a1811a8087017c255800d0416054403d8423183a05340bb8d29008601fc0ac830505fd01fe211805f001a010c21f806102d202ba021c20b0085017e11e805f026e003410a405f8086197c11f80c88087013c059804f018212ac237807f001a2d9402f804300f64a5202fc4ab08de00344164043809e01fc175846f0552108c60e811d03de0d6c02f80430f123e5a059c46f0182108c60e89eb069a1be203fc46f009e01fc05980c080ff0f3c03f80b38c4a003432a821f08da077a03fc60900fe194406e407f88da013c211930300fe06cc20483c1016501fe0798189001a179c07b807e8313176439840f38bce108c799930308da013c30480490c4a00348a380f301ef12a46bb40f384aa060c154800d0782427422288fd07da09ac47a8221160a03cc0c540c982aa1cfa059c2a9030603040648255213902be32f81028107026c0508efe809f013c006821080bf0ae460e404f809e108c02f84090411017e00681d7009e08c430884230bce017c60e844f0c5633e4110801f25124d6a02fc231001a1f040418204809f06cc11881d70c22108c2f3804f19f2017c057818f080902be02f81d7009e33e40068231015e02cc0eb804f19f2) (q (ReplayFast.packedGroup 6 0x1069a882410bca178c020823d0f41010607e80410c6a171c2e5862f0bc6179c0db934302b2059c8bf847f0b4e1422020c1cb056618d42f286370c5e178c2f385e90386082402e80410572048a02ecddf09ae01746eb42098b86172c14941cb8bc601a40e5800b1bb9072e12082b30bc6072c3cc80a51bea014467d82770bce0b2c2d38e9b044e368c9a9847f09ea140c74a8db907f6026c10442cb9d1e33ec142934b23de0e6c73542b3837a09042f185e7056601a40a782eb034638b215cc6350c6e1aca159c1bd0bc638fc0528068855f15fc3ac423188a608c2132c5ed062e1eac8ea87ad0dfa02945788d691d221e9c132819909790aa673f82a908720cca156c467134236120bfc5290a4e38da0a7c17f029d0aa605283a884e317ac47b417f932a19dc0a7c0e50181047e312811f037503ce67080f307f23e32072c0e5029e13640a7817f029e05ce50c84f8829f09048a38673027e214430a865512d211f4304814f07fa2b44258910a829f19542d9413d8092189409e410b809205cc08584e104e1042e698910902e6059c5758d310282195c01485e5029e16944db92a7070a16b493082a90216138c91b82c51e0e11da085d08f0376059c0b2846f0a6214d43cd8335018a046c14280370346091c3bd8bab0216252a0a7c14f0052104213ac10b091105ce0b9802900920904575827508de180c15485311a6214d42ed85d50a320e14235879102ba1264156816302ae0acc0a4841f101a12bc1ec82ae856705cc12082750c0614c42ed8d310a320e142358aeb055a058c0a08535055248ac157c1a30dae0a12156c65712510aa632b81c3055d09d61388d310cae00a429a847725520d3c2084271828200a4138847682e723cc0b98657211e16b45758af9039105ce69885350cae16b493c865715d6423c2d681410052179413a81bb0b4a2a342ff8e2504e205cc0b18d9b08ed09d632b85ad00520d3c23b82750b490a7e840905309ce41fa143c651050d0a5e18b90fa824f049c08d42918c16029420040db879e09c203cc079052e317a03cc079052248844f7829f190e036c7df865712f9036e06d8ca70dda0a4214fc0db0112329a148c29114f50a5e2c08cac8523160c656410b8a7214ba03ac41900ea03541488bf681ab1944185810b018101d681f8297128e2fe414f84bb17d612dc5f684b100ea2fdc06a8e2901822fc430884eb04950a7e03a823d17ee03545f98bf90bea0a5c4a38dd115a216341fe85ae8537195c7ac40759c522fc45fa807514890a5e014841881ab2fd42bf80d4852318945fa8e2917e20a7c0148feb08ee09d62ff8274851b138433e933284eb451c2d48665085e1084270846a821719447fd8029021611e4138c27104ea451c90e936f09c2058c5af428b8ca2169c143c5750c9509c61388651050e14c429a844d0ae204b44a742878c4a0a1c40684490a690a1e0728049058909fe1cb838f1e4109d62ff80e50c1603042e786bd18e9039607286090bfe09c6014847c81cb1d3c0148ce908f9018e03180e484d7018c34a426580c61582130c06304c9096603182ca84ab018c4ed408b80c6022a11bc063254108d6031831c8463018c6e6422180c61ac2108c06305e1082e031869c8413018c980420580c61e020efc06325d1077623e804f08fd075e0b38a1883ab15fc4fc419f833e07220d9d289086a07b20d5d27512cd038e20780e2832b17fc92b86070b4613d435a85568327258c2bf895e83172a040c4c583197505de2c08b8a817b118405e413783e607f4863412b825607dc0fe8dfa825737040f98dc481e7338439981f7219903863178637061e1e62023c799008d03762fc8e2081af00a437c40b3930200a42f94069930217cc0148291135624fa033c0c506f1019630a82ce80c7018c2bf80650f5a035a032c0490e220372031c06301660bb4060806900ca019c070888305c61eb438880f280d3018c00580690f1a1ebc30e406980c602cc17680c101c204ac3f480690b6a16f419287ad0e2234c4059806710fe47b441a406980c602cc17680c101c204ac3f4806900ce15f42c6813710fe05dc3d682e282ef02cc03280670e221e5c41a413780c602cc17685328257018c059806900ce17bc726832510fe1eb42c1858100521b0c409885910f24884181880a81c3018c05982ed0182012406b87ad0e221e2c8a387e901ba03842c685b681c301a4033812a8167018c09b80e1001602cc0bb8e97105102ce0318137016604fc2bf82e31106381c0c4417780c604dc17180a501c202cc0bb887e81c3038405941899f8a1fa20bbce0719fa1fa209bc0b301c21eb43888049026e1c442bf80dc826f384440f412b8a2615f207bc02905150386031806900ce14d4922800b049606541e9912e81bb236470788368167035c05987ac81af018c064c00b0c3902ce388804901b9018e09b80630f9d023692793a880c702cc064806901c2012406b817708de018c3ff88010fe61fec09591cc80c7035c02480e1011a046c031886b10820c0c360933f01ed018e04687d700c6035c05987e300ca01a4181816f0d821b2491787291ef6122a0bbc049023603840bb81d70fb105de07080c900ca01a43ff87f9055a04ae3b687191c1e1fd206bc0b308e602cc032806901ae1b04917933f02560ab4246841b08e2216a095c04901c2) (ReplayFast.packedGroup 6 0xb743ad801880d70c24142401982e201ac00c80b312ce053c06d80fd079e062a07ec0b300d600644b3814f079e036c2c380fc816702cc03580c1021a160c08680190256048c91081768247062400c812b00d60c5c3d686fd03262aa406286310496048a0c9c0490256043400c922120b106262bf810c825728dc0598a4900d6029415b83170f6e1cac9d480a1101e1e9c10e810d0b2a077a086c12b00d60c5c3db872b0f5647543d987430f5a1c4437e80a504ee17b40598019023a300c5d68a8327521e9c6b4822d045e0fec024810d11b207c4578417395e2091c0f3412b825632ec00c8173095602cc8358049180600641618bad062623620b9c02f003205cc9af8deb0312012403583170f5a1d5437e8019155e240c1548b96831305cc0958431175105ce03583170f6e1cac3d591d50f661d0c3d68711014a09dc2f68019023a05cc15b93a90f4e35a4050822b043a0fec08681d1090505ce0598c02821b0b348f682b50b7a0944127810d0d7e4aec38f8205041616740298546825701ac44a801881fb2a0c2bf8a8081db491c3db872b0f56475474882b71ad24ea43d3822301420fec63540b380d603944b38049016603b456f8ba901fa048e0358019001632ec9238e8b0f5a0314388837918c903f605980ed150202cc0c480ed8b0e22d411d801906c21332070c1f91ecd02ce070806b80d600649108a848033006407680b30256161c024811b003203b401f80b280bb0cf414240198032053c09181ab00ba0c5c4b381d3088205cc07e831703261eb20e9c17303aa27d202ec0a50356006402e89c7054a01d2091c0ed0052048a0d5c0ed009206ac024801900ba2adc0a7896701da074c18b87ab0f6e16148ea872b159a103c2528aaf24aa2a446b44019803213340f04019805e07840e9805d062e04842c387b701da128c48a8897116a0bdc0f28967003235da0f3c7b70e561eb43889255275215ec8f641e181da00a44af41ab80522b7a00cc01904ad064e1348b9682e700a4076c0ed02e3042c0c9412b8216257a076c05d0256301402e8049156e271c7df8075180616042bf8bdf1802364c076412b80ba0124095811b13e632dc060831702e605c44b3417380ba035465a41718882240a095c12b02e22eb42c18141146d05c60958bad0afe2ea2095c04902562674570816f00ba030400582b712ce1944148412b80d205e427c81730a4604ac698800b029e0a1414b89670efe1edc0f282cd056e267c563872b0ffa27dc17981710b1e08742c5821082e7048c0b987fd13ea06ac2c3814f12ce15fc13241ab82460c5c3d591d513ea161c4c6804f13da268c4b3828503ea16dc4fb858d079105ce18b87b70e561ed43b5844124a248fc12489668257002c99d8db080bb081c02e40fd9f7e322a02ec0fd00ba048e0e9895e80bb03f402e8cbd00ba244207ec0e100ba03dc54240e181ca448a02ec049023601742388473050a03845a089ed190a091408584e9067a326a070c05d01c2225c47482450216099c4af819b007d038602e84731289017602e846f054e1a6a02ec9530356257431e84e309760a1470482a712c20db41c49166808308f416240318142077a017c293006200bc02086370bc60184949801d042a22fc0f3812a806300c401780410c6e179c0a7805d01c24a4c10a8d2b1c4e37740fe88c081c3179c0a785e50bd2175c4bc405d8b1a00c4563802f00ba4a4c0e08157001601046958e271bba37d45c18d7480bb179c0a7858d0c6a18dc2f4805d096203f406280e11bde4ddc0a6815d0245038602e8031008202940b380e081fb00c401780410c6a18dc2f385e925261ec40bc80fd1a82001469b81c11a76086401a4123806200bc02085c30b96059c55680e081fb179c2f480e880bb05cc6ef40319bbe17942f185e70412103c1428e3f06ae38c4005833a805f09cc01780310bc6179c104846309ea11d2017c285006212c42f285e30bce00bc1ab805d01fa0e6c1c8833b1ce613d46be82be81fb0a142f285e706ae048a017c285005e03f2091c0310bc60784113402f8062178c2f3802f0246078627a847e8247179c2f1847f0bce1794142803109ee36ac12a8e6f06460d7c2198d1f1a9607840b381250245095601884f71b56139473980411c3202741e2804d07d2102c3a6825502ce3922017c28500620e546ef840f09ee00bc74083f11b66010470f804d006209ac0b38e50805f36cc0208e1f006217942f3832306be10cc6928d511baa059c092802f1ca100c62f385e50062178c10482b306ad00c61048de105060a141398295073a377c6dc85e70bca178c142840f0676053c1ce8031008218bc04d82b90b5a163420686890cea1ddc563826d12f10ae60208e26852b178c2f382950567103c23f4295852a0acc1f98f691cbd0ace6f08da7052a010470a8285009a18d42f285e30b9239ac1358e4502be124c6c483291cbe1214034856712bd0a5607e8284850709cc74a80411c460a142f285e7072e0e7473b8e670e360d5c69383c505050a4e020862f0b590a0e1418dd884e708242f285e30bce377c207835719da09cc0058cfa844f396c731839519d90826020934e83c3373c6ea412b808204ac68a8d0b03e234420e5c55115f200941c24123808238647248dab052a347a07ec05503c2017602e8dbf19e101761c7839719d9)))) (q (q (ReplayFast.packedGroup 6 0x1eac2858521022e06240a08018837306e412141d1815e103c06d80e5016601240278ab901962bba076c0db009e03b20c4c06501b604540578351029e010c0728349243e045c00c81b7062e1eac059846d08b2088a08bc627084a1e7c0bb8f3f022e0622021c0db009e25d42c180db009e01944328043117105ce6c58018829f053c057865d081e16ac072860b0c1e16920a7c0e50c2221920a0c20d1955045603280e5015e04546d680c50086036c02780a502823594076414181b6082a08ac865015e0a142078a0100b64a4c35781cc81ab109400c40af815e0194313861501aa010c0e8847c81ab036c53340af8166185405780d5022902be00c806501ca0c5c0598049009e299c5678043079e1a2c0578581182a05cc5de40af81ca0c5c142804f015e317206dc0db00c902ce10380e480cb01940a0822680cb085402789190fca053c4bc8905059a01940278121016608567ee82270016013c10a894880cb02942f6822703de185c1a983470cf20fec03242279fba00a413841738f5a1bf40b94223809e2fec4cf8ba0842b013c0248d051cfe0482105c049142907f612e8122815f1eac8ea87ad0ece02bc26091cb0ade437a076c3f51779032e32e821480cf12d400c40658142082a027c4f90bd64884033857f00ca0abc12f8319062e1eb437e85eb137a27c4554804f2731019e2bf8223093e189c1578319062e1eb43db85eb00ce013c0a7826903fa3262033c57f12b201962bf80cb00ca0c6418b87ad0eaa0a147258223055e1c4437e80a50bd607bc2bf822700ce2bc44f48805033203b433489ce844f48844de406586320c5c3d68755050a392c111849f0c4e0abc3db85eb044e15fc03281fd973207940fe807480cb0c641578227062e088c2bf87b70bd601940f286691239089e2bf80cb88a2088c30a8983019611f2111c2af06320c5c3d686fd0f5600641118af1044e14941064227844e0c642f5804f0fd9089e18c83170f5a00643aa8285226209ea111c5eb0632029418b87b30446013c00c82850e860f142bf8ba30be202bc9b18bc9178616dc286836d0a85088e18c83170f5a1d541428019226215fc5cc4215862e1edc39593a90b621e9a109c491003108466fb8018841b17c419f420b843a077a057c7ab0ebe47543d6876721be1304057822924d102be20d845724ba02bc8e5420586d20dac03c410d823e0c0407a40f786720a1206bc23b06c203dc06b84c481ef0af411d80f70c5618a4187932b23f503de15e823b041a4af41b082ed0d1e05a41db85a1030e035c99a878526c1035e31382fd250d002e07b89d3054e0604330829d021a002c06b40b981724c420fec2bb0cbe04aa0d9c0210eb9062621284a714160622046c08d17ad062625083370291012e26c804a823f047c0c48399071a3ec487481fd2289062610281b307263eac0fe90e2823f047c0c4838f227a43840fe8fa88313453487881fd1f71047e7d7914303fa439a07ac0f5216642fc1c790ac81eb03d48578393215103d61cc838d216d038e08583568097042c23885ff00961964303838901c6082c2d940e3894a038a025c04b08e211cc99584f51fe2169c08f404b8a0613d450c85ff09ea3fc40c4804b0b4e140c238847301ea48a408f41b58422084c24281b4842709fc79442119e3a0e3c7924189809617fc024862519d20b140c441b3a1ba07f47d241959d9e121478e404b832a012c27980cb08e611c425384fb0bfe37fc02486390bfe189417481e1042206cc1094211850a4a4c19081cc809717fc32c804b05ca0932105c20b03861aea105c47306ae08260e68284832b06542ff820f08e211cc06586250365081689f83932271065623884732526047a09ec2c30255047e06585ff032a2bac08f81c880cf019c55440db8c2a036c08a402f805e04f208fc02f023d0806017829881cf00bc07341b3805e06ca0ffc02f0fc102e601780b883f300bc38741f5805e2d2a0f3c02f0e950786017869083af00bc16040a9805e02a20eac02f064d074e017932283a300bc6f541c5805e4a220d5c02f05f1064e0178548800f00bc003418f805e4c620c5c02f23d5043e017810e831300bc2804177805e37ca0b8c02f031d04fe017855e825700bc31d4123805e1782083c157029103f600e801f0a410396147800a8183127c00c400b80160302059c14f01ca03f40f780b30f6e1cac3d5870523aa23b43f28a2f12323644881916f0432098207ec14f01661eb437e87b70e5623b451788b920722462072c14f12f1002e005813f11ed02ce9298b70801713e405980e5027e002c07e82a312f225a40918019057619a4072813f1a0a28fc92987ad0dfa1d541bb8c43020e0062091d2530f5647540ff83eb1add041e0178627093e12e2059c0e5027e25e4005813f0bda186c3d591d5016625a2005c107001608ec26782fb0d6d043601781810cc20aec8f5807b0eea498c945400b820e002c09f80e5005e334c0c082bb040237ac7d0801903ae0f0463c83ad1d11041e09f80e512f200bc00582bb01fa04340e28019020e491c3d68711111a00da083c02f01fa043415d84f9038a00642528cf51c3604fc0058b03020e365a086c00b027e26b45028245248e1eb43d591d5005e1c442f682bb038a26ec00c8c9f1ea60b5c7b3857924bd03f6151811a816700bc15e865f047e) (ReplayFast.packedGroup 6 0x54300842308524f7462c400788de4f72000c015021a1804674844308924ca400080a502c2045a000c0150cae047c09b8ffb021a0054300846f27ba012462c8e1b020211cc00186710306113422186dd0a6e0ff421b841102be0f141a4854b004e029c05f81c5058a07bc04b823d000e01cc000812280e7153c33184d48003050457f8001043208cc37986f126a64c846ca80731f0505067c7909105c23fba09bc01508de11cc00185bf0ce24ca402486dd0ee610442a582c5047a065a091ceef0192440208fc01508e60d4420841178112084a06bd329031e01f48e2815901ae48ac4fe410d802a195c237810b0006043413b80fd07fa01243388115022e255c4bc8a2f021224644b4824509760c1c6a181a51a65045e01e810380f2000c13b814b12fe25ac25d810307a213bc3bc91d51b22246a081c00304ee040c3b286a50f861bf446b8fd511750436575810c822b0a9c391410d821623b401e8aeb11dd03f6239801481f723b401e88ee81f3034c8bb40f588f61964076c47b0f0e188a075c3a30509039e1d0828481cb0e3414240db87260a12069c3950509033e1cd828481970e7c14240c9872e0a12063c399050902e61c7828481670e7414240ab86da0a1200cc493003102a624a8018814b125c00c40a389ba0062045c4a10031022624e8018810f10ac00c40838c4e006203ec6250e5d01a6381801480b31514142404f9aaa075a025c52304d90116066877c808322bc020876e8077012c01d8f8503e23e4201dc1370b25000e001802f95d6005200dc1a905090026995844f08ed000e0218009000611da004c003014a00542ff810b228e010c32880490c4a0a1401780090bbe10bc216845d0e8a192458d8721008a07a400d85a700fa00ec94986711132013c02c937120663f4202cc0cf02221b842b18d04809f27141e883bd060100ee3289147002a042c2ff8049014a1084312802f0012117432481c70e420114001842f0bbe10b403487451636006c2d3807d008610440f48285003201640d489cb0146443403b86ef050a06a4228841f007604740278083126a15cc1fb816d1df23b2477f8ed7042e078a02cc71d0376072200dc5ff0ca2188c142810b0086189400d835704de075425689cb0799011600a8625008600344068175047a0b4c208402f83ea0e12004c0150bfe19441464003802a11bc00a8721002a17fc92b9147002a17fc1c48285014a01a400c810b000638942588009088619c4044802f0dae00dc02c841b008900be2ff828b032100260528015228e17fc14280690086000c0968e25096200bc1c4810b0036104425483e500124a4c20981b100b3012401b811b048e011402c89731ab625d202cc0490236091c6ae88e4808b244c16488e680370a140ba81cd01ea070c9498899016500262ff810b228e0124312854b0952376c02283e4800700542ff810b228e012431280590886000c0fc87c1003603f40fe4003802a029421091470bfe0e2402c867105de110c04480a9021601246598285058e10dc03480190c4a152c017812d02ce064411e828b058a0f342cb82ad023a00dc08d8003010e121482b829f00123b5a001c0b90072031c0019073073e3b42001c0ab090a034c00191b1224e1a8c0ec808a818f0e4c1cb8f2d090a3b5205cd23b090a43941c990ea80b30124052914707120a1402186510c4a01640e1929300c200740f6820f02be2264162821f08220432059c11f0601016600a80a50842451c2ff8389050a01a400c810b00860124312814703521044145802f0a9611940968167050e16340228ddb082600dc08d824701660d7403b81e90852061401d8205009e24d42b983911df248647648eff1dae085c0418b1e809f0e5c0da403b80b200ec0da839d123e468c2429068807724d42b99011228a013c82191b520ea0fcc01d821702f502ce4e2896d07a21c1c287836d0ac617ec13c4045808a05140ff40a5a4ea005203ec0490c4a02e40cf80ea80d3005403e810b00d2299a044c62502e206ea03ec015228e010c39e807c80d301a40738015093e18944d480490ca2062c20f804300fb137c23b406980ca010c208406582ea0052027c1e92251012e8638f7903e6433a021c04b002b0054034403d8ac60a1200ac06509f2022402180b301b6060c02789c500ca13e4024855d01ca029413b8179086e185403e80c7070a14dc0db908d210e42bc0c381ad08fa00f436d86df08a211a437b91ff20560d1400a80f8818f01f402180b301b6060c02789c509f20a1430a81a9265636ba03ec0430166036c02789c500fa031c032804309f2211c1a883d30166060c14280610799031e032804309f20394024855d06a2487c0598183014a185430781b7097e36ec0bb847d089a03ec12d815f268501f6032804309f20d4405980db0306013c4e280c90f6a1dac07280a50196421c06383fd00fa3dd427882031511031e032804309f212a406580c681b7010c27c80650952032c20780c700ca010c27c80490aba02cc065806d1399032e27c80e50c2a0b9c0ee40afa0ce466c2429192808702bc91081e900ca0394057811506a20d2490f80ed0086053c06d80b3009e19dc20781d1037210a40a08123022e292c0658a948283045407280a50ce2024208bc065008603b4072831708da013c06d80af022a0d441a4921f029e)) (q (ReplayFast.packedGroup 6 0x4562079c15f03d603ca0b0c161029104be07e814d023203b409740198032058c08f91568353456c3388f04834712cc260897082bb029c4f3410382ba01740b4400b8016040a0d0c00b04a5005614d8014833f002c1e8419780160ec203ec00b00f900fe01f8014832b002c13e418d802a002c213418980161c1a0c3c00b09a9061692b8014830739c400a40d1801603420c0c00b139505ee00587dc82f3379400a417780163bda0b6c7bb002905a60058a2e82cb002c3b241638016068a0afc00b14350576005884e8287002c987413780164c1a098c991002904b635d80148247002c16241198cb20052085c61f002903c6301801481c7180400a40bd80163052059c00b122501d60058074813b002c175409b8016060a042c00b1231018e0058916809b002c48e40478016246a01ac6230029008600588aa8023188400a40078a5204da002c06d00223fcc80e800703823f9c7f18219030e4a4c00291b71b1e4d248078537108e47bc1e38034800f0044026901d0042018c80780471d7e02cc003847680c70d8c01080bc808f005432c80110b65008603681c11fce3f8c0c380111fe6086480e9293000a46dc9a48d8f0a6e0e24807401180da06f47f38fe3030e070c024809b0d024b0c957802108a202747e0801102364cbc66b803680430054005806d037a3f9c7f1809b0d024abc04281870542354c07180ff02ca058c010901b2006018c11283f305b6187c08b8047202614dc19840e39f82000c00a800b00da06f47f38fe3030e026c34092af0022400c15082ea813702140714007800e4022042c06d037a3f9c7f1818703863afc04d8fd702ae05640aa8fc1200602147e540e380da3f8c0e18a411d7d027623480bc809b02f400a806d05423fcc75f809d009a118c80d80e31fce072c7f1901f043a0fec0ef81ef03e2478c7f640e3834a072205bc0a713c9024e053889280ef002c0914069802a0a840ae816500d101c632b801480db002c00a804900ee3ff405b80f100da060c23880f5071200ac8b2406d80da00548af80b722ee02e405991651e124a4c030801f0a6a012c1f78cdf070501b607880b700ee3ff43388f09005a19c4784811d02b601c47ce87b9028604c40364071802a024c2648683264201c41e280e281e3005405b812d0cb203d40858cef0dea45940788015016e04b407a8659021633bc37a91650232457a085c015016e04b407a84710216057c8af40f5802a11c407a415f816e01dc7fe804900561e8c8b2410b802a04b423880b700ee3ff4024810b1a9a012c0158a190dea4592096c69b016f005403b8ffd014611cc083816d22ca057c033806b016e4a4c3908f9d213e04940b4812d029105d6099812a82d3002c38380ab1139057e083816d22ca03c633880f0820f353400a40b7823e041a03bd17700ee11348af80b326563c2203bc01522ee057c71d804901d205a430086230cb211dc22f80b722be339c059804b1e120fbc03b8060816f1d2465980b711c105a60af804902d105b6051838882d30e241c280a31d65057e8b2932b01e101b603680a8823302e48bb4115901a0052053c0a7005e053c08a800b128e01d44da89a50ef24754791858d002a042c3dd8118829f005408581211292161c01f4141a7ba1abc1c1801f065601840a08212814f029c00a810b129105362388014814f0054053894708e2250a0a5c2a10029029e053811580062542053c049001601d4017857f11b22cf49cb86fe80170054153811500161a6a039c0730296036c053414b9e523c942428ed0828b00546a6852a822b05143388114825f03c43d1812e828f008440e4115822a00520a2c241002a33a42e882a7039e06840ed41418d5e055405f40cf81221a5c06386aa807700ec04840bf817e033c0a081450166029e0538ed4828b469c242906c8283032c0638194819f033c06580c71e41033e79a80b3235502fe0398573019e02fa09fc9eb014606bc6aa817121b104be78280f1025e45a209bc5271b3d01e64b5897f097601e208fc11f237e25c208fc4c1023d04be0659164824704bc0c1411f896e255208bc10b0029044e2fb864509621304108410d9a7a023425884c102020842083c5bf22e903e606a811681e303c406480db1e1103c607c8f0a81af09142fc82b0817f41fc8e38485238102f675f901d0192403a053cf2d090a3cd2051c46f0029021e04380a3003101b6036916c80d302f400c400b80160052025c04b06f9002e23982a70092002c2538181057a1ec4267830d02d206aa005c47108e638241538049001603a4014cfff00523fdc3d18ff9019219c475c402981720e247fc400b81fa002c024802900d22c5a04cc0870425002e0628181094e0af40a68161094e03140c082bd029a002c0fd8737011e026470b813e8133060425380c5057a05340af86b680e73ce42bb8ed680df01bc85990bf01923b8a037c06f01a6036c772406f9dbe032c85b406da2ea1214831403b8d32036c3554001802a042c00a847300de0004003c00700290006000811f0956043401d8d551e7e06cc1ed8d550226041c04c403b802a000408f8073021a1804338847307fa15542ad858d00da012406b800308de169c0f6835b089a18c41ed80a71d4a032401d40a7916e230416f88b2812f3c54064918a80db00940b8818d00da169c0784073821a) (q (ReplayFast.packedGroup 6 0x5c02281630021004e2038012802314dc01c809d006a00949498043002219c40114035806a01ba022c03301460124357807d03c1005e01980a30092011400b838700fa07d2022c039013a01140378163006b012c273919b006a462a025d18923320324789404580e200942d94039807203f40c340398146012401c80b301fa3294022811a807300e407e8903013a028c0248971023600cc00c804b018a019c2df81a32306466c05c8e5503c2462a025ccd71552040437d91d502250066051844908864f74000918d008e466c0d18455003240f2023c1050ab100e609080fd00724684481809d12e217dc031810d008e17dc20d81a316c6466c8cb864501b610ec3e24047845625c4481821102024b8c38c87c920a2190a01cc06312064684258825f086e25c42fb810d0c8a1f0c3e486fd0e560794093805f05ea00e40508a7516f623aa022c0a3008e03f40b68065047a16341fe80450bf20b4412288e3034a25540c881c91c0a4cac0334045822e028c0228b42808f011c08b80a3142215fc023c0a312b100c605389e8804316340b68117005e1a3402485bb00a600842a0853b00a2013c02585990b360b4401887250e4e1bf43a08d17033a14b407380eb013e08da010c04f009609142cc859b0042485c1ff804680a7163c0264021809e16340b68020809f161c025c58f0096045c05e404b822e0b44122858d0096485c384872705e601c4077404b8b32166c2fa853f00961c4c384804f0dc5012e2fa859b0b32012c29f80530b1e03845de4053848a098c2e2913b109a1bec117866f0162114c110404f85a2091438987190e2248943b887c90e4a48e40568d9105ea08c4179404b8b1a045c0b688b880630bd401882f2808f143412282d10bea035c140870b0e121d0c393854705e6014c018401980d20062021c1c1003100ce0858018804b070c00c4005800a009406d80cb1d7500960198ec2801f003c04d819701fa045c012867109fa053427b814100b20064071800f013603f408b802506ae065c27e814d09ee05040de855b0bb6147422d83708067034c80840258032003c04d819709fa053427b81410086052c29b8033041207040e1815902c60044011c023018e02e48c44023a302036c8be4011a20a3e8c86d8057226d003e0be80190296045c008816b001e028c011833506ae131c012932902aa021c03e818b207605ec6e992ed266d009600c800f0146045c011804900220d5c0a584c70ce2038c023810f031e056c0aa8b1b07c5008e0ad80190022008c256808b09fe04d40408565017d008e00c800f0296004407180230822055c0aa802516360e044c5402580fa043c1f24023801e008c0aa804900962c6c02a402380320094011801f1e96055c02781bd0471015600c8099017e4a4c0e187bd02a1012e05180771d662c6c04c8077265602fa01ac0db01923cd2007c019001e104423b84ab0296000c0ac815b009619c463f93dd0886084c0ca81a302aa01cc01a91c7019246e2025c01908ee052c02480e300660f9c0f08209031a0022007c01908ee12ac00880e302b6003c0aa8211009601ec9498033021e023c1aa404b8032052c0248465074a12044f582012656024435c80b90d2d003e00c800302b6052c0ac801108ee12ac0ab804901c611348e2818f27ba110c1a8810f022a062c0e9813f026605cc061800f030633642d38001015e04440af403382aa4a4c0198208808f1b3406740458032052c1c5403d8a1a0b4412285f9227636441838b7b16c63ba40cc819b033a1f0c0d380a10dfa48e411a9140803300bc0838019030a03c4144814701fd00d603980d3019646d48de848520e900ce35793dd017e02a200cc1170031007604581788033011400e84770092046c051804b003a00644ab88ed010a25a425d80348033012408d80a3009618f4083801d003203ec01e804700f200d200cc1850b9a0064051804b020e0074019896b12aa02ac0a24033814618f402a80a322f200cc25d84ab02f21f5202ac6f502ce45a40d091588033012c31e80a3003a026c255801d02b2056c0c281550ba20062025c00300960614078895a8097012c22880ab12f200f40a2404b8006041c4bf404581e2061201ac24505a2350c5a48306806704b485091790057050c09b402982de011200ec06d029a0e2407e8049003a00a40218035029a1394019810900563c148a8802d02b2426c6de80cd029d00ce07e8049003a00a401a814d0056007407e84e5252601548a88f99006605640d4909b024a224c07b80948053012407e801d01d205340144035809203f400e80e9029a010c014937726aa0b44068811a803b02d401a806d029a00740258029025e140c08e804309ca058c03540b580860272035cf011b92425a025c049025e103c588403580da053400e8119071200d42e7921b016a01ac07e840f009502d68b0915b01923c0a00ec671003901b607e80f4803b03f40a6804302320274079806101da007c1c38535003a01b407281a10206456a00ec061003e053407e811901da0e1c4f1801d037e010c04e9293094e012428180b5027a18fc2d3821b02ca43547cb911d03ee22ea079c043013a4a4c25380fd029a01240d584f50a0602d403082c3003a007c1c180f3029a40dc899915711424542072d14f01ca45420d5c06d008602740b1914f018e) (ReplayFast.packedGroup 5 0x12408b800511ee000c0004005800217ac001c00b005e0194910808100fa079a000c001000a000c1ab811b01d2002405380cd00ba001c805400980062e92002c7d10007000c002889a800700bc0008005016e046c06680110006002400792e501761c0437e808301821d443928115087a10540068ca30dfe32aa006c00d1e3e339482a400f82360044066800316a22d6c0b780290d1a174c5a1800d0106005a004c001000a02dc476811b019a02ec041804103250016007800501360004004815d02361b84074819f000e3f62002c00f0002103c004814d0ede0e2401286e101d20012007c11b001e004c252840f029a1dbc50c8025002a00ec08a803f03de048a00ace0d0d5e016a009c001002615fc0184013801e046c009857f02fe227a009c57f0236004c066800101d206047ec40138002046c4ff8177272e03a47ec4011810a15fc02640098002004c00880030236005403a858712a2002401f88b10042435c0058947096e00f200ac0150042004c08d801100ba161c28685fd022e00fc09480010236091400184e90b82105c041800b02a600345d280178182045200ac0130236004402e8587048a000c01f88c1047a13a445183610029004e000811b002209140018117005e25e404281690042435c74c88e304561f0c3e481a50dfa1cac0e4923905ea4a4c0628d0502d6052408080dd006d004601781170555002e041801c8013024c000c003005e028c04e80390002003c0b1815b0712002400584b702aa0842004c0010072139404d84ab0146056c0b1800f013a01c41c48009001612cc04181750421002e00d918b233619c405c91828013028c4ad40018072139404e80a300120004995867100c2019c00f838302c6047c8cd91830172462a000c0110016000405193dd089a0024024803909ca02740b180370212006400d918d214e401478b80b311ce256c08f802d05b2023412c80dc80170024019809d0146004c0b1800b1caa005c00d400b80721394051811f001600aa00dc0972335004e019804900360dec0f0400b8092020c10880f900ce04e410081308013058c051803909ca00442df808901aa011c019804901060784004801b089e1564100841107fa031408b80a3009200e4272809d00e201fc37d91d50026036406f818b004e05c462c85a511ee09d400588ee8027139409b86a50311004601c84e5014600442df808901aa004c33880088027028c0198011007213942df8083002e0824037844d0026045c0c04013814616fc06a8089010601c40b0802300260292011c13b0255005e02481e08023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35775 : (runProg 6 (evenMask 217) (s35775,get4 s35775 0) p35775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h82 h84 h93 h100 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,Z7139,(R u1 Z3 1)⟩,⟨(R u54 Z1092 54),Z5041,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2035,Z5626,Z2035,Z2035⟩,⟨(R u121 Z3046 121),Z6460,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4715 u117 117),(R Z7395 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),Z5286,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z5749 u117 117),Z2295,Z2295⟩,⟨Z3351,Z6654,Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z4818 u12 12) u76 76) u93 93),Z7598,Z599⟩,⟨Z1646,(R Z5424 u93 93),Z1646,Z1646⟩,⟨(R u108 Z2497 108),Z6030,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,(R Z6839 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z800,(R (R (R Z4899 u12 12) u76 76) u117 117),Z7771,Z800⟩,⟨Z1805,(R (R Z5523 u93 93) u100 100),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6248,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3763,(R Z6972 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R Z7170 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5211,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5649 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u108 Z3116 108),Z6516,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4749 u12 12) u76 76),(R (R Z7451 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1429 84),(R Z5315 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2384 126),Z5795,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z6715,Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R Z4837 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),Z654⟩,⟨(R u65 Z1689 65),(R Z5443 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6076,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩,⟨⟨(R Z887 u20 20),Z4951,Z7798,(R Z887 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5553 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2850 u56 56),Z6308,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3835,Z7003,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4439,Z7272,(R u65 Z63 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5235 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5680 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6564 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4783 u12 12) u76 76),(R Z7486 u116 116),(R u65 Z431 65)⟩,⟨(R u126 Z1545 126),(R Z5354 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z5831,Z2413,Z2413⟩,⟨Z3451,Z6745,Z3451,Z3451⟩⟩,⟨⟨Z692,(R (R Z4858 u12 12) u76 76),Z7712,Z692⟩,⟨Z1734,Z5473,Z1734,Z1734⟩,⟨Z2632,Z6126,Z2632,Z2632⟩,⟨Z3654,(R Z6887 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R u84 Z1004 84),(R Z4978 u93 93),(R Z7835 u116 116),(R u84 Z1004 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5576 u93 93),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6354 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3881,Z7048,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z4583,(R Z7356 u28 28),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1296,Z5259,Z1296,Z1296⟩,⟨(R u108 Z2219 108),(R Z5721 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3306 126),Z6608,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z485,(R (R Z4800 u12 12) u76 76),(R Z7541 u82 82),Z485⟩,⟨(R Z1578 u15 15),Z5395,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u79 Z2446 79),(R Z5976 u82 82),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3505,Z6787,Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4878 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1764 u100 100),(R Z5504 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2668,Z6188,Z2668,Z2668⟩,⟨Z3719,Z6911,Z3719,Z3719⟩⟩,⟨⟨Z1048,Z5010,Z1048,Z1048⟩,⟨(R Z1971 u118 118),Z5602,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2964 121),Z6404,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4021 u12 12) u76 76),(R Z7089 u82 82),(R (R Z4021 u12 12) u76 76),(R (R Z4021 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4115,Z7147,(R u1 Z7 1)⟩,⟨Z1110,Z5046,Z1110,Z1110⟩,⟨(R Z2053 u56 56),Z5632,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3056 121),Z6476,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4736 u12 12) u76 76),Z7416,(R u7 Z306 7)⟩,⟨Z1373,Z5292,Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z5761,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z6668 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z7606,Z618⟩,⟨Z1653,(R Z5429 u93 93),Z1653,Z1653⟩,⟨Z2504,Z6044,Z2504,Z2504⟩,⟨Z3575,(R Z6843 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),Z4926,Z7777,(R u1 Z817 1)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5531 u93 93) u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6262,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3800,Z6979,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,Z4347,Z7196,Z35⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5661 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z6528 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4770 u12 12) u76 76) u93 93),Z7461,(R u1 Z389 1)⟩,⟨(R Z1443 u76 76),(R Z5323 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2391 126),(R Z5803 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,Z6720,Z3417,Z3417⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z7671 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2573 54),Z6092,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3618,Z6866,Z3618,Z3618⟩⟩,⟨⟨(R Z938 u20 20),Z4955,(R Z7806 u116 116),(R Z938 u20 20)⟩,⟨Z1874,(R Z5560 u93 93),Z1874,Z1874⟩,⟨(R u120 Z2924 120),Z6320,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3854,Z7011,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4455 u117 117),(R Z7281 u116 116),(R u65 Z70 65)⟩,⟨(R u57 Z1244 57),Z5239,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2173 108),(R (R Z5689 u100 100) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3258,Z6574,Z3258,Z3258⟩⟩,⟨⟨Z450,(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z7506 u82 82),Z450⟩,⟨Z1554,(R Z5362 u100 100),Z1554,Z1554⟩,⟨(R Z2425 u15 15),Z5846,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3456,(R Z6762 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z699,(R (R Z4862 u12 12) u76 76),Z7720,Z699⟩,⟨Z1743,Z5481,Z1743,Z1743⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,⟨Z3666,(R Z6891 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z4984,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1928,(R (R Z5583 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R (R Z6364 u28 28) u82 82),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3886,Z7062,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4619,Z7370,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5263,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z5730,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3320,Z6620,Z3320,Z3320⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4805 u12 12) u76 76),(R (R Z7550 u82 82) u116 116),(R Z489 u76 76)⟩,⟨(R u79 Z1598 79),Z5403,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z6795 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4883 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),(R u79 Z754 79)⟩,⟨Z1770,(R Z5510 u93 93),Z1770,Z1770⟩,⟨(R (R Z2688 u20 20) u56 56),Z6204,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3737,Z6925,Z3737,Z3737⟩⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5017 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5607,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6420,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7107,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4247,(R Z7156 u116 116),(R u1 Z14 1)⟩,⟨(R Z1126 u118 118),(R Z5196 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5637,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z3060 121),(R Z6496 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4740 u12 12) u76 76),Z7435,(R (R u7 Z317 7) u15 15)⟩,⟨Z1390,(R Z5299 u117 117),Z1390,Z1390⟩,⟨Z2342,Z5774,Z2342,Z2342⟩,⟨Z3375,(R Z6684 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4828 u12 12) u76 76),(R Z7621 u116 116),(R Z625 u15 15)⟩,⟨Z1657,Z5434,Z1657,Z1657⟩,⟨(R u57 Z2515 57),Z6054,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z6850,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),Z4937,Z7782,(R u65 Z853 65)⟩,⟨Z1822,(R (R Z5538 u93 93) u117 117),Z1822,Z1822⟩,⟨Z2837,Z6272,Z2837,Z2837⟩,⟨Z3817,Z6985,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4387 u93 93),Z7221,(R u1 Z39 1)⟩,⟨(R Z1203 u20 20),(R Z5222 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5668 u100 100) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R Z6538 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4774 u12 12) u76 76),Z7468,(R u1 Z402 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5334 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3427,Z6731,Z3427,Z3427⟩⟩,⟨⟨Z680,(R (R (R Z4847 u12 12) u76 76) u100 100),Z7677,Z680⟩,⟨(R u65 Z1704 65),Z5459,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z6104,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,⟨Z3633,(R Z6872 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z943,(R Z4962 u117 117),Z7818,Z943⟩,⟨Z1888,(R Z5565 u93 93),Z1888,Z1888⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6328,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3861,(R Z7020 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4475 u100 100),Z7301,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1254 57),Z5246,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R (R Z5703 u100 100) u117 117),Z2189,Z2189⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6582,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4791 u12 12) u76 76),(R Z7516 u82 82),(R Z461 u12 12)⟩,⟨Z1560,(R Z5369 u117 117),Z1560,Z1560⟩,⟨Z2430,(R Z5858 u117 117),Z2430,Z2430⟩,⟨Z3471,Z6772,Z3471,Z3471⟩⟩,⟨⟨Z703,(R (R Z4867 u12 12) u76 76),(R Z7734 u28 28),Z703⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨Z2658,Z6150,Z2658,Z2658⟩,⟨Z3696,Z6895,Z3696,Z3696⟩⟩,⟨⟨Z1023,Z4989,Z1023,Z1023⟩,⟨(R u54 Z1940 54),(R Z5589 u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2956 121),(R Z6376 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z3985 u12 12) u76 76),Z7074,(R (R Z3985 u12 12) u76 76),(R (R Z3985 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z269,Z4647,Z7377,Z269⟩,⟨(R Z1338 u82 82),Z5271,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2274 108),Z5736,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3324,Z6632,Z3324,Z3324⟩⟩,⟨⟨Z509,(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z7559 u82 82) u116 116),Z509⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5414 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6002,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3546,Z6812,Z3546,Z3546⟩⟩,⟨⟨Z778,(R (R Z4888 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),Z778⟩,⟨Z1777,(R Z5514 u93 93),Z1777,Z1777⟩,⟨(R u54 Z2723 54),Z6216,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3753,Z6940,Z3753,Z3753⟩⟩,⟨⟨Z1077,(R Z5025 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5611,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6432,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4047 u12 12) u76 76),Z7122,(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4271,Z7162,(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z5204 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z5642,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6506,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4744 u12 12) u76 76),(R Z7445 u28 28),(R u7 Z338 7)⟩,⟨(R u84 Z1422 84),(R Z5308 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2347,(R Z5785 u117 117),Z2347,Z2347⟩,⟨Z3384,Z6708,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4832 u12 12) u76 76),Z7637,(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),Z5438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6064 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z6855,Z3596,Z3596⟩⟩,⟨⟨Z873,Z4941,(R Z7789 u116 116),Z873⟩,⟨Z1830,(R (R Z5547 u93 93) u117 117),Z1830,Z1830⟩,⟨Z2842,Z6292,Z2842,Z2842⟩,⟨Z3824,(R Z6994 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4415 u93 93),(R Z7251 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5229 u93 93),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2145,(R Z5675 u100 100),Z2145,Z2145⟩,⟨(R u126 Z3209 126),(R Z6548 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4778 u12 12) u76 76),Z7474,(R u65 Z422 65)⟩,⟨(R u126 Z1539 126),Z5346,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2406,Z5822,Z2406,Z2406⟩,⟨Z3443,(R Z6738 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R Z4853 u12 12) u76 76),Z7705,Z684⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨Z2619,(R Z6116 u82 82),Z2619,Z2619⟩,⟨Z3645,(R Z6881 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z958,(R Z4971 u93 93),Z7824,Z958⟩,⟨Z1897,(R Z5571 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6342 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,(R Z7029 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4551,Z7326,(R Z163 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5252 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z5713 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),Z6600,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z473,(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z7533 u82 82),Z473⟩,⟨Z1568,Z5380,Z1568,Z1568⟩,⟨(R u79 Z2437 79),Z5960,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3498,(R Z6783 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z4872 u12 12) u76 76) u117 117),(R (R Z7739 u28 28) u116 116),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1760 u100 100),(R Z5495 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2662 u116 116),Z6172,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3712,Z6900,Z3712,Z3712⟩⟩,⟨⟨Z1038,(R Z4996 u100 100),Z1038,Z1038⟩,⟨Z1961,(R (R Z5594 u100 100) u117 117),Z1961,Z1961⟩,⟨(R u121 Z2960 121),(R Z6390 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7080 u116 116),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z292,Z4671,Z7385,Z292⟩,⟨Z1355,Z5279,Z1355,Z1355⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5742,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z7590 u28 28),(R Z519 u15 15)⟩,⟨Z1634,(R Z5420 u93 93),Z1634,Z1634⟩,⟨Z2489,Z6020,Z2489,Z2489⟩,⟨Z3551,(R Z6827 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4893 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R (R Z783 u12 12) u15 15)⟩,⟨Z1788,(R Z5519 u93 93),Z1788,Z1788⟩,⟨Z2732,Z6232,Z2732,Z2732⟩,⟨Z3758,(R Z6952 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u54 Z1083 54),(R Z5032 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1996 7),Z5616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6448,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4083,(R Z7130 u28 28),Z4083,Z4083⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4099,Z7140,(R u1 Z4 1)⟩,⟨(R u54 Z1095 54),Z5042,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2041,(R Z5628 u117 117),Z2041,Z2041⟩,⟨(R u121 Z3047 121),Z6464,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4719 u117 117),(R Z7404 u82 82),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1364 u28 28),(R Z5288 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,Z5752,Z2308,Z2308⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩,⟨⟨Z605,(R (R (R Z4819 u12 12) u76 76) u93 93),Z7599,Z605⟩,⟨Z1649,(R Z5425 u93 93),Z1649,Z1649⟩,⟨(R u108 Z2498 108),Z6032,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,(R Z6840 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z4900 u12 12) u76 76) u117 117),Z7773,(R (R Z810 u72 72) u76 76)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z5526 u93 93) u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6252,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3764,Z6973,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4311,Z7173,(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5212,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z5652,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3119 u116 116),Z6522,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4750 u12 12) u76 76),Z7453,(R u7 Z343 7)⟩,⟨(R u84 Z1431 84),Z5316,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),Z5796,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z6716,Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R (R Z4838 u12 12) u76 76) u100 100),Z7654,Z657⟩,⟨(R u65 Z1692 65),(R Z5444 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6080,Z2560,Z2560⟩,⟨Z3614,(R Z6861 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z888 u20 20),(R Z4952 u93 93),Z7800,(R Z888 u20 20)⟩,⟨(R Z1842 u44 44),(R (R Z5555 u93 93) u117 117),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2856 120),(R Z6312 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3837,(R Z7007 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4443,(R Z7276 u116 116),(R u65 Z65 65)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R (R Z5683 u100 100) u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6568 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4784 u12 12) u76 76),(R Z7495 u82 82),Z436⟩,⟨(R u126 Z1546 126),(R Z5357 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,(R Z5833 u117 117),Z2415,Z2415⟩,⟨Z3452,(R Z6746 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z4859 u12 12) u76 76),Z7713,Z693⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨Z2634,Z6128,Z2634,Z2634⟩,⟨Z3656,Z6888,Z3656,Z3656⟩⟩,⟨⟨(R u84 Z1013 84),Z4980,(R Z7840 u116 116),(R u84 Z1013 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5577 u93 93) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6356 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,(R Z7051 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4587,(R Z7357 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5260,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),Z5724,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3317,Z6610,Z3317,Z3317⟩⟩,⟨⟨Z486,(R (R Z4802 u12 12) u76 76),(R (R Z7544 u82 82) u116 116),Z486⟩,⟨(R u79 Z1585 79),Z5396,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2448 u103 103),Z5980,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3517,Z6788,Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z7748 u28 28),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1765,(R Z5505 u117 117),Z1765,Z1765⟩,⟨Z2669,Z6192,Z2669,Z2669⟩,⟨Z3722,(R Z6915 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z1049,Z5014,Z1049,Z1049⟩,⟨(R Z1974 u118 118),Z5603,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6408,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7090 u82 82),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4119,(R Z7150 u116 116),(R u1 Z10 1)⟩,⟨Z1116,Z5050,Z1116,Z1116⟩,⟨(R Z2054 u56 56),Z5633,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),Z6484,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4737 u12 12) u76 76) u93 93),Z7417,(R u7 Z309 7)⟩,⟨Z1375,Z5293,Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z5762,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4824 u12 12) u76 76) u93 93),Z7612,(R Z620 u15 15)⟩,⟨Z1654,(R Z5430 u93 93),Z1654,Z1654⟩,⟨Z2507,(R Z6046 u82 82),Z2507,Z2507⟩,⟨Z3577,(R (R Z6846 u28 28) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z823 1),Z4928,Z7779,(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5534 u93 93),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R u54 Z2795 54) u56 56),Z6264,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3803,(R Z6980 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4371 u93 93),(R Z7200 u116 116),(R u1 Z36 1)⟩,⟨Z1182,Z5217,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5662 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),Z6532,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4771 u12 12) u76 76),Z7462,(R u1 Z392 1)⟩,⟨Z1458,(R (R Z5328 u93 93) u100 100),Z1458,Z1458⟩,⟨(R u126 Z2393 126),Z5806,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R Z6721 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4843 u12 12) u76 76) u100 100),Z7673,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5452 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R Z6094 u116 116),Z2576,Z2576⟩,⟨Z3619,(R Z6867 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z940 u20 20),Z4959,Z7809,(R Z940 u20 20)⟩,⟨Z1876,(R Z5561 u93 93),Z1876,Z1876⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6322,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z3858,(R Z7014 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4463,Z7282,(R Z87 u82 82)⟩,⟨(R u57 Z1245 57),Z5241,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),(R Z5692 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3259,Z6576,Z3259,Z3259⟩⟩,⟨⟨Z457,(R (R Z4788 u12 12) u76 76),(R (R Z7510 u82 82) u116 116),Z457⟩,⟨Z1555,Z5364,Z1555,Z1555⟩,⟨(R Z2426 u15 15),(R Z5848 u117 117),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3458,Z6764,Z3458,Z3458⟩⟩,⟨⟨Z700,(R (R Z4863 u12 12) u76 76),(R Z7721 u116 116),Z700⟩,⟨Z1744,Z5483,Z1744,Z1744⟩,⟨Z2655,Z6142,Z2655,Z2655⟩,⟨Z3668,Z6892,Z3668,Z3668⟩⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4985,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1931,(R Z5586 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z6368 u82 82),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3973 u12 12) u76 76),Z7063,(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z247,Z4623,Z7371,Z247⟩,⟨Z1320,(R Z5264 u117 117),Z1320,Z1320⟩,⟨Z2241,Z5731,Z2241,Z2241⟩,⟨Z3321,(R Z6622 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4806 u12 12) u76 76),(R Z7552 u82 82),(R Z490 u76 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5404 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5996,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3524,(R Z6799 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R Z4884 u12 12) u76 76),(R Z7753 u28 28),Z758⟩,⟨Z1771,(R Z5511 u93 93),Z1771,Z1771⟩,⟨(R (R Z2689 u20 20) u56 56),Z6208,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3739,Z6926,Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5019,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6424,Z3018,Z3018⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7112,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4251,Z7158,(R u1 Z15 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5197,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨Z3069,Z6500,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4741 u12 12) u76 76),Z7437,(R u7 Z335 7)⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨Z2344,(R Z5775 u117 117),Z2344,Z2344⟩,⟨Z3376,Z6688,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4829 u12 12) u76 76),Z7622,(R u79 Z626 79)⟩,⟨Z1658,Z5435,Z1658,Z1658⟩,⟨(R u57 Z2518 57),Z6056,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z6851,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z4938 u93 93),(R Z7785 u116 116),(R u65 Z854 65)⟩,⟨Z1824,(R Z5540 u93 93),Z1824,Z1824⟩,⟨Z2838,Z6276,Z2838,Z2838⟩,⟨Z3820,Z6986,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4391 u93 93),Z7232,(R u1 Z40 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5223 u93 93) u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),(R Z5670 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),(R Z6540 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4775 u12 12) u76 76),Z7469,(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5338 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z5818,Z2402,Z2402⟩,⟨Z3428,Z6732,Z3428,Z3428⟩⟩,⟨⟨Z681,(R (R (R Z4848 u12 12) u76 76) u100 100),(R Z7688 u28 28),Z681⟩,⟨Z1706,(R Z5460 u117 117),Z1706,Z1706⟩,⟨(R (R Z2611 u82 82) u118 118),Z6108,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3635,Z6873,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z945 84),Z4965,Z7820,(R u84 Z945 84)⟩,⟨Z1893,(R Z5566 u93 93),Z1893,Z1893⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6330,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z3862,Z7022,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4515,(R Z7305 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5248 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,Z5710,Z2202,Z2202⟩,⟨(R u126 Z3293 126),Z6584,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4792 u12 12) u76 76),(R (R Z7520 u82 82) u116 116),(R Z462 u12 12)⟩,⟨Z1562,Z5371,Z1562,Z1562⟩,⟨(R u79 Z2431 79),(R Z5859 u117 117),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3472,Z6773,Z3472,Z3472⟩⟩,⟨⟨Z704,(R (R Z4868 u12 12) u76 76),(R Z7735 u28 28),Z704⟩,⟨Z1757,(R Z5490 u117 117),Z1757,Z1757⟩,⟨Z2659,Z6152,Z2659,Z2659⟩,⟨Z3707,Z6896,Z3707,Z3707⟩⟩,⟨⟨Z1025,Z4990,Z1025,Z1025⟩,⟨Z1951,(R Z5590 u100 100),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R Z6380 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),Z7075,(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z270,Z4651,Z7378,Z270⟩,⟨(R Z1339 u82 82),(R Z5273 u117 117),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 Z2280 108),Z5738,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3325,Z6634,Z3325,Z3325⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4811 u12 12) u76 76),(R (R Z7564 u82 82) u116 116),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5417,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),Z6004,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3547,Z6818,Z3547,Z3547⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4889 u12 12) u76 76),(R Z7758 u28 28),(R (R Z779 u12 12) u15 15)⟩,⟨Z1779,(R Z5515 u93 93),Z1779,Z1779⟩,⟨(R u54 Z2725 54),Z6224,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3754,Z6943,Z3754,Z3754⟩⟩,⟨⟨Z1079,Z5029,Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5612,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6440,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4059,Z7123,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4283,Z7164,(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),(R Z5208 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5643 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6508,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4745 u12 12) u76 76),(R Z7446 u28 28),(R u7 Z339 7)⟩,⟨Z1424,(R Z5309 u117 117),Z1424,Z1424⟩,⟨(R u126 Z2377 126),Z5790,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z6710 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4833 u12 12) u76 76),(R Z7641 u116 116),(R (R Z650 u69 69) u93 93)⟩,⟨(R u1 Z1672 1),(R Z5439 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,Z6856,Z3608,Z3608⟩⟩,⟨⟨Z882,Z4942,(R Z7794 u116 116),Z882⟩,⟨Z1831,(R Z5550 u93 93),Z1831,Z1831⟩,⟨Z2843,(R Z6296 u82 82),Z2843,Z2843⟩,⟨Z3825,(R Z6995 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4419 u93 93),Z7259,(R u1 Z44 1)⟩,⟨(R u84 Z1219 84),(R Z5230 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5676 u100 100) u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6552 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4779 u12 12) u76 76),Z7476,(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z5348 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,(R Z5824 u117 117),Z2407,Z2407⟩,⟨Z3445,Z6741,Z3445,Z3445⟩⟩,⟨⟨Z686,(R (R Z4854 u12 12) u76 76),Z7706,Z686⟩,⟨Z1724,Z5468,Z1724,Z1724⟩,⟨Z2620,Z6118,Z2620,Z2620⟩,⟨Z3647,Z6884,Z3647,Z3647⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4973 u93 93),(R Z7825 u116 116),(R (R Z969 u67 67) u87 87)⟩,⟨Z1902,(R Z5572 u93 93),Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z6344 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,(R Z7034 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4555,Z7337,(R Z164 u20 20)⟩,⟨(R u121 Z1277 121),(R (R Z5254 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),Z5715,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3303 126),Z6602,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z476,(R (R Z4797 u12 12) u76 76),(R (R Z7537 u82 82) u116 116),Z476⟩,⟨Z1571,Z5381,Z1571,Z1571⟩,⟨Z2439,Z5964,Z2439,Z2439⟩,⟨Z3500,Z6784,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z4875 u12 12) u76 76),(R Z7741 u28 28),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1761 u100 100),Z5498,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2663 u116 116),Z6176,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3713,Z6902,Z3713,Z3713⟩⟩,⟨⟨Z1044,(R Z4997 u100 100),Z1044,Z1044⟩,⟨Z1963,(R Z5597 u100 100),Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z6392 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4015 u12 12) u76 76),(R Z7083 u82 82),(R (R Z4015 u12 12) u76 76),(R (R Z4015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z293,(R Z4679 u117 117),(R Z7386 u116 116),Z293⟩,⟨Z1358,Z5280,Z1358,Z1358⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5743 u117 117),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3337,(R Z6646 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z535,(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z7591 u28 28),Z535⟩,⟨Z1637,(R Z5421 u93 93),Z1637,Z1637⟩,⟨(R u108 Z2491 108),(R Z6022 u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3563,Z6832,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z7768 u28 28) u116 116),(R u79 Z787 79)⟩,⟨Z1789,(R Z5520 u93 93),Z1789,Z1789⟩,⟨Z2735,Z6236,Z2735,Z2735⟩,⟨Z3759,(R Z6953 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u54 Z1086 54),Z5034,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1997 7),Z5619,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z6450,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4087,(R Z7131 u28 28),Z4087,Z4087⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4105 u117 117),(R Z7143 u116 116),(R u1 Z5 1)⟩,⟨Z1104,(R Z5043 u117 117),Z1104,Z1104⟩,⟨Z2048,Z5630,Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z6468,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4734 u12 12) u76 76),(R Z7405 u82 82),(R u7 Z302 7)⟩,⟨Z1370,Z5290,Z1370,Z1370⟩,⟨Z2310,Z5753,Z2310,Z2310⟩,⟨Z3353,Z6662,Z3353,Z3353⟩⟩,⟨⟨Z606,(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z7603 u116 116),Z606⟩,⟨Z1651,(R Z5426 u93 93),Z1651,Z1651⟩,⟨(R u108 Z2499 108),Z6036,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3572,(R Z6841 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z4903 u12 12) u76 76),(R Z7774 u116 116),Z811⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6256 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3789,Z6975,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4315 u93 93),Z7182,(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5213,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R Z5654 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6524,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u12 12) u76 76),Z7455,(R u7 Z344 7)⟩,⟨(R u84 Z1435 84),Z5320,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),Z5801,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z6717 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R (R Z4839 u12 12) u76 76) u100 100),Z7661,Z663⟩,⟨(R u65 Z1694 65),(R Z5446 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2567 54),Z6082,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3615,Z6863,Z3615,Z3615⟩⟩,⟨⟨Z917,Z4953,(R Z7801 u116 116),Z917⟩,⟨Z1871,(R Z5558 u93 93),Z1871,Z1871⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6316,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3839,Z7009,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,Z7278,(R u65 Z66 65)⟩,⟨(R u57 Z1239 57),Z5237,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),(R Z5685 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6570,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4785 u12 12) u76 76) u93 93),(R (R Z7502 u28 28) u82 82),Z440⟩,⟨(R Z1547 u93 93),(R Z5358 u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2418,(R Z5834 u117 117),Z2418,Z2418⟩,⟨Z3454,Z6757,Z3454,Z3454⟩⟩,⟨⟨Z695,(R (R Z4860 u12 12) u76 76),(R Z7716 u116 116),Z695⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩,⟨Z3658,Z6889,Z3658,Z3658⟩⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),Z4981,(R Z7842 u116 116),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1924,(R Z5580 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6358 u82 82),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,(R Z7058 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4595,Z7364,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5261,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z5726,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3318,Z6612,Z3318,Z3318⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4803 u12 12) u76 76),(R Z7546 u82 82),(R Z487 u76 76)⟩,⟨Z1586,Z5401,Z1586,Z1586⟩,⟨Z2454,Z5984,Z2454,Z2454⟩,⟨Z3519,(R Z6791 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4881 u12 12) u76 76),(R Z7749 u28 28),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1767,Z5508,Z1767,Z1767⟩,⟨Z2674,(R Z6196 u28 28),Z2674,Z2674⟩,⟨Z3733,Z6920,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5015,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R Z1975 u118 118),(R Z5604 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4025 u12 12) u76 76),Z7101,(R (R Z4025 u12 12) u76 76),(R (R Z4025 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4197 u93 93),Z7152,(R u1 Z12 1)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5052 u117 117),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R Z2055 u56 56),(R Z5634 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3058 121),(R Z6488 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4738 u12 12) u76 76),(R Z7421 u116 116),(R u7 Z310 7)⟩,⟨Z1388,(R Z5294 u117 117),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z5768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4825 u12 12) u76 76) u93 93),Z7618,(R Z621 u15 15)⟩,⟨Z1655,(R Z5431 u100 100),Z1655,Z1655⟩,⟨(R u57 Z2509 57),(R Z6048 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6848,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),Z4929,(R Z7780 u116 116),(R u65 Z849 65)⟩,⟨Z1819,(R Z5535 u93 93),Z1819,Z1819⟩,⟨Z2825,Z6268,Z2825,Z2825⟩,⟨Z3805,(R Z6982 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4377 u93 93),(R Z7209 u82 82),(R u1 Z37 1)⟩,⟨Z1184,(R Z5218 u117 117),Z1184,Z1184⟩,⟨(R u121 Z2123 121),(R Z5666 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6534 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4772 u12 12) u76 76) u100 100),Z7463,(R u1 Z396 1)⟩,⟨Z1461,(R Z5329 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2394 126),(R Z5807 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z6724,Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4844 u12 12) u76 76) u100 100),Z7675,(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5453 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2579 54),(R Z6096 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3620,Z6869,Z3620,Z3620⟩⟩,⟨⟨(R Z941 u20 20),Z4960,(R Z7810 u116 116),(R Z941 u20 20)⟩,⟨Z1879,(R (R Z5562 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6324,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3859,Z7016,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4467,(R Z7297 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),Z5242,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),(R (R Z5694 u100 100) u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3260,Z6578,Z3260,Z3260⟩⟩,⟨⟨Z459,(R (R Z4789 u12 12) u76 76),(R (R Z7512 u28 28) u82 82),Z459⟩,⟨Z1557,Z5365,Z1557,Z1557⟩,⟨(R Z2427 u15 15),(R Z5849 u117 117),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3469,(R Z6769 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z701,(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z7725 u116 116),Z701⟩,⟨Z1746,(R Z5484 u117 117),Z1746,Z1746⟩,⟨Z2656,Z6144,Z2656,Z2656⟩,⟨Z3689,Z6893,Z3689,Z3689⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z4986,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u54 Z1934 54),(R Z5587 u100 100),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2954 121),(R Z6372 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7072 u28 28),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z267,Z4627,Z7372,Z267⟩,⟨(R Z1336 u82 82),Z5266,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2269 108),Z5732,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3322,Z6628,Z3322,Z3322⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4807 u12 12) u76 76),(R Z7554 u82 82),(R Z492 u76 76)⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),Z5998,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3525,(R Z6800 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z772,(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z7754 u28 28),Z772⟩,⟨Z1773,(R Z5512 u93 93),Z1773,Z1773⟩,⟨(R (R Z2692 u20 20) u56 56),Z6210,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3741,(R Z6936 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5021,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5609,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6426,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4041 u12 12) u76 76),Z7113,(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4259 u93 93),Z7160,(R u1 Z16 1)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5202,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u57 Z2086 57),(R Z5639 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6502,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4742 u12 12) u76 76),Z7438,(R u7 Z336 7)⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨Z2345,Z5777,Z2345,Z2345⟩,⟨Z3378,(R Z6702 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4830 u12 12) u76 76),(R Z7633 u28 28),(R u79 Z629 79)⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z6058,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,Z6853,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),Z4939,Z7786,(R u65 Z856 65)⟩,⟨Z1825,(R Z5541 u93 93),Z1825,Z1825⟩,⟨Z2839,Z6284,Z2839,Z2839⟩,⟨Z3821,(R Z6990 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4399 u93 93),Z7242,(R u1 Z41 1)⟩,⟨(R Z1206 u56 56),(R Z5224 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2131,(R Z5671 u100 100),Z2131,Z2131⟩,⟨(R u126 Z3205 126),(R Z6544 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4776 u12 12) u76 76),Z7471,(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5339 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z5819 u117 117),Z2403,Z2403⟩,⟨Z3430,Z6733,Z3430,Z3430⟩⟩,⟨⟨Z682,(R (R Z4849 u12 12) u76 76),Z7699,Z682⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z6112,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,⟨Z3642,Z6875,Z3642,Z3642⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4967 u93 93) u100 100),(R Z7821 u116 116),(R u84 Z947 84)⟩,⟨Z1894,(R Z5567 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6332,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,Z7024,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,Z4523,(R Z7314 u82 82),Z141⟩,⟨(R u121 Z1270 121),(R Z5249 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5711,Z2207,Z2207⟩,⟨(R u126 Z3294 126),Z6592,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4793 u12 12) u76 76),(R (R Z7522 u28 28) u82 82),(R Z463 u12 12)⟩,⟨Z1564,Z5372,Z1564,Z1564⟩,⟨Z2433,Z5868,Z2433,Z2433⟩,⟨Z3489,Z6774,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z4869 u12 12) u76 76),(R Z7736 u28 28),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1758,Z5493,Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6160,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3708,Z6898,Z3708,Z3708⟩⟩,⟨⟨Z1027,(R Z4993 u100 100),Z1027,Z1027⟩,⟨Z1954,(R Z5591 u100 100),Z1954,Z1954⟩,⟨(R u121 Z2958 121),(R Z6382 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3997 u12 12) u76 76),Z7076,(R (R Z3997 u12 12) u76 76),(R (R Z3997 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z290,(R Z4659 u117 117),(R Z7381 u116 116),Z290⟩,⟨(R Z1340 u82 82),Z5277,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5739 u117 117),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3326,Z6636,Z3326,Z3326⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4812 u12 12) u76 76),Z7572,(R (R Z515 u12 12) u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z6008,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3548,Z6822,Z3548,Z3548⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z7760 u28 28),(R (R Z780 u12 12) u15 15)⟩,⟨Z1782,(R Z5516 u93 93),Z1782,Z1782⟩,⟨(R u54 Z2726 54),(R Z6226 u116 116),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3756,(R Z6944 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u54 Z1080 54),Z5030,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1993 7),(R Z5613 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6442 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4067 u93 93),(R Z7128 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4289,(R Z7165 u116 116),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z5646,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6512,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4746 u12 12) u76 76),(R Z7447 u28 28),(R u7 Z340 7)⟩,⟨(R u84 Z1425 84),(R Z5313 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2380 126),Z5791,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z6712 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z7643 u28 28),Z652⟩,⟨(R u1 Z1677 1),Z5441,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6072,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z6857,Z3609,Z3609⟩⟩,⟨⟨Z884,Z4944,(R Z7796 u116 116),Z884⟩,⟨Z1834,(R Z5551 u93 93),Z1834,Z1834⟩,⟨(R Z2848 u56 56),Z6300,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3830,(R Z6996 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4431,(R Z7263 u116 116),(R u1 Z45 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5231 u93 93) u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5678 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3211,(R Z6560 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7477 u116 116),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),Z5350,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,Z5826,Z2409,Z2409⟩,⟨Z3446,Z6742,Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R (R Z4855 u12 12) u76 76) u117 117),Z7707,Z687⟩,⟨Z1726,(R Z5469 u117 117),Z1726,Z1726⟩,⟨Z2623,Z6120,Z2623,Z2623⟩,⟨Z3649,Z6885,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z4975 u93 93) u117 117),(R Z7830 u116 116),(R u84 Z1001 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5573 u93 93) u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2946 57),Z6348,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3875,(R Z7043 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4567,Z7347,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1282 u93 93),(R Z5257 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2216 108),Z5719,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6604,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z483,(R (R Z4798 u12 12) u76 76),(R Z7539 u82 82),Z483⟩,⟨(R Z1574 u15 15),Z5385,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u79 Z2440 79),Z5968,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3501,Z6785,Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4876 u12 12) u76 76),(R Z7742 u28 28),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1762 u100 100),(R Z5499 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2664 u116 116),(R Z6180 u82 82),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3715,Z6905,Z3715,Z3715⟩⟩,⟨⟨Z1046,(R (R Z4998 u100 100) u117 117),Z1046,Z1046⟩,⟨Z1965,Z5599,Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R (R Z6394 u82 82) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4017 u12 12) u76 76),(R Z7084 u82 82),(R (R Z4017 u12 12) u76 76),(R (R Z4017 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4687,Z7387,(R (R Z294 u69 69) u72 72)⟩,⟨Z1360,(R Z5281 u117 117),Z1360,Z1360⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5746,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3339,(R Z6648 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4816 u12 12) u76 76) u93 93),(R (R Z7595 u28 28) u116 116),(R u79 Z538 79)⟩,⟨Z1638,(R Z5422 u93 93),Z1638,Z1638⟩,⟨(R u108 Z2493 108),(R Z6024 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3564,Z6833,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4896 u12 12) u76 76),Z7769,(R u79 Z788 79)⟩,⟨Z1790,(R (R Z5521 u93 93) u100 100),Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R Z6240 u82 82),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3760,(R (R Z6957 u82 82) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z1088,Z5035,Z1088,Z1088⟩,⟨Z2030,Z5624,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6452,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4089,(R Z7132 u28 28),Z4089,Z4089⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u117 117),Z7146,(R u1 Z6 1)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨Z2052,Z5631,Z2052,Z2052⟩,⟨(R u121 Z3055 121),Z6472,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4735 u12 12) u76 76),(R (R Z7409 u82 82) u116 116),(R u7 Z305 7)⟩,⟨Z1372,Z5291,Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),Z5756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩,⟨⟨Z609,(R (R (R Z4821 u12 12) u76 76) u93 93),Z7604,Z609⟩,⟨Z1652,(R (R Z5427 u93 93) u117 117),Z1652,Z1652⟩,⟨Z2500,Z6040,Z2500,Z2500⟩,⟨Z3574,(R Z6842 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z4925 u100 100),Z7776,(R u1 Z814 1)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5530 u93 93) u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6260,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3799,Z6976,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4319,Z7195,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5658 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4769 u12 12) u76 76),(R Z7459 u116 116),Z387⟩,⟨(R u84 Z1438 84),Z5321,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2390 126),Z5802,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z6719,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4841 u12 12) u76 76) u100 100),Z7667,(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5447 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2572 54),Z6090,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3616,Z6864,Z3616,Z3616⟩⟩,⟨⟨Z935,(R Z4954 u100 100),Z7803,Z935⟩,⟨Z1873,(R Z5559 u93 93),Z1873,Z1873⟩,⟨(R u120 Z2914 120),Z6318,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3840,Z7010,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4453 u117 117),Z7280,(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z5238,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R Z5686 u100 100),Z2171,Z2171⟩,⟨Z3246,Z6572,Z3246,Z3246⟩⟩,⟨⟨Z446,(R (R Z4786 u12 12) u76 76),(R Z7505 u82 82),Z446⟩,⟨Z1553,(R (R Z5359 u100 100) u117 117),Z1553,Z1553⟩,⟨(R Z2423 u15 15),Z5841,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3455,Z6758,Z3455,Z3455⟩⟩,⟨⟨Z696,(R (R Z4861 u12 12) u76 76),Z7718,Z696⟩,⟨Z1738,Z5480,Z1738,Z1738⟩,⟨Z2637,(R Z6132 u28 28),Z2637,Z2637⟩,⟨Z3663,Z6890,Z3663,Z3663⟩⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z4983,(R Z7846 u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1925,(R (R Z5582 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6360 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3885,Z7061,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4607 u117 117),(R Z7368 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5262,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2223 108),(R Z5728 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3319,Z6618,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4804 u12 12) u76 76),(R Z7547 u82 82),(R Z488 u76 76)⟩,⟨(R u79 Z1589 79),Z5402,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2463,Z5988,Z2463,Z2463⟩,⟨Z3521,(R Z6794 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4882 u12 12) u76 76),(R Z7751 u28 28),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1768,(R (R Z5509 u93 93) u100 100),Z1768,Z1768⟩,⟨Z2680,Z6200,Z2680,Z2680⟩,⟨Z3735,(R Z6922 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5016,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z1976 u118 118),Z5606,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7102,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4221,Z7153,(R u1 Z13 1)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5053 u117 117),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u120 Z2070 120),Z5636,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3059 121),Z6492,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4739 u12 12) u76 76) u100 100),Z7428,(R u7 Z316 7)⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z5773,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,(R Z6682 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4826 u12 12) u76 76) u100 100),Z7620,(R Z623 u15 15)⟩,⟨Z1656,Z5433,Z1656,Z1656⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6849,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u117 117),Z7781,(R u65 Z851 65)⟩,⟨Z1821,(R Z5537 u93 93),Z1821,Z1821⟩,⟨Z2836,Z6270,Z2836,Z2836⟩,⟨Z3806,Z6983,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4379 u93 93),(R (R Z7213 u82 82) u116 116),(R u1 Z38 1)⟩,⟨Z1196,Z5221,Z1196,Z1196⟩,⟨(R u121 Z2125 121),(R Z5667 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z6536 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4773 u12 12) u76 76),(R Z7466 u116 116),(R u1 Z398 1)⟩,⟨Z1464,(R Z5332 u93 93),Z1464,Z1464⟩,⟨Z2396,Z5810,Z2396,Z2396⟩,⟨Z3425,Z6725,Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R Z7676 u116 116),Z679⟩,⟨(R u65 Z1703 65),Z5456,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6100,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3632,Z6871,Z3632,Z3632⟩⟩,⟨⟨(R Z942 u20 20),Z4961,(R Z7815 u116 116),(R Z942 u20 20)⟩,⟨Z1885,(R Z5564 u93 93),Z1885,Z1885⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6326,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z3860,Z7017,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4473 u100 100),Z7300,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5243 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2187,(R Z5696 u100 100),Z2187,Z2187⟩,⟨(R u126 Z3291 126),Z6580,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z460,(R (R Z4790 u12 12) u76 76),(R Z7515 u82 82),Z460⟩,⟨Z1558,Z5367,Z1558,Z1558⟩,⟨Z2428,(R Z5853 u117 117),Z2428,Z2428⟩,⟨Z3470,Z6771,Z3470,Z3470⟩⟩,⟨⟨Z702,(R (R Z4866 u12 12) u76 76),(R Z7733 u28 28),Z702⟩,⟨Z1755,Z5487,Z1755,Z1755⟩,⟨Z2657,Z6148,Z2657,Z2657⟩,⟨Z3691,Z6894,Z3691,Z3691⟩⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z4987 u117 117),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1937,(R Z5588 u100 100),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6374 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z3983 u12 12) u76 76),Z7073,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R Z4635 u117 117),(R Z7375 u116 116),Z268⟩,⟨Z1337,Z5267,Z1337,Z1337⟩,⟨(R u108 Z2271 108),(R Z5734 u117 117),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3323,Z6630,Z3323,Z3323⟩⟩,⟨⟨Z493,(R (R Z4808 u12 12) u76 76),(R (R Z7555 u82 82) u116 116),Z493⟩,⟨Z1614,Z5407,Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),Z6000,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3545,Z6809,Z3545,Z3545⟩⟩,⟨⟨Z774,(R (R Z4887 u12 12) u76 76),(R Z7756 u28 28),Z774⟩,⟨Z1776,(R Z5513 u93 93),Z1776,Z1776⟩,⟨(R u54 Z2722 54),Z6212,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3750,Z6939,Z3750,Z3750⟩⟩,⟨⟨Z1076,Z5024,Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6428,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7119,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4263,(R Z7161 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5641,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6504,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4743 u12 12) u76 76),(R Z7444 u28 28),(R u7 Z337 7)⟩,⟨Z1393,(R Z5303 u117 117),Z1393,Z1393⟩,⟨Z2346,Z5778,Z2346,Z2346⟩,⟨Z3382,(R Z6704 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z632,(R (R Z4831 u12 12) u76 76),Z7636,Z632⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6060,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z6854 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z859 u82 82),(R Z4940 u100 100),Z7788,(R Z859 u82 82)⟩,⟨Z1828,(R Z5543 u93 93),Z1828,Z1828⟩,⟨Z2840,(R Z6288 u116 116),Z2840,Z2840⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R Z7248 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5227 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2136,(R Z5674 u100 100),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R Z6546 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4777 u12 12) u76 76),(R Z7472 u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5344,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5821,Z2404,Z2404⟩,⟨Z3441,Z6735,Z3441,Z3441⟩⟩,⟨⟨Z683,(R (R Z4850 u12 12) u76 76),(R Z7703 u116 116),Z683⟩,⟨Z1714,Z5466,Z1714,Z1714⟩,⟨Z2613,(R Z6114 u82 82),Z2613,Z2613⟩,⟨Z3644,(R Z6876 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z952 84),(R Z4968 u93 93),Z7822,(R u84 Z952 84)⟩,⟨Z1895,(R (R Z5568 u93 93) u117 117),Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z6340,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R Z7025 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4547,(R (R Z7318 u82 82) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1271 121),(R Z5250 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z5712,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6596 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z472,(R (R Z4794 u12 12) u76 76),(R (R Z7525 u28 28) u82 82),Z472⟩,⟨Z1566,Z5376,Z1566,Z1566⟩,⟨(R u79 Z2434 79),Z5956,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3491,(R Z6777 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4870 u12 12) u76 76),(R Z7738 u28 28),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1759 u100 100),Z5494,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2661 u116 116),Z6168,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3710,(R Z6899 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z1032,(R Z4995 u100 100),Z1032,Z1032⟩,⟨Z1957,(R Z5592 u100 100),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6384 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3999 u12 12) u76 76),Z7077,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z291,Z4667,Z7383,Z291⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5741,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3328,Z6642,Z3328,Z3328⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R Z4813 u12 12) u76 76) u93 93),Z7582,(R (R Z518 u12 12) u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5419 u93 93) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6012,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3550,Z6823,Z3550,Z3550⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z4892 u12 12) u76 76),(R (R Z7761 u28 28) u116 116),(R Z782 u15 15)⟩,⟨Z1787,(R (R Z5517 u93 93) u117 117),Z1787,Z1787⟩,⟨(R u54 Z2729 54),(R Z6228 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3757,(R (R Z6949 u28 28) u82 82),Z3757,Z3757⟩⟩,⟨⟨Z1082,Z5031,Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6444 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4071,(R Z7129 u28 28),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4291,Z7166,(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R Z5210 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5648 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3107 108),Z6514,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7448 u28 28),(R u7 Z341 7)⟩,⟨Z1427,Z5314,Z1427,Z1427⟩,⟨(R u126 Z2382 126),(R Z5792 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4836 u12 12) u76 76),(R Z7646 u28 28),Z653⟩,⟨(R u1 Z1678 1),Z5442,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z6858,Z3610,Z3610⟩⟩,⟨⟨(R Z885 u20 20),Z4950,Z7797,(R Z885 u20 20)⟩,⟨Z1837,(R Z5552 u93 93),Z1837,Z1837⟩,⟨(R Z2849 u56 56),Z6304,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3833,Z7002,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4435,Z7266,(R u65 Z62 65)⟩,⟨(R u120 Z1223 120),(R Z5234 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5679 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,(R (R Z6562 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4782 u12 12) u76 76),(R Z7481 u116 116),(R u65 Z430 65)⟩,⟨(R u126 Z1544 126),Z5351,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z5827,Z2412,Z2412⟩,⟨Z3447,Z6743,Z3447,Z3447⟩⟩,⟨⟨Z689,(R (R Z4857 u12 12) u76 76),(R Z7710 u116 116),Z689⟩,⟨Z1729,Z5472,Z1729,Z1729⟩,⟨Z2626,Z6124,Z2626,Z2626⟩,⟨Z3651,Z6886,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4977 u93 93),Z7834,(R u84 Z1002 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5575 u93 93),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6352 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,Z7047,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4575 u117 117),(R Z7355 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1288,Z5258,Z1288,Z1288⟩,⟨(R u108 Z2217 108),Z5720,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6606,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z484,(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7540 u82 82),Z484⟩,⟨(R Z1577 u15 15),Z5391,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u79 Z2443 79),Z5972,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3503,Z6786,Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4877 u12 12) u76 76),(R Z7743 u28 28),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1763,Z5502,Z1763,Z1763⟩,⟨Z2665,Z6184,Z2665,Z2665⟩,⟨Z3716,Z6910,Z3716,Z3716⟩⟩,⟨⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨Z1968,Z5600,Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z6400 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7088 u82 82),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4691,(R Z7390 u116 116),(R (R Z295 u69 69) u72 72)⟩,⟨Z1361,Z5284,Z1361,Z1361⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5748 u117 117),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3341,Z6652,Z3341,Z3341⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z7596 u28 28),(R (R Z543 u67 67) u76 76)⟩,⟨Z1641,(R Z5423 u93 93),Z1641,Z1641⟩,⟨Z2495,Z6028,Z2495,Z2495⟩,⟨Z3566,(R Z6837 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4897 u12 12) u76 76),Z7770,(R u79 Z794 79)⟩,⟨Z1791,(R (R Z5522 u93 93) u100 100),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6244,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3762,Z6965,Z3762,Z3762⟩⟩,⟨⟨(R u54 Z1089 54),(R Z5038 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2032,Z5625,Z2032,Z2032⟩,⟨(R u121 Z3045 121),(R Z6456 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4091,(R (R Z7135 u28 28) u116 116),Z4091,Z4091⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35775 ok35775)
