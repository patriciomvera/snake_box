import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s31632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 122058542874686) (lf 90117)) (node (lf 15101075617) (lf 954848888547131420) (lf 15101075617) (lf 15101075617)) (node (lf 106115557105825) (lf 1117012562409111610) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808365639) (lf 7010555456314998652936) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 106507) (lf 85771235721244) (lf 106507) (lf 106507)) (node (lf 15637880997) (lf 8264961094718503436332) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 1144037459110920264) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 105562444922938) (lf 1220629) (lf 1220629)) (node (lf 1450159) (lf 98960878813236) (lf 1450159) (lf 1450159)) (node (lf 186922681647172) (lf 8486529217773582450784) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105593) (lf 936849887495585812) (lf 2105593) (lf 2105593))) (node (node (lf 981870491076804746) (lf 1117009263874179083) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526455) (lf 9371810780636921724982) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862875) (lf 6272523563778688778248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 828752502127362080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3514795) (lf 14899675246) (lf 1204359)) (node (lf 1351717) (lf 1008892084880998428) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 954868679756578880) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7231979435594699227144) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 94561892663307) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452195) (lf 8412580083304722071596) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 1008926169741606988) (lf 5167996997) (lf 5167996997)) (node (lf 8523800679) (lf 828753600296828940) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147990677) (lf 105562176553024) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 98961147363380) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1103490769484300296) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1026943869403299936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814563866) (lf 9150539923744552026166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9371954918370892693662) (lf 999880490263674888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391797) (lf 7305766425083811184672) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 8412670146501176623132) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021381) (lf 8412679173491640680512) (lf 55531042021381) (lf 55531042021381)) (node (lf 15235375275) (lf 8560181037701221892104) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302663) (lf 98965106786356) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 1035922479140929580) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 9372063017957162926262) (lf 999903580276637708) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12282159251) (lf 117656804573256) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 8265096207105371308084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 1103489671583268896) (lf 16711950549) (lf 16711950549)) (node (lf 3293455) (lf 1044936278686892054) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1117019159478976523) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 9371972910223507357750) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821457) (lf 999883788798607368) (lf 17248821457) (lf 17248821457)) (node (lf 3375425) (lf 828755801064947750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 100064618266635) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 9150611967044938924060) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 136347495530568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248886961) (lf 6493920523659648335884) (lf 17248886961) (lf 17248886961))) (node (node (lf 14027202705) (lf 864791188308672523) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 9150611975841031946284) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 9150566962934502342742) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 7305604288900155785236) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1319049) (lf 125353386082380) (lf 1319049) (lf 1319049)) (node (lf 135802102669479) (lf 9150611980239078457396) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1103490773510832196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 6272640667264605274138) (lf 3277083) (lf 3277083))) (node (node (lf 1297071879269629980) (lf 8412526031313100505116) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1144019871287591070) (lf 117653516156986) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (node (lf 3490121) (lf 8560226090190170095654) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 936856486981271620) (lf 155659)) (node (lf 2617548835) (lf 1116978477548388380) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 1035953265466703930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214755541699262988326) (lf 7674638242969750470664) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 963856087935844363) (lf 1155211) (lf 1155211)) (node (lf 15637815433) (lf 94562832302124) (lf 15637815433) (lf 15637815433)) (node (lf 12101532526851584983048) (lf 1144040757645852744) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 46731190509573) (lf 9060319290) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450157) (lf 1008905279020417076) (lf 1450157) (lf 1450157)) (node (lf 186922681532436) (lf 9372063005305799114848) (lf 186922681532436) (lf 186922681532436)) (node (lf 2105537) (lf 7674728321559367811092) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236557) (lf 981902375839809622) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1144014369366540342) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 7674476113383164837896) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 828753601639006240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3228009) (lf 8560172060188781084734) (lf 1335435)) (node (lf 55528894275589) (lf 1144000075715379228) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235342531) (lf 1026926274868248640) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 999903580008202248) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385035) (lf 94567060308012) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 1026943867054456908) (lf 5436448781) (lf 5436448781)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295670933) (lf 954868679756480519) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 1026919677798449204) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 134699302109192) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 8412679167994082541622) (lf 12953559197) (lf 12953559197)) (node (lf 23623114784) (lf 6124994647185017716744) (lf 23623114784) (lf 23623114784)) (node (lf 3522869) (lf 8560172043696106668064) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 8043744272225569259548) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 8486511185782886891584) (lf 125908377182341) (lf 125908377182341)) (node (lf 15168258218) (lf 909801898902110216) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695903) (lf 98965375254580) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 8265096202707324796972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412365) (lf 9150566961834990714964) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233924214) (lf 999910177346502668) (lf 25233924214) (lf 25233924214))) (node (node (lf 14429905047) (lf 125353654517832) (lf 14429905047) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 8412679166894570913844) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354475983060) (lf 134702523793446) (lf 136354475983060) (lf 136354475983060)) (node (lf 3227925) (lf 7674728322658879438870) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 774704902915325980) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705567) (lf 954868679756480570) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 882806693175001126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 123154362793995) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 810742495758942252) (lf 11208532105) (lf 11208532105)) (node (lf 963883583311200390) (lf 1026937269984591944) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17181769904) (lf 7305577262904345001996) (lf 17181769904) (lf 17181769904))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 819754092120686644) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 8486529212276024311894) (lf 14430150867) (lf 14430150867)) (node (lf 210015244697662) (lf 7305631310497920057364) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1269787) (lf 136348502523980) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 100060658876470) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 134703328641092) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 7453250302382673575962) (lf 3490077) (lf 3490077))) (node (node (lf 10805829789) (lf 819740897981153308) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 126450682921018) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 7010510420318724866056) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293515) (lf 1044936280029069354) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 936857586492899398) (lf 548883)) (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 105558217130048) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 1026906483658555399) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 1026915279751823404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12175256455500754599946) (lf 1035944469373550668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007269) (lf 8559982881516640485388) (lf 2007269) (lf 2007269))) (node (node (lf 10182981046450943836164) (lf 117653516009483) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581233) (lf 1144013269854797876) (lf 1581233) (lf 1581233)) (node (lf 9003002017000365523092) (lf 9372063008604333998182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 999907978860085268) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 1117010363385823243) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 1008906378532192310) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612367) (lf 6051198663690790535176) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 828755800662294560) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3309935) (lf 891820485741428804) (lf 1597603)) (node (lf 10773348927599370608644) (lf 1008892084881031196) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 7453367386077380771848) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961593105864873558022) (lf 1026915282369413164) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3288703013) (lf 1035922479140896812) (lf 3288703013) (lf 3288703013)) (node (lf 5436465223) (lf 1035953265466703948) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 855785093665898508) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 1008911876090232843) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 981883680853688372) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 1103490769752735756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 1035953267681312868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864795044384964764) (lf 8412697182392592056374) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123710025212113) (lf 7674521149379438624776) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 8560226086891635212320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 8412697168098940895260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 9371981922920320254016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 630829) (lf 122054918389768) (lf 630829) (lf 630829))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580074636) (lf 8412679162496524402732) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513254010252525640) (lf 9371954912317672259668) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712016057) (lf 936825695689637900) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659209) (lf 139647037456456) (lf 10134659209) (lf 10134659209)) (node (lf 65424633159703) (lf 8486484157588052852788) (lf 65424633159703) (lf 65424633159703)) (node (lf 190221619118106) (lf 1103489672657010736) (lf 190221619118106) (lf 190221619118106)) (node (lf 3211543) (lf 8560181045397803286550) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 6715425576528734748700) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 5100863546) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 7453205256490795139080) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 122058140074022) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 819740897712504843) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 8264952087519248678956) (lf 15637815463) (lf 15637815463)) (node (lf 8486466157489704943750) (lf 1035945568885194824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1008906378532012043) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 7822239241346715402292) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 9372062999808240975958) (lf 14698602707) (lf 14698602707)) (node (lf 140754603131070) (lf 828753600833699860) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 85231410240267290920763402) (lf 963886874261880843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1026920777309962294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 134703462858822) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 828759098794573850) (lf 3244321) (lf 3244321))) (node (node (lf 10805813393) (lf 8043600157037493141532) (lf 10805813393) (lf 10805813393)) (node (lf 175926222913568) (lf 1008922871206674490) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 7674593206973476683784) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 936849889374634032) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 936859785516154954) (lf 1138821)) (node (lf 11476983971) (lf 9150449837458353291292) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 1026926274868215872) (lf 5570617411) (lf 5570617411)) (node (lf 1044962122311188646) (lf 936849886690279432) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1026938369496236108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523817079) (lf 7231844329804901122060) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 126450682773515) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 8412580087702768582708) (lf 3691421747) (lf 3691421747)) (node (lf 1540295949585891398) (lf 1103469878763061256) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3293443) (lf 936830093736149012) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 1035947767908483083) (lf 88521223397517) (lf 88521223397517)) (node (lf 2039993) (lf 1144014369366573110) (lf 2039993) (lf 2039993)) (node (lf 9371954918371161194702) (lf 7010429355525432049672) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244337) (lf 882806692772347936) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 8560226109981379395658) (lf 1409359877)) (node (lf 12148121765) (lf 1144000075715411996) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 8486457142587358347328) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016101) (lf 882780301137838088) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 963864884029259820) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1144040757645852748) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 936849886958714892) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777031044682629126) (lf 1116998268757737483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 1116991671688069172) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761493) (lf 134702523662358) (lf 1761493) (lf 1761493)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 8486511180285328752694) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345490641) (lf 828747002958528520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 936849888569327652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 119852807848008) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493358686254) (lf 5903624713299868942348) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 11879456905) (lf 1116991671687872523) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 9371927868729675431980) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 9371981933915436531796) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 999881590580625428) (lf 2105533) (lf 2105533))) (node (node (lf 1515671) (lf 117656804573260) (lf 1515671) (lf 1515671)) (node (lf 101717107957927) (lf 8486511179185817124916) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 134704134553680) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 7010483408616565243930) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 810733699934355484) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 126450682888250) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859747) (lf 720650714552205320) (lf 1859747) (lf 1859747)) (node (lf 3293511) (lf 7674728331454972461094) (lf 3293511) (lf 3293511)))) (node (node (node (lf 145140366778374) (lf 864776894657298443) (lf 145140366778374) (lf 145140366778374)) (node (lf 12416589989) (lf 7084369473998944649260) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 1117012562409111624) (lf 57729796874311) (lf 57729796874311)) (node (lf 679987) (lf 7231799293808627335180) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1035927976698888203) (lf 12013723795) (lf 12013723795)) (node (lf 167129056133164) (lf 8486322028001467220020) (lf 167129056133164) (lf 167129056133164)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 7305676346494193844244) (lf 17249067257) (lf 17249067257))) (node (node (lf 120407194820755) (lf 1026937272333533268) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 16443490414) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 909828290133966874) (lf 3178789) (lf 3178789))) (node (node (lf 123705863938193) (lf 9371765730346996776988) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 1008923970718318650) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273482279) (lf 7231889363602151653384) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342673) (lf 8560226095687728234544) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 1044939579503476798) (lf 155653)) (node (lf 123708011454609) (lf 981870486714007580) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695665) (lf 1026943867054456890) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 7231916385199915925512) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 221195) (lf 954848891969896476) (lf 221195) (lf 221195)) (node (lf 15637717129) (lf 8412535047308448284716) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 1035953265466703944) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023635) (lf 828747003226963980) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 9060286522) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 98961147248692) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 9150612004428334268512) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249018081) (lf 1044936278552674324) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590588432522) (lf 1144030862041055243) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1515703) (lf 100060658991158) (lf 1515703) (lf 1515703)) (node (lf 123710025195679) (lf 828739306377019400) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7231862355198526914592) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3539297) (lf 127555697754216) (lf 1335431)) (node (lf 29140078338083) (lf 1026906483658915868) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 963875879145537600) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 7305766411889671651336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523466) (lf 94562832187399) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 783720904639398026) (lf 8486367059599694495788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1026940568519524428) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 7453232280287582666764) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295474325) (lf 105558217064455) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 954862082686779444) (lf 3691405347) (lf 3691405347)) (node (lf 14967038151) (lf 1103496267042521096) (lf 14967038151) (lf 14967038151)) (node (lf 3383707) (lf 7305631311597431685142) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638221) (lf 1026943867054456843) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 9371900852629469298742) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9371950412022486253726) (lf 8559955857719852957704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424565) (lf 7305793446681575456800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 8486457122796149047324) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 8412697187890150195264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1851594) (lf 891787500392595464) (lf 1851594) (lf 1851594))) (node (node (lf 1433735) (lf 98960878764043) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 1116987273641558060) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 8265123246295321624660) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 999906878811570188) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 119852807815179) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 8412670159695316156468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843413) (lf 1103490771094913056) (lf 1843413) (lf 1843413)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1144040758250029158) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 9371981917422762115126) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101206689) (lf 8559982879317617229832) (lf 15101206689) (lf 15101206689)) (node (lf 3408193) (lf 828759099599880230) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 105562176487435) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 9371972895929856196636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 139646433067080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638077617) (lf 828743704692031500) (lf 15638077617) (lf 15638077617))) (node (node (lf 7674638256168252833928) (lf 100064618414134) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 9371972904725949218860) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 9371927891819419615318) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 828750302298767380) (lf 2089087) (lf 2089087))) (node (node (lf 1515681) (lf 125353654517836) (lf 1515681) (lf 1515681)) (node (lf 105015642841255) (lf 9371972909123995729972) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1103496271069052996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 828753601236353050) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455674396) (lf 8486313007608072929308) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 9371810785588483047582) (lf 119852807847994) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 1044957170481561638) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 122058945527876) (lf 286731)) (node (lf 2885984291) (lf 1144000075715264540) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 1117018059967332410) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608643271) (lf 999895883426693128) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1269899) (lf 981870486713761803) (lf 1269899) (lf 1269899)) (node (lf 15637880969) (lf 94563100737580) (lf 15637880969) (lf 15637880969)) (node (lf 1663051) (lf 1144050653250650184) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 5100748811) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 1026919677798334516) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 9150621013826612281444) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 999906879348441108) (lf 17248821441) (lf 17248821441))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526453) (lf 954863182198439990) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099727) (lf 5534689829625983565832) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 7231871362397781671968) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3162479) (lf 7674737351848366751806) (lf 1597579)) (node (lf 10773132750418740527108) (lf 954848888547278876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1035933474257207360) (lf 14161633475) (lf 14161633475)) (node (lf 1621353597059760200) (lf 8560145008904202862600) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385055) (lf 94567328743468) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 963864884029227052) (lf 3020251173) (lf 3020251173)) (node (lf 12248998395249496195084) (lf 1035951066443415628) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 954868679756480523) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 1144013269854912564) (lf 12282388643) (lf 12282388643)) (node (lf 16577650839) (lf 1103463281961631756) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 7674584207470803320854) (lf 3260681) (lf 3260681))) (node (node (lf 6936696433977169445004) (lf 1117015860944044043) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 8486466144289054965814) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 828744803935240200) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8412679153700431380508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554259650) (lf 8486529200181396406336) (lf 125358554259650) (lf 125358554259650)) (node (lf 15168258218) (lf 999913475612999688) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695919) (lf 954862082686615563) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 9371927890719907987540) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924200) (lf 8560199054298754662412) (lf 25233924200) (lf 25233924200))) (node (node (lf 118209782145171) (lf 126452897726536) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 9150548929844295155764) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1103489671985922086) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 7453376400973216923670) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 7822194192156302082076) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 981890277923356730) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913024035) (lf 7010483398720960593928) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 126452897726475) (lf 1237127) (lf 1237127)) (node (lf 15637733541) (lf 810742496027377708) (lf 15637733541) (lf 15637733541)) (node (lf 1035941177349128326) (lf 1117009263874179144) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15570960560) (lf 7453151215494289850380) (lf 15570960560) (lf 15570960560))) (node (node (lf 3422724115) (lf 954863182198259723) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 7084369478396991160372) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 9150611998930776129622) (lf 14698586323) (lf 14698586323)) (node (lf 141304358756543) (lf 7674566191972782178324) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 32437673631771) (lf 136347495530507) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 954863182198292534) (lf 135802505322647) (lf 135802505322647)) (node (lf 990912328639266970) (lf 1103496271203270726) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 999892586099720218) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 7084369465202851627036) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 136347495530554) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 7231871349203642138632) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342667) (lf 8560226092389193351210) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 122059079745606) (lf 548899)) (node (lf 11476967587) (lf 8043645193033766928412) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 954868679756546112) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652997285959254020) (lf 1026906483658555403) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1044936279761125512) (lf 1144008871808286764) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893198019) (lf 1117009263874179148) (lf 13893198019) (lf 13893198019)) (node (lf 2007253) (lf 693631315811188748) (lf 2007253) (lf 2007253))) (node (node (lf 10182981059645083369476) (lf 119852807700491) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1450129) (lf 864790089602433076) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 1103458883646619656) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 8560181044298291658772) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 1144031962157006934) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581241) (lf 1026920777310109750) (lf 1581241) (lf 1581241)) (node (lf 140202699612319) (lf 6124985639985762959368) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 7305703374689027883040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 1026906483658948636) (lf 11611185315) (lf 11611185315)) (node (lf 42336097181763) (lf 8043735284817523802176) (lf 42336097181763) (lf 42336097181763)) (node (lf 16712016103) (lf 7674728314962298044424) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 1035922479140667403) (lf 1187979) (lf 1187979)) (node (lf 3288702989) (lf 1116987273641525292) (lf 3288702989) (lf 3288702989)) (node (lf 7449747535) (lf 1117018059967332428) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 882806691430170636) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 1026926274868150283) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347856932) (lf 1008905279020564532) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076798001593970114710) (lf 1103496267310956556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 1035953265466703883) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8486484158687564480566) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 999881589775319048) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8486484144393913319452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 9372062987713613070400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 1044909887723470856) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 1026919677798285323) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 8486466138791496826924) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076940) (lf 8486529211176512684116) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9445854497302812360888) (lf 122055186825228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237141) (lf 116557292929100) (lf 1237141) (lf 1237141)) (node (lf 11437512784544503578662) (lf 9150566944242804670516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 134705074012208) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8560226081394077073430) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 810733698726395932) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117039) (lf 117653516124218) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 7674566185375712411656) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 1044936279760633894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 145136138895364) (lf 85770967138332) (lf 145136138895364) (lf 145136138895364)) (node (lf 12416508041) (lf 8412526040109193527340) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 1117010363385823304) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 666609718046916620) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8043600170231632674868) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 8412724223781565628506) (lf 14430134467) (lf 14430134467)) (node (lf 1153061708849987774) (lf 7305658332095684329492) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85232590831888008332066826) (lf 981901273039798283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 134705074225226) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 855785094605422618) (lf 3277089) (lf 3277089))) (node (node (lf 12953329821) (lf 8264961085922410414108) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421881) (lf 1026937269984591930) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867796758692) (lf 999890385868472328) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211601) (lf 122058140155952) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 122059750834256) (lf 1204357)) (node (lf 12013887651) (lf 9371810766343270563868) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 1035933474257174592) (lf 6644359235) (lf 6644359235)) (node (lf 9076843046387410583718) (lf 122058139828232) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 7896071249239915102252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 1035945568885194828) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626131) (lf 136347495383051) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949585891350) (lf 1103478674856214536) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3318163) (lf 1044957169273602068) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638235) (lf 1117012562409111563) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576050203) (lf 8043735279319965663286) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265145767599913156766) (lf 7231790284410349322248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260721) (lf 891813892027105312) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 7896161312436369653788) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 9150539929242110165056) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908965) (lf 7453376393276635529224) (lf 1908965) (lf 1908965))) (node (node (lf 1695889) (lf 819754091852234763) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 981879282807177260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1144050653250650188) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 122058139861004) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238822162438) (lf 1144019866924613643) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996995749) (lf 1144013269854945332) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950551) (lf 1103489670912180246) (lf 16711950551) (lf 16711950551)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1144039658134208523) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956091) (lf 9150593966940080570422) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 7231817306008113594376) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 1044936279626416164) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 8486511165991677591580) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 123151745384520) (lf 56629748359235) (lf 56629748359235)) (node (lf 1648386740299874350) (lf 6051198665889813790732) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14026940553) (lf 1116991672963498036) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751184) (lf 9372062998708729348180) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007261) (lf 828747003763834900) (lf 2007261) (lf 2007261))) (node (node (lf 1319061) (lf 119852807847947) (lf 1319061) (lf 1319061)) (node (lf 105015777091751) (lf 9150593965840568942644) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 16443490488) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 7231844337501482516506) (lf 3162395) (lf 3162395))) (node (node (lf 53328528793629) (lf 7822230220953321111580) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144030826654) (lf 136347495497786) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 999906880556400678) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 85770967253020) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 819749695013699628) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 1144034160575987784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1666396739890462770) (lf 7674521151578461880332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 1116992771199516683) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381430828) (lf 9150404814656219037748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 9150612001129799385178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105599) (lf 7674638249566820237332) (lf 2105599) (lf 2105599))) (node (node (lf 711654513434574986) (lf 1026937269984591883) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639157) (lf 8265006136212335362102) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329564) (lf 5460866824533992112136) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195173) (lf 936849887898239002) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454621) (lf 864776894657544220) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 1026938369496236090) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 882809992917844030) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 891820490707484740) (lf 286725)) (node (lf 8265006124671624773776) (lf 1026906483658801180) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 1035951066443415610) (lf 141300197630113) (lf 141300197630113)) (node (lf 56631493189671) (lf 7305703361494888349704) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 352267) (lf 954848888546885643) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 9371765739143089799212) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 1117018059967332424) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 4832313355) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 954862082686664756) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 9371972933313251541088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 7305766418486741418004) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 981902375571374166) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 1008906378532159542) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862871) (lf 7231754255613330292744) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 7305649331493499338784) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3391845) (lf 7305793463174249873470) (lf 1597575)) (node (lf 55528894275619) (lf 1035913683047874588) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 981890277923455040) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7453340364479616499720) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774704907278172292) (lf 94567060275244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1417261) (lf 9371810775139363586092) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 1117012562409111628) (lf 5436448837) (lf 5436448837)) (node (lf 8523800631) (lf 7674593209172499939340) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925125) (lf 105558217064459) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 963869282075738164) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 134705073684488) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 7674566193072293806102) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 1035951068658057312) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559221) (lf 8043744286519220420662) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 666607519023661064) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 7674728328156437577760) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9150566950839874437184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1851562) (lf 7674755336560062316552) (lf 1851562) (lf 1851562))) (node (node (lf 1695879) (lf 98965106819124) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 1144008871808434220) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 8412697198885266473044) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 7453376395475658784780) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282224791) (lf 123154362794056) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 9150539922645040398388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2040021) (lf 134705073881120) (lf 2040021) (lf 2040021)) (node (lf 3178773) (lf 999903580947726358) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 1144040757645852683) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 9372062982216054931510) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005126304) (lf 6051252706886319079432) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440961) (lf 7674638259462424887334) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 9060319243) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 9371981903129110954012) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 981901273039798344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248690353) (lf 7010429357724455305228) (lf 17248690353) (lf 17248690353))) (node (node (lf 1204243) (lf 100060658843659) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 9150620983040286703660) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 8412724221582542372950) (lf 5839151171) (lf 5839151171)) (node (lf 210015244697710) (lf 7010483405318030360596) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1515657) (lf 126450682920971) (lf 1515657) (lf 1515657)) (node (lf 105015642841239) (lf 9371981916323250487348) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 134705074176068) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 828755800259641370) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516225564) (lf 9150395794262824747036) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1144019320927797406) (lf 123151745384506) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13134550210374361710628) (lf 6494001586253917896712) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3195211) (lf 891813892698193962) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 1044942878038360132) (lf 548875)) (node (lf 6644080675) (lf 864776895194464284) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933595480224) (lf 1144039658134208570) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805324288199) (lf 8560081958509419560968) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 981870490002604060) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 981879282807029804) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1008922871206674508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108019663920054450) (lf 7674539165976971395084) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122309) (lf 9328754746) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686289) (lf 1035926877187293236) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 9371981942711529554020) (lf 14832804037) (lf 14832804037)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 1035945571099918422) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184565) (lf 963870381587398710) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202699612375) (lf 5682263782215928414216) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195179) (lf 7305658338692754096160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3244399) (lf 8560181067388035842110) (lf 1335443)) (node (lf 10773348923200854310916) (lf 963856087936237596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1116998268757835840) (lf 15235375299) (lf 15235375299)) (node (lf 15638257893) (lf 855758703373565960) (lf 15638257893) (lf 15638257893))) (node (node (lf 647199) (lf 954857684640038923) (lf 647199) (lf 647199)) (node (lf 3020251149) (lf 1008900880974020652) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1117015860944044108) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 999892585160196108) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108525670533) (lf 981890277923356683) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 954862082686812212) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 134702523580428) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 999889287296352278) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 1144037459715145824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 9371909859828724056118) (lf 12685058205) (lf 12685058205)) (node (lf 193520556703776) (lf 7231799291609604079624) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408183) (lf 999907979665391648) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 8486466129995403804700) (lf 1368103) (lf 1368103)) (node (lf 116561454579844) (lf 9150611986836148224064) (lf 116561454579844) (lf 116561454579844)) (node (lf 827469) (lf 8560226073697495678984) (lf 827469) (lf 827469))) (node (node (lf 7600842271574581133446) (lf 963869282075574283) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 9150539918246993887276) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 8412724220483030745172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130793) (lf 909804097925365772) (lf 16712130793) (lf 16712130793))) (node (node (lf 7896026205551422750854) (lf 126450682888203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 8265123228703135580212) (lf 30239992635415) (lf 30239992635415)) (node (lf 190221619183690) (lf 1103490771497566246) (lf 190221619183690) (lf 190221619183690)) (node (lf 3293461) (lf 7674737329858134196246) (lf 3293461) (lf 3293461))) (node (node (lf 12819095707) (lf 8412490002516081475612) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 1026926274868150330) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7231844327605877866504) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 909828290939273254) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 774704900767711243) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 7822230229749414133804) (lf 12416589991) (lf 12416589991)) (node (lf 1035945575395639430) (lf 1144030862041055304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17181573296) (lf 7674512144379207122956) (lf 17181573296) (lf 17181573296))) (node (node (lf 5570207763) (lf 963870384875814966) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 819754093060210740) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 9371972927815693402198) (lf 14295916739) (lf 14295916739)) (node (lf 140204310257855) (lf 7305649324896429572116) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 32437539397651) (lf 139646433067015) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 981884780365168694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999919527894007962) (lf 134705074192454) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 8560054946807259938842) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 819740899189112860) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926223028256) (lf 139646433067066) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867797004484) (lf 7305658325498614562824) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391821) (lf 882806693846089776) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 1044943977549987910) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8412580074508629049372) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 963875879145504832) (lf 5033730115) (lf 5033730115)) (node (lf 1108013067185963206) (lf 891813890416492552) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 9887797112474035109892) (lf 1026906486276390940) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1044936280432230536) (lf 864785691287486508) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698537163) (lf 1144030862041055308) (lf 14698537163) (lf 14698537163)) (node (lf 2007221) (lf 828750301761896460) (lf 2007221) (lf 2007221))) (node (node (lf 10537312403) (lf 125351036928011) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 1103463281693196296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 891794097462362132) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305586188) (lf 1008926169741606923) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711688377) (lf 1035927976699068470) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579599) (lf 6493920521460625080328) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178801) (lf 7674638256163890004000) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1044957172494827588) (lf 1089541)) (node (lf 12148056227) (lf 1035913683047907356) (lf 12148056227) (lf 12148056227)) (node (lf 46734143692867) (lf 8265096213702441074752) (lf 46734143692867) (lf 46734143692867)) (node (lf 1908967) (lf 999906878543134728) (lf 1908967) (lf 1908967))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 1144008871808401452) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1144039658134208588) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 891813890684928012) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447049751) (lf 1035933476472012864) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347856916) (lf 1026919677798481972) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101255893) (lf 1103509461450686476) (lf 15101255893) (lf 15101255893)) (node (lf 3244301) (lf 999890386807996438) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 1117018060974129252) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356244535) (lf 9371927874227233570870) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 8559964864919107715080) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 7674638258362913259556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554259588) (lf 116553870311496) (lf 125358554259588) (lf 125358554259588)) (node (lf 69826438291503) (lf 5534689831825006821388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14026940557) (lf 1035926877187244043) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8412697176895033917484) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256791076936) (lf 9150611997831264501844) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2105589) (lf 7305586274501646270484) (lf 2105589) (lf 2105589))) (node (node (lf 1319063) (lf 116553870311435) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578646) (lf 9371927873127721943092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 134703329247300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 1044957169407819798) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 7084360458003596869660) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117023) (lf 123151745351738) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892579) (lf 999887087333539848) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 101166210727974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989884648439812) (lf 85765799510027) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637880999) (lf 9150395803058917769260) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 1144031961552699464) (lf 57729259987013) (lf 57729259987013)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 140754602934462) (lf 7674593213570546450452) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 120407194837147) (lf 981901276328181844) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 864791189114060854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1103509466014089296) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 882806692369694746) (lf 3293473) (lf 3293473))) (node (node (lf 15100813469) (lf 8412535038512355262492) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421857) (lf 1117009263874179130) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7674728336952530599984) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1044949475108126800) (lf 1335429)) (node (lf 15235113123) (lf 85767007830044) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1116998268757803072) (lf 13356277955) (lf 13356277955)) (node (lf 1108013067185733798) (lf 1044936277747367944) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 6346382602072256233604) (lf 810742494416699403) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 8043645201829859950636) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 1117010363385823308) (lf 5436448843) (lf 5436448843)) (node (lf 8121147479) (lf 7674566187574735667212) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 136348770959418) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 9150449850652492824628) (lf 3557187619) (lf 3557187619)) (node (lf 14967038163) (lf 134702523547656) (lf 14967038163) (lf 14967038163)) (node (lf 3449251) (lf 828747003898052630) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1117012563684425818) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814629418) (lf 8265096208204882935862) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9371954918371161194654) (lf 7305577260705321746440) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309873) (lf 936849888300892192) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 8043735265026314502172) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 9371900858127027437632) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016101) (lf 7674737322161552801800) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 98959939239947) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 1008900880974053420) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 8043744303011894837332) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 1044936278015803404) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 9060319304) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996995733) (lf 7896161325630509187124) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843415) (lf 1103490770423824406) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 936849887629803542) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1144039659006836836) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 8486529194683838267446) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305041) (lf 7305604282303086018568) (lf 15101305041) (lf 15101305041)) (node (lf 3277119) (lf 7674728330355460833316) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 9371954881531346681884) (lf 12282355879) (lf 12282355879)) (node (lf 47834058006599) (lf 125351037075528) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 1144013269854748683) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 9371954890327439704108) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8412697199984778100822) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 7010456383720266088468) (lf 2007229) (lf 2007229))) (node (node (lf 1220745) (lf 123154362794060) (lf 1220745) (lf 1220745)) (node (lf 135802505339063) (lf 9371954894725486215220) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 134705745166440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7305631313796454940698) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 8043591149838238384156) (lf 53330676293663) (lf 53330676293663)) (node (lf 1144019871287656622) (lf 139646433034298) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778806341) (lf 7010501413119470108680) (lf 6778806341) (lf 6778806341)) (node (lf 3424585) (lf 7674737338654227218470) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1187977) (lf 85770967285788) (lf 1187977) (lf 1187977)) (node (lf 15637815461) (lf 819749695282135084) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 1026943867054456904) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023669) (lf 5903651734897633214476) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1144014369366392843) (lf 14161240211) (lf 14161240211)) (node (lf 167130062790702) (lf 9371765743541136310324) (lf 167130062790702) (lf 167130062790702)) (node (lf 1744981) (lf 9371972930014716657754) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 882806691967041556) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043492070650799079562) (lf 1035944471588290644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 8412580088802280210486) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195735) (lf 5682227753418909384712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 1044936278955327514) (lf 3227941) (lf 3227941))) (node (node (lf 12953329809) (lf 85766739279900) (lf 12953329809) (lf 12953329809)) (node (lf 141300197744801) (lf 1035945568885194810) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 7674611221371986198536) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 891817192172601406) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 909834889216999492) (lf 548869)) (node (lf 1335331) (lf 1035913683047759900) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 1117015860944044090) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 954848892238331932) (lf 614411) (lf 614411)) (node (lf 15637881009) (lf 864785690750566444) (lf 15637881009) (lf 15637881009)) (node (lf 12101532530700077023300) (lf 1144039658134208584) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465157) (lf 5100748807) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 981883680853540916) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 9371981940512506298464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105569) (lf 7305793440084505690132) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236565) (lf 981902372551442443) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 1026920777310076982) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862863) (lf 7305541231908302716936) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 7674584212968361459744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3359079) (lf 7674728344649111994430) (lf 1204363)) (node (lf 55528894341157) (lf 1116978477548503068) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1008911876090331200) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 7674701293364533772296) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253963) (lf 94563100622855) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 94563100852268) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1144034160575987788) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 999890386136907788) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408773) (lf 105562445021248) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 981883680853655604) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 1103509461182251016) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 999887088273063958) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 1035951066443415563) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 23623114832) (lf 5903633718300100444168) (lf 23623114832) (lf 23623114832)) (node (lf 3506485) (lf 999906880153747488) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 9371900838335818137628) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 1654954) (lf 8560199052099731406856) (lf 1654954) (lf 1654954))) (node (node (lf 1433759) (lf 98961147199499) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 8043735273822407524396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 8486484175180238897236) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 999907978323214348) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14429708439) (lf 125353386082376) (lf 14429708439) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040033) (lf 1103489671851704356) (lf 2040033) (lf 2040033)) (node (lf 3195157) (lf 7305793441184017317910) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 774704902646890524) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 105558217064506) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 855785095410728998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 116557292929035) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 9372062967922403770396) (lf 12416508069) (lf 12416508069)) (node (lf 118211393151171) (lf 1008922871206674504) (lf 118211393151171) (lf 118211393151171)) (node (lf 17181769936) (lf 7231790286609372577804) (lf 17181769936) (lf 17181769936))) (node (node (lf 1543675923) (lf 100064886882358) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 9371981911925203976236) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 9150593984532266614870) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 7231844334202947633172) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 828750302433935496) (lf 136347495530503) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642742935) (lf 9372062981116543303732) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 1103509465208782916) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 7305676349792728727578) (lf 3440925) (lf 3440925))) (node (node (lf 1297089473536073758) (lf 9371756723147742019612) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1581121) (lf 125351037075514) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 828753600028393480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244363) (lf 936849888971980842) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 107764488454212) (lf 286739)) (node (lf 2886000675) (lf 864776895462899740) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 1144050653250650170) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608413863) (lf 792708308590264328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1663115) (lf 1008892084880637963) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230564) (lf 1008900880973905964) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175202411205714526218) (lf 1026937269984591948) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2040053) (lf 999883789067042828) (lf 2040053) (lf 2040053))) (node (node (lf 10182836931262867980292) (lf 116553870163979) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 1116991671687921716) (lf 12953460881) (lf 12953460881)) (node (lf 14295802005) (lf 9372063007504822370404) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 1035945568885194763) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515701) (lf 981884780365316150) (lf 1515701) (lf 1515701)) (node (lf 122610245099679) (lf 5903624711100845686792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244331) (lf 7674593220167616217120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8560226103384309628990) (lf 1597587)) (node (lf 10773348927598900822020) (lf 981870486714155036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8338874188302428700867) (lf 1144019866924712000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 7305793433487435923464) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 1008900880973791243) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 1026915279751938092) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1144037459110920268) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7674638245168773726220) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 1008911878707740736) (lf 117110136348821) (lf 117110136348821)) (node (lf 819754100241744018) (lf 963869282075770932) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135804653068487) (lf 1103489670241091596) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 1144037459110920203) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 8265123229802647207990) (lf 12684992669) (lf 12684992669)) (node (lf 15101321437) (lf 7305586267904576503816) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 8560181050895361425440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 30239724199971) (lf 8265123215508996046876) (lf 30239724199971) (lf 30239724199971)) (node (lf 125357547602052) (lf 9371972915721065496640) (lf 125357547602052) (lf 125357547602052)) (node (lf 827437) (lf 1044957168468295688) (lf 827437) (lf 827437))) (node (node (lf 9731940489) (lf 981883680853491723) (lf 9731940489) (lf 9731940489)) (node (lf 846771849111306380) (lf 8043744281021662281772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 9150593983432754987092) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16712130745) (lf 8560226075896518934540) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805764245) (lf 136348502523976) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 8412697181293080428596) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221619183642) (lf 134701315375142) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162391) (lf 999907978994302998) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 8486276978811053899804) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876195) (lf 7305631303900850290696) (lf 1876195) (lf 1876195)) (node (lf 3342661) (lf 936849888703545382) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 810733698323546123) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 8043591158634331406380) (lf 11879637129) (lf 11879637129)) (node (lf 1035945575865442438) (lf 1026938369496236104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140753059315888) (lf 999880490532110348) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 819754093328646196) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 9371981935014948159574) (lf 14295916691) (lf 14295916691)) (node (lf 140754603131102) (lf 7674584206371291693076) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 50031738724379) (lf 139646433067019) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 1008906378532044854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1103509465343000646) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 765696606430642202) (lf 3211553) (lf 3211553))) (node (node (lf 12953329823) (lf 7822239228152575868956) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047604256) (lf 981901273039798330) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099005867797004452) (lf 7453232278088559411208) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440973) (lf 891813893100847152) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 108864000081990) (lf 1106053)) (node (lf 15235063971) (lf 8486367050803601473564) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 981890277923422272) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185963174) (lf 909828288926007304) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9887797121270128132100) (lf 1035913683047514123) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1044936280432214152) (lf 864785691555921964) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14698504387) (lf 1008923970718318668) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7010483400919983849484) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 126452897726522) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 8043645206227906461748) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1103464381204840456) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 8560226080294565445652) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 1026940568519524363) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1116992771199696950) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 828743704423596040) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211569) (lf 855785095008075808) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3359091) (lf 1044957172629045318) (lf 872488965)) (node (lf 15369281699) (lf 1116978477548535836) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021443) (lf 8412670166292385923136) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712016103) (lf 8560172030501967134728) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 954857684640301100) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1117019159478976588) (lf 7449731147) (lf 7449731147)) (node (lf 17114783959) (lf 909828289194442764) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632915856606773254) (lf 1035933474257109003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1035926877187440692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711868629) (lf 1103489670777962516) (lf 16711868629) (lf 16711868629)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 8412724203990356328502) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321377) (lf 5903651732698609958920) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 891813892295540772) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 9371927859933582409756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 117653516157000) (lf 1630279) (lf 1630279)) (node (lf 1648386740300070958) (lf 5682263784414951669772) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10805715081) (lf 1116991672695062580) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 9150566939844758159404) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 9371972926716181774420) (lf 15101206735) (lf 15101206735)) (node (lf 2105565) (lf 7674521155976508391444) (lf 2105565) (lf 2105565))) (node (node (lf 1237129) (lf 116557561364556) (lf 1237129) (lf 1237129)) (node (lf 105015777091763) (lf 8412724202890844700724) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 134703463465030) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 828750302701420570) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 810733699665920028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 125351037042746) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 8560009900915381501960) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989884648439812) (lf 85771235573788) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637733513) (lf 819749694074175532) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 1026940568519524424) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 828744804203675660) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430828) (lf 8412535051706494795828) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569923) (lf 9150593986731289870426) (lf 14698569923) (lf 14698569923)) (node (lf 140204243140798) (lf 747678909386244116) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407060603027) (lf 1008922873824018516) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 134705745477736) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 891813891624452122) (lf 3326241) (lf 3326241))) (node (node (lf 106113677893777) (lf 9150404801462079504412) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 1144030862041055290) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616163) (lf 747672312316477448) (lf 61029942616163) (lf 61029942616163)) (node (lf 3260753) (lf 999906881227489328) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 127558248497256) (lf 1597573)) (node (lf 8338730055520019054755) (lf 954848888547246108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1144019866924679232) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 101164197462024) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 702640716170477700) (lf 819749693805658123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234467) (lf 8265006130714777223212) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1144031961552699468) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7674584201973245181964) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 139646432919563) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 9371810779537410097204) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1103489669972656136) (lf 14430134471) (lf 14430134471)) (node (lf 3514795) (lf 7305604289999667413014) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 1144034160575987723) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629402) (lf 8412670160794827784246) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9371954918371161129118) (lf 7674512142180183867400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 1044936279357980704) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8265096193911231774748) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8043744292016778559552) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040041) (lf 999907978054778888) (lf 2040041) (lf 2040041))) (node (node (lf 1433739) (lf 864790088797028363) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 1026915279751970860) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8412679184486756958292) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 7453340366678639755276) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 116557292929096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 8043735278220454035508) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040023) (lf 134705073799190) (lf 2040023) (lf 2040023)) (node (lf 3260687) (lf 122058139942934) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1117019160485757030) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 9150611981338590085174) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709890896033) (lf 7674539163777948139528) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 126450682921032) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248886993) (lf 6272559594774731063308) (lf 17248886993) (lf 17248886993))) (node (node (lf 14027071633) (lf 100059450884107) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 8486484176279750525014) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7231817312605183361044) (lf 1810621) (lf 1810621))) (node (node (lf 1515669) (lf 125351037075463) (lf 1515669) (lf 1515669)) (node (lf 101717107859607) (lf 8486529193584326639668) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 16443179118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 828752501724708890) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 8264952078723155656732) (lf 53330676293661) (lf 53330676293661)) (node (lf 1144019871287656606) (lf 116553870311482) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6778806309) (lf 7231862342004387381256) (lf 6778806309) (lf 6778806309)) (node (lf 3457353) (lf 999907980068044838) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 85767007469579) (lf 1138699) (lf 1138699)) (node (lf 12416491657) (lf 8043600165833586163756) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 1117015860944044104) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 6125012663782550487052) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 105557411708939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 864790088797077556) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 9371981937213971415130) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249067201) (lf 891813891221798932) (lf 17249067201) (lf 17249067201))) (node (node (lf 981871590655615114) (lf 1035944469373550603) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 5903588682303826657288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309861) (lf 7453340374375221149722) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 85767007715356) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171377) (lf 1026940568519524410) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 828759097586614280) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 936853188446388286) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p31632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470625f80cc93d327a41de89fa8e9720bc3a551bf869e448a3f8c7d10e491ce605887f10e7146f618080cca377000c8dcc06100e546de20b8490a24b449405850ff85ba43fa8dac7d30fcb21443f251b3811a0ba40665127861a0332003c061000d1f56058912702711cf605887390e7a213c41f87250faa001e0038460a36301b417580cca35f120426751ad869e44328d5c6070e8146a601b80968e8302c43a091a7902e20c432e51a5896a44ea8d1c06108f6118a003c00700e91d0e3a180b0a343018409c519fa2ae1fd289dc47d00c244ea8cec7390161466e15282f8a333440412a483990a620e433d519580c246528cbd1570f3101e60308078a32b00ec039519385ae44328c8c061223501de0308076a31f0fa417e510d80c244b440b878704a6003c002910ca25b018439687572259449689282568f7b20bc3de475f8ea61d7a889c0150162444c38847db8f7e1f6a4e7c9cf01611cee39d80b0a22b0e6c058911502e11d1e01c8061030e01d43a3810ea31b45f41f8518ba2b207828c4c061012601d48c3d1570e6946160e682ed07c1460e1dd83eaa30321643dac8530f6945fe03081bb03c204dc3a98770a2871fe43df87368587022406982c3228545f642287c4a2f7205c38c50fb816243ec03a471f8e3e200a8bcd0870b5145de34c86c6a1772164407c853101d1ece85d87b2908b211c42251758e8202c28b9c80b104221723fec8530ff945c618d8334a18b0fac86287b2a2df438c199516d8d461ba28b5c31b066545a60e683e480ef120c01e8076a2cf21348245165862210228b1c33322c31ea43e5884d0d91457e19083c5073d215642b885521151d1e3a388510e4d457618d915b873e1ecc42b88410d8d1e060678780a2a70c6c8a9478d853602c4889878c8f17213c3c54783907e1e0a8acc77122af20fc394514980ca45228aac0630162449c09f5153866642bc1cf515190ae1eca38ac7830e2a20b64168658a29f03241f2514d86661e5e87186c68e671e5c399514b8f1a1e5e3cb82f8a29300e403950e5a1ca1b1a8a3c8510e65451631f8668a287014c04e514190a21e32892d1250f0544fe0fd8410a26701948995121837206240588095139f1ce442787308f030224025809c8e37273c4f1822714bd1c3e3c087870e1e1c6c39287d9224144f639e80b0a27702c439c873d0e1e1c5439287d52243448403b5139907e1f5289bc787102e1f6289ac79d05f144ce1078254a26302c439c870f225f1e5417c512d80e6000c09b512b81260bdc399879790a21e5a894c08f09760332891d12301611d4e41f8752a24f1d4c892c83f0e79448e39f9071026d1e7638d879ca243001c231511f84d619a23a7c84f0e9d4476031803b223701cc05890fba1f61c923b0c82f0ec144268848780a23306fc09b5117909e1e023aec8510eb91f4642787d0a22b1d74889c8510e7544461fd83e0a21f1db40f1417f811605fa3aac755105e1e12886c13700e6442e3a79109909e1c92883c8510e8d44161888410a2071c6c3c351018f0e02c438d87408307022c0c150ff841e094a0c1c0f7030543f617b80b10f2a43ee4278738a1f302dc05c83e4a0a3414436243df8116060a1eec3df018e0f723d8c6fb0de11c8639087b0a15f42bc3d950f78a0643d640186c90e3f1c7c42550f38e4642f2878c69921161c8e3918854a1df0e7c33c854ea1db12a42d550eb82920dca874c69b0c4e1b12873c16f031d4376401831b0e3e1e9c19a508b8d321ba238ec6c52116211438e87c521b9427e84f87b2a1cb0cd4871c8430f43214c3d050e190861b22869c69521a5437e422871d0f8a0faa403c8070e471c8c42086c8a1bb131c33682f507d51fc638787f109a1436e06f8204a1b3137c28150d7875a1b8286ac6a708be1462869c3250685434634787010c7e1b4a867c8550e461e7c19a50cd8cf20cd2865c6990d9143268378032a18f077c2d450c58e461f02861c7ff0a05430640f871f0f8e0fb285fc4e10a9d42f635286e8a1771c8c3e083ec8f57215c3d550b98b4e42de3fe8853103542d60ef83eca167138c2a747a38f460fb438e87c4a1632154857c8570f3d42b618c8334907720ec33d50ab8ece1ffe42387fe901b203442b8762a1531ab437850a7902620843dc50a58ff6428e42b880ca143203484fc8571081427638e87af06a9426e33d8811108e20ea84cc5190ff6425e42b8806a12b1d9c849c8470f45424618a83030199423e1d486e0a11b0bc4151508b8d8a42262d39087908a211c40e45ed8d2217b2842c6f90da5420e26f8500a103006c017844ca0ff084c15e82a2a0bf109482f507d85f241ee3c0884f0f2941e637f9077874e1b8283ac06f08d61aec23450738fae41c641787548c1701bc260846b0c161834346506f842a085c346506d80de1304234506b8d5a1ac42cc5069897e419e0e4859aa0cb12bc2695063816a03041025061818e081282fc08f098212622dcc5b90b621b8282ec695048217ca82cc08f083e416282dc4bd0b3b01bc20e846a8b3316740648598a0b312ec24c5057897a11a282ac3af0dc1414e10c82a2904b214c41250519082413e42b8854a09b1a74364504b81fa05f2824c69f0d91411e27684ef0065411636486730665410e19083b50739410610c82ef04c540fe271854ca07b133481dc45f090d) (ReplayFast.packedGroup 6 0x24da2aac083010e16042c28999131e138c2aa52818216064a93ed269134e020c04392610aa625fc2718535131d49d604180870ade15d49435269a50249a43dc881324ea225c0408769010606440ec926d126e1b7c93e88b306160e4c20852758106021c2bc8573250d49a69348083010a49d43785287933249844bf5281a50226ca942c67f0c854a0648c9281112e020c04286910dc249f445983ab20f2235449b831b24da0e8c941d1510ec54a0694089b3936619344b252818d221b8493fc3af116649f63288964a4f70bc483f52798b9e17ba93ac3b324e949de041808524eb0e8448c527392322354938c31b074549be1828408a4db020c040926b83be0642934c6ad13821ae434b88f91232020c04283210746499e3db9265908a1b22931c4bf09b20332930c4e10aa545a617891688fb301943ec91392206497e89e800b04a9497604384b71041496e04480d10199496620e8468a4af015404f504b882e11f4925452d898a0714296904b0abe07e42cd52558392037c8e052538e9e1cc2928c5d50c85493e2bb81b4a49b00f423b924b88c61fc63f88074a4933b343038ec4a48f15bc0be801b013d49162c584f10ac9490e0e580f702f5412e2af904aa48317ec32c476f81261dbc0f1523f81f605ea91ec3e9037a01ca91dc1c3069e04da91cc527029948de0bd817f01fa159289ad1350ead068e0d186e08f2717643c952358af21b82919c6b90ddd10a621484270d19445604282df222944261d68340a1ff442412a422b84561dfc3ab4405869e039c87f8755026d100620284010dc148c625e846aa45f20ac408854ca45b161c915c6fd0ddd48a6270854ca44f08248ca910904a5489634086d2a4470c941a0522180d6074406643ff87fe1b8290fc0370902129c90ec075230e025290dc5cf0bd91c5638a9132a4331efc32c52178096027a332c6650dc1485601b91b885c30b8489e52138196136a908c6ff0de1483e0ea83daa41b014404f520b875e0b3a904c2ed03aa470a8c5c20b0536462c11652078baa1922902c41308c1480e02d844ca403078c04a876fa28e1dba8ffc42108a147f61b583650d1947ee16b85fd0cb147e6262853108dd47de2e78648a3eb1d2439a51f3a20e04428f8d15903c547be2628468a3db0c6c1ce51eb894e02528f4c4bd09b5197e32f86e0a3cf1ee4409854ca3cb03540d4809ea3c7107422651e18062113a83ed07d04a9443e410910ea3bf0614099475f82721d7c0b951dd883a11c28edc34b07b547668ab8074a3af1adc37751d5841e452e16a914aa3a717ac22851cb901619ea8e2c3e707b546de8ab91b8a353035405051a5a21646e28c7c2d5231d108621184210d19468e152809ca34346e48859118a33b12cc26851998dfa1adc2c286eea3270b54153918f8416452e8a5829aa3171df43c75189903e169a892c041055e44928aec0df09b544de27084390a010dd6399809286db0db43428374a25744dc2315125810244aa88ec0652331215e032912490a71a7c8ae4851810e4692387c0670e1d213e0dd911c8c171094305484785b2463a41fc087236d1d1e0748746907b02048c4483b8376472a41bc06f238920d60dd91a0906706ec8c948318962468a417c081235101d6030807482e3020c0b8425380ca094a04bc081012d0a6e042829a82e7020c0b9446380ce118a049c0810125123e043848e88c3019c230446580ce119212cc06504b1095e0328256827f018c09f413980c604e209dc063027504f6031813c826f018c09b448d810e123204ac0810129124604384909057211c41d4809908e20223eec8470fb91ebe42387ae8fdb214c3f6476590a61d92389c83f0e2520a641f88288efb20fc3be4749907e1d22410c84f23391c36427870c8fc7213c41547cb909e1f8a3e4c7cb0f911eee3e587ba8f531f2c3d4476b8f961daa40fc821103d204e41088129017208440548039042200a3f0c8210fc11da641087688fbf20d43ef471990ae1c62413c857104d1efe3df88328ff31efc3fc47cf8f7e1f3a40bc81710611dfe40b877e8ee720bc3b9471190a21c423e6c8510f991dee428877a8cf720f433d4719906e19ea00ac71900291c5e38b80148e271c4c00a47118e220052386c70d002901ce0308072a1ff019487f511981de018c88c47a583721e92846c08d211942163479084a0ff023483f505780de415a24cc08f0931029604480a48143022405045ef8d2217ba1a2c69506890d1e34a834684c701b413142a3811a0a8a829c08d20a511ae037846a829b01ac0a6409f8112027a04ec0890139028e04480a28be71a442f945f18d2217c2288c6930a210d0e34a834286931a541a443418d2a0d02369c68f0da5412e045904a82fb022c0be417b811605ea0c0c08b030111b6037846c88df01bc237446980de11a2836c42520d94106036904080e7462c03947a5810603a40c381708f27175c01947298e5220fc3cc82fc835b1e9441a8792835706b436f81aaa3a30b648e850698b7641a28e8c3e905f5473e2f5844ea39b022415280a088e301bc238517b89e215aa207c6fb0de9101e20786d9080d1fae3df87ea8eb7213c3ad5101a20209623c3c01522f61e1a8e5c0e7026d114e0188452a393050407f425580ca09528e3c4bf0cd91cfe1f490fc81631cfc05851c581c212f406651c381c2)) (q (ReplayFast.packedGroup 6 0xdec95a53038d720f44981533d89e215949528532a6770e5499753398bde17b402d9274a66f0ef41f65335811e0234903500fa01e387c23b9016a667379c7e484771f954cc6357932f8e0a1b4a996c8b101120234182823905954cae11c8348a1ff43fc03a5329811e02343408648a64f1ad43d853258202140a991c7b7073d258e20b91129163258c45853218402104233dc67b100614024b1c65112c54c7e047808d23ed4c7612085ee9db73b8c76d81891cc54c562b79314a637210c3d09170916322ac047808d11614c668b08334916319348fb88b0a6270ea4044808b26251d0625b8740a62f210c3d0916aa62b023c04585810ad14c4e2bb81fb0361258e047808d0c9e258a988c4e10a054c1e047808b0ae24c1a987c7a710064362986c50326170cd4984c7a910094c1e275856aa6071bfc3794e9787563a5a772c3a71dc9412e25a904a9dcb02240468ee492c747dc4b1509d811e02343234ee5860a0b3274bc239059d3a1674b8e8486ab1a7c1aa4e97a6063b940c58e969eb3427442d4e859d0a3d621aac3550d921c844265187806e01d48c3882ea60b20ac42d49a7874e269a76ec6df08213a1676e818d1d094c0e0c381891cc94c068858136a5ff015405052fd8436087434652fb903616a28dad1a9075e027a248c4b5082e11948da8490a5f316dc2d052f780ca082438652f5896e105c3038464a5e703bc3ea52f1824a0d22977c0d305760282976c1cd02f54bae06e92e983920332973cf0109023bf2972c2e9056e4b8e10982a2a5c3071c17683fb07b54b7e75e803f1e0541161f687c30f8a1e84422904490ab2154420496180b647fa49ed2df127a10f44b052df887e10e44a352dda512412296dc7f108c142ee85d854ea5b3037c0688e6c9def0b5c16d8ef6a5af00dc24f809482e306fc0778170a5ab0bb41ed52d380ea4b468cf84d0a59f023417880cca59b03ec1ef858d07b94b2e07380ef1cad4b2607d83dea58f1c4439352c58f860fb2961c03923711f5603187d4a583016c01952bf85aa082c153829aa57b12e42fd84628e671ccc04b52bb839603dc0a652b98a464ade262846ea54b13049524ed99db2148c76a52b5864a0eb41a152b3839a4ac617883daa55f169c40d881d0ffa2114284850308ea19c436252ad8a6a1132955d0930f8943ce1e290f2a55345b44e2c5a91383207c42e49a7860a10424ccc1210685263e11c834092ff04a41c58342929b1c1437049378aea1b8246ac6b30c72225e38086d2871b13c42b3430d81e205ea097c30d103e202c401812f13824aa44d385450a7e25344bf430da55625fc42e812f13820c342a389a6861b266444b812f13820c344e2808301024ab49368193032224dc08581d90e0a23541c683a50a7e102c4c783b322d94ab609789c10ece1dac3ff8809104614fc4a6c98f09be420c4a685a6a55704bc2a289c0a4ff10c42804999a4fe266409789c12552269c955854512fd4aae04380830aa2203c40d85a7102220243ff812f13821384280894d0a7e263a4a6c30d138a1a8c28c847312994aa60978547138149fe93f8573025e2704953c68f25154a96212846aa54718f42f74455847a26ca225c44b003e1152945c7010dc149f602a9275883e11324d9c63924f1259642190ca825f04bc4d948b38cea14023f6c4df0ffa1402097c12f12c91616275851089570eec1d0412fa4fa210c255880f025e269c93a8691251912ae3da88b3251504be93e8843101e1fb409784ab12fe16144b2843912991fbe1c583488b0b49f4421880f010604bc3f684ab12fe1ff43da80850fde1402255c083010e02042c28551133215c42888431129a259426684aaa543052494fc6bf0a654a7635f8370a5371c2494cc3110cd14a5e1888406a52b0c941a252938f6e424c8b852918d7e05241b8528d8e0e1b8248cc5cf0c8504be080812f251a25fa097c10101060204097889703261d9c422927c825f040418689c50d3204bc46a86c910861e848b889188b0b020c04384dd09d61612947c083010e4984861c4e121862042946c083010a49f442187b50ffa140c3f7c6790fdd49f618690cb138944163849104a4ef1c243705273903620743fe88450a0619c4364430d8df60c32934c5d30ba200ca893c4eb0ac923e634886e09167020c04283ab24e50c3618689648aab0bfc893430da4d2269c93e858910d601fc18685550cfa1a0437086511166191414e82b924c619b22aac6f10766155440a87bb24ed0c3693489a70b0e16242aa8811108a21ac03f85b10cda23e437882ed019a0c34945c651116549f62aa8811108a23e437747ef874624622c2c5531331155693489a70aaa161434186ee8b0b49a44d385550dea0ecc3f7889724d2269c2aa8083010a2464377867d0b0a0e823f7d27d12fe49a44d38555010e020494584c7129a259421c84ab0fde1ffc84191d7131d4a2e93489a724ea155404180810b8a07640c8928b0ece1bcc42288f98d721ab447c904913814a2e1d98083010202140c88763123245441d05289a2fa0fb293ed269134e155493e86ee83f307e40f680cca4fb49a44d392750d26155493e89990ace259435c86810ca222cc207864520f2073414e83daa50f211482445858d5a270493489a724ea1b841d688d50f6a1f0c35c88f901060ecc42986210dc219a41d482f507d6) (ReplayFast.packedGroup 6 0x37547d1438b8a261214037806b07163d4478981630072039c6ea8fae8717144c037806d00d6058c1c58f311f1a3bcc01c80e71bab469441a438b82c617ac2f386910bb601bc035802100460e2c76c8f231e9e3ca401c85250a3a08248ca868d0e4e1cb43bd879d045e0cc46ea8f4306ae0cba6eac06f00d6211c1438f3687171a442ed851300de0e2c6ea82a51be601bc39287270e9e1dec09c8003001e039c1168eec9bab01bc6ea87251be746549618eec9bab01bc02f80230e9e04e409e800901ce0d3c4108f0505ba423477c438b82c603040378021004602ac0e181bf03763e847c28f5d1f5a149428e92270d1a0d2c966838b065d370e31686bb26e5370634c86e48cb7068c034806f1c7e37040358daf09960314060805f02be058c6ce8dcf0376375428985a10dc6370c3a187bf0cb6390a6e1c06d00de01a46e18dec9bab01a4037806b1b5e06ec073806d1bda1f546e1c2e51c853706034806f010e020c71d8dbd0ac24cba6d4c709211d24d61049368834711ec23c84cb099a131c06280c100d2068c4e18e1d1b52144c49a89170b3d24d623c847b00d2057c6d18db5138637040b189349b8306ec2a580e70ebe04e46e187510ac21f949be8e469b53131c06280c10b42245e37d866691ef1ad49b841a388f6132c26680c5018201ac034805f03461c2437d86611b82418c6d488f70b42386c6d98e0b02be058c6d08dd501ce06ec43289171ca20b6c8914917818603041a583e3122d23de26684cb08f6068c38486610df637048318da911ee38c26d4c54b00da01ac034805f1bce37cc6d48df71bca158416d8def010e105c24687eb0e8606ec0b18dc691ef13c447b856125e523de06180c100de01ac0348e510a66181c35f86bb07c6245c47b52f3804a005c29c84510bce190a90cd1790d9546ae1dd908a9c6311cc23d84cb099a0e540348e131c6238d2831c4cb08f611cc0d186d70df637042668395018a030403491ab0b42418c7098e318a7238c2831c53920c546ae71a8567071a142c2a44dc1818a0304036806b00d2017c2cf8df31b6639441728607265e370404181bf24321d0a0d1c47308f6132c2668395018a030403480210346384c71a8e3125e6167c9bd86e300d201ac6d6806d1bd6017c04181bf1c720b948d552f389d615c40af85109c6301a4239806b08f636b42a4816302be144c6e68d9b0376039c09c87510fca4bcc2a5875f1b761584718937d882e1232979c06900d636b40dd806d1bd6030401092f326f70f7c6dd52f381064bcc1728e38a65f030401083dea0c7009400b9062a637067c0bd41a3804a005c0d190638c76114246bc0c301820fcc1f141a3a0c6068a45ac8b511ae089c4da524d8f420cca831c4c7050e19b26dbd31b0d9536366bf8d8f1af606246c64d7fa0c635fc0c58db6a0c706340c38d7c834711cc23d86930996133406080b500da01ac034805f0042005c6f38dab1c26143c2868d9710ca068c384924d0dc20e9c1d4809d02f6360c6dc803f031602540df89ce834701a470d84cd0a7201a40358dab1b2e039c34984fd018a03042d081670df6418c0c281a31b0600fc8fac09523ea0442926c2e51c3d492e81b8e14872b18fc1ca508580de01a46d184791b39393e474937a9c53004c002924a9b6b01bc03580691b6a11e46d7493580de01a46eb84791b9d0e561cc83950e0238a21cac395018a030c060839911d24dec1f1895111c624841de853f0b424002474c6ad21090e561ca870511d218fc36986af126a270c4a5937f00da393c7e84f0789be43526cdc06f1b3611ec2408f069b3701bc0348d9d08e6366a81bc47b090240127f1c7250fa21182727c5ff203d270e0378069138640dc2428e3e9c5323a403486d3126a4dfc4e1c47b08f2393a128d1950e4a094441049938826493249ac0c501821ac435685a0827f09643aa813e922f01ac0348db3069e38a2474c63f073214fc2a288ed26f63f8c48b88e911ed245e4768fe326f60304062853f0b42030c9bf891707c6400449a89c30d52117c4c949c392a20ef44904935926a0ef44e14fe38d5e225a48bc0c111da031429f85a126fe4cbc34b86af26fa40044c98fe308be270c1e289169fc7030447680c50a7e16848008951078a240a4c9c0c1018a16840368993131626342d38819209e1b9430385fb1fc54df61d993812706117c4c9937d13154e0e4e1937d13494e064a8937d12894dfe0379012a6fb1a5c8c4c6e9231221729bdc0c3018201b4035836d0d664cbc1f05379877a42f41f593778f92217a9bac7a106694dc6037806d0c394db62b986e091db0e649b848e991c623bc476936d11d14dce037806d0b9a186a9b8c6ad0c7e42129b7c6a7239643529b6c4df21aa169c84b8818a6d701b403583d106d9001e39587d708f6001a9b4c2d722391c3e3878254a6cf08249b2c2e504a947668ec87f4a6c71bec3775361883e12629afc0dd07f616dc102535d8d721bc29adc2db22794d662af83de902f123c32c88170fd14d5e216868ca6ab158482f5353838604fa3afc1bf01de061c3af5351a5121b2a9a7c19d06194d361d781b1249e4d2e07883dea3cf1754339867124a21914245829923ce0e729a4c54f268f20340c853458d6a1bba9a1c69b0d8913a627493418d7e1a3283bc70b20ed4c36338867326194cfe2bb85c4a56b))) (q (q (ReplayFast.packedGroup 6 0x1ac010847b090a3cec80a8fcb037623147db803b04124654393872b0ef61dcc11781e30662477a4dfd037201126868b09170931b01bc0af8f9d08f63e6a4becfa308f63e924bbc15f202521a62a1886891af0a1c7fb48698a76057c805453b804a005c22643518c3a0e544d4853b06a2269422f86270d36262c36288430ffa235c23b853910d1235e1a6815f0c3a0d444d2853b00da01a46f386071c3d21a6284897686a30d3430e853b0c6a21a41ca806906a2057c70e84751c250d464d4806902be143c70e83510a9121a61ca806f004a005c31a815f1db2143c2a48dc308a120be47b85a08a770d3429d806f00d2057c70a9037105d21861a6806f00d23c521a8c62706a114ee1a6853b0a1e009400b845100de01a40af8e15090a18ec80a453b869a057c417450590861e84856434d80de01a40128017069a36742828f0f1b3612146ea8f128a0b01bc1a68f110b6625a21a6c0c5016a0d3423d847d0a0a3c5c78d85178b66136a282c34d0a0a25a423d8efb1e0114161a684771df211ec30e806d00d6009400b85050b663b5c77a8f090b6e16bc2da8eeb0376150c46284511dde1b842ed803b04124654393872b0ef61dcc117822d03c6079c19882a5030a0f9c1d845059e16106e01280170833150c226434d8a0a0d3429d8394869b1414034806d1b26187429e89a9069a368c2ff83518c5226946e189a0869b187403485050a7a26a4434851300da364c0358d8b1b2e017c31083511b3e12c40b18d8f03760d346d243518a2601a46ca8516869b181c172913d22721194008841b083245541a8834d0bcf1b1438c88408a0b01a46cb85050a2f058c6c7450580d201b46c98da100d6362c68a8d9700de017c012801703763bdc2d785b30b6a151c2a18d9f1b364214258847908e6114446285e71b221b841048da50c0e0b94282861f0d6a1af446b8d99069e21848804505937e25f44c685150a2e141438f86c49def01a40368da10c3a0314060806f1316168422f89a50d6a1f762ea861e8c3b031405a80690b4a0e2c30e87dd09b6367a6cac06b00d2362c0dd806d1b2601bc6ce805f0cc636546d28ef70972181c78c8465001a00443ea4f198fae44e4838913d001204e23eec5a50c3a01bc03487dd1e2b057c70a4e5388ea38ca71cce5308ea38e2786c2811bc11f761ca838b0c3a01b4034815f1bce3c3470e87dd1c3d3c36034861d071601b46f38395004a005c23a85ff1c26143c2a484511b8626fc957897c9e0b17342f749b18c4e18a44d847dd8c0e18d43ee47e18fc2212a723c15f1c3126d604191208e970b8c8d6461d8c3a057c3a547dd9dda26fa30ec38b018a02d43ee861d08fa136c78b481d8f420ce230ec38b018a02d403784db1e1d186630e86810c311f763a5838b072a3c1472386211dda18ec4da85a7103a1f742f184869c8f01bc7234f058e960e2c4b48efb9df60a047774efb9df601b477a82d704124654392911704aa181c78c4efb850e3bea77cc025002e1a4c34884511a6d3bce72c81bb1ca93b5615186468e970e2c06280b50e96136c780474b82b61d2c76a4eeda1121b2a76ac3950a92143c76a4ed99db2120c23b90149db3401423e900c9dab01bc1c589691ca34044721c47720111d2e1c5806d00d6009401080170046144c29c882f08ee11f44b48d5920363f3c79e8f9d20124074292851d0376114446285db0bce3ee43a5868c92d3031405a84da918b009400b91d2905f031405a806f09b6404232dc0c1269d0e2e1ca806f00da01ac03480250042005c01181a30716355c70a8fcb1e76404c2429037202a196c77f850f0a92056c22885130a4a14747cd85db0bce17ac0dd868d1f6e1d2e01d919504121c94393874f0ef604f4117834b06620cba32dc38b00de068c0348e15202601ac79d806d1f9613341ca80c1020200e4073865b0e4a1c9c396874f228e441c3ce923b1ffa1d2c75a882f02ce4d7c0cc81851eee04440df84fd0272144c2a4482f80de01b47e580b5002e3fbc16b91cd05f11d2e034806f1c2a00e40608023012a20bc0c2818d054a3e6c846935f1fca0aa47f7465b80d201bc9618e148717068c26584cd018a0304037806b0cb60e2c0af874b1daa3d3c01c859b118a152c00880e91e3e15847288f4a8e970e2c26681a30cb6057c0b1848509960314060806f0e963c447898ee90b36152c4b48e430022000c0778ee10ac23c34728c48d236e1f9a721c06f1dd2390c8ca8e4785023bb2721c54b037601b40378ef300be1c943ad81731dc2158478a8f0d05ca49724b4c0c100de00840c289591cd206240bd8ee092b302d400b809e8e970e2c1ca84cd0346196c2a484fd02c602d403780170072039c4628fad12123b1c3a58185013d1d2e036806f1fbe00e4088874b0e564522484c18d23e9231632d803907160e5426681a30a921a4c0b18485018a03042cd85a10ae237dc27e805f12d2256443286cb0d3a210c42087a1212e14642728e43030a0ebc1d6811111522424462874522d6088c3864e43818202d40378021002e027c43e8e3b82f638c67188f5d03163a6a718c18d030e3a22705c6cb0e3e420a6fbc6fb0dc123e637d88f89be7009400b8dd58c76113a1c5c5130cb612040d184cb00de01ac012801702be14e41c584511ba90e2e1c58513090201bc0358dd59b363d1c0b1803901ce) (ReplayFast.packedGroup 6 0x48ec419902f069625623eec54302c60a0401c91b90e4a445c3a780e700da14ec23d84771fb23e947de82d7106a082422f8254891307642d64433903e16b21fdd1f30ea1068e21983fb00d20fbc2448e1908f201b46f3806f00d6386c2db81a3072a26a43ee88ef06da0ecc42a89ad0dda387c1b986070d12187c4d247dd872a26a40348e1b00d636ac0368de700de0d3c7088855135a1bb470f86070fba26923bfc0c5016a005c26d91b50e0e370c370474d816a009400b844f0142350c2ed82a50e9a19663bf822c87f708bc01c91b907de11f423d80c5016a0fec80e8d9f08650fee39383fb091208bc1f7847b00d63cf40739107007203040128021002e11346a184fd1d7204446ea818502f63dea244cdbd086701a4117810100d6059a1fdc3ef08ee01b47e4847b20121c943f1806f00d2198c8078fed0972181c16d865887df031405a806f091210cc3f083ef206e0fea1f7c48900de1f8421980c5016a0fbc80a848507f7367c80843ef8fc201bc21983ef0b6e404a1f7c7e100de10cc0358f3b1b7a4044310806d1f960e541c589a91bda0fbc1d9834f06da23ba1f7c06f1fde07647fe83fb125e0fbc8be86ca9bdb1224117806b00de1f8479d8039086636f4808838b072a26a4073806d1f96076403482f505ae452439287270e5a0a343a791070f3a0884462923b09fa044c82282fc9b7b031405a8d9f8b86136a6a1c0b5004a005c04f844d030a37b2049c2af01251f860b184328b73120c6b04433891208bc03785b91f36367c7c984331b7a0b143f0806f1a86031405a84851f56218426d4dbd816a005c05047e1850e3eba219c06f00d63c8c073806d1f1a00e402f8025002e3a6c0408dbd0fc21cd404a82791f0a465410487270e22441c21981111f4613f42264dbd80de06146de8e309bf7070c3a54dbd804203040bd4d9f845e01bc2dc8f9b091203040108d9f030a38ec11784890b7201bc7cd8d9f030a01b47c691490e5a1e7416b80b5002e466c04e4d9f80de01ac79180e700da3e348a487250e4e441c01c811109fa14ec7d18483087210d47d782811f0a219497b45b9845e122401c806f00da01ac2dc8d9f1b7a02ac0dd81bd1e763cc47a68481090a373c8a48f471ea21c9439386d1222e441c29d84fd0222003c075825306aa150c4d44dbd891208bc01c806f00da01ac6fd90111fba3d340738dbd229137ee244822f0072373c6cc4ded89fa04426e7c5a5071536f66cc87250e4e16943a79107106a044428984fd073215226d7c1bb01ce00e439287270e561d3c8838773106a04440f1851309fa16941ca85489b3f00840c280c1045e05ec0c2806f016a005c04f8e309b0f0b744274d3d87762152403c69d100e14624acc0c301820f6a3abc0c100424c6a2dcc0c3018201bc035802100461d5c0dd81b91e3e3d3c2dc932f0ac205ec1d78ed48b731d5c0dd806b00de3d3c69e85b912d11d5e06280b50eae136a3f0c039236d1d5e244822f00721f843ab48618b7a367a3f0d1b70ee11d5e2d2822f018201bc01081e3030a38ec0c28958891301bc034822f1c2a12240b18dcf0eae1694034806f00d636bc0dd80e702721d4c3b88d21018202d40f187e1030a06340c38d871b7a491c37085b51c7d1d5e034806f00d636bc1178e150912058c6e781bb01ce04e43a9877112d238f41c581e3030a06346c3806900de01ac6d781bb01ce04e43ab879d10c238146fd486180d201bc0358daf0376039c09c87530ee201b46f680c10042021416e87d5099621840f14e05816a005c04e82a500da01bc0348ded0576381416b82f89ca3063404a4e47816a005c15f809c9c83021410787109bab00fc0c581109b87009400b8575089912262448dc30a8637523f0c06900de01ac6d781bb01ce01b46f680c30182017c72081e30ee21d4c41d923b06961f82720c0c100de01a4010818510c3061c4304e2f831a48026eac06900de009400b844d1c5e366c31d865a921300fc4844dc380d201bc24485b31c7d122606280b509b612223f0ce2307e60f6a244c06900de38f403780690a2608bc08080c5018238fc1ca838b0b42166c2a489a909d615c434e851108621224310862711ee2692244c6c50fc212226d6c06f00d237346e984731b9d366e03780691b3638bc71e847f1c81366e6cd8e3708e639326d2c4731be1368e6c484731b09368670184731c11367e2e086e09b3b01ac0348dad08e636c26cdc4791ca536668f891b89b2b1c948dc4097855e025a6c9c7070b89100e1438ff487ff100c1ff4d918412094a38fc71f0d95363e20d89689b1720143d48338937f009400b850d0899263638f850092f30b5c41087d50e4a46ea4bbcd6b090235824a9c20f223924f616e913290d30a64821485590aa45da430c17b1b79187634f83518f2e42b21a6c025002e1a4c3488450845f0d441a68069045e18742d9815f1c3518761a68351045e1874430815f0a8611cc034853b1c2521861a6822f00d2391a32dc93d12a610ec4bc461d90c208be1a8834d045e11dc240843100de18742d989768c3b01bc0af8e50845f0d441a6861d00de01b4035805f004a005c43485b30b6e16bc2da898d02be150c4df84510d221b8432d822f20223cf47bd8fcf08fa020c077901d118a3ee401d8209232a1c943a7870d08b220d2117c025002e11442ed806f00da)) (q (ReplayFast.packedGroup 6 0xffe270850087171ff440d85ac86bb10cc425424f8e461b92057c03f1c5d008e0578025002e106405780230a7214ea04ed0df0d95008e11783ef03460274057835d004603140608025002e373c4c5845f134a113c316882f1385017e3bb87f909a5008e0b180e700da01a402f8025002e008c040803f1b1e39146f88dd3096a105c0dd818d089a13f42a185450222100c3a2874f0e1a093c41d42c5812a061497640239b1e058c073806d00d239146f88dd31b1212d420b81bb08b6382401181390eb21f6c23285ff050e3932011c16300d2374c0dd806d1be2005c2898e4b00460e2c71392ef080a37f2011c9bf02c601a46e981bb00da37c41a680c30182008c2da86e107fe0b141c182a307b637f42028e2688b706ec0348e45096a021c0368df101ce017c16b88630fba448c289834b069e392c713838b0b4a079c1f38958871726fc1a680c50182166c1ca85a10a921bac285856b0eae1b821aec0af013a068c0b1822f0202031405a8069004a005c6c7844d089e126427e850d0a8614e41c5835d1b12028404f83af035e1584725438b87de116c1c5895c88b701bc03684cd1316117c4d2862d0c310d7601f854b01ce374c0dd818d02221d143ad81731c9615846df42fb8ac205f2057c09d034608bc1f780c5016a116c17d85c109b6058c3a680af0b66150c3ba865b06ba1a44430435d816a005c8da835c8eeb01a471a435d818a009424c83f30dba196c3ba85cf12b2158c1ae83570d1902be073806900be1dfc2098865015e02b425c87dd10d621f44338dd890fb01a4707486b80d238b2433c0c5016a0fa4433477f81ce031405a806d00d2017c6f58dcd1c06388416b81bb07d221aa2e0c3ef013a0bec3a6845b0346058c11780e700da01a402f85c10efe12d420b88651bd637347018e2105ae06ec8df486581ce01b4034805f008e11d44328dc71bae372c91d87510e2208241408dc490cb11d402380e700da01a402f88651c023794706923b0ea21c4410482811bb521960dd8475008e039c06280b500da01a402f88651bd20fa416c886b8fba219e0f385a509b521960dd80e700d2017c16b913d22461c4c1a782091c560a046ee477f80da01a402f8dd11bde381c71281bb05ae0d3c89184b91c9117060d1877f0b81218e0dd87d48eff0fcc1c189588eeb04040348d7f0356220c21c887c8b83027417d80c5016a136c2de85c10a861b8403486910cb6347a3a6c74d018a02d403484db10ca150c43088670872347a3a6c0830102021406180c100d20084011874d1afa360415183af02f51d3605a801723690bee1f7809d0e9a01a422d8da105ae068c0b18dad037608bc073805f05f638cc20980470efe218c3ee877503c239043888185031a37f41048da31c8e3782431c86310671c24336477f8e9a0b5c06180c100d200841f383e91c4e1dfc04380831c8a36fc1ef83db07c215841ae93628eff01a47198047082606ec3a68d9b01ce017c3ba871104123c323bac7510efe1cea17dc3ef013a1d34034845b1b420b5c0d181631b5a06ec11780e7004211cc6e782fb07ce0fa4710883303c606140c392ed1b750bee16b81bb00d2017c01181e70ee21dd43ee87530f3a021491d82fb1bf23884152908c906706ec073806900be1dc43ee8753010a020c41d8df91b761f861a592b28807039c3ea88210a261d1420147dd8ee21db43a988210eff117409c445b813a068c1f7845b045d1d3603680691b4a37aa22dc069050e38e4036806f0c320e6403480e700da017c1848279071e17cc22d8df51c6e378c3038413008e0824435878726cd116e0348475136222d46ef409d8346058c1f78477013a1d3422d877f018a02d428b8fa688b71d3404e83ef08ee068c0b1806d08b6363c7c5445b813a363c3a683ef08fa11dc11780390346058c073805f1f523a6422d82811f051d3604e83ef08fa11dc11781a3018a02d402f874d118a136c01280170b66150c22688d720691dfe1a6877e8e9b02741f7847712d2150c2d9806d0a763f6a201c833022102761f7822f0072068c0b1809d0fba1f8420191b908f611dc036892f1fb1100e23b847b0072017c46288ef0e9a46e4201892f8072039c39391071a851d3623e847b08ee00e407390330e9a3efa477c05f118a11ec23e828104f23fe2462c1bb01ce452416b872522ae1d3c88b883508be117492f47e188f611f446287e105023b3a3f0c0390fc1231623e847b0072039c036805f11de23147f0845b1f7d23be23d806d1d4a3a7c8ca87250e9e445c41a845f26ce3b42462c6d10072039c0c691b90e4a1c9c3a79107106a0444289883389fa15223f0d1b9031a36ba22dc08108b51f7623b847b08fa00e4073806f00da017c4be8f8f1f621f7474e808105023e1c22dc20908b6465422c92c68fbb1f741408f868fbb01b47c780390e9b08243a6445b841202048ca87250e9e445c97b813908b602ac12a42bb8d9613844c6409d8a86169423b847b08fa058c3ee87e1013a0a1c819409d88f611f405a806d002e0a1c7f08fb1106606140c68ecf24fa027413c903905763efc04384b51b0e3faa419c1bb007236623f0c039016a01b401280171f2a3fe47fa8fc50376114446285db1f6a46541048d990e4e06140c6877b1d5e468c11647dd872611f423d803902c6039c03691b90e4a1d3c3ee8fe11f62) (ReplayFast.packedGroup 6 0x42c47675005887a0ffa7fcd2ab06693fde261859a9feb0e644744feb872223a27f2c42908e13f8626d80df03553f7e05d85a09fbb032426d47598dfe1d642cd86f49fb71ad43784e2f89e638ba7ecc38f125d3bae40d8eea9f8b13cc3464fbfa146153a7dec439099a42e41ff4fb78ae64a9a7dac6a118e13ec631e933a9f5f10e48414fad898e169a7d5c38321d53e9634f8fa49f5305a40d54fa788723e9687a83fe9f4742243644fa1835e06cc06880a09f2b0074018844c9f2718ec12185f29f1f0c6434f83529f1b33dc2708cce9f17181c9b44f87898616827c2c6990d3e1a6c5e14f8389863bba7bdc1230a213d760e381ae9eab02ec2cd4f53811602240d94f518d324c627a7c6bd04be173431886169e9b08848a64f4b8c6e1b4a7a4c63726613bbe37c8eee9e8f0ef48b64f45899a169a79dd1790d913ce620f8059089d174e2e982370bdd37462e68dd09e6f1a6434d8cb89e6b19cc6ea4f338a7233aa798c1df266d3cb62b884eb00b6015c2884e7b8e0239ea795d0df0d8d3ca684491769e4f19345964f2589be3382716ce2d0d893bae77585a69e4710f42804f1f80b6114278dc319107243826e9c1df1ba53c5e33e867f0c293c5698585089c8b10c47224827904e2102789c3190d521c62788c64f153136fe40f880b10061a8c6df4f0f8d4622d442c885b10ba1ff4404881f1b7f137c6df4f0d8b8e08842f74dd789be375c8564f0b844e38e671c90489e130c648b14ef78e023bda77dc31110653be618991bc9def1acc31f8ef5870a1b4a777c6ad0ddd2b367688acc9dd7131c3334ed9898e19b276bc05301493b56310929a9da3089c767c31906653abe21593569d4b1c0431c86669d3f1b4c13686689d3b0bd474dc4c70cdd39ee31f86669cf3014c04f4e4986323922729c2f50591394631193429c9b042c6ecd30d1bb1374e1de8dd29c97035404f438b887213341c585089b87042c9868dc29c9308841994e47852e1434168442d885a107c722c63b0bd9367e2e68d9e9c8312ec3364e3f821638f686685069b9718cc6e54e3b861219ba71cc31922dd38de43a9281121d38d694092830efd38ce085928e9c5f1adc3464e2d9086203c81f4e29a2e20cd418c8b709b4f0e9c6d34dc39b861b22712c0c907c538462d490870d89383e34c92649c1b0ed496e4e0980462542703c023129d248601189209c0b077c1de92dc9c0707341f04e0186320cda6fed18d0d9137e618482d09beb07a40664df382d206ca6f8c85d0dc937be37e93449bdb15543364deb8dfe1bba6f4c10b1bbd379685791ec9bc70eec8bb909f23d9378685392609bbf45c487191769bbb1ad430f46e7a1621b9a6edc18707d9376636489a590861e843fe89a49baf4c242814dd5a2de1b2a6e9c7a32159374631885ec9b9f077c0ca4dcd8c7a36026e5c6af0c29371e9738d969b8b0c243364dc3903a210a6dfc5010a3211cc2d34dbd89ea1a326ddc4e10a9a42942804db58c5221526d1c4df1b4536ce85086c69b3b137c6ce494d8d1e25326d8c5ad210e1b2a6d7d271215e45aa6d6c3bb181536ae1dd81df2551369e18282d09b4b1f0c85a4da3821636726d0d17d2169367e31885ee9b3b1a7487b45058a0a41226cdc1c50199366618588329b1f1a649334d8b87020db26c4c3bb22a5361e01188c09b0308f42f94d7f847a17ba4e5c10b1395350e011887a9397362c28449c3804624fa4dfc1df031d26c631d85ee935b071410249a98c7617ca4d2d0cd0a05205e25b8816933315dc9a6498d8d4a43ca4c5c05b239d25fe0e992388383070488a497d81024d6a4b4c4b92481025e020809689d31a4c274495d83924be241fc4b5107d20f601b883c880b12bc20243ef839e0fba4acc1cf05f524be1d6899891df00fc72848d78e12269a462c3a512fd22d61de90bc9077018c41d47758dfe1dd207ec1cf01f9220e09092b490fb1bec9a2486b80a24792433c6f9215121961779052905f1dfc48a47dd8c0e1c3a3bfc083010a49c23bec4c50a4649623bbc63711d11dd61e8935c8e7b1cf4000800d25b51d6635b92108eaf1a2c1b9475581aa028a3a6c2a723a11c3e714870e8e47015c09946eb8d4e1a743518d108cb72ca4634810b144503f607e93588bcf1d5409e45c184120b8c129450d819e485a285c9c9139a10fc4e5448d89d6159a22dc1cf061910ce34c90510dc9106e20e9056880b105424d848c880703f42b183de87e70f8491983da87df130c2b0859e845f15dc1d7928c8347084413140ab8c46179a012c60726c9008e03580690046068c1f780ab004a08bc0b18da6845f01ac06280b508f6136c0b18f24804b02ac01181a307de08bc1f9847d08f600e403580c5016a01b4012801709b6100c7998f53089e176c2f582871e563ce410491950e4e451c3bd8093045a473473d43f380d2008c03580ab07de25a42018db11be636d21a6c1bd10a9024e0c680928157008c0d183ef045e1014219847701562184035834d1a7502ae23e85b30b86030c060806d00d6106c055850b037a3d547a28f3505020fcc1ed845b1e59142e0358f2688b70d2c913441b8b66170c0358f2708ee116c05a806b002e46d420d8e7888b700e42d2818d1b3110ce0358069004610142d98db288331cd43be822c880b0fbc011841b080701ac6ce847708f63d220ccc199013d)))) (q (q (q (ReplayFast.packedGroup 6 0x3a742d654018d6e1bbc2c693ff898612629fec5d50c2d4fee14c91eca7f3390432153f783de0f3c20353ed874a4fb29fac709062218ec33453f38c7649e29f8c62124f14fbe1bb90d2a7db0ddc91153eb874e0c2c384840ca7d3016c9794f598d4a3d6485e41c5838a05ea888c1c7222143ee03090fa8b3b183c2ce51c181b601a40ea91c0a7cf12d420b846087fb03a40dc8172843b0a8c10e864287eb0ff41fa86e0a7cb036c9f1c5b323e94f869ed87c2891b15c424653dd87524f4e349923485231a7c1488f08a2f34c3c8b84f3fa2f24132704c69d134103169e993e1018a38241c193dc9c134f849e980c5209a21048278e091e8e0e4c49040c5a09a21048278023018a03042d093e31e7e25429f1c02312a24134420904f004601b4035916d07660db44714f3f80da3cfc8b653e1872a381a79fcf3f1fa13d4618d8f5085230884148451b81ce139c28d53df8c8a0a64938512b8972082489553dd8046238a9edc7b527a94f6608590aca7af15cc84753d586360e7a9e9c02312814f4626f85189e7f01ac1a78f3ea2b307848ac8074929b15cc4a653cf860a0a329e6c7b507394f2e0858508928b008c4a253c980da01ac344868106e54f1e18d87189c2b379c3038e14a78b15c437053c38df64d729e0c321076a0d4a9dfc22105320b229dec709061619a29ddc09f05a14ee61d58325276f0dec1a1478784121e1c2e04093807e024a003c4b1000d0bf616d82fca39f0eb48e753718ade4dc2128c06504a11d060438740a247018c8914f1980c63c62895c60722560092966c1bb25994ed624093b3807a01d29d8c7850e5646e40028254a5b7001c23d9071106a004400192daa73b1bf42b7939c931f0eac4c753af89c605bc2a7487d90fa4c9c31692090cd14eb68229326a757042c8b853a987561b829d3d0910cd94e9602c844ca12b42548b8420384064e7a944d2890d8d4e8e37e86e0a7430a04168539f87aa0f4c066539d8b0217129cdcff924cd4c762e6931ca7331914432861e9f2718ec7c983ad048248e42f7868902be0d1a9cbc08b011e15aa6ded2011b794e560a08372a7270eec3d1538f860219aa6d4c6911b513e4e31d8f93047a49e299dc6bd04be185a963c0cf0141111e2e884470bd946360b081b4a24315cc8c64fa18be617bc2e8844c9f27448431d933b0d224e342bc8da91ea63e82224c4491f253e862bc863b0b9e17b42f784470892088411b92c7271e00cc2878fa086e31a243408370a723096c10f512186020c4c188938d0c76173c2f685ef08924bfc1108237258e246424a9121271f361c49080231c124b9c4815121a60e15e497980cd0a1e44840bb81c903554e3631d9386a7170dcc1b8825d07c11d763ae8726a7130ea40fd924ea70f173c9c2d33912314e0e31d8d9f0b9a097c9bd824323c54e060ea83e0a31b46342b59245039e03329bfc4bb09b54dee35e861a971f38e44714a7f94fe19445c74f538af2048c7a9528fa51e314a7e2c6bf1f8933be08a91c88dd71bac67746e787761b9c8b5537385d219b29b8c57d07194d965b28627165533c622f8cf0a6bf0a9c1f54fa983b23ea29acc6730dd14d5e15391eca5cf459414c8644a58f246495a92c704264b9a9a7c8650d754d3636c81b4a5e7023c9795341875a04840f881b4a6771b643344a77877a0eec53b533187760e7a98dd20126354cbe25f85a08d77186435d906ca24305dc890531b89e24d02174c2e90c894c2e9728644a6130ba41514fdd816e3f7297cc05b0bd947ae02191eaa5ef07341ef52f3883e00ca973c0cb05454b360738138a58f10b424c442b8856126295ac5cf0c891e8e3d18332a1c302dc8704f879f0e15aa957c4c508d54a3e60783b51789499e1dd83eca16342c48b55265864a4d0285cc49712313c9685c8f251991497e0ba8566a3e71af4900868ca36b46d48f9497f92fe059a923cc3b07762fd2920c479090a38526dec6bf1b793e860bb8fa0a47317bc3448340a467046c0195227864e0ca40195201865648028a4c06d01864522295c0552351148629585210d19050e0a18166a42f427c3655201865a00ca8fac4bf09b5093e34c824e92f301944bc51f3979e0f145bf51df86e6477c1b751f1899a16b28f2c3bb0dd246041d051df85e207441f051d38d7e13d4196868c83d3138c86a41b3836a06cc0f483dea1d71afc87551d182920db28e7c12106914736345836ea37f4a842a451bd87760e7239ec0670e7946ee5e483c516ed46d61de83bb16e546b63d7885a81eb03cc07a868ca3470cb41b74df583e237d28cdc1c707c146362b98564a2cb45ac1dd8de4a2c74c5c8bb514980d603041f0836ca26702640d8499983f2033404c8998a24313e42b34cef8d3633ba88ac57720ed1aee35d8616a20b008c4525101817202dc1f150f784b60dca87ac41d08d93e167c286c4a1e7414c1a050e3877a0faa86fc43f21bd438605d85a2a1bf10f463050cd8b0e1bd285dc64f14e942e627084e3198142be3278ad6a153193455d50a78c9a2cc2536c64f14d942863268ac4a10f1c248488410a10b1ff477550638e124592707d16d1c1e216a829c235047e00ca828c39322093eae35f8faaa08b1bec43e86692412199a78dc69f1e35141e9848506a0731a8c27190bb0dd140d618c86ab105540ce0b481ae938b2714374500b916a) (ReplayFast.packedGroup 6 0x45543c1800f04b104fe004800b027d41ee16982f305e2397472f90ff1cb624f483d94aaa38b148c7374fe5837606f472a83671cc9079e2d281e685ef0b5415391c505ed0da607e836920824d549284369898a34ac1b183690d1a18442918fe4a987398c1338e5aa98325a472d54bf801e0952a5ec47b0b6639b2a5dc18502f552e60de82d9104152de2598e72a583108496054b580da34ac8ca91b91cb600d4108803d0066108473354b381ae4b646bd94ad007601d2a58c00f04a552be1428e62a95b11ec0b08d7aa9570a9c17c435b86b6398aa54d06d1cd1254e0428952a94f397c9598e56a1ff528c87f54a582ca398aa51c2e508f61f7287fcd7b12d309fc731482d8002002c87f4829a86639aa315c2db0bf612c441682db12d20be42fd84791052193c315496985b625a43ca549f9cc20b6c23d87dd1cba527ca50c2671cc5527e730949f1ce211ec16d8e5b007601d439289698fc625a2a4fc2db08f61f7472e949d84ea398aa4dc1591cc552661458e62a92f181c20984b908c9525694993d483cb0fa40de81e4a9270ebc04c81b4a9231bec06691c726c551563268b3aa143193c8504edb96c6335c6ec8d0e904f0c24a2a46099ca2209c3044aa58f363b6a549cdad18992a1661b83bb17e529de53b8a850c9e2a1e5e08c4f076a3032542c64f14f329e45be83c5179929e61de83bb16e114a6294851f0d1929de53b8a79150e0f145524a7794ee2a141da8a928347068c14b528fa36a4a3aa47d049178118262e48608a91b30ec50c810b1639522e3268ac2a53b480494e525f8ae6497aa44c6fb28593b8e3cd8ee2a90f0e0c94e51d9a3b235c2a35c051026537c602c81329ae3126c6f84d4fa8d60b3a6a6cd4d0bfa17fc6b84d4d9a9e17ec6a65143a2861342a26d44d08f2121469054858d5e4ff2a41c7d51e32004423045bf8b7e4572a3fc0d523e951e610e8646912f225ca3c8ff50b6651fa5d1cba317ee0ed461e54818ca22ad2174c2e90cd151fe35884bf1fba16827dac6a31f6951f6327864d154d51ee631864d190d421626f90850a013bd63808ef4a8f31c0433354778a8e14fc2cc5475a672112aa39c9c10b5551c612f8294a8df042c0ca546da092427c8214e978112023474b53a38aee4e8a905c089011a482aa35c019005251aa74cce99116951ae184824aa8d31a1ca20456d811e0234045856d0d0e1922a33c3090cd14e6e1c1829492c70c6c9cd416d896a258a0b5c16b02da444a74ac7a11d9d38c67188e94a8cb1c0433454638312078aa30c3a724dd185635a85d50c29225e1cc8896a8bf13c42b6545d806200bc197545b84be0c2431a8383051d516611c91cea8af0b3c069809ea8ab0eac11c82c8a8a716348eb4103863e040c19a545187764f84933544d9a4e51346ba544f9dca22c2a26c47b1add4936412924d0cee1792a25c56120cd1e5e34f87971d9d319e85a917d1ca12886633810b144151262e48f12a88f0374168544584024142a21c69f251116562ca9362a88302340478648a87f1934630543d8c9a32daa12c64d172d3a9631c86f91d4a5094334543b9fa63d041a79002a8730ed482183eb1ca70a64729543781320b42a1ac2f1241d48d634983af246950ce291906ca8631bfc1d383d124dd478600e91e0a85f01440524dbd82de454a43ecdbd006518b637d862d10fa199a77ac6b31de950b635b85970de550ae35a8616a85315dc2b98ca0a84f0c7419a512587d20b6489242f785ee46529e2c69327895096777920910cd4b1e02592c6a847014c8d45099a106137c84c541b878a0c841ce48b98baa19123cdd41b0f3622e2a10c0512351507e2bc851086f30de4911541d8dba1b6c0d7541b831a22e2a0ccffd0bfe3f1a99bc2e304ad473634191cc9edb02140418f6c8fbb12e43ee50c5897a11ba7add043076a4312770c37f04be0a3a74cd377266d3a1e743818b030e3a62743ce87031a3d6a74ace691dd2062477048b99d2a061c741479b83163d5a20cc9b91172089c46d404180820abc20c809683cb07943b9879aa82f00ac227541581de04e28e1c5cf2385504e0778172a3870ba48e15411875206c297ed2fd0545503e261856126c14a5e1bf92968847108c2275197a5fa423217bd19705ed503620b84b508c5502600d9408a8170c841cf4dbf8bd236faa04c02f089d501e7e5834f1ff91f3e3e78736a80b173431785ee88e313042128470a75b0034009911ca7070e9c18282c88c13188c304533b874e4c761c990629e1315bc2c08566915304a41a445f78bee2b0c4548ab90d3a4c745358621154e18a43138abf158217346cf82211e124cec53e445380b6114c125536f83e60ea482848aba2d62a2a454d31d14d617dc5618aa70c522afc45588a90c42189c56093ad158a1a646cf82211ba23c2453e8539270537c625784d09b7f016c12545f7873217dc2a28ab68bef17dc2a38abc8bef188438086d30d622ae426f931d14d61acc53e83190d5e2b0434b88e9158a2a9c9b78dbf0bee37c298ed31d15861c04310931d1586489455f83910da61abc5608625154d48961c88241280a0d0436c92250bdd501634485eea0bb0e3c82e5403a44e00cc08b8342a63b4c74a018ac0a63b188498e8abf0c522a9aa01c627154d417612085d320ba17bc1a2842300b2045c0195305a60a1ba274ec81b07e2)) (q (ReplayFast.packedGroup 6 0xbbc72e882900260b5c38a460f8c1e39ac043862b00260bbc72e82d70c1e39ac04394a51af60184414835b1cd217d482d94db1ccd18ae414801305de397416b94a51af601848fd46139cca12f40b281c3037a39547378e5923f214c42dd93270b41183e1ad8e69286639ba1adce6f06b639b425f94a51af6183ca5e84da8c1f004c1778e5d05ae52946bd87dd1ce50d6e00982ef06b51196a518e7285df11941778e5f002652848c98e5a88cb1194736806d02ca39bc25f909d01991196036801302ca5274738909d019a533c734862b1ce5004e0098e60826b11ec03a4013802604d209fc48123b1004ea60813f294a35ec232806d00de3974734847d1cc609e472d803b00ea1c940098e7288cb39cc31094a51af6059423286131cba186430791b31cbe24f488b872500f252946bd848312d1184e84e81652362533c73482650c26396a232c4652981184ea528d7b0076412c73584c31cdd119673994a51af60594172860f2366397c49e91170e4a184c73484b908c9184ea528d7b22aa52946bd8075007a43fa307c2e5294a35ec25684650923533c734446588fa1c3a1afc709274d0d6e72e8e73294618ac3f542738efa09cc2918e6708e200f48ec8e6a84e71214738860f257101ce7f281d906963984007816506b639941f482731cc60d7c1b083591caa52d4039930084e7399472f808b1cae0e6c48080258706101a009d1170fa2009400992bc83cf4bb472b4135a98a39c2013c74b1cb9003ea728e6929d239cca728e6903ce39743038e6f001e04d4a4d8e5529ba00840138465037639640b092551af6528c736400f826a079c72e94e51cd2526c72a94dd04e639cc303800f1cca0bb41788e611cbe41ec49e8e6d0f121f6c97a94971cd6416473342739ce609cc72b8e6f0ac239ac2a5813503ce3974a728e690c0e124209ad4e51cd2526c72a851303ce397473782731cae039401080270c2606ec0e181351cb239940b085b71af6262c7398e6b0c0e105c39e92551cda20c43eb9071299a398a39ec5b70172032c4ae906707a605dc4d6461383ce3974a728e690e86399430982ed05e2398472f8e73010a083c7c546138a26184c39e8e728c27526c72a81e71cba184c1a587431cca5394734806329ba44f48ab883f03ce39741398e572936395403194dd005a254c88e8e5f041242349598e5b25ca0a941f390fd1cc120fe2ff845f00f21faea4c8e708c27144c3094743a936395428981e71cba0d3c309ce730c26079c72e94e51cd2537430388570e7b539473481e71cba181c73782731cae00840138165010a021c0978e5f1cd6130c2b080cd21c219046ee461383ce397473782731cae539473481650196184c04280871cbe39ac2b08e730b4619043038ddd025d184e0f38e5d2936395403194dd227a1e0c73994e51cd25374303825683cf39bc39e82ef1cbe0214a6e82eb1cc2526c72a806305e639940e187430fd620fc410876d019603940b286131cb20fa43ea81c30a26079c2cd483f84e6395ca728e690a96158441f8e6a8c271cf41778e5f010a5374a4d8e5500c60bcc73281c30e861fac0658e6f04e6395ca728e690c26144c2db898b20ce39ac2a5883e8c271cf4a4d8e5505e639940e182ef1cbe0214309473d9ce61cf46ca8d7b29ca39a4a69949e9b2b5394a648e689317130ca2547d98986158424c473d9cde09cc72b94e51cd2526c72a806329ba00bc010802702ca39b492a84bf1cb203340dd80db1af61cf428985b30b361584735808710424644392803d007653847338e5b131639c239ece6f04e6395ca728e6929363954a6e80e50faa1cf404384771cd6399c2b090588c27537407287d488cb1f649d6846484e739cca728e69097209cc72e949b1caa06fc041806329ba45d4881913b1cc2184c0128d951af544eea4d8e5504e6397473194e51cd212e40df94dd0106018c8ba91030c0e09e49b38e5a84e753aca4d8e55037e020ca728e6929ba39cc731827504e639c46bd85fb227553be25f94ed8b66166aa75d4e51cd253a625c8e72a9cf00f48ec93551cd55396a67802f29c74714234459d8b3a39c2a60d4d31cb924d61a782528c27181c49a94c08c231844309868ca9bb537473954e19cda036c6bd847d00f15376a6e82db29ad537e28992591cd1537672e94d585ca39caa57c6ef266f1a043214837896612e425b8e6d1cd239ac047883680e706ec0728003259652ec0394f1989660b9c89e44619e3211822f3c34f0bce4cda4b4ce670efa39ba3ccc7f9099d06de239920482cb059473081b7295e35ea0b2c799036e35eca6a896905ea059414754d5836e5266a4c8d7a836f06dca6a54db807a446a0dbc1b71caa074c73741b78f3239740db874aa9ab53547324829905239caa6cd2a51cd5531e2ba8510905312e425b8e69105239ba3ccd4d5298e1e6472c81c91cdd535ea698e60a9ab075473747999af63994a698e61108e1e64a509157232a396aa69c26d1cc5534692c8e66a3f744746cac821000a36523dfc06f213a033496782d305e60bb472f8e5d1cc2083c09f82550f121efc8fd54cf898a39ba0e8c1d10299533609b81bb02c63962a65c4af091f105424754c984de09dc730862b1ce1531e1398e62a98b0a1c7315155890643fe235841d1ccd0966291895c827f17f4739400f8386018c1a7813f227a) (ReplayFast.packedGroup 6 0x33403e83d1187e1a6c66f825f076619cc19a87a10f860fac17a86350529095e34c827316aa095c67e869b19fe1a7c5da8c7b0c523cd4110822728b62b62139c6990d3633fc34f8bb50d3a338c12f825484af1a6434f8bb50d363d3c67f4255864a0dec8754253875608e41bc4251811e130c9744219839e3fda104c1cf07bd079e48c84230c85078631d905c835b042c86e850882cb0ad40d68332827f1a549d441378c9a300a06ec4970c8502d62bc8f7a815b07542d040a78d121a041b74073847a367a01dc18d2249009e073834f0f0d004e1d4840c801f1b5c9a64009874a4fba001c05525e500060048e5d29a600040018e6080135354000400385b639ca000c0130002000ca5b92d880070004a52800f1cd63964a748e69293639546bd80091cba000c392874f222e41b495285130bea52fc41a400f896e39ca001ce5900123974a4d8e55294a35ec007801301c60004a748e6923720bbc0018e6720b6106c2fa8513276241c441a4009a98652946bd800f1cc2002400980b902ca4654396879d004e397c3a682f71cc9009e396879d0e4a1f8c0078e610012004c82085f51ce60bf442383e71cca44043718656801f000400980b902ca20dc7394009800202b4a4d8e55294a35ec1a58009221a3972004c34b015a526c72a8013294a35eca508e5b296e39b496c80e11cb20be4896807325961e7400994b71cda038473092d91cb253a473488471cde0da47324001a9363954004862b0012009c05a8e5d000204fc0078363007639a400992d9294a35eca4f8e728077004c96c949b1caa39bc0df8e57294a35ec69582730a5a1842007c0130012526c72a81bf1cae009c05a8e5d000204fc73080b9294a35ec00781650076397c17b94c280774bb40fb92b28013009c05a8e5d0002526c72a94a51af6018488d8035000600f401d91231cce396c1a583608003526c72a8013017252946bd800f02ca34ac04280870106029c00080091cbe39ac72b91b904324bb4392908d07be1d3c2ad813729260fd48ed40b5804e526c72a94a51af6003c05a8e5b06b61cac3b98e6301ba0f9c1fc8e590376078442781850106079a06ed4a51af6059405a8e5b0412004c05c802706b61c9488b82530696037473082f71cbe0954a4d8e5504ae4acc12881bf1cad02d606e8e61016a0f9c394835ba94a35ec8dc83f700020d6a05ac0272936395400994a51af6095c1ad81bb1cb24b641fb8725222e02d42328e68816b004ca4d8e550376396496c8e6f037e395c05d80b5016652946bd800f1a5614b4248852f29ce399a297c05b083a00cc103906f04aa14bc2fa91dc8923004ca4d8e550376396496c8e6f294a35ec240877d1ccd0fde009949b1caa06ec72c92d91cde52946bd93b500f2399ca56877d1cd10d6e06e8e612936395400980bb294a35ec0308821227a446c4bc87250f060014289807904aa117c2fa846f1cd1095ea4d8e55294a35ec0428083014e397c72b87e122190376013949b1caa004ca528d7b01ba39640dd910d1cc60d2c1fb813f010a020ca53413fa936395400980dd1cb206ec0708e6d017652946bd80611042446c3928003007a01e43ea8e6708f6537a013d49b1caa52946bd8e650386009ca6b94a51af6526c72a8e650386009c09f949b1caa39940e194a51af6018412b88210e4a0bbc733835b006a00ec72d83618422004c05c80b5016652946bd800f04c617d401992f3083a39ac1358e6910a239c21add49b1caa39940e194a51af6018412b911a85df52946bd803d05dd095e732949b1caa000400582571cb60bbc3929117126a528472e42efa94a46e46bd4257810e39ac004949b1caa399400982571cb20bbc72e834f0b821e1488b90710e4a4d4ca59851329510bbe0098e6504ae396406f82f51cc609d43354257a94a35ec0418e570002003c0b294bb247904fea4d8e551cca070c00980b5294a35ec007834b027e397412b8085010e002472f8e6b04320bbc73393e905f2396a1acc5b713150be609b910b23290bbe12b800900020d2ca4d8e550386004ca528d7b05de39840708e6d09024c0403a42ef84ae020c72b80851cbe00241a5949b1caa004ca528d7b001e059417792d91cb20fa4a5d917e85df0bbc396879d05f20a9443242efa94a4ed46bd42578696526c72a81c3294a35ec0308821227a1c943b6875305de095c9da8e6685df526c72a81c30026003c0b28e6d25b2038472c8e6122320fa472b94bb03c1095ea4d8e55038652946bd80610026208439280bb016a02cc0078d2b098e534c0718e6306b20d8412b8e5b007652cc87d8e69090a167212bc211258104fea4d8e551cca070ca52874b1af5004e1ad8e69299e0d6c734801305de3974248813f1caa070c732882902ca01bc73987bf1ce24b3c72f82d70c261cb43ce94ab1cc60a0472d413f8c1e14c4736835b1cd2004c1778e5d05ae52946bd800f02ca05341a586130e4a445c1298257000a17d423891dd1cd604fc73346138c1e14c4736835b1cd252946bd93b529a1183e1ad91c51cd112462988e6d10520d6c734801305de397416b94a51af61244733803d090243ec41680870bea5362248c35b1cd210741ad8e6929c60d6c248453186b639a430985f5218a183c8f48e6f0a6216ec779462b83763962309ce7306b639a425e816500de183c30992cf1cbe))) (q (q (ReplayFast.packedGroup 6 0x52323afc6d928a5119636c94530a720e2c1d783ab074e28245888afd0ebe0ed41dd89f91746042c6ec8465171206b4218843d1b9a29e23afc53d14ba2c441d383ab075e0e2c29c8a090ebe24d44f78b9d131a14fc66749ef875e14e45888a5d0ebe24d41d383ab071628240ef89ef0a7e2634522493599a2077c523475f94ba2bf458883a707560ebc1c585391412152c28989f30a7e1d7c08581df1bb234223afc31b14ce27e46ec835520921d7c49a49f394ba2bf458883a707560ebc1c585391412152c28989f303be1d3429f90f113ed27ce2a585130e9a27cc0858dd90a7e2eea52ec3a707560ebc1c5853914122bf418d8b110a96144c1f687c30f8e1e843da881f066a4f540b493710b522d740858a5d0e9a27ca5aeccd10e9a2e7257ecb11074e0eac1d7838b0a7228245ae8afd13a214f457a81df0a7e25a457d49ad89e226b4102858f0acd2d7658883a707560ebc1c5853914120ed45b992dd131a279c0ef853d16b92dce1d58b730a7e2d9a5b9cb1107560ebc29f853d16b621444f24b11874e0eac5888b730a7e2c725b9c3ab07160e9c5888aeb163e0ebc29c898d1411063e84a818e96230e9c1d583af071614e4504831b0a7e2c446298b7f291a46d47384b11874e0eac1d7838b0a72282458889eb1c9a2dda588c69f0d92268442086f715d3413c7254a0994122f2457f89fb021614fc6ec8bce941314f45048b1113a62c2457483bd03be4b7429f8b0e941314fc5b98a09021627fa504cdd9180e28246074b7397ee2daa504cb7306321a946e9931914112dce5b58dd916e52fde5fb8bf5140238145f8474d876a0c843a688b49ce3433c85e438b8a720e2a29dc18906e90e2e1c5853b1b0318ec6c0453b871613c41d786df21023e5429d861127d24fca737c18724cd39b621881ac9cd70eec8784e69839a48fa6d0c5cf0fad0e2e29e85390c9a0ebc1d583a70db214fc72c94530716196c7348e5b1b4229840858cd49cb728540858c369b43193472d8a4119ae2a146668da12195396e326810b14c6396c52c4e698c9a2d8c5ab8b1916c213341dd869923110e2e32683af07560e9c76d8e6913c22d5c5a18b191652077c1c54e69874e0eac1d7864d1cb23d445308cd51a06313464281df1ccf10e426685ad1ccb42dc9e54e638a4e490c1c64e6199ae2a1e7268a6294f329e45434e5f87764f5272dc64d21e2432c425881f1cb63d141dd8c189cbb43b40ca4e5b8c9a2f5c7a28c029cb32c2c5f98a051c9a302a0e8c0f903a11846308856a9caf03ec0c0451989c6146272ac3c522d9392e1e290bc9bf314e48368ddd8d12190a5d6c69f0d322eb2093cc9f0c9a33b208cc119024e00ca6dfc1b928c51c3e31f870e8dcb1a8c37248f791ee4c9a6cac4b526f935ee24d94ca8a1319fc28445318e1214c20dbc4b1036d096626282588b6316c4a3f4d2b8c66521267fc38f28b133d61bf943099c71754a154217842e36fa66fc03700e90bb6176911087fb061c1fe4cbd87024fda375c6c30dd516562b8912683971adc2ca41838396060a650c63d244923de47b9044978b1a5493246eb8d321baa5dac4bd0fa9068e0d1829496ab034492b419981a2066210cc56104312c8e02b90c895af06fca0a49c183de101a3c1c7530f0652c491d498b875e4c224c4c2132119261602a841f089d1d5e341875692f3492c80845098d021a242844969a4ce45f4865495387764aa249ec6391fe924de7a389c1218d24d642187b5281502ae19080aa92030e5c46b486b8b224d8a428c1df1d31213e35183bb23064ddc374483f820240ca41bc1f5267d20d61d9935090630ed4a05818725b90da634983688fe30e9c384926e831f042c0c746f7987a042c50d45698b261fc42b48565039a1a0c37b482d819a1644414c7ef0fe31b5ca5747efa46e15a23f5d121092a03343f0c58f24bd1f6e11c83ab06920b44435813e8faf18ec6bf478d810a1e323eac5c322b90a3e12682f5051d0cde18d83368f9f0a34179c2f304c51efe271849d094a15348529082861f07f4187478987660bba3c3c32110711e1602184430f9e02523b6c5c70c891d367ac885910be1e843da87c922e2499c3af93308e974c5c8654743877645b239ec7930c9107960f28846861f0c3c208472989624b6a38ac1bb03c51c3e38094668caf132c794462b8c461a6c8a6461390b21ed440790ee8c2305ec0c081cf0ac910a62148468887f2c8421f8b228c1f034405145c18976126209ac13509623f8a0d7c1b100a206ba2cec7f127cd05b6043816c8b0f096c875455b870609741e691d08a630e9c9e2452f81e205f2296c0511c950df61be90d28a1310a423644918d6e1ec2232d1b51789108e328864d15a90fe6652865115ad0fde2c1925e86f70e3c8e7436f8b32075499343698e0e24da1b0c23b1bf10d6e1d287ee85f30c941bd812506890bde192837b2521095e1c191d083ff07fc34d8cf50d3e2ebc7a7825719e50bbe14c839c84af07fc3268ca083ff1a7412b919903fe2d1c34f8ba50d36337c1298f4f04e733743278ace83ff095c8cc869d0d3e2e9434b86fd0de21a6c66f8f4f19ba1bbc2c48989130a161c1eb80cd03fe01f41c182730202059c0c185af0a8632f4085864f14922b3c15ac3af035d09ce34f869d04ae46645d283830d2e1bf43778589131226142c386f107ae) (ReplayFast.packedGroup 6 0x21cc1248c33142205bc29e8c351122206c42186f70dc60b7c3dc88130a9d0f2e245829923ed0b7e0b7892912560c6c9ea83a305be169c2d481db07961ef405884c918411bde36183af07560e9c37b4891901e153a399c5f10bda088431088908be70e9c12483af031e042c50984e1111a21cc18d89eb044217cc31086cb0e66210a2f9c5f31e0a17bc2188a170b8e1a6c33d49eb90e645ac3d4884d0c5a1b2a446c18f04920ebc1d3888d09fa042c72d8a1309c21c7c5064891a62e1b2a446c539074e0ebc0c7824910e62c4461b8b77142230cc0b7814906360e0c60986290d96210c3da880f27aa0e8c1d9829906e21924443c48b0aa108b61dd89f8831f21cc18d8249075e063c085822d1cd628a452b84e10e3e298c443862700e62992443c6cb1baa210c11087338ffa0ffc21889a88e3f18a438f8f22845b0ebc0c7810b1a8627ec124810116221adc116888d13e20524316921903b212441c1830907b20f5c0b3807d2921196e4f59268845b063c085810d020a14e4439831b1622138431686cb1baa210c11087b50ffa1dfc1ff84310bc6196c21a822d0e66221c2e685f0910f0ebc4fa87798db24d743c488b8845b1b2c1108843075e0a9434d88390b8e08342f888910e1a1de41164733875e26a452f465b875e0eac4d4865a8c5b188436c9466831f14e443983af1386063c4438a1f1cd6291c39986290c4e29043168a428e6727ec365884b103e0ebc29c818f143e0ebc7a28a2a831f27ec124853910e6077c4b4818f19963194399921892eb207c2d4473392ea188431388f7198d063e43989fb03be25a40838249075e14e41d582a502de28941d989fd0e6612440c747338c42077c0b78a25076e18a4510916b0f4e1e843b4881f0f8649ac8f8873307e128860ef816f144a0edc18d86d914421f0c74e4a218f6a462c1d149fd83be0c6c3658dd51086213411087650f6a1f2493583a307e2024449a49fb8a7221cc29e8249075e27ec4fe8cc302de28fa4fec53d0a720ebc510824910e60c6c0858a4f13fa1b2c42187fd07fe375421882210bc626a452c49fd8c52189c52c807314b527ee29e8539075e2884124887313e62c041d98b070216293c270854f1022424c422916b0d9643a4110862113f627f2583c873049214f429c8b01076627cc2488cd096034f543db87b9108a204c36486710a9e07fa512d3e107d927f64fe862914524c9c51249fd94c64c9c52f49fb9e0a296a439c539074e0eac1d789fb049214f44398b0913a62c1c58284e1160210c44fe850096030eac1d786c317120eac1d78873160a092458384e113a614f458483a713f62c0479189fd8ffa21de40d90c690e72dfc12483af0216280c270887710e60eac36189fd173a200c42586cb219643a43148a0b140e18b472c4b9d875e0eac2808f2308622e266c08e5896ff0ebc1d383ab13f614f436c8bf11402077c184866d0cd2131c3108db096232e241d383ab075e2c444fd853d173a042c5bf8b08973b13f412483af0d860eac50189d31f4a138471c84310bc63c6c1108e590b8e17c25c4c3af16222e2429c8a0097130e9c1d583af162227ec29e853917e22dfe8248b7390962d7640f90c693f727ec57f810b0a722f22588c249074e0ebc588869f07562d745b98a1313aa138471c8f1b0d9208842ef85c7108628543fe927f0be12dce0858b1702de1a7c36488430f6a502c8af83b309222c7a5aec249074e0ebc588869f06961b2442187b50a7230cc508816f2816457c1d9849117452c46190869f0a260a941da904925ba0d544218841259a1ed43d5875120860d4c8a0829b85ba083c14d4afda26a2b5a52ec16f28a1182e40a88130f7621743054a1b876a510a0c7cc6d14522cac0c78c7a93f30fb48be9176926b0a6449a49f784423c124f5c6890d0e052e0a580fe831f05bc085818e93d327a4232c46514360f144f549ad9bb22f2249ac2f505951d7e1dd860ba6b24cc2304c69b0c11179e1da940a8afb070c2f3446587760ed44fc438d83be499a1c5c43d035909263058249071a0ebc2be84650a720e2c1d583a71dee32cc6568a37192630b459c8c61087a3994863460b84921b7c1d78e63071a163c2be84650ebe1afc29c838b09e24e5c1d583a70c160e0c8a4938b062e48fc8bd844b1e6e24d43649319108604043d083330442125c900807b02ce017406889ac926b1b0c59a8b210c5227da305c6df08ca1afc1d7838d1cc6148c1c1825f06e61a2430f424988ca0e0c29c838d04921b7c1d78e630b1e11943af86bf07160eac1d3914927161a2491f832b065a45ec49a84311be24fa497985ef009e18840b381d913ee182c5f58a37035a324a305c60b14ba2f7c72689fe8c17182c6104a5d92d2282651c8e4d192924d6344838d0afa0ebc3af838b07560e9c2f882210bda188449a89f796262c0c59d8d3d167124d618b8935197632b45f58a37185a077c9c94935862e3752124c6df075e14e42788249005e1744308863d267109261d7838d0afa0e5436f8e630b1e11943af86bf09e24e5c1d3824924020e149c54249849226ca305ce4d141d0e3649a84650d7e0ebc36f838d2486182c1b6825f267927ce6c78e5e93df2d5c4f081df163124d61c184648c17119427883af0dbe0e34921929f0aca1d7c1d386dd0db246140e6923f0c1619a237bc6f72196)) (q (ReplayFast.packedGroup 6 0x240a061c0c11c0e030c49048e98d160d0a061c1d90046030c036806b06da4f241d9802300de01b41f693510f8a1884422937b0d921a6c4a540c38186238a1f1c06b00d2059a061c0231c1a240a060c0c10c7e393a060c63f0186030447483e313be248250bd4071e85277e474806f00da008c4718951077a1c044ef86d30d5e50644a549df80da01aca1d48c583ee44ca452c881072601a403685430a8a14e4062936b0046361c70388e3128e38e47858221279e2292440c3930d2623141ad932d11021a2c34286890652277c82980c3141b4bf432249df87262204462868b0d120e944ef8a0d083e144436b839306221024508d08d0c8928366ee88c494174e7c908430f87260c3a500c881077127f63268bd693f719345f149f997ce194454849eb951219445e849e98c9a193c5454137826e2f924f1cbe50ca22a3a4efc327118908c6196823093b70f64a4449d7a73e12424eac31b0f4245ac78688388117022c6cd49d38daa1b74208446187b637ac1f2400da906003423049d18102021c74549bf8d1a10ae2ae84c308550f8605e83e08cbb12cc16d865c935b1a745d6487d9f8a21f2448c8910b3523de0178958912b1a3427bc4f909ee00ca448c5a30dfa1bc2446c4b309a91d7626c866c87fb0ff43ae92c2853f176414f864491030eac995487789f203fa439cc5f192210f46584803970a2ee422f8ba688cb27a42328a0a8f7b4c5c36247b38d021912325c5d7092e192a3cdd469272d1dee1ed8ffe8ef3021416a913c8def1bec33445f38d0a1a2430b43b987721376659865115c10ee6327948a876f193c32685f6831f0ebc0c74307853e17649c8424980fa0a32087c32d2391010629f83af0082043c0c7cda114c2193451b410f8a7a0104124853f0dee17cc0878c07031e33dc0b784fd02164eac3cf87a721461da426e410f849214fc020830718f2092429f8041060e17cc08786f703be399c65243078dee077c18387fd25f50c1e08785f302164c42087c6f703be0104124853f0a7233245fa816f021d04f635086e8821f0ebc12480410a7e0e9c37b8bf50ef20e0c0bf8149069617cc29e85130db20a94a288a251eae3c7466d83b9076e043c102813d060e1d3c8978f708ef304245d047518c9a329237bc249074e0ebc2f980410dee31145098bcb0a6e30cc3a88c430716305a3a8c6f704920e9c1d78041188a14dc6198bcb142617cc7368dcc8def14fc02083a70dee14e461d46f780820ebc1d583a70dee14fc5e7816f14311cce21e867a8def14fc27084fd291a4c447df87fa8ce7077c0b781088cb705bc2f345f38a7e17ca316c63f112d17ce12483ab075e01044f28b53161e05bc2f9880f217e14e45a245f380820eac1d383af0a7a2c744f2887716b513764df8cf71f1a153a1cdc6350cd1063e29c8cce82130ed43d985e68083063c02081090c5a36da163c8950c9a2202160c9ed0c9a27d2118c149290d010629c853d0212063c0208dd917e101060c781090a7208c41d78dd900822802118c539031e04241d389ac8083077c02083f11bfa1f0c33993748083077c36c82f50456188402083390f4e207c74d85ac8083077c2f080410d9219cc19a8b5d0f4d0106421884b0eca1e8440f8195284e16b4254804084572dcc365418f821214f41d583a7031e08ac5848aff046214e45824231a4e6431a115c53d04920eac084822b169a14e45a082310ff64c42118c3ab049214f40c7822b0a722d345a084e102de3efa115c539031e09241d583a704562c5c0ef8109167e49cc2d4422b831e0eac1d381090db205bc11581df0a722c5498890a5217d08ae87387670ec61dac3b488450ffe428c41187c7262208ac29c8b14845705bc1f882f50a9e16ac33884c70d8e1884337418f875e0eac4e983a713aa144c152818f13a20ed4190904906aa210c42687b50f92410ca0583eb05aa2bf20c7c3af075614f44ef818f13ae48641d783ab0c52189c4f0807313c5063e1d583af13ae0ebc1d5818f0a72276a0c7c3af075614f41d38383049227744e9810926221fec4019151109643a44f1807304be27bc8758629062e45dc3bc89e6827718d447b410f838e50b2084d09d09ba052429e83ab031e09241d788731622144c1c1817f021207640b0810f045608c40b7813a84632c9c3148627169e01cc5a8422b827605bc90c8b4c82773c746dc80e7027600e48d2410f831e0eac29e83af13be18b490c4109875e092426e838302fe05240c783ab1b0e14e458881010a26059c03d8109021e276c4eb89dd09c21c7c31689e10d9608f442187fd07fe10c432d85f0821f0a943cd818705820b1c78e8f651ebe039c09d8045041608aa084c4dd029204041c18167075e09240bf83ab0a72063c1d388731622144c1528f211eae039c09d8751220e1dec08783b3073605bc3cd8b17167e2c9c1639351021218a41188f808737063c1d583a7075e27543169350821f3c840738f5702023e5c1b6839b04d23e447c082c1008a3b8c087417f9cae05fc0e6929089bb063c58883ab15da2c441d5818f04922bcc1d3853d075e27445758af503be14e457884dd15ee4864313807315f11376270871e8993480401985d909d10b7e00c9416831f14e41d3818f162217cc5bb88730492223416f84dd0b9e2464399841f27fe417c95042df874e063c1d785f31622) (q (ReplayFast.packedGroup 6 0x1ba084c2f1018901be515810900de19cc32685ad28fa14c462c45ad8ce651f42a581090ce6193403786fb27ba287467a8c6517a22e0c2d6862302de2c8442983b3186916b618586fb0b5919ce62e806f0df604249ee8a2317ae19cc5948531074e0c2c63b816f0eea1bdc5c3862110a60ecc98e467382122204037410994562544084806f177631a4a3e864d16422f44629864d0df6316c0ef867328a63cfc62b467398b6077c37d867318b24d740b78bce98a71bec91a8c5298cb19343ee8c5e9777317437d806f246a31a45dd853900dd2eee5118c7d03be3192084c10912a3254460c4109977631a4084806f28fa04a437d813f277215c4339c64d18b2316c5e88673170504265dd8c6918fa2f5c0ef810918bb2abc3288c5c821301bc09486fb07564f1463b816f277204245c34c698a8601ba632cc7d1e7e31ba2a9d3470aa52eee0378bbb1446314e3268a1c97771bec5dd44a18f621bbc25080c4986b0e4ca30488182522202619c4e32891305e05c906086c70d8c1464c0f981e305c24f849b1d65305e80384a71d6d303e75c9019094640225fbc8b116992fc61ef9410979f0ecc51241cd839a3d725ddc5790d26435a521c6ff1485275e0e589d694874334521408b81a6028a00bc0170115282e00b8a0a912b005c44a44f7802e13da43ec01710f9132600b84c89647005c5914119802e04623f5c0170fd52eb600b8ef88e7b005c39e41e1802e0782128c01704a1275e00b89d6974f005c8944003802e000a5cec01725812e3e00b93e89713005c94e4b85802e52425bfc01723e52d7600b8ea496b7005c8e14b4d802e4e7a101c01704052d0600b905c86bf005c1af4b27802e500a588c0171be92c1e00b92f2960b005c98d4b01802e489a57fc0172401266600b899895fb005c8434af9802e414a57ac01723652bc600b92ea95db005c9674555802e1552575c01724b507e600b81f8951f005c9314a57802e4952523c0172411290e00b9090819b005c0664033802e00ca51fc017208d28aea1f8c84942309f433649df8bae38ba037c8ed00dd270e26f86a70b9219ea099c10b22f102ae17887b080df28ac4ef894f0156427409989c300de51f400b909d074e36649de8fdd22ba136c06a90870502369a037d09d02661beca298775190a31746378b870d3a0c84508909d074e0c2c6cc93bd1fba136c06a862100de0b3436283b305324f3442149c3802e42742c0840f138613649cf4a2b8156277c510c017075215cc37d909d0dc219f433f886b0f6237ac321939f0ac20c540fb941d118a5044a10866c8267005c06580bb019204ca50fc6fb081e1bbc34186810d72159c95986449423194455749fd8b0219f491549df81561beca2983e38a920b962c082e507c6103c34186b90c8a4acc784494d875225324e1c201273925463268c10929f2f5c4a5c64d17a1251e31f8fea928b3bdc5c3493f8d0a1a2419388e394221ec2460c5d527311f6e37d8dc486fb4c941be4793802e1bec91692631bd91286178821d0f26465a055c8ed0155031632380c50c8902ae2508c5518b22f443ee8c6118ba138462f80ab17061a6c2e486fb0c9e2a9c9ae83b30fb60c6c1298b20905b1bdc41686668fb720ac91787b709160e7414c864681571a6c2e480aa8b5b36641c487da894316b432684a08fbb18d43ee48a5802e1bec33386f7213a52bc32192090d021ec2250c9fd18d2321427084a11906494499387dd09160ecc310854d23ce36ca250c651155e1284310887b86121bda250c4e12686210c3fe880f07fe12842a6482d802e1ae49ae92090ddd1f7630a905f24a11e4e341842b0ddd16b63268c76881b31ac86f8c8487c71a0417243958d1a0d6e00b879285cb16049154291802e43ca099c495105903162eb93fe80df005c37f9091081a4574419406d8726101a035d0c10b5901a600b812b2465005e00b85470729008e17287dc8043104c221401780de0c4400b854300de0e4c00b85391c0e01ac00b806f00da01a4011828d018a088401040c580de0d6c12088a480d7381c011810100da01a414a828d0c42088449f88e32092210c3d08e011b0e0f8c120829080430314460936b171d005e43d806b002e01bc0ad83a51289005e43d806f0042005c09983a903e62516384841090f70e4c037406b9c0e01b4035806910f625140b381d900460a54310893f11c61a7c708493f80de01b40358d8b26d60ecc42a895090f7381c037806d00d2251c011893f10f60a344a582211b8623024a5c06f0e160e9499049478e160ea489f43e380de01b4034830507c5250626f867a924315bc94645858ae21612481c6d70cd90a464a3864f220903061da935f208501be060838300dd09e61d782c880df0304011806f0732253a037c0c11282008c471806f0c7601b403482910182008c471806f04f24fca037c023128e01bc34f89210d8e210c3da87970046240c1da904323263caa037c02300de01b431086230c32252a4a0c38f1b0d14d637e8fda87c708e414640c38e0e04fa060c0c11242030c1f1853502520f8c0808e07138625044a292730242431c6a149419386381c1f18101004614f46ce89408a6b030c1f181010182381c6c385351bb2270a29ac9211b0e030c0608e070a6a25141f18023024614e46a1894103be3cfa29ac3e30202008c29a89411c12) (ReplayFast.packedGroup 6 0x32de3288cb69dbf2e9c3214e8783e610422d6cccd087232a21f2c43b087a2ada1d2c43b087a32321c4c3a507120f9418885ac9c633cf47ff834f1f9d389e0a9853287cb0c4438483e51c4e4fb488f82549c4f0e943848389082207f420483e5289e275c78d915d0cd936366c68e2708ee12048154d8da04e388423d9024800338c46c684771d0e000477381891dbd3ba68b4945e9dcf3b9c23b8ee89ccf415c3334e279c4611cc71343e591023c820e3c1c707c9047e733808f083e047a7a1cf431bcd3d4602d844e823f2c0408f48e991d21442630c65118c13d3e7a785fd0bfe405a7a7cfcb0bf63f527a6c4970af53d0e7e5847b1f9d3cd63228647011e0d6a794c6350f9d3c8694d83a5288a37fe31f85488c1b3fbc7f684771bfd10a630684288f9f1f3c2044f1d898a496278ac2670c2d390e78a8e43090a11fc7094e439c3a12048064d9f9b3e3c824bcc9791e3a390c70c4f219c3a407423d9014823f047c1a14f1da06e11cc7094f1b8196453a78ad01d1c32120c80443918d5e0e447a54e6f80de2caa72fce5f1cde45c2786d16b16d93c2e0f894929a9f02340448d4f05993c269058555286e033277cc4e31e2526a64f78e0d161500ae4d48019005611320f0c1e104821a244d8452d8a5a0b42779c64d1841030e2b780c29dc70a64a0d4135882604d276dc6fb027d3a9623b8e1c9d3b41041464e9b8df619b2636c06f18d90bae17582629d3309044d44e8b8df648d21bdc88306f51d76383875c918b0e9c46245198d461462643c6fb28a52d6e0378c868de71bf437949d1810627420e8c36503a105ae041816a804f0194013416d80ce05b23f5c4f10fd504d623d813493ef4c7c5ad46318c6227dc71c4e7388723ebc1ff8cdc9c5740b47158477205139c634584ef09da2be41a243e1887a10ec5ef40bf817e0f82736d09f0745399e11f80590691399608f8af90691393e1c78b011c9d398e0fd8577271203c4a084e5b824615e415a4e59a62216a43d290be9c9f2c9c01682909c5f1b641644e0982d206425e7c3a7060a2f3a703c3191b6538065cf8af71beb39344fa4ded8d3a1a7c5d445978b2e475a6eec7c92871374e34f869b177937468b58ecf16e10d861d7809b06c137367268b9e9757007411993ba96ff0e9c5bf938282571a6c5d54069825608fc11a806882570eb4884834902562c02034c3ad00d22c041a14bab8d3a1a7c5d54dc596fe0b226d9c10b1e2921ce21c887291f323e47c94db181a20b326cfd2411c3211f48084d9d81aa39e256dcc9121c5296e52d8ada9b3738e45344d9382164c3a4a7c6290ce50dee1c786951fb20eb4090894f06f52bf663e8a82905b07f457e480789c6201a130c82d04c1362e36185489a0f014c02b81b490ef173430b43d787ae4f0a08ac141022a21da5acc5770e16423a5a0c24106f12c361218237006526861928129276d09861308543134129965348a078ca22c824d0ca070c424e1a2f9c4d909ae48822e8c6910b9e474a1b8cc210ca22a62130ca0704c23e4c9fa83710a721bac6d085d10be61b24425881f1342520463149a18c4e29946838cb903be47c22e8ca0727ea3e4c6d085d113422a8c54a8c5b0ca22ab2551c9c70ca2287254acb73219526865038621152917461308a0706e24fd47c985390dd617443138aa313422cdc5ac84cd23120eec5864371940e0dc42e8d09d0c420c945a04371940e09847c9837126ca17443138c6d1c9a28a22e8ccd91c9a29921b8c6c30a9205241c18a070c420dc42e8938486e3362c1b883b321e12a5660885cf1afe194454a4d8b8bda480c2f74aa3985619446d08aa29b0f3f7486d4b7f9cf20b322f9cc510c4e307a130c6c3140e37446cf85f300b6173435e909d0c421524223861704c22dfa102c0bb01920812379c6b907b216243794c7da19621343e488430f6a0eec3a5935723052b8e57186511969306e519865113992ff65658651191d2a8655086511851281e4168a0697b3137c9e3482d8df64274310882c946b193451a4a5b8ca232a2526d19323d9281e503862717b23b546438bd71cd63062503cbd918fa30245ec8c7d1daa34347358c4a93e7193464d49a1a19621343e4884b103e21048278699140e301452d896913e6061c4d04a07949a1d0c8638a06949b2ff41c68a4c97b331f43118629191231f431486231daa306c7358bd89b0315bc3704d4381220b32684c01b0141338e52b93ea941b189c68641af835e0284a0847e189e21f82205c689141907ae0f5840a99a31844078856a999f02dc05d859e999702dc7ef4cc78d2613ac3464b7f8d2628fc5bf4131948e199a08fc131023d16862d081cf0ad5330e34c8fa299631b5c3344c9185ea19a22f9c25f0c4217cc7d54c83863608848b74c7d8c4231ee35e825f27f931e60ea80cc98ef03c40c0411f823e00ca635c32d272931a68b592ab230515fe2bf84950ac921de0bb887698cb0f3c06642f9847e0be262ccce318af219445c4c5386323d325e7c3930b592eee17a90e28c270f1485e816f0c25141e270850722e1253e194894e970f19cc515498d8b520ecc4bfc1d927d501b6100806c92a3131c6cc40138622004a4a7c57703ea493c1179423258e25fc6c94673929e19cc4c6806f28f519ce5c3864d170515d62ba907680271c2c0fd80128b5b1c2c990406f91da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc12d821f05420d0c1b68151028a2eb414643439c064e042b342498066125c39e40dd9e6a02341ad80dd006508760f38325071e1a5435c86fb213a1ec4377821d046a08fc0eb8869148e1bdc1358c6a843b0e3c0f383790dbe4a5435c87b1213a0f5c19283890d2a0be409481171e6a21a44329197043a00c4875824909f50a4637d81d725c6423405c91f5081d079e1fb909d0df60e3c1f18291025239c449f892f06860d1436f823f03ae14441f9905903cd0fce11f909d281222521f1c3f70df61a54250429187ee0e3c36182910d860fdc11a83890d2a1bec0eb83e308460fcc3408a170c8a124c97180c729da423420743f38846170499b43278df64ffc24c840f01920fca124d09d143e12542c98bad04920332148d09d0df60e24460801d005a00c419385d91e6a0a441a2864310ca1b7c0ad815d051a0a4c331854905ca4ffc2e248c191820d14092815d022e3cd4432890291831a1434488e2912b08d427b8f5d15f121ce44a825b23be087a434c35b00663abc321461f8d6a17546f7853518ae46642c4861f07b641b417892068f031bec37b8667261200c42e045338d6a494483688c08a431bec250c6b7190e1282285c64d1515108e37d84a086ab0c841da835487ef0e3c015433d8c9a0cee3278abc8653193c3268ac085bf0b7c1a4864f0c9a0ffc55d42df86920ffc139c4231945098e326864f152d090636388430ffa09cc1a441e1a4ce1f0c3da88692569050e1fb80cc823f032c131405da0da4942015c2df00ba090401581e080bb047c02e8547067a0ca436c8b9d02861b0419d840b84f619a219dc6d90cd20eac34a830102ba0d14345840a86530b7c225833d0506047c1d583ad00ba151c1c48a77170e05741a28689064e0ca432282a3018e05ec3c083dd02c23a1419d8ffa87234314333433d823e0e241ee83ab05be01742a38a77170e2e7422585291b1a16cc800433b87ba142c59382978ca228ca0a1c53d00bb0174868868502860d1408f86d90d0218fc174907f0c89050e1c4811f07561b6402e839119420b7c29f8a770c7e0f7419f815d052e00c47ca8e67200621cc1a0405d867a047c36c805d1b920d1402e815705be152408f83ab173a14a41c483dd067a26c45c38a7708961b6434586850a664f9450882890cd9017608f86d9075a0eac1c483dd05be0cf44d8844b170e3e0453b8c5d213a1a542a4852910e636347158d870cc6059c0a1805d047e0cec1ad852080bb017414690411e690cf608f82df067e04945fe815d06792ff631d8fa08a534a9450b8f86867b0e2408f83ab05be29dc5c3844b024a045c19f833d07ba1a542a4909d06b614a44398d8d1c56198c7ab4b9d823e0eac7c042df825226c408f86df0a720eac1d6838917fa0b7c8f094090a8615147c086c1173a1a247b886431c46013c71081669c4708144ae81c5091a4d82710cf5902992ff6094909d17f9372613d8fc4936309044d886890689333e12093f2973b1a545ce834490e721cc710847d204921ce24184751c4510be0c0842f0c4e21ca62ec08b0eaa19b25fece710a212e8e5d183c5077a2f1a5d1cb6907762dd2090cfa50a21047e08f837b02412dae6e48f8b1f31240e984828c91d3032c7124121823e23a408f8cff003e00bc0188a171e6a125c24982a3261202e405084db120604840d94a1194223e34812847f205528468168f91205d23a60348e97116122a6963918c8ccb3224645862316b510be313862919a509ce98890d904e50d265fe864d0c9e2ada1a0d47d18b90bae24b842e8583515c1644181915223a466a411f823e08e418488271c8e0b4431a850d1d39047e08f85470302090431d92388303047c34a928d0a860e241ee844b170e2dac53c83410d2a4a342b782eb014a22c4727802f0bae060432184250b7a2844160434194f22e1c2a1844b07ba0d241a086650d12190c2128a118b7a28425b5c389170e047c2a1844b07ba29dc593c64f07ca3fea50bc5d70c85197e34a8d8088cb2e8c8dd83bb077a2daa175c23f25e10a5e14b82eb0525047e232811f0cca08d411f8b272652434208fc4650d2a047c32f466586920d0408b81250d120c9ca2080328cbf175c38086431e9a1b82232c38907ba119408f824114ee2e1c11f82350cbe175c4588b268cbf3b5c120844b1f0208fc34a864328824a94727802f092e124c0c0857b0cbe36340ae82c08cbf136c332865f017201f40d142c19b1a05840ab828304d23a147cb8a17058128460ae8d8c91d310e421e8cb2915310ec21e8c9288cb047c1a483410d161a1434483270a9226c45c3815d024a045c1c483dd0c863e04a2092a5160e393c7138497199e29dc7bd411f9152090408f85450771075e5088666823f04a41a183290d121a2c4548241046a0e241ee86c31f7e395c29c8b870b32190ca20811f20da399476b88e909261b5c2328a7703ae2eb47e281671b0e36327e2c2830cd1075e05b81d702c23dea232c15502ae05347ee84649f7f4c1c7af8e649f571abc8684fa58d0e510451f4f979f1a40747c8c47320513e3623c8475204d3e2e23b8f9a9f0f11ac95280cb28f13e0631a88b90baa4d3c9284f7b8bae10bc6c6849309b53dc658381e69ebf00bc2b88f5d892e1842232c3dd000211946c64f59818e0a8c3224f578c8a21941464f219f0e159a773c4952489) (ReplayFast.packedGroup 6 0x1cf476a8314860b0e9c18243158622374c36288331096131c40f85a714b50c1637f830f07261d7210ec62104b901b60368049043a01b4182804919ea4e0c6d390410a1a0e4c146421d9dca04ea036c3b700d9071e2c88495043901b618a831110661b2c263908880933b549f9806d0092071c53193f300562d8c10f83a7060a05ac1648531181a343414c8cfd06364d0c0b78e6c867714e456843158c9a1cf419d425b80561e0a036ced500d9088e015816b166d01b60e3806d0c9a1cf465783a720a24ef40ec86351e6e38420e3c70900da30d41d9885482d718d494d40498e7a4fcc36183930622096c76a81c70e120c5465e83e50682087c1a489f922ee0c6c42188410f421ed43fe904f1836042c9e583370b5a012421c84350cae2afc4af82ab04460e741d18dc105ce05aa18ad3f307260c4412d8ed50e1200ac244821f22ee210c3d0831487cb3b949c183a72676235c178830f019a4fe46cc8687176a295c8df425b84b61ecc76a81c707264fcc3268f370d8a210c3b287b50ffa0f949c18da72676235c14c8091076607648f689ff28de2f7a1f2c64f0c9a0d041a489c907ca4f2a12dced5038e3b541c983110e1200ac9f9825b09130e9c6d393bd061e209a12dc64f0c9a0db41a089c904b6381c1a441c78e7a00ac1c993f3038e2d5c5b18b35165245dc2668651109629cc40f848911ad209e5d5850d1e51071e0e387b307261cf4015864d0f062ccc59d8f372676235c1d981d91389071e1c9802b0f064e0c99d88d7053a071a3e7c43d1c151efe02785848f670c4431a8ee08f07193c3c0c64d14d51d7618283a71b4e2eac28687ce8e7b1c2c188873d179e01b418884d789ae16cc77d44d7881e1d7441984d717ed1cf631086688ccb1b0c332862914190d3e2758f5e85c70d3c1714027808a009a376c30b16fd16c6351918885c70b8c3c1406d80da0ecc9f98855043d01b61888709072601b420381fd0cda136c065856d9c8251e218ac5b10ad9097637f88a50dee0c2c18183150cce2e9c1ea86f1081e19f42c9825c8dd727d45cf8133175115fe50283e317e5050e98985770afe050a344ce4d17e515d634985748baf3b6466145bd89f62afa2d8d17710861e841a4865114662cd49ec8b928adb2b2c53989cd27b22a0a2b4ca730ca22cd229ace2916c514b653183e316c50e961d285ac84b70d2427d843d04b60f8c59a427384e6193c85444fb8c9a0d243288a731c9a273227bc1190b0912862158642892f0ea41c08e86804b0c4401241b38af2006c09681b287ef34241fb41af83f615dc1d481ae8927059c0a48548881b057445443f783f615dc7318bf0804b080401243f38ae636a21f1c10b261a269436243ad94861624207438f85ba462a1bdcb91184e179c5f243798e1636021b6c64d0c9e29f21a3ca830ca22e4a11ac0a50146006c11a4345816e3d52193c5d7064e191a1a1c4bf0de90cfe376879285ff1efc2d341098df61adc248812102121bba17cc0b905fe0bc46e24291852228ec2718a3c85ef0a64a36429189c2137c52442558d121a14090829d0c89094e90883d510d620b450542399a0629840ef8c4c80d3191c321868100d102f637e88b9268a14d414e825481571ad42ea9345137e4942046ccf1191501a60558120805702f41d6838f011a01a40158253168208e2034c2f7017a0eb41c786950df642749b68069006233fc49f829122110bde1bd80bc848309a41b640bd871e02f40158ef7071e02f40158253199e0902160c181081908e677b83b8824b2a4c68740bd85ee04941c78389017a094c11c83ab131e1a14160829d02431bec09087b082532f3460181df140902f64a380bc822f33ac86c8cd4817b0bdc094808d022e04941dc8e991f2a02f20a8c15100650bde4a3808d199e0e3c50042eb8d0e175c22785108523108c14887b285bf1704333425d914a108c3c087b284ab16241ed4241811a0ee211fd2f707be073c37a4235816e05ea0f3c6450c8e175c24c408d811a094c1fb869507120eac0f393a304723b6c37d8309104e19b4168829d1fba16c41ed840e83cf023412983f7075608e40f386fb061214b4336421d8ad220a20f3c389011a094c1fb83ab04720d1c3428689028b1bec3d88645286a1bba090d20f0ddd03fe7588ea11cee37ec6c1408d999e023205ecb07123102361c7808d0c6a4cd409d8c7b005502360f3821d017a051411f8235071e023409490d30dbe048405fc44f28122c1c50b40bd864a0e2417b8255029202fc12e811709ea380c07f408d83ce02f40468117028a08fc11a838f1e6a42340a9836c82a313dc17540bd828a09ac132808d022e0cfc08081e7047e08d410e826110ca02f436b81510f36092205ec8830d2a1b8433785bd0dc219bc2bd8249017a4cbc2b6408d83ce0e3c86986d9028a08fc120808d1e6a1914150c68118d502360f38145047e0e3c86986d90a52090436f8883043a3b5c11a8261011a4b94846866906da0a0c0a09243112a055410f917710861ff422583490682000416f825b887210f4519424184ca447a10fd0a115c505160f3838f252a087408b8145017f0be419283890d2a0bdc12a80bf04b60d6c43e4145843a0e3c34a838903ce0c9494a910906f21b7c17c8129022e1bac0a28261020209020a8c6eb048105163cd835b10e61a0c6688497092a)) (q (ReplayFast.packedGroup 6 0x98409582f7025213ec1d88255043d0ede1308a591496298c35c86fb0f620ecc1db4489813a4fcc4f086e50f2504a68bb8841209e122429685350252300c79f8bfa8a5b2c2c1dd871c8913292c3a18a0485ef3104623869d0d8a212c40f8f45183104ae08182f7020e19442a18261013a4fcc095835d0a590bde2a18699020609843638841209e041c17b809d27e646ac24442f7813a01249f98a1518822c645e681330a8630da081c02b02050b1e17b88b88207040c3288107058e4fcc04e8ded0afe1a243644793a09a2d22344c843109621343d087b5103e1f2434486e5215a1bac1da8ddb0bcd1b96425881f0dc91c767078b488aff37b44fa8a4b140a4134a3683b5108221343d587c90afd1bae8638c028dcb431c5ab4689a18e2eda163c543058d14d6421884d0f421ed43e48e5e86f721343e48c9107d50b1e02493f3013a040c0838ded058e0dec36488431096207c29a8e4d0cb7431c66645359bda27d45258a410632137c41c85c7140a0bbe17b8644858f4fcc04e81070ca2040c09582c70cb618846f682ef0d12188436488430f421ed443d8c0d106214d2344c2ef1bda1b24383884d0cd21f245dd465ba7e602746f686c7109a1f2442087ab10861ed41778489076a410c2bfd3c123aa0faa296c52d19ad12262bf8b0a85df2bdc3758b70858f041c9f9809d1bda292c52082c70d8e210c3fe8faf144504ae04e93f318360d245398da315a1040e02493f3020e027462081030a86311c826884b103e3d143394107805614e49f98049013a041c095853d09f601046a782ef0cb61a242448cd707ae1bec0e589db0aaa033416880d50cd91a261309177108621343d087b50f92397c344465b84c22d5c4f793510d960ecc42684910f922d8c1c68b0a85df010413093f3009202744f086cb108621343da87c9140a0c6c32d8a6309220f5c64383b305de0c1232dcde31ca6460a244c26107c504ae083809d00924fcc29e84fb008204ac1bd8dcd1c9a33340ef8e0d17e50dee5ab8af713de1a7c79d412b93ea04ac82442c7813a4fcc60d870706120e6c511862714bd04ae421884d0f6a1f24a1c8a04820f14e4081c02b00924fcc04e8a151632393461b409d8056040c024864d058e0274095810706f6122432d85710dca1ae438e87930d720f5c3ee87b1060a0ecc14c91ed0f6e1ed442287c31ca242d4655479397ca1f743d88be90766319a38ecbc7184a1f743d8816f18560ecc9ea8713a13e3942372cc2f0dca32ba32dc09d0d26193409580490cb61c4c38e87930d721bec1eb909d1bee1ec418286ef07b20ae41a28b848f271a4c0208df68e3b04ac35c864d013a098438e873da60e1ae413086fb07ae1ec443583b307b21554066866d01aa0b2c14c921723d91c765f286fb0f62321c1d983b717c11c4e024812b0c9a0274349865b195e193404e86e583be14e479f8c9e8cb709846138c2f178e1ae418d8df70f6201041d98c230d3a413479f90e51086061c9ed448984c201245078a3114721ae437d87b107660edc29c8a2c876f1a7438e437b8762428412ac6b904a9041e024864d058e04ac1308b1313b2196c59d41038c9e0b1c04e864d025609840249177076e21343e4837b04c245dc42187a1020621343e48841209e1ed434c84891cbe377c8b5877f1246309c08385df044a4f1c29c8c231c1e1b94272908907921c4c78c4489978e2f940ef85391e7e2f821bdc37b16250b1e2a1809d80561224163864d02560984024809d0e7a282435c87b107660f8c6108c8d03be4d4239ec2611626515432dcb330d72077c41a87b0813b193c1308a0f147227fc4ec86b906361ec43658dd50766210c112809d0f6a452c8f6437b96660e3458142c78c9a04ac9f984890c9e0b1c39e837b0cb50d7638386b90de642741ae437b84c21c1c1f18c9512ae0dea3aec06f18c5196e464865b16751cf6535821f15160d24099919915710b1e1638a391392196e35c86f30dfa0d722d6c10b0672178c71e448982560984327864d00920edc244917710861ff43d08d3d16062f7c71f83e117a112266108b131bd22f1a1dbd177109a1f2442187a1141e27fc4ec91831bc6463c8b542558df609521bdc6b90de60d761eb87930ddd095634993c5084502ae37d802b15de09545b480ab063618ac5ca43518a96417a193c29923790c161938644825704ac31493f30ce504ae024812b0c9a00ac1f2864f06ba1a7c363884310921e843ef8ecf060a12241db804900560f941ae869f0d8e1bec425881f06a2193c2d683090cda131c32d869f0d8e212c40f88430f6a431c1bd8be5030e286a32dc69f1f4628c22d6c33d218e2722244c049124e2a5c61783090df604ec3368c2b098e30442f1903b18460426643810886bb01243278b9116ea27b44738a7d03be0c245b4822d17321bec09d866d172a131c1ae8e5087cb2c4c5778b3313b21a7c5b986c6876f012418a412ba7e6253c095429188964032095c04900560c14326831505ca46643ee812b00560124363884310821e843da83b707ca45ac8b885df278e12242a18291275620c45c54489984a138c61143e596d22fa45f18c3317c10ede5898aef13b22c0c32d8b30862b2cec5cc8c2f14722fb434f8319076a510c429818721c90c16024864d17462152036c2f10c8901260b580490eea4fcc024830500da) (ReplayFast.packedGroup 6 0x88414746c185620fc233bd3571e55188e6f291708c330dd496245cd8d5e1b4a2d6c6a506a646b485e45298b9a18bc3578f1486eb1ff43d085ac80bb0dd42948c1500ba4fd4637452980ba31bc95a852918ea1bec02e8c6f0c7621a49f9452997a6017463785cf256a0a648b282210bde4a8c3108de318e5017602e8c710bb601bc63a8bd30a52160c63987010c32089c63482f522891866555805d18e2176c0378c7517a614a42c1870f18e5160e1dd862310a914a65e9831b00ba176c0378c751f6a31c460a852918e62e1c31186c722c6193c421822115560dfc3da83a720c61e249c145298c9e2aac247c63f27790dd60158b2480bb01740398f8080bb01741ef8b8680bb175402e8dca862b1f243d487bb1cbd0b7e595916b17b9099e36391770d363222108c63b02f305e433585cf0bde173c98541e582f21c1c3334179811e12ec2e7921b24f207949b0841f04221c1c26c947505d212345d381791619084690d927909764d840f285cf28ea457426d848d01b60b7c1088b8f01e203dc133816685bf12ec26d80e101b64e6c90d841f09761a442e7927926c251d427581e5091a0b7c83a861909b6038406d87dd01fe0c5436086cf03450c562e7921b0a7251d216fc68d20de03ec5c741e5a4f2023c2e781e5062a35fc3ee82de862b1c1c1748a8e85bf4b8c32241e58976486c9b085831fb903fe37d840f098618ec90d86670cd24d842c989f680b7034473c405780ce021c25a913c809b494431a8f81061219ac25d8693045e0c5426d40238df60b7c452400f842642340118213009a15cc0078f9311f21bec207898b0cda214c8fa404d809a003e33b805300b6003a026cf9312321bac207400f90e60614109802b0c7609f431a828304d60a042448677003e00d402692a508d648c4256866d001e0d046078dc702aa03fc04a87350e62455c3e592c31c2e123c709404d90e618ec33b8035050209ac141827d030a0d0499987bf0c1a0b5c1598374804721cc31d8873042619dc02d804d00ae014c4c4887b249e262c31a826b050214a444a85a50b6606140f28022915319343ae41e596d618340f29000912b1c1c0eb487b8e0e170c0eb487390e61c1c434487384260a8c05c80cb09b64e3a19ec33d14b521a6972866890a702e49714677842600ac12543278cee0c9c3b6483f90be1d0a41cc393134d20d605c80b707b520c6257849b235d20b689882a5258d0b3e14e82ce90530d148fa48279d5e12623eec0b924251efe75a8d8308ee3aca3c9ceff1b2e11dc77e473d838643ea011ce1b1fa2408401190128e3b1b5c76e402d805a006c12546d38c5e1b4a376cdb11b891bae21693fe87ab0cb41ea46e598c22aca35ec6fb0d221ae43d892b50dde24641ec9197098615742cd45d18c76174c9f985d112322e3c90d41078216430c08346898a1243d42f6467b90be45b2305c3bb020e05bc305456d86361a8c0b784e3275e204440a882b0f76171c9ef4411875e3eda0fbc06f183d07ae0f583a9082210240fb83cd0ad90cde0b78b52832b19ec19b822105a20b240488299032a4a0c8f6467b8f3e1e9c8a8876923da065414c8d428adb15b4066430786560c1a32dc12d0f7d07ae1d483cf03d5054621e8b2c823b1614096811d06b6054230ec63528e10f7e35e825f07bd175e26f86a70cf5161e350845f213114b62b8852c860f08cc183408d811a34422bfc6b9084514b62758f2089f7061c859448980ae092a1fbc32b0b0d0f9676b804887bf18d49fe43d589ea052a0d9c09b03650f4e46b81fd0dd90ede21e843b18410c562bc81231e150516341868702890c163d087b504a90bde12886ee859b0ea41c98e8684ab45c441f93d4835f06bc1fb83de82570f541e98709169a2e1434093f882534dbc055410782de42fa081d09d027502ae0158049044219340838103015618a471c8b828157012411087970092088432789ed16ea29f47268b8b0d2604a45ca88b9053202ac5b48de30629041e081864d0256040c08382238d3e314c024410782061934024816b04422e5434d8107229904ae0248623044238e40b58b94825318ac083c31b16d1040e32681290206193408383e48207193408181298c522c82081c64d009204a431a810282532bbc34f86c7108620940248221166e17242f28b21087a150c59641078c9a041c3118222820f1934083804915de1a7c36388430c9e29ac1d387b511920c2c0948b3b106636741668b0305320a74190839d0766338c207412986161c242eb8b32820f193402482210446188c72885c90f0615d45968843104a179421e8b2082071c1c1cd92510baa099435d409d8c6a4ef2024c02b00924fcc04e8103185228cc0838ca903be04a408193f3013a2cd45198e4d0a72323a094cf3f1931041e015810327e6027459a810702064fcc04e8a33166a32d48cc8c991b4604a2083c04927e602740818c291466041c5c9826122ee14d45f34107820e042c094c543191d041e30e90ad0c421e843e1870715b5040e01593f3013a041c081812b0092098417b812909120edc12a84fb0d3a368c363884310961ed440f865b0dd614b435c804907ae1cf43d8830507664fea296c69d0d8e212c40f8d0503be47c45ad44fb813a4fcc5fd8ced19ca1ae472681df0f6232fc1d9873d144a05bc66e4255a7e6012404e81070206))) (q (q (ReplayFast.packedGroup 6 0x3bc401c877d00ea3f2c39284b109aa034c0018fc31f9a021ca5c4079826a3f2405980bb01722bc47e180b715d63a8406b8de701621a14345809301b63f3c6a48cdf0e4a1e2c04b849f1f9a107c3ec8f6300f220f40c58ef101e601640198b2304363ecc95f8fc0812f024c66f8727228e02c405c9187012e0a940c14135816e02e405d8aeb1d42035c6f380b315e23f0c0588135054a0abc0c1c2a91f663f0410a82a2826b036c7e784a710a503462a580d080f302c4342868b0172352415282a900f103462028fcc801b034400685231f9500360068fc9019e3a8402180db1f9e129c28981b70fa61f948a3818281a3144c0068fc901b63f3c6f385231f9600f409a400d81b63f3c00684b10efa3f2a03cd2fd1f8100de0498078801b144c05880db1f9e00dc29185271f963cbc0068de703ba001c7c4907115ae3d8c0f88e68801b3f2c04980d901ae3f0c7c481bb05f6003201bcfc7016602ec05c82c51f122bc47e182d901a23a8406b8de7006e020404985270e7a3cba162cfc70a26024c0de82c51bce03647e182d90a46149c7e5800d1e5d0b1606d81dd1f9d034606d8fcf019e03446f38f8903bb148c17e8fca81e303c47784183819e3a8406b8f8911de3bc405b8095058a06140c4854b0a5e3d8a058c1dd1d4212cc0588fc901b63f3c25380d91f86024c7ea919d0fe619ac8a38182816312cc06b8f8901b23f0c0ee8ea101b63f3c2148fcb1fa202ec0278373093e3f3420f87d9089a3d8c28781b91de202c47ea4373896603647e181dd1d42036c7e784291f9612c404983731f66450c04b4373896603640ee8ea108523f2c7e8809301b635241b9851d00de17ac37d866e8a3b035c7c480db1f9e12c40498ccb0b4a133c3f9914711de05747784373809e1494293851d06e61a342f491ff0a6e2e1a259c1dd1d42036c7e784291f9612c46f3887b03ba379c750809309663f440ee8ea101b63f3c24f8fcd094e3f2420f87d91ec602cc05d80b908523f2c26a8f8915e23f0c25880670ab23a6c4ae45598a4e3cbc0df897d1fa913567508de7006e036c7e784b10126156417e87350ee21f9c3fa84d11f9213542678dbf093e19767b1940f1f99135606d8fcf0b4a0d142a584a9058b02dc47780951b2a0b12268c4b1094e13420eec093019e379c03c80db1f9e3f442148fcb019e379c0688f8905fa22447e480d31f8612c404980bb0e4a1cb439787e30f3a1fe426a85a503ba3f4c4238fc7015a1b8c7ea8f4f0cb90bf628985270e523cba0eec0d11f12034c7e18fd503ba3f3431d898483bb0b6c033925d03ba0bf2448c0cf1bce3f2c049803d00ea1c9439791570ff2036c7e787d1036e144c0688f8901a63f0c2588067012635c426a8fcd0b4a08647b180830372157e9ad8fd488533f4405d8d490852157c75080cf01a60a522afcfd10efa3f2404980db1f9e129c4488fc301b2379c2af889ba33a3f5244acd711f9922467e880db1a9202ec21482f50cd510a62918429256d21ee04980db1f9e4b4466f48538126461a2afc7f50ab3024c259d15719bd0b1677880f11f99024e06d8fcf01260b147e9847f0f363f2217dc2db1fa90b167ea8fd101b63f3c25980930efa50cc7e48fcd0902021c24d8de702c2036406781571f123f0c7508f2f03060b6c03181bb139d024e06d8fcf1e863f2c06c80cf01ae019c258847308f23f0c7508f891f923f4c0408093228e3f5416d873b051b06ec10bc1571e5d024e0278183093e3f3420f8093089a143c7784183812e0a0c7d94093889e024c2f58fb281e306140c48f6301e20bea06dcfd501b6379c06a8ea1006e085c146933300ea0a347e584b91fa203847e182db01b6379c03080d51d42020406f8f890e4a060c41081b91ec50a367e882171f9203847e182db01b6379c03080d51d4200dc06f8f890a4641b47e684b7094626d47b1921503071c9c8a38725042e3f240708fc305b6036c6f3806101aa3a8401b808101be3e2414694b910423f1c0dd8f2f01ee0b142518fcd0ac2060a146c4b9096e3f2c9aa8fcc842f1e6c7e584b901c23f0c16d80db1bce035475080370102214c8c880df1f12035407080db016e35240de81b903763f447e38f631e5e53bc95d85590abe47f40a992432682524c10b828c90a7037c7c48853037621ce7e885271e5d214e3cd8fcb097203847e182db01b6379c06a8ea1006e02048c8479b8efa3f423c4c02b16851bae13088548da708849f846cf95da22421e5d3ab0f3e428c8a89261079649c22f9c6d7075e0264a2394928abb0bd414c827887a30f446d0855c8b8b15e447c455da87a342a24bc22127e510663488b5887a332dc572436786fe269a058c18b01d2020c03384b905b602c43b081730a9612621b2c4bf18f10b8604282e082cf115c0b3828904de09ec7a78fbb1fa644ac81141679c3e17ec3038e1d04e2379a071c54b0b31014e0198aff21ed009601283b306fe00ac2a38bcf0402014c188931f0052006412593130e3a1e6c024891d0832226c4ce8dbd11b5014e5e78025079a51e41008025079e0f341e8870b06fe0c4438e89d302ce0d941b583670282052424b85c502ae130c2d1855d051a03341ca805301c5125e0b38025079a17ca0b3c025079e0c44100837f0e3a1c2c24b8bcf079a059c26c8ba682cf171426180cd00fa038ca178166851f) (ReplayFast.packedGroup 6 0x154001809f25fe0ebc20f844d0b8a2612006c79b1f9e3f248f587310f9600342398fcb01a241b46bd8fcc801b3f3c7e491eb0e621f2c90f8de7094e003c778803f0122003427e80791f9603440288161143a06ac0588fd0801b47ac39a8749007e0034008811080b33f3c0078ef1007e0164057851301a23f2c03c8fc902c2001c7c481571f9a3cbc24f92cd24a6025203cc4b100f103462918fd0815f3f3c0078ef1007e02bc7e5906d1f9a127c25780950e621cdc3e587f909a61e6c2d2906d1f9a3f3c7e484050a9603447e840db82c23e22068d2b9098a0dbc2cd40af9f9e003c778803f096202bc7e48079894e11cc03c40af9f9e12c402c800f1de200fc0b08f8902ae3cbc07381bb01a23f3424f8079015e242423c85a509fa37fc7e940d180b2013c20f8fd1089e113426182110c76150c48b80ac80b33f3c0078ef1007e379c02c84a9243901667e78de7243e3f243cd8f42800f016400380b31f9d001e0038de70a720342003cfcb083e144c439800720e22b5c7b187d91fa1034620f80d0819f12ec3ea40b38976000c06784da80a3014420e80b301a3013c22640b39f9e014420e906d1f9a02cc6f3800f1de200e42d29065236e1fd2059c49f089a01547504097801e3bc40e981c9039e3cbc7c48f63030e1c52028c0510b6e3f4203bc1611bcd017e3578f4a80a33f242d28fcf1f1201446f3802101a1014683682171f923f3c7e6849b095e16940078ef1037602bc750850d030a017c38a4021a76a467c418400f801e00840788fc88043008402880cf1f9d0146007815d1bce01442578fd128663f3202cd4331fa1003e0ae8de71f96036c7e78f43096201447e4850f00a23f2400780210b4a000c92b93a51d42107c66f8fcd0e5e127c3cc4051801e00842d28097276a467c8d7400f9a9200840078ea10006014411780a0801f00840c285a5001e3f240ae8de700b23e2403b8fcf01663d0c078c41d0a1e4e92059c0b31fa101de03b8f63033a00846a4886080ef01647c4815d1bce003c7e48091004215dc2d281691b7e06c43b886d922ae337c03b80db8042033e2d98fd080ef4cfc3be8f4280b305740078fc900b20614010819703da07ec7b18077029e3cba03bc5c301de06fc6f3806101023f3c03b874f008604e425884af0a2603447e540779f9e379c398872525ae337c7e68f43083e4ab48364043837e1d3c3ad8821223205c416983c306960f6c7e3400f8042054c797815d008606142d28de7243e3f3c2e18f8903761c543b7877122ae01dc7e98663001e3f0a059ccdf0e4e1cac8a3877325ae36fc32e40b1898a08640e78fcd01e2166a02bc4b10fea015c7ea919d05c20b6c24f8fc11f864bbc75040978006129c9068ea08043000c04b80b3004214fc001815d1bce02c47e48fcf019e48347e48fcf276a1cbc3fc8ea109a23f2c8368894816705746f3802101623f240c280b31f9e036c90f8ea08167008405980db834e06a495340b381623f240ae8de7007a06140018ea10166025439a915719be47a499940b38006128c7ee87dd174e3f32010c02102ba379c0ad8f890a92000c05980971f9d02ce0ee8fd081630084058854908963f4431c88968163036c0588fcb0042000c289815d1bce112c0ad81531f123cbc3948fcf09b6072c7c980b281b7008484040b3805637c2058c02100b2478a010c0b11f9e02cc0588fcf0a1e3f2406784fd0a7205746f3803d276a1c9c3e6802108863f2c20a80d1a0da3f32067c48102ba379a059c50f094a3f22058c003012f47d47e8400f854a0aa41578fc1001e3eca049cde7010635241fa84011f8e3f0c16c90fa80f3450c04a403782aa3cba006c4a70f09000e7e880b10126036c7e7800d00f23e2406b80031f92033c6f393b3007a1c94393872b0eb6451c3b980d11ec600dc8f5915903c63a842d280d3068a3f0c2a583e902e63f1c0778096806f000c7e4809301b6033c6f393b30e5e1fe40068fcf006e0d142d2888d1fa900de01b8ea100f23e240688f63030e3bc402880b101e6000c7e480cf1122024c06d8de727661c943e580f91f9e02cc2a584051f9a10945808df928d503460018fc90126036c0678de727661c943e580f901623f3c05b80fb02fa2564068403780063f2404980db00f2033c6f393b30e4a1f2c07c8f8901623f3c05b8189006e3d8c7e680fb02fa03c62a58404819f03e403c8f89016202dc0678ea101e204d207cc0031f92024c06d8fcf030a03e40a68f63030a000c7e480b1001a01e47c480d70126036c7e78de7276600f490f87250e564564750875b0ee6034c0f18fc30b4a0fa41a28fc70a9607440b980ef1e5d05360c280031f9202c400680791f12035c342868b0126036c7e780b91a9205346f380612766487c8ab8ea101a6224404c8fc325fa4d547e08fcd095e1de20a6c185026b000c7e4809301b63f3c07cc0cf1d42129c8f587370ff2226a001c00300fa379a078c189247e3d8a06bc1bd03763f1c04bc1d11e5d00de0c680f0800701e47c480971e5e06ec03880610162036c7e7877d1f9612c426a80d31f8600dc8ab87791f82086c06b808701063f347b180fb0005035e03880791f121df47e584d501a63f0c03080971e5e06ec06d8fcf096200dc8ab855e812f01c403080791f120034058809301b63f3c05b81d101f205347e3832b02a6)) (q (ReplayFast.packedGroup 6 0x3e604f8b5b144603e460c831510be2d6c29f874300b903e6078809e81ef14fc02e40f18c7e4a6a04fcb5b190a2e1c1309163044201245ad8c850d322e1c13086c710861ed48b18221129203c460c809f01e71c249c1829923da0ecc06d40f196b6321434c8b8704c21b1c42687c910861ed48b182210776378c8c1867701d70a6417a8279155d03a60158b2881b70dfca304043808649e206bc7bd011103460b78088819f25a404440b181622ccc3268da116ad02ee1ec855481671abc3808d2b0c663a7a058ca710ca22cca04fc709013d02be1e29038813f0dfc18881ea812f524c462810102d25252047d45d13bd02260448097180e00345ea809f180a189c0158b090d361b1442187fd015e375433c8501012e00345ea843917c9022609b86390112023c6024089815e00ac77b8b0916de3b3c3cf8ef716de00ac58481370c72025c29f8088815f08849f98136812f1514603813717aa00ac584809716de1a7c0578c050c4e1b1442187a11c924fca057c02b0c622c2204bc097013f04dc03989e2812f15146038261026e2f54602863b0a722fe4344845f0706405204accc72812478419740938a8a0032047c7010b9a14a4782408997f2003426f8f130b924e1c60140779a4e011e6b784771acd00fe01f80471b0900de17293150b021bf401b807704061bd203bc03700ee160437e939d0dea13645fb40798726068a01bc0770b024c0c37e856f019602ec0648079273a12ec1a180370fdd01e637e80c90176032c2c0856f03f61fbc17b86f50cfa0fd203bc56f0dfa0e9c4fe86e080eb0c642eb4067a5f217ba030c439139501662c483d7151d015e31d89190b9e49e42f681e528ea0da493d92b4804718ec011405582de0f2a021c869256900de23081af0d06050a010c8f70fb10046018801f0495003e70a8e1e801b0034666800f1b422b22007c651191900363268c8c800f15dc02440039fa2001c2918002800f01540038fcd001a3f2420a800f1de2015c6f3803909024ed401087270b4a00dc7e8400d8f36000e0018f8902aa015c7e580071f9a003c7788de7007200342ce80111e8500366f38043000e3f347e584b500063e242898fd1039216dc02c8f4308be11f4834932f1fa6152c371800d1b2a3f548d387e880b3003c7788039000e3f347e584b500c24b4c7e740578006036a021cf2f008601560088fce80a316ec8fa4043800e3f340018f89093e126c7508fc900aa2d540cc8185034a3d8c0df84c7001e3bc40038fcd1f9612d403380031f12021c7e881c902c2379c7a1803900ea024c0218724809f12f4928846e801b3f5416d86631f85000e7e880071f9a021c0078ef1001a3f2c03384b5082e000c0088fcf1e8611e41468fd305120a0c0ab8fc31f663cbc02280e7009e3f5416d912310c6444c355845f0a2a0c8c10693050e81013e0038fcd010e211ca5c8794802301847e840039fa2000c9f1800f1de23f440278de7007201d48ab8051001a3f2c02c8ea100aa004479781bb00ad00467e8805100b23a8402a8089002201740068fcb000e3f3425a8417001e3bc40278de7007201d439287d108c61a9c8ab8067010e352402b81b901ae06f47b18fc701ee4aec1b58fd50842180401982070e1a03ac07691cb0a35015e0038fcd096a019c043855f1f863f5417092ef1f81013e03080591d423f3c028828d009e01c40038fcd001a3f2c20b84b500ce021c7ea80771f86059ca06913900ad01de16d882c80b3003c778818d00b1018600193e280a3000c02884bf00c2136a028c0071f9a00347e5841700223f2403080510fe635c47e740619f92001c7e6800d1f9612d40078ef10b4a16cc7e7849b0042133c6f387f30fee451c3b988ef1d4214340c281570e2a3cba028c00f1de2011c0038fcd000600dc8fa8fce806f1f343f2849b080a11142a585db00de1662008c00d1f96001c7e6800f1de2144c29393e700c23cba006c1d90006003c00885230efa13142348427001a531c028400d8a46131423484272572001c00680370eee017e2d08598801b148c2628469084e007c001800f00221df42a48585283e166c04f81cf1d422a9400640378dae017a008c4c50a2d001e0038ea1006e3e240078ef1031a02cc02c4007800e130c7e8400781663f3c01b8f89000e3f240078ef11fa2004428985230a4e3f2c79784b108e64814030d073259900460088fd11a9201846f3850d258e0ebc03b85b50b5e1b8203bc0611bce4b1c152850d030a012c0598fcf0962019c7e880371f12003c77882191ec60ad404180e9037215cc2cd81d51f8e07047e092ef1faa3f0c173873e80c302cc7e784b1000e3f24209806700c23f4401b8f89001e3bc4023848b276a264c39287d10eb606dc35380770b4a08647b1808301d206e40c3874702e61e94386903f09c60c6c2e5909a80ef02cc7e780071f924ed439587730962019c7e880371f12023c0078ef10006025c06682d300ee3d8c10c85610fb216d42d1802f047d01de04181b9030e443a030c0071f9211cc0084037819e3f3c03b8011006e12c403b80071f9205846f393b522ae01840018fd10b6e08641288f6305a6020c0df913c80ef001c7e480790e4a4ed403b40798a26001c7e487d1036e03447e54011a0da3f2a003c00f1de200447508007016601640c6818b1f123d8c1ac8fd08023) (ReplayFast.packedGroup 6 0x17547668ec5025e49242fd8ea31d9609d475b4211870a3ada0f6c9af077602220bdc3af0d1e05ec37c936d02f61be401581ed246a086c108864d12b5084604180870422498210dc64d12a9084610882178c9a231a108c8150f761dfc0fdc64d121507b60bd86f90056020c0438455122a265c469877f0f7248d4409926112f505ee0bd896f0c9a3e4c4dd417b875e3edc380923502f6031c3fd81cd12b619344cb92b5057e26ca0e6c083010e154440a88130f7621740e688ff12561dfc72584e1117e0df447041cd8106021c2a888150f760214255890b121e3ef4482417b8106021c0428931132a02240068de10955031e041808522a2031c496899f0956244a063d0a30106021c2a840a78f7619ea051c64d1249025e7538ed30c0e3b1a036c89f00271a948f240098146151c00488b70146193c02b89b68013028c1d38575130201b43dc891b074e004c051870b01060204042877f07420e8c46c83b306421a5447d837906ee488c0048c7708120b0c15b8e8080db004c44c80a30e16020c04380810ed2204c940926111b2197c4cd4013814e028c88a867f0056236400983b30aee07ec1d4870b00fe0c2c9fc891b018e025c080806d039a0332053c8b7014610640bd40138026028e05180a71236021c04180a3014e266c0f6898124c220543dd82038efe08420f6c0a3014e266c04381ed207e14e44c841ed8146029c44088d9032720543dd819282f7193c4db40a78056029a06fc913018f4a4c3bf40a78a7e151405388cf130e250c4b989130efe1edc3ff8faf12b5029e2a283970a7e1c1405288150f76029c3bf80c6814f029440888090ffe233446188cb09c63c8c78380a711a5031e052881110121ffc4878911120a13847918f07122a029e2e6812e814b020c0439261207e25c2051c0df04061c1494c848f0e0a1a3c36886cd27ae020c04080a50146029c0638e830d0e158c32140c7a5fa0c0c3ee866c814f02040428ea88147183c04581ed014502969eb8083010202140528ea9046a3d92052d3d710ca029406383cf239a4bf2052c8650106020405291a3014e47340bd92fd1d061d549b940a5810602048cb908d09f200740bd80a51d05080e1018215936e19344b5420384060fcc44c42038406084601588d88407080c09b88b68407080c29889808407020c04092810ec645440c9c77f1235037e04180810056037c46c891b0efe1ee43b48a2111324a044c081370d2615c483c88b6826f19444b540df8dfe00ac34780df27ae21bc09b889d0eea22ec45e80830102021419083a30f721da40c881d9120104de015812d8ca2231a06fc12d129a04dc3568083010215140c9877f121e042c94090ab01bd064e04180810f721da432792811f6225ea09bc6ad0c9e3ec4449412d8d5a1a3c37f807f27ae04b409b886c825b151404180810406064c096876684071ab403f810b115a04de1cb83a704a504b63ff9093215a0cd433c85030eea23aa06fc53f121e4364488409b8c9a193c094809b154e29f455e85f70d3e1b1c42188410f6a1eac34f88a7152e2a2ca3693c10bce383410782dd03721e342658fa28137176c3618b87015604dc1d78f530d2615e482a8211003e026c09680df0cb63cb416782d1036a17cc5888163092a165410192af23ea19846cf4211815604dc2ed83af1ea607a405a91e128122c1c1ad8642840704dc02680aa83d313bc27584ed053e037c01941378c9a176c3398217087a1c7c33a86290d96210c41285e50442086c42687c90f6a13840f480ab0252193c10883af042a50e409b8bed04062f8210acb8d021208545cc421195722aec6438210842f086c055864f0c9a31545c586292092210c42687c9047e08843cb8216847f1ed455b83af171650e45ef421b8252193c77980ab0252193454b892716ea30441d7869f0c521c7c1db81e90d9219d42708c231086309410188250f6a15cc3f08ee7185e17942aa8bc704423b8c164421780562cb210acba321e108465628a7d040f0ef48784203825204220f4c6290f9d05ce8bb884b103e3d14420909708662154173851902e607a40f8c459102d07b687c840683d70f3463241e5a4da21ba0f1ca37185a077c656408f8056023a0eec30b0dda235a0e8c337161d072e3268cfa838301040158d4e837f1c2491a41b784fe09020d9c1cb13b64c7c31d8bad0ded06be7f78ffd07d23e6a0d4c5eb12c1047e236846f0062047a0d3c64d192906962758585130a15aa0d1c7010c7e38ea0ced16b011106669ea818722e1065e27d85a88317098436541898d3e424c4228ecf0da61b1a0c1c69d0d8a212c40f85a908660d3432a86530e72169a0bec8050ffa1dac40d8e5c82e71a7471640df875e06ca01fc32d19dd00e601c803e80a3037c0284171837e504a0b3c38307ed053e2c4833e829b173c1754143875e3c2209bc3bd1b6904d635184df07761d0c98288590bba1fb207dcf2d089d03e607b809f00ae18ec77b8f9324f24fd41ef8221047a174402e80f904c2099c42187a122d627aa07ccc7f19162f6c5138dab183903de04f863b24f208f453d86511705027e04f8bd681d70c4416640e984c245da04fc0e9013e251407c809f0d1e03ac60c83a90c7e0c44658927681d7027c07b8b5b069603e442c885f0f421ed43e48dd12086460c11080c101d503de5ad8e5501ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0368129010e26ec047813b025d023e0408009002601b40948087137623cc34f801d0d8e189c0374087802602040368009025200748bb816b025e189c04f406d80da002400e80e90102004c3ba89ba80db08840098009003a1ecc0364081a7ea004a036ce51025d00760098843003a00ac3da80310f6a1934463877f121500c641788d2803b1a44421880f0eca020c0438081003a1c2401588bd00620e9c2a8891327ae4f1471b403191421944485401d80561a4442187b50efe1c2440787650106021c04080850aa2233c9eb886f03220e840ec83b327d604b444e40138026015c05189328027002400984971266026c0158497126600241ef812f0e2601b2009c01d108600ac45f80091c72004a00ec7b5005601b2009c6cb04c22382004c02b016e0024009801d0056227200ec0310012004c04788af24da1d9c849801d014a227c9ec85451159004e047802b003a004c06380b103ca1c0431f87651dd5031e00e8399011e00c406f80c70a8a434418c864f001a1a046d98e451345037e00e8ef7006249b406f876322a21dfc46f40df806249b43b487c70ece424c0ef86c11d9d031e77b88f08187193c04f4031802600c443880a59dee0072018c013005621bc004886d0106021401882b11b5e21d2018c013001221b4015886f06320074040808502ca088411389b31125002600e8545011e00ac01880130012020c0438081014a233c45f886f0162031c27081df0aa50296061808f003a00c4004853f014a042c71980de814b25cc006892b014a203493640c38062004c04180871116221493088150f761dfc43a406d917e1dfc47f4031806201b4049806d00260024015803710de22fc06180b080db00c4070806d123d03860368037011200742a2801d01c201b400488ff121e49b408587670ffe436429f891081c301b4009887480db0074009806d005621bc3bf87b72126038444280fd10e23b3c09b853f111104de11087ff09be40d484185c70bbe10c42f8889281fb1dfc3db87ff003a004c04180850a7e0e1c6d788892106178c46a889281c3151400e406d803a15140368083010203840158037016238d400640e18062020c040898301c21ee43b4928101250386018877f012501b6061806c818f00ac465409380562372036c01d00260024041808110f200ac04988be80630024009803110f201b4063801d0106020438093c51256249447f864d126626cc1238e35117d00c603680c3002621d401887bb10be1d0c444853f0039031e00983ab008202dc0618875006222243dd883e818749b43b58823218d02de00e80130012020c0408879117e23fc049c77f0f721da49408545125501b600e80130012020c040806d10f224c4381856f027e23fc45f877f0f721da49408541125501b6036808900ae07ec48a406d8106021425587b90ed2024c0368097805602c2036c7b90ed2030c10b806c8127004c049888f00ae224c326887e8127020c0409281003a024c047c547003901b60098009117e07944698057016100c600980090106021443a84ab10f100760098899001224e400e89ab24da1d8c8a882031235007602b82148027004c01588d9003a266c0c98083010e42cc93089910a72260200ec5730026061400e88b7031e25ac32688f9136d007609b80138012151c00e8013070a020c04380811d6e02dc7bc401d8026025c041808701020f7400e806d123e237c1de803080db025c009801d07ba1a3c0418087010201b447e83b51efe3afc0cf81a1251501b604b8013003a0f74041808701020eec018cf7f016e3afa00ec08311fe007449d40138106031c77b801311fe0076470915f2302392a009c02b1dee031c0418085003a22f400988ba803b023c00e80c71dee01b404b83dd07de020c07088df077a00c2070c083010a47946d786a10d4a0884113812f280a23ca036c083010a01b445040c7812e00741f78ef7123e24ec1ee88fd076a020c018c3991ee500760428031003a020475680b78342067c9534031803a39ec0478701228a12ec98480e100622bd40ba85c0803b031c04788650106020473d80b726120074059863f025e46a473f8e930bfa3a4205bd465016e020c04086d11d0502de25d80b6818f020c0428f6a816f035426d40979dde025c04780b7018e02140418f6f01fa191404180850baa04bc2388f670c0e17ec7b08f6d04ea3d9207ec0c71f0616340f340c78d5a1a3c433842b232d02de04b8f830d5a1a3c7778561039e4b2441340978df21a3c04b80b710ce023c0418087010a3da41789478816f067c0d086e0812f219c0408087010a3aac4e882112565023e0bd8097011e021c0408ec8812f023c208817b0d1e020406380c9098203f405b92c90806190434686b30d5e025c09740fd810205ec042808f1d59025e8208096818f023c777841102f60ebc040905f26c2126401780b725ee03f47638ec3018e07b449840c7818e20642d38473039212944b741c9818e1fec38093d3039a250a07ec0811d8102de047817b01060204747408f882205ec0418081011e02dc0e781c903a607544e881ab1cfa39d482f8e8910ce1664289815d26fe35f43948e8c811f1044835817b0d1e020c04080fd09864ffc2cd859f005e3abc04782091d060d5c43340fda0d61a3c4e892c901fa1a3410d853f0b35086e0408087098a) (ReplayFast.packedGroup 6 0x2662041d22d0dfa00dc04091990f621bbc0f38589106a1b3a02cc8b107ae1bcc03a922d017215dc01b922b03f2033402c8e9b0afe034c36e8082802b196400a40c1805615a205cc049017200dc03a802b00ae48b40088499250a108a05cc6fd006e01d43d8922d213a1bbc2c4814f018a02e457640758cfa1a0435c82010dfa01d406081c7048202ac01580811b422c6457b82ef1615071e10080570d02191414c80750182020401586b90f0608d2060c20100561ab403a80c100ae2d82060c075038d0296a3680c1071e4f0203ac24f00ea080437e86b90d2e19f405282410156012411091611ba1029612780750d72029411f82539c720d1a11fc6b900ea029471c836c814b1a04321824f00ea08fc10086b90d6a1adc34b848b006e1b2442187fd101e094c91480a484a71b2442082270c9a0db42ef832915723be455d40758402015c3568201006e1adc35a86810c8611c435c86452082094c79283d1047e01bc160844b08be3f5c84190310c061fec789942500e9094e35686b719d6193464e4075977e01d467542518f3e3b3a127c057040108fe1008057049e1ab435a823f07a2080401b8cc90d722e8435b8cc100562d1466a85c91df21e7c566424f80561ab435b8201006e08fc7928697168a1ae45d083191992335435a83d10b9220ac3db86fd0cfa2fd41208a4502de179c5e780b2848315dc82a423f84021bf401586b90d2e19f436488430f4209045cf8b43047e3b3a120c2010dfa1ae405585770cfa41541a4423f84420d240039055009108d657b8b1928da2c2a052cca31ce60292100c6ad0d6e15220e3c02b0d5a42ec356802b168a1ab435a83d100561a043eb8b610b921adc5a584df0d722bec34b8b0f06421ccc03741b183fa080437f8efb03620d0c8ae41b1a13a1dd4970812a810302046d08023010103ae07381cc810706c49a581b481034dbc18886f70c6a188407587750056020c18883930252374c37f944f01020ecc0e3823501122ffc5b88a0518124d0c28283e31086212c5f9880f103e065c29c8bfa846b00ac0418311072604a46e986ff289e02041d981c70f7a08761108048838f2bdc5a789e116160c840b7915a81d70c445e784d6810703ac0e3858d008600dc0158049043a088411a8cf5025237b404186c51096207c4a885a6846b010c07580490056088410e8037038e164c2c8858d0eea04a46f688b101061b14425881f0b4e131c1af40fb81f61612075c6ff01d5071e5108deb0cfa1a04024803704ba103c32281c725ca49ec74d927722ba0a0438e421ba8e604f210bc21b127a3bdc1888216843718e4a3242178c7208561ee8179123108463538bd882631bec33486f102621bba104c18b1f0906760ce80b081771bec9ae80bb0cd907ee130822a83db3a2c01141e593e633a46d08ad30ca2326a0edc0431f2502ce0ed804306e207b461d80b3187230f435081e5001a24a40158309162a07ec6188e0f049e413479f8fa30caa194c42181bd098e1e840a8866b1792440c31d916b078a36446098c370407117c30441fb83da00ac58a8309187602cc61c8c3d0d42079400690cb21e23e8c421884b0766131c3d0881f0cd616a45e4846503b245c41c191d1020209dc24941ed8e1e00ac77b8b7703da088458a8a99044e26cc61b41ed9de630dc0f2800d0c721c0458a8e951dd5079602b81db9de630da059c0b300ae30dc78880b30e0e0c241cd40b3816630ec0ed8c3700e60dc20edc3df0135074e98384f683671bec41486ee81ff102c2f74023a7ea06cc48c842d0df6015ca0086bd00464ad448c80ff25660bc4907848c83674fd495a86fb03a612440d985972561074e98f8b5d00ae15220c1cbdf07c627fa004c0090305009e0048026839f00248c841cd8012218a0e4c00926d106860048716833f0024388419380121c320c8c0090e7505ee004882082cb002489e4151801245d200ac009002904fe0048856826f0024898412f94d20b7c8b18a88825b3ddc7ba84771b7103f68068ea5202902b647480ac81d3343c53086131815038621f80df88760542053c0a723d9035e21e85871749031e6c993d8816f193461240a98056429a052c04300dd028e7678f0c81271b1c42187a122d6280c7268bee811f193c5a74085811e021456c408f8ca2329a042cda1010a33f2043c543013502163268ca68107035c0584081810227043ac83430cd9020610083ad080d01fe31a92a480db343c01b8d0280871bec31d8042806304f41e8401d8ca610ca009c69903b63cea005cf9313cd0026004801d1086062c00480130062002c46f801d10861a7c3638621123e1f0c03683eb07661bec9938043025e394448a406d8c420bd437b400b803a210c0048013010a01b434f8f5b0d8e0bd4310800b0dee024a005c085002601b482187b7212600247ad801d10861a7c3d693c1001602a403f8e511da241f203fc0850012004c03690430f6e062400e88430d3e1b1c3108f5b05ea1bdc4dd406d803a210c00486cb005622ec04280831b5e08849f888f30c9a2392018c00912ca007600e87b50efe0cc44858651114219346d08030803b00ac3da80130106021445e84ab0bce0e8446e88bb07664f0a009c06d002600740048083010a01fc09480e90eea247c6d7809280ff02040368083010a00ac4698daf122901b604080130012)) (q (ReplayFast.packedGroup 6 0x343409886f70d020bd432282991eb63022025c2230696011c01580ab16c627845af804b045602c2025c0bd0c3d011e1de8855009618840278047049a0ef41a580ab1c1e01c452f8ce91c9a14e466940718baa1aec928404f869602ac025802b009e0bd44f08b5f07361c1c7028096809f438c94387c480970ef402e862710a9011e1de8f8f0e42459a01ec62700b9007e023803d003e1b549f2866c808f007c36a8669007a0a2c6ad403d808e3474023803d0d261a3c0258d2100ba071c68f84731a4616cc2a485271a2e34a425c801f1a360b6c289816302be34640758d14808f011c025c03d0d1e1a4c02585230b661522023c05d007a1a443478693089603e4023848108ee06046b585b31dda0e92023c05d0d221a4c225803d003e1a3c0238d511ac201442d98d410a9235a4289852705b612e469d81cd1aaa039c0af8d36807b356c692803d02b234fa01ec1631a8a06ec00f8d53009e35dc6bc82db00ba071c6b2803d08ee073c6b684b700fe35ca027c05d0d221a4c241844b1ac9012e00f86d50cd9011e6b08d6308f6347a00fc047003e09bc1368d1c803f012c04f86d5009e0a241c8804b003e0174348868f00e2353418483d10c522b7a038c04f050a0a246ae404f808e19fc321804f03ae349a027c047013e41b4690805d0d221a4c22580d28097011c06c8f170cfe027c09740478d221a4c2258047050e355402e80470cc60a1c2408d58808f027c023906d0daa49441c84047808e0a1c6ab8047050e017423d8d590cc6011e02e86910d26112c03880f9008d007e02e809f0d2219fc33e86930d2a0a9400f801104f63c7c13e82650c2e11b403b401f854a027c027808b0096028482b801f028e46a46894147813e028482b801f083601743318147090646a469a4147a35234ba050c04b00ba198c050852b00ef01dc07cc0d30b723482069c47508fa347a050cd351a6211f4689404b850a34b402591a88117028404582851ab1022e050804f01f20a9402e808b1a4635ac23e8d75050e3562050c04f01f20a9402e92c701165134152804f01f24b1c13881d68117034c04f80a10116007c8f7809f0daa1a3c34988370a9103e634886931a6603e42258d2e81f3017423f84811a6a0a24689404f854a0174348869301f2051c027844b03ce07e40c48d1e83f3120c23f8d2283cf1a4434982a5028e112c310805d0cfe19f4347826f050a355430b842e809f188402e86910cfe19f43478693009e071c6b084831a4209bc30d842e828f03e40a3804f0cc635ba027c09f20da013a0a3c05d0db61a4436e868f0d26051c6ba844b1ace12041608d27081a01220a3c0f9050e0a240e38d1d00ba027c33f8977025f41b432140f980ba1a4434980f908fa11dc23d812f0cc6071c6b340f981f2036469382851ab903e602e86910d2611d423c80f9025f112c6b140f980ba11d431084570122027c36d86910cfe19f436e868f0d261a540e38d1f1a8e09bc2a4815d0b86186c6a58d37036a35042ff818d0e35036614382891a39027e04f867d0c6a036413693fc81b3027c31a86910cfa1a4c6ae93fd00ba09bc68e8483025d027e04f814701f2036433f86d506023b7c3334147851203e204fc0f9051203e404f8311050a079c0018d5d03ee051c2898d390d26357402c86910daa017433286272196312c2be837a83ef18a402e41e7813e03e4142868f07a2000c6ae85fd1abd075e13e82870d221a4c1498d1d0cc6356402e8481025f112c6aa40f981f201740978d27038e359c23b8d6f257235da0e3c6910d26112a097c05d0d221a4c0e3844b025d071e348868f0d2610ba097c05d0cfe347c23e812f1ac106262428d62825f4a9432140f98cc60174143867f0c864a9468e8d5908f6355a04fc26f04da09c402e8d1d1aba120c242847d1aaa356482d8d5680bb0174387809e81ef1384982409f80ba085c1a04079845a076407b406fa0da190c2ea850880bb01e45c38079013e03e43268a1d00f2071c02e806f0316027c326884d00562c84608831517a101be03c806f038e03e4514809f0316210c0158e6f06ea31b402e81f71096207c2a190c71901017603c809f00ba22a207fce0f076625fc79f405d838e1a6402e818b1082413c061c3810fe20ecc374405d838e01e4037809f0186009407c818b1086098401588a314d22ad455689c706ea193455483df156214e4004805c81f301e404f864d0eba252c0e383df26de317c2c18c1081ef0eec12a40798bb600ac03c834b01ee010c07c8a0681ef010c0e380790316210c3d08261005636849f98221025d01e603c802b0bb603dc24b81c71b42366a03cc1c70056010c7c980430b9e062431d865118221c2417480ff062205ac03c418980ae176c07b82a514ca0a940c487c50ca22a8c6318f3118b5071e3728da11455048602c88ed19a90166040805900ea048405c80590056062c421884b0f42207c0248221033a1bec7d681d6829f090c9f940b98102016405c807502431ec409086fb0dde075496a87dd1d3502e605c80750df61bbc3d883d907ae062c425881f10861e8402c802b0fb6131c25f85a7028608840ce40b980b201d43d883d90df61bbc1eb818b1096207c84e947909860334021833d0b4e131c1898e9a81070c245c24059817201d4041805907ae1bcc03a922d00ae00dc01583af1a9e) (ReplayFast.packedGroup 6 0x14e40308841209e023c5e08ba914f245b2047c08f0126018442080a1a09e22d2049cc0d058e1992047c08b0a7226b41d7857900561b1c4218841209e023c94481d9217a2d8c1828c0c811f001c53c408b800e00ac045804b1c01022e02c808b189e29e4878408b80b2022c57b820716c5022e045805914f201844218841109a1e843da87ab0f9237447148045011e2f0457e8b70811f016434f80a521e23032045c059075e29e40308843108221343d087b5209e1f246e883eb04420bd4164829923da2dc445a8c0c80c3432ca47404f832e0342003d36f00920884094800704a6013a003c04f00ba001c9b780490442020409480610092088409490cb10861e847678bb71726133466140619c722f02003c01f222a007c38583a7009e04a4040805d0aea1b841bc8007007a08840308699011629047d38a328117007c38583a70dc2001c1108575009e04a46e18e39173d01865318cd700c232d2027c389025215a41c4812900ba0e9c0b58b5f21d2210c42587fd103e013c0588b3523e20764828404f803e0e9c3848d81007a04a42ba8b35226e2d0a01ec03d042e022c0278092810b25e402e4071a3e20172027c3e7007a23b4042804f06960ef41ee839921a2151c8359000809f00f477b804f007a23b404283991f56151429f805d1766035c5cd404f809e151401e404f807a085c038804f007a33140478cf30a7e01747878cdc811f151c01e4071810a23b401e404f809e02dc01e404f9dee00f60278071007a021405c81ed1d1609ca01ec071009e1b8c0518f93014245dc01e80710146022c047804f0dc63e4c5d88bff0642310c1de88b90532363c1ce40a984421572051c01f011e01c42ed804f013608bc139408f80e2062c420904f0116023c0518a9d23562a32051c0710316013c3718f930c9e028642187a10116310c0158bff169e027e8b5831b018d023e0478da113f62ffa047cda100e2062c420904f2356024c045d36f009d01c6652809f0395013e038808b009e028c03887508117151c027407f887a0172038c0d300b2022c0548071031602140618535011e01fc0c580a11085030e0478a510c9a28ba038c2610152034c0388a1307c602ca045c04f00ae022a054c04f005602a406140d38a86013a063c84d0f92210c3da9183232646f2061c057169d02de10b8bb08147015c67d40a186ea2fba047c057009f0174027802b014623b40478af3010a028405889dd016e2cfc49b8537168d02de027802b014623b40478af3010a02c40508f0f0a7e2d1a051c0a1009e085c0518a5119e63bdc5d888ed10a20212051c04f1dee028c3d087c30f3e413c02788ed010a028445a808501422ebc4f8838d16d9028e02788ed0146178431f839928ee407a050c04f0a8a01c40598071011e2de40388a1300562c5c085804f1bae14fc61f408f9dee013e038804f188a023c049c0b71885023e038802b162e010c04293f304421d2c5e5404f811e33dc0ff8a4f005602c402e8093010a010c679808b0c52062c9e1808910860ecc3d087b5009d024e0478cf703fe1b24015808f0162293c29a8088811f023c600808f0126022c0c5884b103e431c5014093811e010c0428a951405023e015808f13ba2d4c0ef809303f6022a049c02b0086021411681e104c22bca047c08f044245ac3d3881f0126431c52a4093a2d61ea4426818b0116010c3a58084811f0124047875119f5023e52a808f00860212047c1df12a6258c670810b0a723322045c071009602ac5d84071811e022c0128070811700ac05880710142022c040808504c2022410e9162811f023c03880a10116062c425881f010202144c686ea811f4fd404980a10116020404280710056023c0618acf0dd63cfc1d981d9252d030e03880a10116062c425881f10861ed4040808504c2193c5ff8a510636377c8b185a9030e0aac1d1408f811e29ba049c0c300e202840458081010a1a641308539043a024a061d3f5005601c4050808b169e193c537818b1082413c04080850d32030a050cef700e1022e045807119ea022c038802b16a62954600808506160e9c1c087f111ae0ecc0ec80a1199214e467080a705320f4a050c10b0329022e85793f519f501fe7268cc480e3022c03f807101562ec4050816b007b00f467c40a1810202143cb9177018e088442193830f6a0a6405040c795aa0204042879722ee210c15587b50143506c5ff4071811601c467d80710ea1022e0458071013f36841fc408b80fe01241108da11c7229fa03fc02b00e22d4c05593f5169d01c602e802b0a8a0e5c29f8071168e2cfc10b8f49169e2d44476843d0b0e0212038c21700e201fc29f8cdd1762031c528407f8a8a085c66240718a8a01c4327848f158d01c647680850a7e0e5c02e843d00e236cc1c5831916d901c652485871e92294a025c34b01560124110804b005638e458c404b808e012484e804b0c4204c437b86812615012e0238059069601242a18221005602ac3cb89a8808f00ac02388432091011e023834b01562d8c531804b0bea1a7c3d087b514f23034332804f83324a22025c34b0156011c0388a630096013c310804900fe007c1a588b905320adc15e8a79181a32c4821928d0f6a3694682407f808e01c410f407780562d8a038c04b0c42011c02780590a7249448368614809f4274310834b0156))) (q (q (ReplayFast.packedGroup 6 0x1afc01f8033005e13d46358b8903d60174228816102b60f540bf858b00924a8413592311c8500ce0038029003200cc27981ef03fa156c06684672542295c6cc402983820066015803f00a200a400c824b0091014e7308b6280a314e4036800702921afc130803f0092114c1c1802d0022014c03d805d00a201d428f875704d603f203ac007007e4a8423592311df60812028c05d04b201444bc406d8a72016201fc00700ea220c0fa80b1011214e4006806d0316210c3fe87b50f4209840f98059007e193405183ff2852309c03c8cae81471e842f1819c807f07d403a81d90a7207cc02c803e80eb076403a4091a00a0172036c1f303ea14e402c81d9008201b4327807515ba033c54f407584c24862036c05904c2486401fcc47019e3412018c03f006231345e783b8807f0ee403a803d1a0600fc687806d19d6302c0188c4d01222efc0578e5501d205a442e81f31cb6207c66a82ff196502460188c4d007e01b403a803d1a1e33ac0a38c0b012233540df856d14c102460188c4d0702302c0a3810714c207cc46b407580da33ac0a38c0b006231340488a61077214c40998cd480db0174605814700da14e401e8147181600c46268cd5020e4dbc530406d8122298429c8cd5030206b2018c147007e0f9c6878c0b024a0c6c0188ceb0d46213c37482f510b2217c3d087b5062a45ac8de8a6104420a64153827915c100c6605803f014600f41f38d0f0a7a00c4530823914b900c601f853d18160c6c1f381251a1e05ac0188ae107be0f4409e88590f421ed48b582ab237900fe03a803f1d160ee201fc03f01f231340158b6118160c6c1dc806d07660ed43d886b9177d01b607c823900562d8462683ed00da3fe203ac07514c2024401e8cd5007e340c0c38cb280eb1bec03a8cd501f200fc6818cb300562d84626818503be042c1dc936302fa045c2c6812b808215ec04a403f807e29842a18037025600f201fc5430dc600fa095cc0b00562d840838cd481f30ee418583a713723a6c37b81b111ae4fac09580d52741028e1f38d0f181604940518ceb0d460244530802b16c20c5442f86e88147137468783e7181604940a383e7012201b4a4a896302d24dc411c40918772028c0488c4d075e035c37d8d0f00c600c2051c0a31a1e1bec06b83af0771028e6758c0b0d460244626802b16c20eec18d86e910b2217c3da87c9073e0fb40ec8158812315cc07c406d94c2042c66a806d0a86340a036ca6103be01b44ba87a680db2984036810b19aa040479981df181645ac4a982211a1e024441185a88123302c3e4876b07da0fc41d983b505ea2efc04882d10db24d72048c571012238240d2406d94c2042c66a81df007a302c0b7916b044214e467593af09c620549a487c90f7602441f8893524e100fe68785a500da01d403180ea8063302c0b58dad1a0626e429c8cd5196605c40ec888316c206140c786bf00620fac17a81890ae613c43f080d71dce050c11080a31a0e36248b28169053200fc12441439c5e0a740a14189807a061e7de805c80631f0c3e087b5209e47b414c88b9006105c6659853919aa302c0b58dad1a06499c3e187c7101e207c0b8803d09c2153424e85aa82e31ed40c2818f137215cc3f08ee70aaa220c5b0831b0f464efc8f6416b977e302c0158dad030a2d8485e93792016216442f822105621ed4570818f1bb9058e289874c81f30ea407c415f831e035a0accc0b0f4245c42b9810102d20ad41dc414780562d8209dcc230c9a194409d8c40828b07b47c9413b9b422a6a00fc01f048104e600f81a8825f007c82a4123803e15fa07cc01f24ed03d600f892081df007c1ca40eb803e108a06cc01f0a41035e00f936c81a7007c43e40d1803e2c8a061c01f251902e600f92fc816f007c58240a5803e03d2051c01f20dd025600f86e08127007c346408f803e37da043c30d0a59017e27584710b2a131402f4069800e3684003863b004608549fa800780d2018400380870117007c055822f0135021e1b68059040e4282034c08700c1018e00f822e800f007c0038061013602ac117826280c3001c045806100c614e46204063800e01845be869f00ba024c623802b0d92210484b88490fbe210c407804b0116048c031803d0b0a2f342188ae9189e01a46258627207a30a2034c5d50d6a0252031c4e3207e4354245925118950186045854300c62dc402e808b00c2018c05180a50d9601a404740a58c42189c62c8bbc80d3022c2bc8007005601840318af701462a0c0a28069063623d43658db71baa213408087c90a2204ec4c28dd305620fac6fe83b303b2124420782190355028e29c8ded0d923a2c047c84b103e2edc86389f480c7001c02e804b0d3e061404780a3076a1b24a3683551c1a210c420884d00c606ec3da87ab0f92502c9e083eb01de0b5c107829b0f1e1e443c687530ec205c409c845d100d028e0478007009601840458e8b1521023e049869f000e012c030808b00ba0a9429c81230d92210c42487b50fbe14cc0348145016a10c44c2808f17f602246048627207a2f9a047c3b51c1a3ea4a0540618056023c0518b630d3e018471c85051086210442680450f6a1eac3e480a51819028e103808e8127150c045408f8056023c5e08a8315ee31f45b8408f800e00ac047804b13ea2bdc5e08b710a6a432a047c0070116) (ReplayFast.packedGroup 6 0x4c1f2803f002600249fa8025139900fe034818b1086203c009800b001200949fa8a91275e0cea012c06906fe0c442a580150102002c29c85991fe60acc75d4019802622c200ac5430015004e034936f043a2f3c6d0818b10861e840058539010200ac004819d002645ac5a480ff00ed004e6d0800b0a7202040048bfb01fe3032005c0251b42006401f80070096017402982210026062c4208261004a0164004920b002a10e400586991969005601286c3057600542a4400b801210e40058be6802b016c01e400b801604340828025054a002421a843909fe257c9e3820d0029014e0c588430ffa1e840058009066645ac33c850108722f9a025c03f00c6009201fc0190096001c0058e4d04c2002402c802b004a014c01f8a0480970064005800900c2012c0c58071142a011c502407184c20f8c005404b8096002c0048df480c3002c02c8009150d00660128da100b2002466b806100322a143754019804a0e9c5e78d8b00324142012c0690316210c3d08071004a002c36185cf263e053c03a8221046e0ccc18b80d30a9101d69f9802480e3015c012c349000e0094005805900f201d49b7807080f3002457140758316011c036407180122a82036c00913f1011e42187a1013d0096005802b001216f4009810b052d004e6ec800b80ea0024060806d2196002403a802b00162c64425881f000e1c24015800906ce00940ec8b3500e202c2005c2a50056002403a800b00b20f9c0238af7166a01740c588430ffa0984005802b001201d43c4806d00263ebc29e8b48802700240158b1913c2234434c80b113de004c32b93511bfa0efc09b40759b42002c02482370c7600e2036c05900124e3403b400ba6de00ac02c800900163e4c585400b805601640c2800900da002c03b406d805601640048e6b1f262c6202fd0b9016d016e1d780d70ae63b9c3f080518aaa050a027c687237d013635c8130807f45dc42187b5001200ac4f09163044203ca01cc91902f2423495a402f8316210484b90d4803b1a1ca2081e880131934028803f007200bc02783af0af214e402681bf03ee248c4938c2f178e308c61591770b92210c4208825212e0da46138e0f003a0f241e3829f00b6017c08e84310bca002401590d503222c4c27284e7045208940cf405b984e248c01e81730011013e05580490442062c421884b103e203c01c802f0a72014401f805b0a6200f4015806d160627fc5f0881d0aea013c859406d807a02ac0c58843101e00e429c8075165e4ebc4ec405b809208841308c2f178e458c58983ab1341014601f8039005e00ac0408b131d1601d45e3403f80a200fc01c805b005d014601f8051007200bc04d80891d1607ec4ff403f80a200fc5f64051807e07dc01c853909fa014418d8075030a01b44b68c9f009a1a741048cb921ca21042e4862b008a1c6411284e501da064c3a2811080eb02ac0248c83031501b60178e8b0071014601f8051005600e40178b3b00b70d7474580aa80a300fc01c802f0136062c425881f00562cec05890c71d16276201fc1f7007214e48bb8841209e00fc028802b0e862cba028d1770636031c8b1403f8072150c01f808903ee00e429c8be122ee212c40f90c713fe01345f4801d1c1e0f041df809b0696241c421815122060144218924d1b22080c0044051811207dc01c802f22ee212c40f90c713fe24340f480b4807300bc01c808a807f00ac58140398056014401f80590c9a00e403a8b3a8073062c4218039007e0884130882500b6193403687b500ea2c0c19380e10bc901d6130818b1086088403f924c80db00bc589837500c6283a02dc18b108600fc11080390f42193402d8b1322d62f1a02dc03f0442062c421864d00b21e8402d8b3b22d62fb202dc03f00a2016c01f82210c9a062c42687c910861e840ce806d16060e344ec406d8316210c3d0826122d6060a02dc69904c2062c42182210c9a212c40f880f0ffa1e8401783af033a016c8b58333249a20744838317063e0c742208437020206843b08e111cb2076401e8573022a06d468382bf1e69016e7358b0280a300fc110864d0316210c3d08b2d22d62f7a01fc0390316210c3fe805900ba00fc01e90050166193464a8e6b17bd00fe361802f00920ebc07a920b06120b4416480990a920a743f5403980ba062c42187fd0f422094130802b007e088402885e5116600e2028c0df22d60f8201cd24d1e4d00be015864f0f0200bc094818b10861e8401c89e8807f4dbc0244039a2d64dbc10e40338aca00f2017c02f0066427402840338c9e142c1318039031600cc01f825a80a3193c01c818b109a1f2413080330f6a209401580590df6036435c83d702460134275935d28f202e41d984710c8a171c2ec811d086219342f28a97151629ac52683ea807f1e842ed831b22d6031c10f40398bb6001a019c5db1086062c003402f8056193405580490442062c42187a10c9e22ac3c140299082425c8278843101e370401482e7211500a6271851921aa07c481f40198a7a01b400380190706097c8e882ed02c2187200cc03f0032305c014806d2336001c015853904c2012411881c502920e0c1a58723036e09ac7a08f031c3a3df402d844b00724682014c06d003200fc60b919b04ae001a00cc00702ce006401f802904760122014c1fd000e0e0401485390292)) (q (ReplayFast.packedGroup 6 0x16e23e805c80af11fc02e404d88ea0172021c48300b900fe22f805c807b159c01e4037892a00f201ac175007900be2c5803c805b163c01e40238ae600f2010c56f0079007e278803c802f048466b4011802200fc000801700b6193400380570b9e18ec05880670016077c2e78077005e007c4a981e100e2017c016400b804600047c9800a803f00f4046801f0023013c008864f27ea001a00fc02f007e007c01f80210532221c3234021805e0eec1d087bb10be008437440238146001a010c6710a9e007e40a88130f7621743af4001809a18fc0008023010d000602680010c763a2c003801f0c9a01b200fc0010df6061404c803d009a18ec003802b00861ae4326801900b61ec49b180c507660a648f687b70ffe024200dc21100b1003e32680528003018400083d70d7200ac3ba936328f20ec4047855701d5000608186fb00c201ac04a804101064314044936300021a1c250400180c202249b1800f08b61bec03580950002020c84e804d003e01043d8882900ba0f5c1b280d5097e457401b8663053e18ec1528cd11e721904052809301ba0d5c01a812d201e2dac3df860d05b614ea007c6fb00d6025400082bd01121ec484e806101064d8c026801f006e198c00786430856024c1ab8362801f1bec035809500020184041801f008202249b188290d0e1904308801b029a013400f8dfe8003018437d806b012a020c84e804d003e010404493630f6220a42a5805d07ae0d9406a84bf22ba00dc331863b0206191416586470c961a1c1358f510042025c2888001001e152204bc68705020a84068408381124d8c84e8e9b01760ae4261864680d71b7c026801f0df601ac04193c51bfd003e0078a3514bd003e225805d0da204b40078b6b07fa1e4a041c06b00c20f5c04493630f62075484e801f068a020a035c01f0df6321c03540898d720182035c53902550136030909d0099010e31f804280c323b4021c043010e013c1848e9b00c2007c7ee81090fba0f6c414840e80c3010c003801f00c21934025406186123a6c263804f0086001c00f86fb0c9a00640298069076a01ac0ef8099012d00de3ee91c0803f151c02b800700c2013c1ae80bd0116172437d801f005646640448037007a016c02c8053008e01a42718019063240d40b783b5264501868cc8089006e00f42a38057000e00ac02d8059024601842718069044e03ac2a386b50116512412840898a8e026a03ac053012e1864023404f979e0c2c384866d00ea013c1c98709186a0e9c187936f00de3b9404a937f03ba15ec2a489d71dd101d638483a7061e4dbc61a8ee51b320be41b2404f8e120e9c1878c351dca0c2c0f591c70e120e9c0378ee5186a0c3c0f5830b10664fe48f4804e80df017418587090a6202a429c857519ea16641bf80db06ce02741d981d9011601bc4199013098e022422f821b00e902a699d83a70e1220e46cc80950b7e06c478d40a78c9a0092051c64d00b5027e0bb803c80fb01f4012805b00a6006402c80692016213c05480a68137015c326800680631a8409e89d510b1001e00380308133001c0af4097800e078a046c00703a1022e00383d08113001c0464087800e0ee2040c007031d01f6003928e80f3001c9234077800e236a03ac00719cd01c60038b4a80db001c6494069800e2e5a030c0071585016e0038b3880b3001c64e4053800e30b2025c007195901260038966808f001c51b403f800e2c72017c007161d00b60038afa804b001c65d401d800e336a00cc00717d5005e0038b66802b001c50c4013800e299a008c00714e9002e00389e48013189402e4007803a012400a8017000e005c11080110c6a01740c588430f42002400e802b005a062c42187a10012002c00c83330cf2004c6808539005e3392009c18b1096207c009800b0012431c6258539005e04ea00cc009004a0302008c18b10861e843b2801704c2004c0048221004a007401580110202122419c83830426278458c8a73012e3fa41568dce8023005c01580250022002c07d818b004a048c00c40178c76486c01288b1001601a42f482210316210c3d0804706660c5c31d8261070613a41ef90f5003a009476b8ebd007e4b7c18f833900ba111c1a582370892004c27e8a3f161a05040878f4100963e7c1028d87182e005c03e8d9e809706341fd883a808f002c01f801d004a3b5c034818b1096207c31d844704c20d2c27e802b01624c7c58680e5008e0e0c0a092df1e82044c3a2874f107616a2023c26107063c0a01fc00b0c76111c11b931f02310096005801d009208f411d8233007e00540058069004a1ae429c830903663a6a012c00b003a012411e823b0466009401fc34f089e074a012c015001601a40c58009003a012411e803d1096207c42187a100ba14e4110802b033a3d140128cb4805b27848b58a04805313ac01e401d803a010c0058069003a15e401480370dfa04bc0914029801600747458029001601a400e86b90f6203ac84e83d726c621ac1ec84eb28f22eb405a8f39130a08647f08e9a805314e4005401d801601a40c5802900320d8400e8307017e02d200cc00900260064036821f008e2a82014c14500150096034818b00ba00240148c98803300240604013a6de009401e93f5005601a41888019002a004c040800b009200440168f2d197a03ec2648086804b) (q (ReplayFast.packedGroup 6 0x2a045dc8803001e0024263805c8027193464b400d8006001c03f8011005e006401c800503ca00241484005800a4212003c00300720004017802100321b8c0038ba9177a00fc84c93d11016217402f916c800f000c01c8001005e0084015800716be2d2401f8f4722e64f42003c00100220192001c02f003e0064000800d00a60044013800300ca1e22001c05300560ef40018013098e003c53640038022019402940018002000c030805b024d000e00c8003178219345cc4003802e010401d801f1bae042c18c802d007e1a9c289803900220184341806b137a298c00e80030046018c0038031007a00cc0cd8035006e01445d681ae8007144c07190132132431402b8002803b0014289801c808300aca2a8b62805b000401c802b178634345b28019005e33640f284df00fe140440287a91da200b4573403b8076015402d8060807700e40158043000200ec02480410632172400c805300fe175a021c0010085019618c83bd20164de414785ac80c741b495b803280bf017c03f801a800f18b40034061a1a2001a00dc01b14f1017e00d846480b71ac400340598036312202ac01b0275014e00d80b280a3006c1ee404f8036311a026c01b1635012e00d8b188093006c58f40478036312a022c01b16f5010e00d8b808083006c627403b80363142013c007042e2e7c3268b8a802b0e6400340138b622cf2002c701000d000e0038ef7000e3eac003801b002a055c79e81611f3a06ec0138283203a3fd40098ff1008200ec00185470a7e01142379019202212d42ff8049000900560038013008200ec013853f0a8a00ac14a86cd0c6e18f423780850272517478f4013800e00ec013853f0a8a09ec13e8e19203a004c021900921ea107400a8f1e8083006c25680c901963fc43bd803b00060b5c032804102f6059439282e31e7a055c0a98e1925863c02020c1c3037a3cf40aa8f9c800b00ec00182d7039204fc0028e31039e055c70c403b800e009c29f82691c3209ac80e80130086402478e901a804f001c31f8fab1dee01040ab815d02c23cf47808f9d0376039c013803b04de3fc2013c007003601040ab8f3d02ba3c047dc8ef70c7e00042a3853f0006011480c80472022105c0138fff009302b480d4047800e3eac95c901a8083001c31f804105250116003853f20da40442a2901d00b6013403d9275201100ee0038fb9008a407429f85452082047c7f3901104160b54026816d201240647ca927d05e63ae401d8ffe8083001c70c853f0a8a3bd480e80130086047c8049405089500e67d5800680634a9c0034017834e005a017c53f000d00b6387800680530c64354807f0b922502012cef7000d008635086a303c9007e2a38006803b001c7d583912029006e078800680331514003401380b6004c80a4015800e1abc31788768027017c80840118c7e001a007c1a3000d002e10b800780163684003400b800e18ec2e98038800f003c00080070016193401283bb0031002e043802b0022006c00a8001001e001c00585390c9a016401280190096004c81c895302d2076472d4015810e00540058029016a50248f083611ee1006e3838015001648d404340158056001c00880150027000400380a7001e001c00d8076801f001c009800e8037002c29c831510be19343a18058802b193400c4013a7ea002c03780868017002c9c6808680170074009818500160a940008015003e4fcc003864d00da00941dd802b002202241ba801b0c461f0c112914b2305007e00a801300160004110823d000e1934036802500e2006e1dd8185009e0c6c199807522ca1e7c0108299018622e43b680410036022a00ac04f0029004e027909d0026005600a8052802700bc005800100264fcc003864d00da00940348047004604bc0168059026a0c6c0244013805e02040008221003e011c009864d00ce001c00885cf25cd007e00580010046018c00f8031004a01a4025805907761d0c954885903b20c14024c8830021007e00f80318c9a018200fc01f04420a940008049004a01a41dd803101161a8402880110636454c3d1916518d21b9c0dc82d50ca604da028c6bf003e0c9412280ef0236027c0a540318baa22e45e2829922ca0042017c02b006100b600f8055005e00b40284055804600cc01e8037006a0142018c34b0002013c00580111b42001c3268025008e058c03e400b809e002c00ec019002b19346d080068017000400a8025003a19340338007002218ec02a921b24f2020400984310442002c95a850705320afc0808df31b5d005601884e1002a00041a583dd1c961a941e2832110b2216c3da87870f5e506c2e38353053222e4324808b06a217242fc8605000e18ec816403180da01e43268067000e004431d807324f2022c11090b10279005600a80110062019e3268007048e4fca018c05300d2182c4418046802b0c6c00a80070c9a014c1dd808301164944245807f1b75005608380310776076c00a403189c218ec03980310115018611e800680b7018402d80671c3101860308e1c811301b4085804680ef1934023400b800201dc2bc8023030a1b5c00c806d00a600941dd802b00160c6c0ed8007010e0c241cd808b01071a842e480f680ef19340ed800680e300ac008406b80fe270a030c06120390176243805c80cf11e402e406188f6017202fc48500b9) (ReplayFast.packedGroup 2 0x15004a002c0018039000200bc010801f000e0154004800500b2013c0148044800b1b8c002807f008e00fc9e8880b10ba006c8b6400980560134025803f00fe4262002c0110009001e001800700fe0004017801f00720034009908310021fec32787df0142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31632 : (runProg 6 (evenMask 217) (s31632,get4 s31632 0) p31632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h47 h54 h64 h76 h84 h93 h100 h102 h108 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R (R Z7738 u28 28) u47 47),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),(R Z4969 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1646,(R Z5564 u93 93),Z1646,Z1646⟩,⟨Z2625,Z6830,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4080 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1011 84),Z5215,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1831,(R Z5692 u100 100),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4372 u93 93),Z440,Z440⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5328 u93 93) u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5838,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7132 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4583,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u76 Z1426 76),Z5442,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3498,(R Z7401 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R (R (R Z7767 u28 28) u47 47) u119 119),(R u65 Z25 65)⟩,⟨Z864,(R Z4995 u100 100),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5598 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6848,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u102 102),(R Z4199 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u117 Z1062 117),Z5241,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u54 Z1930 54),(R Z5725 u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3029 57),(R Z6961 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4422 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R (R Z5352 u100 100) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),Z6002,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z687,Z4650,Z687,Z687⟩,⟨(R (R Z1471 u30 30) u61 61),Z5471,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2452,(R Z6745 u47 47),Z2452,Z2452⟩,⟨Z3564,Z7454,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z5015,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1732,Z5619,Z1732,Z1732⟩,⟨(R u117 Z2764 117),Z6867,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R Z5263 u102 102),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3069,(R Z7006 u47 47),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z522 76),(R Z4478 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1336,Z5375,Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z6318,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3388,(R Z7255 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4703,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,Z5498,Z1563,Z1563⟩,⟨(R u108 Z2497 108),(R Z6776 u47 47),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3614,(R Z7568 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z5045,Z958,Z958⟩,⟨Z1787,(R (R Z5661 u100 100) u102 102),Z1787,Z1787⟩,⟨(R u120 Z2922 120),Z6890,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4319,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z5301,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7061,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4530 u102 102),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1376,Z5406,Z1376,Z1376⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨Z3446,Z7320,Z3446,Z3446⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4946,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1603 u93 93),(R (R Z5533 u93 93) u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u54 Z2573 54),Z6801,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3658,Z7625,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7743 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4977 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,(R Z5572 u93 93),Z1654,Z1654⟩,⟨Z2637,Z6834,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4087,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5223 u93 93) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1842 u44 44),(R Z5701 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z458,(R (R Z4378 u93 93) u102 102),Z458,Z458⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5333 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5852,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7147,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z654,Z4592,Z654,Z654⟩,⟨(R u84 Z1431 84),(R Z5453 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2437,Z6726,Z2437,Z2437⟩,⟨Z3506,(R Z7413 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,Z7774,(R u65 Z29 65)⟩,⟨Z884,(R Z5001 u100 100),Z884,Z884⟩,⟨(R u65 Z1701 65),(R Z5602 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,(R Z6853 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z309 7),(R Z4210 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R u54 Z1940 54),(R Z5732 u102 102),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4429,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),(R Z5357 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R Z6026 u119 119),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3353,Z7208,Z3353,Z3353⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨(R u126 Z1542 126),Z5475,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6751,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3570,Z7466,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,Z5021,Z909,Z909⟩,⟨Z1758,Z5633,Z1758,Z1758⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6873 u119 119),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),Z5270,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2032,Z5766,Z2032,Z2032⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7024 u47 47),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4492 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1340,Z5384,Z1340,Z1340⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6410 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4926 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1569,(R Z5511 u93 93),Z1569,Z1569⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7589 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),(R Z5196 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1813 u100 100),(R Z5666 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R (R Z2926 u118 118) u119 119) 120),Z6894,(R u120 (R (R Z2926 u118 118) u119 119) 120),(R u120 (R (R Z2926 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5313 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z5802,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7075,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4546 u102 102),Z599,Z599⟩,⟨Z1385,(R (R Z5420 u93 93) u102 102),Z1385,Z1385⟩,⟨(R Z2345 u125 125),(R Z6626 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,Z7337,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z785 76),(R Z4952 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1614,(R (R Z5537 u93 93) u102 102),Z1614,Z1614⟩,⟨Z2596,Z6809,Z2596,Z2596⟩,⟨Z3668,(R Z7650 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7749 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4981,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R (R Z5587 u100 100) u102 102),Z1658,Z1658⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z247,Z4097,Z247,Z247⟩,⟨(R u84 Z1019 84),(R Z5229 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1897 u53 53),(R Z5712 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6930,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4387 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5339 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2187,Z5868,Z2187,Z2187⟩,⟨Z3319,(R Z7155 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4615,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5457 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,⟨Z3522,(R Z7424 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7802 u119 119),(R u65 Z33 65)⟩,⟨(R Z890 u20 20),(R Z5005 u102 102),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1712,Z5608,Z1712,Z1712⟩,⟨(R u84 Z2696 84),Z6857,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4232,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u54 Z1089 54),(R Z5253 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1984 7),(R Z5738 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z6992 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,Z4443,Z486,Z486⟩,⟨Z1288,(R Z5365 u102 102),Z1288,Z1288⟩,⟨Z2233,Z6074,Z2233,Z2233⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨Z702,Z4674,Z702,Z702⟩,⟨(R Z1547 u93 93),Z5482,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2482,Z6759,Z2482,Z2482⟩,⟨Z3579,Z7481,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z5030,Z935,Z935⟩,⟨(R Z1762 u100 100),Z5646,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6882 u47 47) u119 119),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4289,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),Z5279,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5773,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u108 Z3117 108),(R Z7030 u119 119),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4510 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1361,Z5392,Z1361,Z1361⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6502,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3424,Z7276,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4937,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1586,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z6787,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R (R Z7594 u28 28) u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,⟨(R u84 Z1003 84),Z5201,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1817,(R Z5675 u100 100),Z1817,Z1817⟩,⟨(R u57 Z2940 57),Z6899,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4343,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5317,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7097 u28 28),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z620,Z4555,Z620,Z620⟩,⟨Z1390,(R Z5425 u93 93),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z6650 u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R Z7343 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z795 76),Z4958,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5544 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6813,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,(R Z7692 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4989,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R Z5592 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2662 u119 119),(R Z6843 u28 28),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5719 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3019 57),Z6938,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4403 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),Z5346,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5970,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3325,(R Z7166 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z680,Z4631,Z680,Z680⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5463 u102 102),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2448,Z6739,Z2448,Z2448⟩,⟨Z3547,(R Z7445 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,Z7835,(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5011 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,Z5612,Z1723,Z1723⟩,⟨(R u120 Z2703 120),(R Z6862 u119 119),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,(R Z5259 u102 102),Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z5746 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),(R Z6996 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4463,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5371 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6194 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,Z5489,Z1556,Z1556⟩,⟨Z2488,(R Z6769 u28 28),Z2488,Z2488⟩,⟨Z3595,(R Z7526 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨Z1767,(R (R Z5655 u100 100) u102 102),Z1767,Z1767⟩,⟨(R (R Z2848 u53 53) u56 56),Z6886,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4307,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5291,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2076 120),Z5782,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3203 126),(R Z7050 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4518 u102 102),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1369,Z5398,Z1369,Z1369⟩,⟨Z2325,(R Z6550 u28 28),Z2325,Z2325⟩,⟨Z3430,Z7298,Z3430,Z3430⟩⟩,⟨⟨Z758,(R Z4941 u102 102),Z758,Z758⟩,⟨Z1598,(R (R Z5527 u93 93) u100 100),Z1598,Z1598⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6792 u119 119),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3649,Z7607,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4071,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1007 84),Z5209,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1824,(R Z5685 u100 100),Z1824,Z1824⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4351,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z5322,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z7111,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z638,Z4566,Z638,Z638⟩,⟨(R u84 Z1422 84),Z5435,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),(R (R Z6706 u47 47) u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,(R Z7356 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z799,Z4965,Z799,Z799⟩,⟨Z1638,(R Z5552 u93 93),Z1638,Z1638⟩,⟨Z2617,Z6821,Z2617,Z2617⟩,⟨Z3696,Z7725,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7739 u28 28),(R u1 Z5 1)⟩,⟨Z804,(R Z4971 u93 93),Z804,Z804⟩,⟨Z1650,(R Z5566 u93 93),Z1650,Z1650⟩,⟨Z2626,Z6831,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1012 84),Z5216,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1834,(R Z5693 u100 100),Z1834,Z1834⟩,⟨(R u121 Z2956 121),(R Z6922 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R (R Z4374 u93 93) u100 100),Z446,Z446⟩,⟨(R u120 Z1217 120),(R (R Z5329 u93 93) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5841,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z7135 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4587,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5443 u100 100) u102 102),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2431,(R Z6721 u28 28),Z2431,Z2431⟩,⟨Z3501,Z7403,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R (R Z7768 u28 28) u119 119),(R u65 Z26 65)⟩,⟨Z869,(R Z4996 u100 100),Z869,Z869⟩,⟨(R u65 Z1695 65),(R Z5599 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6849,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u102 102),(R Z4205 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1070 u93 93),Z5242,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,(R Z5726 u102 102),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6965,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4425 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),(R Z5353 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2220 108),Z6010,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3341,Z7195,Z3341,Z3341⟩⟩,⟨⟨Z692,Z4651,Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),Z5472,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2453,Z6746,Z2453,Z2453⟩,⟨Z3566,Z7461,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5016,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z5626,Z1734,Z1734⟩,⟨(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R Z6868 u119 119),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2766 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4267 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R Z5266 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5761,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7013 u47 47),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z523 76),(R Z4483 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1337,Z5376,Z1337,Z1337⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6322,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4706,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5502,Z1564,Z1564⟩,⟨(R u108 Z2498 108),Z6777,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3615,(R Z7578 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5046,Z969,Z969⟩,⟨Z1788,(R (R Z5662 u100 100) u102 102),Z1788,Z1788⟩,⟨(R u120 Z2923 120),(R Z6891 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z386,(R Z4322 u100 100),Z386,Z386⟩,⟨(R u7 Z1146 7),Z5302,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7072 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4532 u102 102),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1378,Z5407,Z1378,Z1378⟩,⟨Z2339,Z6610,Z2339,Z2339⟩,⟨Z3451,(R Z7322 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4947,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1604,(R (R Z5534 u93 93) u102 102),Z1604,Z1604⟩,⟨(R u54 Z2579 54),Z6804,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3661,(R Z7630 u47 47),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R (R Z7745 u28 28) u47 47),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4978 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,(R Z5575 u93 93),Z1655,Z1655⟩,⟨Z2642,(R Z6836 u47 47),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1016 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1871,(R Z5707 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R (R Z4379 u93 93) u102 102),Z459,Z459⟩,⟨(R u120 Z1223 120),(R Z5334 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2164 108),Z5855,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),(R Z7149 u47 47),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z657,Z4594,Z657,Z657⟩,⟨(R u76 Z1432 76),(R Z5454 u102 102),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2438,Z6731,Z2438,Z2438⟩,⟨Z3517,Z7415,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,Z7777,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R Z5002 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5603 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6854,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4212 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1083 54),(R Z5249 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1946 u46 46),(R Z5733 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3034 57),Z6976,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,Z4431,Z483,Z483⟩,⟨(R u121 Z1276 121),(R Z5362 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2225 108),Z6030,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3355,Z7210,Z3355,Z3355⟩⟩,⟨⟨Z699,Z4667,Z699,Z699⟩,⟨(R u126 Z1544 126),Z5476,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6754 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3572,Z7469,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,Z5023,Z915,Z915⟩,⟨(R (R Z1759 u100 100) u102 102),Z5638,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),(R Z6875 u47 47),(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4275,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),Z5271,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,Z5767,Z2035,Z2035⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7025,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4494 u100 100),Z535,Z535⟩,⟨Z1341,Z5388,Z1341,Z1341⟩,⟨Z2295,Z6418,Z2295,Z2295⟩,⟨Z3417,Z7272,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),Z4927,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1578,(R Z5513 u93 93),Z1578,Z1578⟩,⟨(R u57 Z2522 57),Z6784,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5197 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1814 u100 100),(R Z5670 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),Z6895,(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4331,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),Z5314,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3247,Z7077,Z3247,Z3247⟩⟩,⟨⟨Z602,(R Z4547 u102 102),Z602,Z602⟩,⟨Z1386,(R Z5421 u93 93),Z1386,Z1386⟩,⟨(R Z2346 u125 125),Z6634,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,(R Z7340 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z787,Z4953,Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5540 u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z6810,Z2602,Z2602⟩,⟨Z3670,Z7680,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R (R Z7751 u28 28) u47 47),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4983,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5588 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z268 u8 8),Z4099,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1020 84),(R Z5234 u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u117 Z1909 117),(R Z5715 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6931 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4391 u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5341 u102 102),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3321,Z7156,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4618,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5458 u102 102),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2443,Z6735,Z2443,Z2443⟩,⟨Z3531,Z7437,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,Z7810,(R u65 Z34 65)⟩,⟨(R u84 Z891 84),(R Z5006 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1713,Z5609,Z1713,Z1713⟩,⟨(R u120 Z2697 120),Z6858,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4235,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1092 54),(R Z5256 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1987 7),(R Z5741 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z6993 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5366 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨Z703,Z4675,Z703,Z703⟩,⟨Z1553,Z5483,Z1553,Z1553⟩,⟨(R u108 Z2485 108),(R Z6761 u47 47),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5031,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1763 u102 102),Z5652,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2842,(R Z6883 u119 119),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),Z4291,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z5280,Z1129,Z1129⟩,⟨(R (R Z2054 u8 8) u56 56),Z5774,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3119,(R (R Z7035 u47 47) u119 119),Z3119,Z3119⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4514 u102 102),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1363 u28 28),Z5395,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6522 u47 47),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7285,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4938 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1588,(R (R Z5523 u93 93) u100 100),Z1588,Z1588⟩,⟨(R u121 Z2542 121),Z6788,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7595 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4066 u93 93),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1004 84),Z5202,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R Z5678 u100 100),Z1819,Z1819⟩,⟨(R u57 Z2941 57),(R Z6900 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5319,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z5817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3260 u125 125),Z7100,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z621,Z4559,Z621,Z621⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2384 126),(R Z6662 u47 47),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z7353 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z796 76),Z4959,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1633,(R Z5545 u93 93),Z1633,Z1633⟩,⟨(R Z2612 u118 118),(R Z6815 u47 47),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3690,(R (R Z7694 u28 28) u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7760 u28 28) u47 47),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4990,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),(R Z5593 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2663,(R (R Z6845 u28 28) u47 47),Z2663,Z2663⟩⟩,⟨⟨Z290,Z4116,Z290,Z290⟩,⟨(R Z1046 u53 53),Z5238,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,(R Z5720 u102 102),Z1925,Z1925⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z472,(R Z4415 u93 93),Z472,Z472⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5986,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3326,(R Z7170 u47 47),Z3326,Z3326⟩⟩,⟨⟨Z681,Z4643,Z681,Z681⟩,⟨Z1461,Z5465,Z1461,Z1461⟩,⟨Z2449,Z6740,Z2449,Z2449⟩,⟨Z3548,(R Z7446 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5012,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,Z5615,Z1724,Z1724⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6863,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4255,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5260 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z5752 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R (R Z6998 u28 28) u47 47),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4467,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1319,(R Z5372 u102 102),Z1319,Z1319⟩,⟨(R u108 Z2274 108),Z6202,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4691,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1557,Z5492,Z1557,Z1557⟩,⟨Z2489,Z6771,Z2489,Z2489⟩,⟨Z3596,(R Z7529 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5037,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,(R (R Z5656 u100 100) u102 102),Z1768,Z1768⟩,⟨(R (R Z2849 u53 53) u56 56),Z6887,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4308,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5788,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 Z3205 126),(R Z7058 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4523 u102 102),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1372,Z5401,Z1372,Z1372⟩,⟨Z2330,(R (R Z6558 u28 28) u47 47),Z2330,Z2330⟩,⟨Z3441,Z7299,Z3441,Z3441⟩⟩,⟨⟨Z762,Z4942,Z762,Z762⟩,⟨(R Z1600 u93 93),(R (R Z5530 u93 93) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,Z6795,Z2560,Z2560⟩,⟨Z3651,(R Z7609 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4074 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1008 84),(R Z5210 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z5686 u100 100),Z1825,Z1825⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6912,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4363,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1206 u8 8) u56 56),Z5325,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7123,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4567,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u76 Z1423 76),Z5436,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2396 u102 102),Z6713,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3489,(R Z7357 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z800,(R Z4966 u93 93),Z800,Z800⟩,⟨Z1640,(R Z5553 u93 93),Z1640,Z1640⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,⟨Z3707,(R Z7733 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7741 u28 28),(R u1 Z6 1)⟩,⟨Z808,(R Z4973 u93 93),Z808,Z808⟩,⟨Z1652,(R Z5567 u93 93),Z1652,Z1652⟩,⟨Z2629,Z6832,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z5221,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,(R Z5696 u100 100),Z1837,Z1837⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,(R (R Z4375 u93 93) u100 100),Z450,Z450⟩,⟨(R u84 Z1219 84),(R Z5330 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5842,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),Z7138,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4590,Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5447 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2433,Z6723,Z2433,Z2433⟩,⟨Z3503,Z7404,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7769,(R u65 Z27 65)⟩,⟨Z873,(R Z4997 u100 100),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5600 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z6850,Z2669,Z2669⟩⟩,⟨⟨(R Z298 u102 102),(R Z4206 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1076,Z5246,Z1076,Z1076⟩,⟨(R u54 Z1936 54),(R Z5730 u102 102),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3031 57),Z6966,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4427 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1265 121),(R Z5354 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),(R Z6018 u47 47),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3351,Z7197,Z3351,Z3351⟩⟩,⟨⟨Z693,Z4654,Z693,Z693⟩,⟨(R u126 Z1539 126),Z5473,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2454,(R Z6747 u119 119),Z2454,Z2454⟩,⟨Z3568,Z7463,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨Z1735,Z5630,Z1735,Z1735⟩,⟨(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),Z6869,(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2767 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4270 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R Z5267 u102 102),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7016,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4486 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1338,Z5380,Z1338,Z1338⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6338 u47 47),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3412,(R Z7262 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),Z4707,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨Z2504,Z6779,Z2504,Z2504⟩,⟨Z3616,Z7583,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3931 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5050,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1791,(R Z5664 u100 100),Z1791,Z1791⟩,⟨(R u120 Z2924 120),Z6892,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z387,(R Z4327 u102 102),Z387,Z387⟩,⟨(R u7 Z1148 7),Z5305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5796,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7073,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4535 u102 102),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1379,Z5411,Z1379,Z1379⟩,⟨(R Z2342 u125 125),(R Z6618 u47 47),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,(R Z7333 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z782 u8 8),Z4950,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1605 u93 93),(R (R Z5535 u93 93) u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2584 u58 58),Z6807,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3663,(R Z7645 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7746 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R Z4979 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1656,(R Z5576 u93 93),Z1656,Z1656⟩,⟨Z2647,Z6837,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5227 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R Z5710 u102 102),Z1893,Z1893⟩,⟨(R (R u121 Z2964 121) u125 125),Z6927,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z460,(R (R Z4380 u93 93) u102 102),Z460,Z460⟩,⟨(R u120 Z1224 120),(R Z5335 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2173 108),Z5856,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩,⟨⟨Z663,Z4602,Z663,Z663⟩,⟨Z1433,(R Z5455 u102 102),Z1433,Z1433⟩,⟨Z2439,Z6732,Z2439,Z2439⟩,⟨Z3519,Z7416,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z7780,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z5003 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5606 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2693 120),(R Z6855 u119 119),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1086 54),(R Z5251 u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1977,(R Z5736 u102 102),Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z6979 u47 47),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z484,Z4439,Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5363 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R Z6062 u28 28),Z2226,Z2226⟩,⟨Z3357,(R Z7212 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z700,Z4670,Z700,Z700⟩,⟨(R u126 Z1545 126),Z5480,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6756,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3574,(R Z7471 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5024,Z917,Z917⟩,⟨(R (R Z1760 u100 100) u102 102),Z5641,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6876,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4279,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),Z5275,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u108 Z3105 108),(R Z7026 u119 119),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z545,(R Z4495 u100 100),Z545,Z545⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6422,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3418,Z7273,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z745 71),Z4931,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,(R Z5515 u93 93),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6785,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7591 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z5198,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1815 u100 100),(R Z5671 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R (R Z2928 u118 118) u119 119) 120),Z6896,(R u120 (R (R Z2928 u118 118) u119 119) 120),(R u120 (R (R Z2928 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4334,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z5315 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5806,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3256,Z7088,Z3256,Z3256⟩⟩,⟨⟨Z605,(R Z4549 u102 102),Z605,Z605⟩,⟨Z1388,(R Z5423 u93 93),Z1388,Z1388⟩,⟨(R Z2347 u125 125),(R Z6642 u47 47),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,Z7341,Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z4955 u102 102),Z788,Z788⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5541 u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),Z6811,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3672,(R Z7689 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7752 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4985,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5589 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u119 119),(R Z6841 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z269 u8 8),Z4100,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1021 84),(R Z5235 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u117 Z1911 117),(R Z5716 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4399 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1228 120),Z5342,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3322,(R Z7157 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4623,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R Z5459 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2444,Z6737,Z2444,Z2444⟩,⟨Z3545,Z7439,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7815 u47 47),Z35⟩,⟨(R u84 Z892 84),(R Z5007 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1714,Z5610,Z1714,Z1714⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6860 u47 47),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),(R Z5257 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5742 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R Z6994 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5367 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z6094,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3375,(R Z7224 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z704,Z4686,Z704,Z704⟩,⟨Z1554,Z5487,Z1554,Z1554⟩,⟨(R u108 Z2486 108),Z6762,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3591,Z7517,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5653 u100 100) u102 102),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2843,Z6884,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z364 71),Z4295,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5286,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5777,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u126 Z3200 126),Z7046,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4515 u102 102),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1364 u28 28),Z5396,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6538 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3427,(R Z7290 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4939,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1589,(R (R Z5525 u93 93) u100 100),Z1589,Z1589⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6790 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3645,(R (R Z7596 u28 28) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4067 u93 93),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1005 84),Z5206,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1821,(R Z5679 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z5320,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7102,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z629,Z4560,Z629,Z629⟩,⟨Z1392,(R Z5432 u102 102),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6682,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,(R Z7354 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z797 76),Z4960,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1635,(R Z5549 u93 93),Z1635,Z1635⟩,⟨Z2613,Z6816,Z2613,Z2613⟩,⟨Z3691,Z7707,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7761 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4991 u100 100) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5596 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u119 119),(R Z6846 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z294,Z4191,Z294,Z294⟩,⟨(R u117 Z1053 117),Z5239,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u54 Z1927 54),(R Z5723 u102 102),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z3021 57),Z6941,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R Z4416 u93 93),Z473,Z473⟩,⟨(R u57 Z1244 57),Z5350,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2216 108),(R Z5990 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3333,(R Z7178 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z684,Z4644,Z684,Z684⟩,⟨(R (R Z1469 u30 30) u61 61),Z5466,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2450,Z6741,Z2450,Z2450⟩,⟨Z3550,(R Z7448 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5013,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,Z5616,Z1726,Z1726⟩,⟨(R u84 Z2707 84),Z6864,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,(R Z5261 u102 102),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z5753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z6999 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4470 u100 100) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1320,Z5373,Z1320,Z1320⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6206,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3385,(R Z7252 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4692,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5494,Z1560,Z1560⟩,⟨(R u108 Z2491 108),Z6772,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3610,Z7541,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R u84 Z948 84),Z5041,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1770,(R (R Z5657 u100 100) u102 102),Z1770,Z1770⟩,⟨(R Z2850 u56 56),Z6888,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4311,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z5297,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5790,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7059,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4526 u102 102),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1374,Z5402,Z1374,Z1374⟩,⟨Z2332,(R Z6562 u28 28),Z2332,Z2332⟩,⟨Z3443,Z7300,Z3443,Z3443⟩⟩,⟨⟨Z768,Z4944,Z768,Z768⟩,⟨(R Z1601 u93 93),(R (R Z5531 u93 93) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u54 Z2566 54),Z6797,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3654,Z7613,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4078 u102 102),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1009 84),(R Z5211 u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1828,(R Z5687 u100 100),Z1828,Z1828⟩,⟨(R u121 Z2949 121),Z6917,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4367,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),Z5326,(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2136,Z5827,Z2136,Z2136⟩,⟨(R u126 Z3293 126),(R Z7129 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z647,Z4570,Z647,Z647⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨Z2428,Z6715,Z2428,Z2428⟩,⟨Z3491,(R Z7360 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4967 u93 93) u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1642,(R Z5554 u93 93),Z1642,Z1642⟩,⟨Z2620,Z6824,Z2620,Z2620⟩,⟨Z3708,(R Z7734 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7742 u28 28),(R u1 Z7 1)⟩,⟨Z811,(R Z4974 u93 93),Z811,Z811⟩,⟨Z1653,(R Z5570 u93 93),Z1653,Z1653⟩,⟨Z2632,Z6833,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5222 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1839 u44 44),(R Z5697 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z457,(R (R Z4377 u93 93) u102 102),Z457,Z457⟩,⟨(R u84 Z1220 84),(R Z5332 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5846,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7145,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z653,Z4591,Z653,Z653⟩,⟨(R u76 Z1430 76),(R Z5448 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2435,Z6724,Z2435,Z2435⟩,⟨Z3505,Z7406,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7771,(R u65 Z28 65)⟩,⟨Z882,(R Z5000 u100 100),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5601 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,Z6851,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z308 7),(R Z4209 u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R (R Z5247 u100 100) u102 102),Z1077,Z1077⟩,⟨Z1937,(R Z5731 u102 102),Z1937,Z1937⟩,⟨(R u57 Z3032 57),(R Z6968 u47 47),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4428 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),(R Z5355 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),Z6022,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,(R Z7199 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z695,Z4655,Z695,Z695⟩,⟨(R u126 Z1541 126),Z5474,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z6749,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3569,(R Z7465 u47 47),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z5020,Z908,Z908⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),Z6872,(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125),(R (R (R (R u117 Z2769 117) u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,Z5269,Z1119,Z1119⟩,⟨Z2030,Z5763,Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7019 u47 47),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4490 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6370,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3413,Z7265,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R Z4925 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1568,(R (R Z5510 u93 93) u102 102),Z1568,Z1568⟩,⟨Z2507,Z6780,Z2507,Z2507⟩,⟨Z3618,(R Z7588 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5056,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1802,(R Z5665 u100 100),Z1802,Z1802⟩,⟨(R u120 (R (R Z2925 u118 118) u119 119) 120),Z6893,(R u120 (R (R Z2925 u118 118) u119 119) 120),(R u120 (R (R Z2925 u118 118) u119 119) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4328 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5306,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z5800,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7074,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4545 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1384,Z5417,Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z6622,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,Z7336,Z3454,Z3454⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4951,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1606,(R (R Z5536 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2589,(R Z6808 u28 28),Z2589,Z2589⟩,⟨Z3665,(R Z7647 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R (R Z7747 u28 28) u119 119),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4980 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,(R Z5586 u93 93),Z1657,Z1657⟩,⟨Z2649,(R Z6838 u119 119),Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4095,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5228 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1894 u53 53),(R Z5711 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6929 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4383 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5338 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2177 108),Z5862,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4603,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5456 u102 102),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2440,Z6733,Z2440,Z2440⟩,⟨Z3521,Z7418,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7789,(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z5004 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1706,(R Z5607 u102 102),Z1706,Z1706⟩,⟨Z2694,Z6856,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),Z4227,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R Z5252 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5737 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6987,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,Z4442,Z485,Z485⟩,⟨(R Z1282 u93 93),(R Z5364 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2232,Z6070,Z2232,Z2232⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z701,Z4671,Z701,Z701⟩,⟨(R u126 Z1546 126),Z5481,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2481 108),Z6757,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3575,Z7472,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z928,Z5029,Z928,Z928⟩,⟨(R (R Z1761 u100 100) u102 102),Z5642,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6881 u47 47),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4283,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),Z5277,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2052 u8 8),Z5772,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u108 Z3107 108),Z7029,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4506 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5391,Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6446 u119 119),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3422,(R Z7275 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4932,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6786,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3641,(R Z7592 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),Z5200,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1816 u100 100),(R Z5674 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R Z2930 u118 118) 120),(R Z6898 u47 47),(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5316 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5810,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7090,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z609,(R Z4551 u102 102),Z609,Z609⟩,⟨Z1389,(R Z5424 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6646,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R Z7342 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z790 76),Z4956,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5543 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2608 u118 118),Z6812,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3674,(R Z7690 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7753 u28 28) u119 119),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4986,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),(R Z5590 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u119 119),(R Z6842 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z270 u8 8),Z4103,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1022 84),(R Z5236 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u117 Z1914 117),(R Z5718 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z469 76),(R Z4402 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨Z3323,Z7165,Z3323,Z3323⟩⟩,⟨⟨Z679,Z4627,Z679,Z679⟩,⟨(R u76 Z1439 76),(R Z5462 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2446,(R Z6738 u28 28),Z2446,Z2446⟩,⟨Z3546,(R Z7444 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7830 u47 47),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5010 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1720,Z5611,Z1720,Z1720⟩,⟨(R u84 Z2701 84),Z6861,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R Z5258 u102 102),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5745 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3056 121),(R Z6995 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4451,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5368 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2271 108),Z6138,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨Z1555,Z5488,Z1555,Z1555⟩,⟨(R u108 Z2487 108),Z6764,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3593,(R Z7524 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z5035,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,(R (R Z5654 u100 100) u102 102),Z1765,Z1765⟩,⟨(R (R Z2847 u53 53) u56 56),Z6885,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4306,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z5290,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2064 120),Z5778,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3202 126),Z7048,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4516 u102 102),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1368,Z5397,Z1368,Z1368⟩,⟨Z2323,(R Z6542 u28 28),Z2323,Z2323⟩,⟨Z3428,(R Z7297 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z754,(R Z4940 u100 100),Z754,Z754⟩,⟨Z1597,(R (R Z5526 u93 93) u100 100),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6791,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,Z7605,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4068 u93 93),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1006 84),(R Z5208 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1822,(R Z5681 u100 100),Z1822,Z1822⟩,⟨(R u57 Z2946 57),(R Z6907 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5321,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7106 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z632,Z4562,Z632,Z632⟩,⟨Z1421,Z5433,Z1421,Z1421⟩,⟨(R u126 Z2390 126),(R Z6702 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z7355 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z798,Z4964,Z798,Z798⟩,⟨Z1637,(R Z5550 u93 93),Z1637,Z1637⟩,⟨Z2614,(R Z6817 u119 119),Z2614,Z2614⟩,⟨Z3692,(R Z7709 u47 47),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R (R Z7766 u28 28) u47 47),(R u65 Z23 65)⟩,⟨Z859,(R Z4992 u100 100),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5597 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u119 119),(R (R Z6847 u28 28) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z295 u102 102),Z4195,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u117 Z1056 117),Z5240,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5724 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6954,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,(R Z4419 u93 93),Z476,Z476⟩,⟨(R u57 Z1245 57),Z5351,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3337,Z7181,Z3337,Z3337⟩⟩,⟨⟨Z686,Z4647,Z686,Z686⟩,⟨(R (R Z1470 u30 30) u61 61),Z5467,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2451,Z6743,Z2451,Z2451⟩,⟨Z3563,(R Z7451 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5014,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z5617,Z1729,Z1729⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6866 u47 47),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4263,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R Z5262 u102 102),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z7003,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R Z4474 u100 100),Z519,Z519⟩,⟨Z1331,Z5374,Z1331,Z1331⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6222 u47 47),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3386,(R (R Z7254 u28 28) u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4702,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,Z5497,Z1562,Z1562⟩,⟨Z2495,Z6774,Z2495,Z2495⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,(R (R Z5658 u100 100) u102 102),Z1773,Z1773⟩,⟨(R u120 Z2921 120),Z6889,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4315 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z5791,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7060,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4529 u102 102),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨Z2334,(R (R Z6566 u28 28) u119 119),Z2334,Z2334⟩,⟨Z3445,(R Z7310 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z774,Z4945,Z774,Z774⟩,⟨(R Z1602 u93 93),(R (R Z5532 u93 93) u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u54 Z2567 54),Z6798,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3656,(R Z7615 u47 47),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R Z4079 u102 102),Z194,Z194⟩,⟨(R u84 Z1010 84),Z5214,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,(R Z5691 u100 100),Z1830,Z1830⟩,⟨(R u121 Z2951 121),Z6919,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4371 u93 93),Z436,Z436⟩,⟨(R u120 Z1212 120),(R Z5327 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z5831,Z2145,Z2145⟩,⟨(R u126 Z3294 126),(R Z7130 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4571,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1425 84),Z5441,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2429,Z6716,Z2429,Z2429⟩,⟨Z3495,Z7364,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z4968 u93 93) u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1643,(R Z5560 u93 93),Z1643,Z1643⟩,⟨Z2623,(R Z6829 u28 28),Z2623,Z2623⟩,⟨Z3710,(R Z7736 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31632 ok31632)
