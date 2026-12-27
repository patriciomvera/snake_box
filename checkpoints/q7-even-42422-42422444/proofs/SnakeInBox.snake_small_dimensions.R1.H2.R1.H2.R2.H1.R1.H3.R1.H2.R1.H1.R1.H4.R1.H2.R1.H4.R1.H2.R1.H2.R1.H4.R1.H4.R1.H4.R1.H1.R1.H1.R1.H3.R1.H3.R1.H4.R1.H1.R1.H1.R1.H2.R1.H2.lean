import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 6494019602851450667020) (lf 57349)) (node (lf 88521223381137) (lf 1035911484293300248) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691372719) (lf 9150666023434607001652) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781927) (lf 1008923970718351446) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 1026919680415924276) (lf 6493974574551758274586) (lf 1155211)) (node (lf 1035927981531652258) (lf 900805693421453340) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 9150620988537844842550) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 1080990361923174502) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 131950724382796) (lf 999903583229689918) (lf 5570224147)) (node (lf 11745452199) (lf 94564040261676) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 136347898544186) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3449251) (lf 1130534358420930582) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349911) (lf 819738698957897752) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307581975) (lf 8264961099116549947444) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567305452923486236) (lf 8855401035659521736776) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3359031) (lf 1130525565012131902) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 702645114081869848) (lf 6272568606372032331796) (lf 1597573)) (node (lf 2885984291) (lf 8486276978811053899804) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 864791189114060854) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098570) (lf 1035945570495938646) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774698310208405636) (lf 100064887128118) (lf 7674611234566125731872) (lf 774698310208405636)) (node (lf 101166882259080) (lf 8486466129995403804700) (lf 101166882259080) (lf 101166882259080)) (node (lf 99740291179273090748661770) (lf 1080969471201902650) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 1130494775062216712) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 1035951066443415563) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333678096) (lf 8412616112101741101100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1613973) (lf 1080969471202000960) (lf 1613973) (lf 1613973)) (node (lf 3211535) (lf 1130500274231050272) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 1035911484024504344) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 864790089602433076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162959) (lf 8486529204579442917448) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408193) (lf 828744803935240200) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 963856091493089308) (lf 7010528441314304147476) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 819740899189112860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1859779) (lf 900819989488533558) (lf 1859779) (lf 1859779)) (node (lf 69826438291535) (lf 1080990361923141722) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 9329000506) (lf 7010528450110397169700) (lf 1695889)) (node (lf 26941055131685) (lf 8855464061865049227292) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 7114162234) (lf 7449747535) (lf 7449747535)) (node (lf 17249018103) (lf 1130500272888872972) (lf 17249018103) (lf 17249018103))) (node (node (lf 6641530511650192507012) (lf 6641530511643681980440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 8265105209906579554348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 1008911876761583680) (lf 14430134423) (lf 14430134423)) (node (lf 3277083) (lf 1130534359360454692) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 8265042148516679974936) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622745) (lf 9150485879449511854132) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 1008923970718318668) (lf 1859683) (lf 1859683)) (node (lf 3178845) (lf 5903624713299868942348) (lf 3178845) (lf 3178845)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328743468) (lf 6494019608349008805910) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 85769020981276) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843523) (lf 100062672404534) (lf 15503843523) (lf 15503843523)) (node (lf 62129856716849) (lf 1035951068054077536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 1008916274136809483) (lf 999900283755282474) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 810742499382820908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1080987063388209210) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018081) (lf 1130507970007253012) (lf 17249018081) (lf 17249018081))) (node (node (lf 117657945956498) (lf 7379472332187444281368) (lf 117657945956498) (lf 117657945956498)) (node (lf 169328347742228) (lf 8855464070661142249516) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950537) (lf 1080969472141819968) (lf 16711950537) (lf 16711950537)) (node (lf 3244331) (lf 1130534359763107882) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 963853890255241240) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 8412724202890844700724) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 1117015860944044108) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457387) (lf 7231799293808627335180) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548869) (lf 3539321) (lf 8781415867995595816972) (lf 548869)) (node (lf 123705863938193) (lf 1080947480969691160) (lf 123705863938193) (lf 123705863938193)) (node (lf 105565935550638) (lf 900819985864540214) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040457) (lf 1117010363385856086) (lf 6913040457) (lf 6913040457))) (node (node (lf 1155085) (lf 1116991672963498036) (lf 6493992588950267789338) (lf 1155085)) (node (lf 12416589991) (lf 900805694495195164) (lf 12416589991) (lf 12416589991)) (node (lf 14027399365) (lf 100064014712886) (lf 14027399365) (lf 14027399365)) (node (lf 2023635) (lf 1080990362862747750) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1008923973604081750) (lf 999906881764573252) (lf 14161191059)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 1130496975293464602) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 7896026202248525037592) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 9150404814656219037748) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701911) (lf 1026930672914874440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506487) (lf 1130517869235929162) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 83572212580376) (lf 6272586620770541846548) (lf 1335443)) (node (lf 12013838499) (lf 810733699934355484) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 8486367065097252634678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175177901) (lf 1080981566769725526) (lf 16175177901) (lf 16175177901))) (node (node (lf 139271) (lf 100064887291958) (lf 855785095008075808) (lf 139271)) (node (lf 58827831877675) (lf 1035913683048022044) (lf 58827831877675) (lf 58827831877675)) (node (lf 13826089098) (lf 109957203165242) (lf 13826089098) (lf 13826089098)) (node (lf 8523800631) (lf 1130507969201946632) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312403) (lf 1117015862219309152) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 1540295950055694418) (lf 8265105220901695832128) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3326223) (lf 1130514567882424352) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 83571339903000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 8412580087702768582708) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269340878) (lf 1026930674659786824) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 6272631650169745866760) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 1035913683047514123) (lf 855785094202769428) (lf 13221568645)) (node (lf 15369281699) (lf 8486322014807327686684) (lf 15369281699) (lf 15369281699)) (node (lf 97926681079912863791333380) (lf 1026920777310109750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110621361578709332299202606) (lf 136347495776346) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 113261375783050) (lf 9329164346) (lf 936849888569327652) (lf 113261375783050)) (node (lf 1351106279510458404) (lf 8855473069064303984668) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1008923970718318650) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 1130514566540247052) (lf 2056429) (lf 2056429))) (node (node (lf 47832447000599) (lf 702645109854011416) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 1035922479141044268) (lf 3959873587) (lf 3959873587)) (node (lf 2040023) (lf 8486529200181396406336) (lf 2040023) (lf 2040023)) (node (lf 3277089) (lf 1130507971215212582) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 8855337958876459368472) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622809) (lf 1026919677798481972) (lf 16711622809) (lf 16711622809)) (node (lf 7181459523) (lf 1117010363385823308) (lf 7181459523) (lf 7181459523)) (node (lf 3293535) (lf 6493920523659648335884) (lf 3293535) (lf 3293535)))) (node (node (node (lf 9731907717) (lf 1008900883859898412) (lf 8191120063133374562326) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 7379562406379015110684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457663258818) (lf 8412724203990356328502) (lf 126457663258818) (lf 126457663258818)) (node (lf 132507191877809) (lf 1080987064327864416) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715081) (lf 1080973869248479243) (lf 8191210146121038413866) (lf 10805715081)) (node (lf 4228259887) (lf 819749695282135084) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 125351439925306) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248821441) (lf 1130534358286712852) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8855473077860397006892) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087635) (lf 1008916274136842312) (lf 6376087635) (lf 6376087635)) (node (lf 3440941) (lf 1130514568956166192) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 1116976278525394968) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 9150593965840568942644) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062975421309026468) (lf 1080989262411497548) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309935) (lf 6051225687487578062860) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 936849886958714892) (lf 286731)) (node (lf 123708011454609) (lf 1116976278928293912) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 1008906378532044854) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121098341) (lf 1008923971389489238) (lf 8121098341) (lf 8121098341))) (node (node (lf 80999653353768227677749252) (lf 100064886882358) (lf 7674611231267590848538) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 85767947386908) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 900825483422728250) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 136347898544234) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 123154631229530) (lf 1071971072872398928) (lf 12013756563)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 8855337980866691924032) (lf 1761491) (lf 1761491)) (node (lf 3260681) (lf 1130511268944838682) (lf 3260681) (lf 3260681))) (node (node (lf 10268876937) (lf 9150404799263056248856) (lf 10268876937) (lf 10268876937)) (node (lf 135802505339063) (lf 98962086772788) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451407) (lf 1117002666804461640) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440955) (lf 1130534362313244752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 1116976278524854283) (lf 7453178241490100633620) (lf 1089541)) (node (lf 15235080355) (lf 8412526031313100505116) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 900819986133090358) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 123152416637018) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 9328754746) (lf 999900283084193824) (lf 253963)) (node (lf 90068884532267570048622602) (lf 8412724189696705167388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448843) (lf 109958276907066) (lf 5436448843) (lf 5436448843)) (node (lf 16712130775) (lf 1130534357481406472) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 131948912394247) (lf 10537345173) (lf 10537345173)) (node (lf 16174686381) (lf 1008900880974053420) (lf 16174686381) (lf 16174686381)) (node (lf 1761491) (lf 1008911876090445888) (lf 1761491) (lf 1761491)) (node (lf 3162391) (lf 1130494776941264932) (lf 3162391) (lf 3162391))) (node (node (lf 10470252682) (lf 8486367048604578218008) (lf 10470252682) (lf 10470252682)) (node (lf 12953526455) (lf 900818886621462580) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 1035937873914544200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 855785093397463048) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 5903651740395191353366) (lf 11074183301)) (node (lf 12148121765) (lf 864776894657544220) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 100064014467126) (lf 15369576645) (lf 15369576645)) (node (lf 131957436235950) (lf 136347898544218) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473613) (lf 1035933474257109003) (lf 7453250308979743342630) (lf 3288473613)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695947) (lf 125351037190202) (lf 1695947) (lf 1695947)) (node (lf 1941693) (lf 1130485979774369812) (lf 1941693) (lf 1941693))) (node (node (lf 84023517438318590189256710) (lf 8486204919017992585240) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 94566456442924) (lf 12148170899) (lf 12148170899)) (node (lf 15101255833) (lf 1035933474525855808) (lf 15101255833) (lf 15101255833)) (node (lf 3162407) (lf 1130534359494672422) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228684) (lf 1008889885857775640) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814629418) (lf 1116991671688069172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 126450683035724) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7453151215494289850380) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490069641) (lf 1116987274916986924) (lf 936849887629803542) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837104) (lf 9150621013826612281444) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14027071633) (lf 9328869452) (lf 855785096081817648) (lf 14027071633)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 126450951569466) (lf 123709085573321) (lf 123709085573321)) (node (lf 3219847) (lf 1130494776001740822) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 774702707247513624) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996881045) (lf 1116987273641803820) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909905947) (lf 1080973869248512072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 138001461477438) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 1008889886529028120) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956087) (lf 8855464075059188760628) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365607) (lf 1080990361923141708) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539313) (lf 828747003226963980) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 7453340366678639755276) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 774704902915325980) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421873) (lf 1080963973643714614) (lf 106115691421873) (lf 106115691421873)) (node (lf 1621361844068073572) (lf 8486529212276024311894) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 7231979445490303877146) (lf 95118293082253)) (node (lf 101166882275492) (lf 1080949679992700956) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829174300739) (lf 1008911876090232890) (lf 58829174300739) (lf 58829174300739)) (node (lf 1126035161941164210) (lf 1130485978969063432) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 29138736029715) (lf 136348770959450) (lf 8781532989073698357310) (lf 29138736029715)) (node (lf 62126769446929) (lf 864785694911365164) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 105559156686912) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 1130534358689366042) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 83567984459800) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 98963160514612) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1008916274808094792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 6272523563778688778248) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 819740903416971292) (lf 6272631656766815633428) (lf 4630585349)) (node (lf 1351717) (lf 810733703289798684) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574799) (lf 1080989262411497562) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647215) (lf 125353654517818) (lf 8781650066171335786528) (lf 647215)) (node (lf 95669055742090) (lf 9150593952646429409308) (lf 95669055742090) (lf 95669055742090)) (node (lf 12248998395249496195084) (lf 6040420410) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577650871) (lf 1130491476795719692) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 1117024658312331376) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 1080958476085723180) (lf 12953460881) (lf 12953460881)) (node (lf 2023639) (lf 1080969471202115648) (lf 2023639) (lf 2023639)) (node (lf 3375385) (lf 1130507971080994852) (lf 3375385) (lf 3375385))) (node (node (lf 18143888236565) (lf 864774699795087384) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 8412616116499787612212) (lf 16711622839) (lf 16711622839)) (node (lf 17248821457) (lf 9150666034429723279432) (lf 17248821457) (lf 17248821457)) (node (lf 3342673) (lf 999900281473581064) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 819749699509993516) (lf 828750302432985110) (lf 188423)) (node (lf 15369412773) (lf 85767947239452) (lf 15369412773) (lf 15369412773)) (node (lf 1026930679425286276) (lf 963870384271835190) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407076245678) (lf 9150612004428334268512) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 105562445430848) (lf 7010555475006696325162) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 810742496027377708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1958095) (lf 8456454202) (lf 1958095) (lf 1958095)) (node (lf 1720444884563640382) (lf 1130494775867523092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118207768879251) (lf 702645113209454616) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 1843353) (lf 1080969471202246720) (lf 1843353) (lf 1843353)) (node (lf 3309863) (lf 1130511270018580522) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 1116976278525280280) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 9150548929844295155764) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 8456454220) (lf 6778806309) (lf 6778806309)) (node (lf 3309929) (lf 5682272791614206427148) (lf 3309929) (lf 3309929)))) (node (node (node (lf 106507) (lf 98965375107124) (lf 7674728322658879438870) (lf 106507)) (node (lf 15503581351) (lf 8855301932278463594524) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 8855464076158700388406) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011597390000) (lf 125352782151780) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1543675923) (lf 125351037075467) (lf 8781587024572645507120) (lf 1543675923)) (node (lf 11879702699) (lf 819749698637578284) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 131948912394298) (lf 123709085524113) (lf 123709085524113)) (node (lf 3285391) (lf 1130507970141470742) (lf 3285391) (lf 3285391))) (node (node (lf 88520954929301) (lf 8412526029114077249560) (lf 88520954929301) (lf 88520954929301)) (node (lf 846776247694688404) (lf 1116987274044571692) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 745501) (lf 8265105225299742343240) (lf 745501) (lf 745501)) (node (lf 3375413) (lf 138004682702958) (lf 3375413) (lf 3375413))) (node (node (lf 87045020344130017658339344) (lf 8486529178191163850776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705591) (lf 1035926878798266420) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 136347495776332) (lf 15504007335) (lf 15504007335)) (node (lf 3539315) (lf 7010483400919983849484) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 828755799320117260) (lf 90117)) (node (lf 106113677893785) (lf 8855473066865280729112) (lf 106113677893785) (lf 106113677893785)) (node (lf 105565935550638) (lf 1080962875072053300) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365720846502) (lf 1026938369496268886) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1269899) (lf 1035926877187244043) (lf 828750302701420570) (lf 1269899)) (node (lf 11879637157) (lf 8265042150715703230492) (lf 11879637157) (lf 11879637157)) (node (lf 1712329) (lf 1035927978309894198) (lf 1712329) (lf 1712329)) (node (lf 1666396739890462770) (lf 1117019159479009382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10134659219) (lf 136347495530507) (lf 1071961177267748926) (lf 10134659219)) (node (lf 12819226795) (lf 1026915279751823404) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 900825483691229248) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3482023) (lf 1130491477735243802) (lf 3482023) (lf 3482023))) (node (node (lf 10805780631) (lf 7084369463003828371480) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 8412535051706494795828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 9150548940839411433544) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 1130534361105285182) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 774702708119928856) (lf 828744804740546580) (lf 1204363)) (node (lf 2886000675) (lf 8855211860285916020764) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 864791190053584950) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 1080981565830152278) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907479523466) (lf 1080963973643681803) (lf 828759099197227040) (lf 774704907479523466)) (node (lf 1400875) (lf 8855401011470265925660) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1116998268757737530) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 1130496974085505032) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 123154631311456) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 8486403088396713525292) (lf 11879702701) (lf 11879702701)) (node (lf 14094467220) (lf 1116998268757835840) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 138001058627616) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 83569997725720) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 7896071253637961613364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340878) (lf 1026930673317609544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440961) (lf 828747002958528520) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 85771235835932) (lf 7674611227969055965204) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 819740900128636956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 963870381587398710) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291503) (lf 1117019159478976602) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433739) (lf 131948912001031) (lf 7453250307880231714852) (lf 1433739)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 131948912148538) (lf 6375989323) (lf 6375989323)) (node (lf 17249018041) (lf 138001058463756) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8855401020266358947884) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 8855446067257749012544) (lf 14967038103) (lf 14967038103)) (node (lf 3293467) (lf 1130496976098770982) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 8412616101106624823320) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 900818889976905780) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 1026938369496236108) (lf 6913040483) (lf 6913040483)) (node (lf 3293533) (lf 6051198665889813790732) (lf 3293533) (lf 3293533)))) (node (node (node (lf 9740205138888510980100) (lf 963864887586111532) (lf 828755799991205910) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1080949679992553500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909059) (lf 1080963973643976758) (lf 15503909059) (lf 15503909059)) (node (lf 7583965233) (lf 1080987063388291168) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715085) (lf 1008916277022687304) (lf 1071957877793341482) (lf 10805715085)) (node (lf 1433647) (lf 819749694074175532) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1117015860944044090) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 1130514567077117972) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386017198226) (lf 774702703892070424) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101716973740181) (lf 9150611975841031946284) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101141145) (lf 1116998269160849472) (lf 15101141145) (lf 15101141145)) (node (lf 3260715) (lf 138001058758704) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 963853891597418520) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 8486511179185817124916) (lf 12684992669) (lf 12684992669)) (node (lf 129757741859012) (lf 123153758814284) (lf 129757741859012) (lf 129757741859012)) (node (lf 3162479) (lf 7453160222693544607756) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286727) (lf 3187075) (lf 7010555458514021908492) (lf 286727)) (node (lf 123708011454621) (lf 1116976278525526040) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819284142) (lf 100060658876470) (lf 12819284142) (lf 12819284142)) (node (lf 8121098343) (lf 117656200626262) (lf 8121098343) (lf 8121098343))) (node (node (lf 24740152582149) (lf 100059450884103) (lf 6272640667264605274138) (lf 24740152582149)) (node (lf 11879637129) (lf 8855337961075482624028) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 9150666024534118629430) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023603) (lf 1117019159881777254) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 117657073336406) (lf 936859785516154954) (lf 10403111059)) (node (lf 16040583343) (lf 7379562415175108132908) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8412616123096857378880) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 1130500273828397082) (lf 3178761) (lf 3178761))) (node (node (lf 88520954912905) (lf 8264961083723387158552) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957927) (lf 864790088797077556) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701903) (lf 1035937872303833160) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 1130525565817438282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 1008889888743620632) (lf 6493947549655459119124) (lf 1597587)) (node (lf 15235063971) (lf 7896017197248293535772) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 864791191127326774) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906676909) (lf 1117010363788755030) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 105562444922938) (lf 882806692772347936) (lf 253969)) (node (lf 58827831894059) (lf 85769021243420) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624688778) (lf 1008916274136809530) (lf 13624688778) (lf 13624688778)) (node (lf 7986798679) (lf 1130514566271811592) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 123154631475296) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607919) (lf 900814491930394668) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 8412679173491640680512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178773) (lf 1130517866417356832) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 7379562404179991855128) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416639157) (lf 864790091615698996) (lf 12416639157) (lf 12416639157)) (node (lf 14967029966) (lf 1035937872572366920) (lf 14967029966) (lf 14967029966)) (node (lf 3195205) (lf 6493992579054663139336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 1035913685531148316) (lf 936849887495585812) (lf 10000375941)) (node (lf 99517413499043) (lf 8855256896282189807644) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495683) (lf 1035927976699068470) (lf 13490495683) (lf 13490495683)) (node (lf 132507192058063) (lf 8456585306) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 105562445021248) (lf 999900283352629284) (lf 1187857)) (node (lf 1351106279510409228) (lf 9150620974244193681436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712335) (lf 1026938369496236090) (lf 1712335) (lf 1712335)) (node (lf 2056381) (lf 1130517865075179532) (lf 2056381) (lf 2056381))) (node (node (lf 47832446984211) (lf 7895909108658213191704) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959840787) (lf 94565114265644) (lf 3959840787) (lf 3959840787)) (node (lf 1761433) (lf 1026926275271098432) (lf 1761433) (lf 1761433)) (node (lf 3178789) (lf 1130514568285077542) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 9150485864056349065240) (lf 88521223348365) (lf 88521223348365)) (node (lf 9150449853405433594008) (lf 1035926877187440692) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504023779) (lf 117656200593484) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 828743704692031500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778629) (lf 1035922481624170540) (lf 855785094336987158) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 864776895462899740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200129730) (lf 8486511180285328752694) (lf 126458200129730) (lf 126458200129730)) (node (lf 132507057660081) (lf 1117015861346893920) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456905) (lf 109960491941960) (lf 8781505956480817807402) (lf 11879456905)) (node (lf 7449485359) (lf 7896026213243641315372) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 1080989262411497530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1157561459784024256) (lf 1130488178931875862) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619768341) (lf 8412490000317058220056) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 9150620983040286703660) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087627) (lf 1026930672914759752) (lf 6376087627) (lf 6376087627)) (node (lf 3522861) (lf 1130517867491098672) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 83571340165144) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 1008905281033994292) (lf 35738356244511) (lf 35738356244511)) (node (lf 129757741613220) (lf 1117018059967332428) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342703) (lf 6125012663782550487052) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 999900281742016524) (lf 286739)) (node (lf 864779649611399312) (lf 774704901707366428) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 175926223028256) (lf 1026920777309962294) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584129097) (lf 8855446079352376918102) (lf 7584129097) (lf 7584129097))) (node (node (lf 81000833945388945089052676) (lf 100064886997046) (lf 882806692369694746) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1008892084881031196) (lf 12416491657) (lf 12416491657)) (node (lf 58829174317131) (lf 105558217064506) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 1117024657439916144) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 9329000538) (lf 1071978769453793374) (lf 14161240211)) (node (lf 35737416605713) (lf 8412580083304722071596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 1130514567479771162) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 819738703521300504) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 1008905279020417076) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 109959619231816) (lf 69825364451359) (lf 69825364451359)) (node (lf 3473723) (lf 1130534363252768862) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 1116976279800709144) (lf 6272613642368306118676) (lf 872488965)) (node (lf 12013887651) (lf 8486313007608072929308) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 1080987063388209242) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647179) (lf 6040272903) (lf 7231979448788838760480) (lf 647179)) (node (lf 90068884532267569981440010) (lf 8486511165991677591580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1080973869248479290) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 1130484879725854732) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 136348770959466) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 1026915279751970860) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134423) (lf 1026926274868363328) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 1130496975964553252) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 864774698452910104) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115288719513) (lf 7896107282434980642868) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321425) (lf 1080973869248757832) (lf 15101321425) (lf 15101321425)) (node (lf 3391821) (lf 882806691161735176) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 6272586621870053474326) (lf 13221666949)) (node (lf 11611185285) (lf 900805692213379100) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 8265105215404137693238) (lf 13490495621) (lf 13490495621)) (node (lf 1080995317645164718) (lf 8486529217773582450784) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957261) (lf 105560230330375) (lf 909828290939273254) (lf 5435957261)) (node (lf 97318390243469) (lf 1080949680932519964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7114276922) (lf 14966972619) (lf 14966972619)) (node (lf 140754267504828) (lf 1130488178797658132) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 84023517546408279848181766) (lf 702645111867277336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 14430052505) (lf 8855473088855513284672) (lf 14430052505) (lf 14430052505)) (node (lf 3211559) (lf 1130500274902138922) (lf 3211559) (lf 3211559))) (node (node (lf 846763051944411276) (lf 1026904284635693080) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414164371814629402) (lf 98964502839348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 7114276940) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7674512144379207122956) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490135177) (lf 94566456066055) (lf 999900282413105174) (lf 13490135177)) (node (lf 12282290339) (lf 8412580074508629049372) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 1008906380545622070) (lf 5436416069) (lf 5436416069)) (node (lf 1085498367919390896) (lf 1035953267077333092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202705) (lf 123151745384459) (lf 936849889374634032) (lf 14027202705)) (node (lf 4228243495) (lf 819749697295401004) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 1080990361923141690) (lf 132505178595529) (lf 132505178595529)) (node (lf 3227907) (lf 1130496975025029142) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 7379508360984463310872) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846777897163571364) (lf 94566456573996) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909840411) (lf 1117002666804346952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260721) (lf 138002266783818) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 8855446045267516456984) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956063) (lf 1026919679543509044) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012121219110) (lf 1117019159478976588) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359091) (lf 7010456379322219577356) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 8191210129628363997196) (lf 1138821)) (node (lf 1008911880453030032) (lf 774704903854850076) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691389105) (lf 1116992771199549494) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621357445350457416) (lf 8855464093750886432854) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 95118293049477) (lf 1026920779927552054) (lf 828752502127362080) (lf 95118293049477)) (node (lf 96768164659336) (lf 1116978477548535836) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979639883) (lf 1026926274868150330) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 1130488177992351752) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 9329164378) (lf 8191291221909447508030) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 900814488574951468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728709) (lf 1008911876090331200) (lf 1728709) (lf 1728709)) (node (lf 3244301) (lf 1130493677161185312) (lf 3244301) (lf 3244301))) (node (node (lf 12416393353) (lf 83568923983896) (lf 12416393353) (lf 12416393353)) (node (lf 135802505322663) (lf 1080962874132086836) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 8855446071655795523656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 6493884492663606050824) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 85771235573788) (lf 6493992585651732906004) (lf 1409392645)) (node (lf 55528894275619) (lf 819740897981153308) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 900819988146356278) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 1117018059967332442) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 126450682773515) (lf 6272640672762163413028) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 1008892086894460956) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 123151745384506) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 1130493675819008012) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312389) (lf 131949851967495) (lf 10537312389) (lf 10537312389)) (node (lf 16174817457) (lf 1116987273641558060) (lf 16174817457) (lf 16174817457)) (node (lf 1761431) (lf 1116998268757950528) (lf 1761431) (lf 1761431)) (node (lf 3490073) (lf 1130514568150859812) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 900803493458673688) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 8486403092794760036404) (lf 12953526453) (lf 12953526453)) (node (lf 15101206689) (lf 1080973870188331080) (lf 15101206689) (lf 15101206689)) (node (lf 3359063) (lf 8191210127429340741640) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 94561892663303) (lf 7010483406417541988374) (lf 319495)) (node (lf 15369281669) (lf 1008892084880883740) (lf 15369281669) (lf 15369281669)) (node (lf 15503794371) (lf 1008906378532306998) (lf 15503794371) (lf 15503794371)) (node (lf 1974385) (lf 1026943868799320160) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 109960491532360) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 8264952087519248678956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 1026943867054456890) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 1130496974890811412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782161559) (lf 6715389545532692463640) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856932) (lf 1008900882987483180) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040009) (lf 1116998268758081600) (lf 2040009) (lf 2040009)) (node (lf 3326247) (lf 1130514568553513002) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 963853889181499416) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 1008905279020679220) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1026943867054456908) (lf 6778560549) (lf 6778560549)) (node (lf 3342697) (lf 6051207673089068548108) (lf 3342697) (lf 3342697)))) (node (node (node (lf 221195) (lf 98965375254580) (lf 7674755344256643710998) (lf 221195)) (node (lf 15503646887) (lf 864776898818342940) (lf 15503646887) (lf 15503646887)) (node (lf 1477224663142137864) (lf 1026920779055136822) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 974947) (lf 9150666049822886068324) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 125353654517836) (lf 882809992917844030) (lf 1812111379)) (node (lf 11879702695) (lf 864785690750566444) (lf 11879702695) (lf 11879702695)) (node (lf 132505178546321) (lf 136347495776314) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293443) (lf 1130514567211335702) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 8486313005409049673752) (lf 84122774184073) (lf 84122774184073)) (node (lf 846777897163456660) (lf 7084369478396991160372) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794701) (lf 8412679177889687191624) (lf 794701) (lf 794701)) (node (lf 3391797) (lf 1130511271360757822) (lf 3391797) (lf 3391797))) (node (node (lf 87046200935750735069642768) (lf 8855464059666025971736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705567) (lf 1080962874132480052) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577847527) (lf 1117024657037197388) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 6272631652368769122316) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7010528436916257636364) (lf 155653)) (node (lf 123705863938201) (lf 9150620972045170425880) (lf 123705863938201) (lf 123705863938201)) (node (lf 12886466742) (lf 1116991672091082804) (lf 12886466742) (lf 12886466742)) (node (lf 7584145509) (lf 1035945568885227606) (lf 7584145509) (lf 7584145509))) (node (node (lf 1400971) (lf 98965375500340) (lf 7010483408616565243930) (lf 1400971)) (node (lf 12416508069) (lf 8412616103305648078876) (lf 12416508069) (lf 12416508069)) (node (lf 14027399305) (lf 1080963973644107830) (lf 14027399305) (lf 14027399305)) (node (lf 2056439) (lf 126452293779558) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 136348770959436) (lf 909834889216999492) (lf 10403094675)) (node (lf 16040452267) (lf 94565114003500) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 7896107289032050409536) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3514795) (lf 1130493676758532122) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462601) (lf 7379517368183718068248) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503578646) (lf 819754095341912116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 963880279876485192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 1130514570298343492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 819738704393715736) (lf 7010438369321756573716) (lf 1335435)) (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 8265006136212335362102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1630361895557480490) (lf 117656200757334) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774704907278172292) (lf 1080963975456096310) (lf 7674638256163890004000) (lf 774704907278172292)) (node (lf 32438747504683) (lf 1008892084881145884) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 105561572507706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 1130500272620437512) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 1117015860944044039) (lf 10268876947) (lf 10268876947)) (node (lf 132503030849709) (lf 900814490588217388) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 105561572606016) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 1130507970812559392) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 1080947480969297944) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 864790090541957172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034212566) (lf 8855464086054305038408) (lf 15034212566) (lf 15034212566)) (node (lf 3522881) (lf 6272613635771236352008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 1008892087766876188) (lf 828759098391920660) (lf 10000343173)) (node (lf 11611185315) (lf 8264961085922410414108) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 100061598548022) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 126452293746778) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 131950724382778) (lf 8781415881189735350308) (lf 1695883)) (node (lf 24741897609229) (lf 1026906485403975708) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 136347495530554) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477880) (lf 1130507969470382092) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 30238247673875) (lf 702645108646051864) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 1008900880974168108) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 9150593972437638709312) (lf 1843415) (lf 1843415)) (node (lf 3178785) (lf 1130500274633703462) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 8486403077401597247512) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 98962086920244) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 1035945568885194828) (lf 7181475939) (lf 7181475939)) (node (lf 3211615) (lf 6124985642184786214924) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143286557491204) (lf 94564040146951) (lf 7010528442413815775254) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1116978477548388380) (lf 1368103) (lf 1368103)) (node (lf 15503909071) (lf 1116992771199811638) (lf 15503909071) (lf 15503909071)) (node (lf 1657386792661942320) (lf 1117015860944126048) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456909) (lf 1035937872303685639) (lf 7231979454286396899370) (lf 11879456909)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 123153758814266) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952545) (lf 1130517865612050452) (lf 17248952545) (lf 17248952545))) (node (node (lf 117659959230615) (lf 7895981166252251250712) (lf 117659959230615) (lf 117659959230615)) (node (lf 103915996995749) (lf 1026915281496997932) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950489) (lf 963880277192048712) (lf 16711950489) (lf 16711950489)) (node (lf 3309867) (lf 1130507971886301232) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 1008889885857890328) (lf 4228112407) (lf 4228112407)) (node (lf 864795044384964764) (lf 1008905279691817012) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 129757741858980) (lf 1035953265466703948) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244399) (lf 7674521151578461880332) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 882806691430170636) (lf 548871)) (node (lf 106113677861009) (lf 83571340296216) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 963870381587251254) (lf 1581121) (lf 1581121)) (node (lf 7584145481) (lf 8412724221582542372950) (lf 7584145481) (lf 7584145481))) (node (node (lf 42333143965709) (lf 100064886734902) (lf 6494019610548032061466) (lf 42333143965709)) (node (lf 12416508041) (lf 9150485866255372320796) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 1080963974583681078) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 1117024657037197418) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 123151745499143) (lf 999910180299456586) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 864785691555921964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 8486403099391829803072) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 138001058578458) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349909) (lf 8412535036313332006936) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 900818886352912436) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701855) (lf 109958277054536) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 1130534361910591562) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 83572212711448) (lf 828747003763834900) (lf 1597603)) (node (lf 11476983971) (lf 810733700873879580) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 8855301946572114755638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131957302001836) (lf 1026943867054456922) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 385041) (lf 109960491499578) (lf 909828290536620064) (lf 385041)) (node (lf 90067113590792198824411146) (lf 1116978477548650524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263322349706) (lf 1026930672914726970) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 1130517864806744072) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 1117019159478976523) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 963864884029259820) (lf 12953460909) (lf 12953460909)) (node (lf 1540295949585891350) (lf 8855401031261475225664) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3195157) (lf 1130525562998865952) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 7896071238244798824472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107974297) (lf 8855301945472603127860) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 8855473093253559795784) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 6494019600652427411464) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 999900282278887444) (lf 11074117765)) (node (lf 125905692565667) (lf 9150404801462079504412) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1080963973643862070) (lf 125907571876035) (lf 125907571876035)) (node (lf 132507192058031) (lf 1117024657037197402) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 105559156588551) (lf 7231979450987862016036) (lf 1140957193)) (node (lf 97318390292645) (lf 1035913684658733084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 1080981565829988410) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 1130525561656688652) (lf 2105581) (lf 2105581))) (node (node (lf 47832447049751) (lf 8264843990133075312664) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 1080958476085837868) (lf 12282405043) (lf 12282405043)) (node (lf 15101255881) (lf 8855464081656258527296) (lf 15101255881) (lf 15101255881)) (node (lf 3195173) (lf 1130517866820010022) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 900803496814116888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115755) (lf 98963160662068) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789635) (lf 123151745499212) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 7010429357724455305228) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13490004101) (lf 94567328989228) (lf 882806692101259286) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 7896071240443822080028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200178888) (lf 1008906379203444790) (lf 126458200178888) (lf 126458200178888)) (node (lf 141303419117745) (lf 1035953265735155812) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14026940553) (lf 117657073008716) (lf 7674755355251759988778) (lf 14026940553)) (node (lf 3154468903) (lf 819749696221659180) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 1117018059967332410) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3187075) (lf 1130491477466808342) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 8486276976612030644248) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 1035922480751755308) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 1035937872303718472) (lf 6376087579) (lf 6376087579)) (node (lf 3178801) (lf 1130525564072607792) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749209) (lf 8412724187497681911832) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823350956091) (lf 8486529193584326639668) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 125352782102604) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 6272586616372495335436) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 1071957875780075532) (lf 548883)) (node (lf 1008894837687255184) (lf 7084324429206577840156) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1441187619047604256) (lf 1035927976698921014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121000009) (lf 9150593984532266614870) (lf 8121000009) (lf 8121000009))) (node (node (lf 81000834017446539126980612) (lf 1008906378532012039) (lf 936849887898239002) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 1026906483658948636) (lf 12416589961) (lf 12416589961)) (node (lf 50032947060803) (lf 963875879145439290) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 1130480481410842632) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 131950724382810) (lf 7453367415764194721854) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 864785693569187884) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 900825487046672448) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 1130517866014703642) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349897) (lf 864774695634288664) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802102669479) (lf 1026919677798334516) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364418639) (lf 8412724213885960978504) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522875) (lf 5460866824533992112136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 774704907143184412) (lf 828750302298767380) (lf 1409359877)) (node (lf 15235113123) (lf 810733701947621404) (lf 15235113123) (lf 15235113123)) (node (lf 1614019) (lf 900819987072614454) (lf 1614019) (lf 1614019)) (node (lf 62129856929871) (lf 1117015860944044122) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385055) (lf 9328869434) (lf 8191210140623480274976) (lf 385055)) (node (lf 783720904639398026) (lf 1008892085552283676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1117002666804314170) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 1130485979237498892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 8456585227) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607917) (lf 1035922479140929580) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827031) (lf 1035933474257322048) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 1130500274499485732) (lf 3277079) (lf 3277079))) (node (node (lf 10403070090) (lf 8855301930079440338968) (lf 10403070090) (lf 10403070090)) (node (lf 136902151184567) (lf 900818887560986676) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321377) (lf 1117002666804592712) (lf 15101321377) (lf 15101321377)) (node (lf 3178833) (lf 909828288926007304) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 85771236130844) (lf 7010456384819777716246) (lf 13221798021)) (node (lf 15369347237) (lf 85767007715356) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8412679167994082541622) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436039342) (lf 1026943867457142880) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2214731785) (lf 105560230330379) (lf 999900283486847014) (lf 2214731785)) (node (lf 130304007577741) (lf 1116978477951549468) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 131948912263226) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 1130491477332590612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 8855139800492854706200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 8486511174787770613804) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 9150620994035402981440) (lf 1843401) (lf 1843401)) (node (lf 3227943) (lf 138001058709546) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413179532) (lf 1035911484024651800) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1414164371814563866) (lf 8265105214304626065460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1035953273856082082) (lf 131948912263244) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 8191020978444014092300) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900803498022609028) (lf 94567329153068) (lf 1071957876451164182) (lf 900803498022609028)) (node (lf 15503515811) (lf 8486367050803601473564) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 1080989262411546724) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7674638256168252833928) (lf 123154631229516) (lf 999900284157935664) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 8855256905078282829868) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 1117019159478976570) (lf 132506252353743) (lf 132506252353743)) (node (lf 3252619) (lf 1130500273559961622) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527685128) (lf 810731500911099928) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 846777897163571348) (lf 9150666019036560490540) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 794715) (lf 109959619117128) (lf 794715) (lf 794715)) (node (lf 3309873) (lf 138002669437008) (lf 3309873) (lf 3309873))) (node (node (lf 35736342700049) (lf 9150593950447406153752) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638576148527) (lf 1035926877456089140) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911075) (lf 126452293746764) (lf 16040911075) (lf 16040911075)) (node (lf 3391859) (lf 6272613637970259607564) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 5682272796012252938260) (lf 1204357)) (node (lf 1335331) (lf 8264916049926136627228) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 100064014319670) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068073544) (lf 9150611998930776129622) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 6346382602072256233604) (lf 1035927976698888203) (lf 828755800662294560) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 85770363306012) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979607107) (lf 1035933474257109050) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 1130491476527284232) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029701) (lf 1026943867054456839) (lf 8781587032269226901566) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 900814489514475564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728661) (lf 1026926274868248640) (lf 1728661) (lf 1728661)) (node (lf 3293453) (lf 1130494776672829472) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 1008889885857628184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 1116991671687921716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424395685918) (lf 9150593976835685220424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 828743704423596040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 864776894657298439) (lf 6272640663966070390804) (lf 2483134469)) (node (lf 55528894341157) (lf 7084369465202851627036) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 69826438324303) (lf 125352782102618) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 7114014727) (lf 6494019616045590200356) (lf 1187979)) (node (lf 95668988559498) (lf 8486529180390187106332) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 125351037075514) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 1130494775330652172) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 136348771008632) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 94566456328236) (lf 16174686353) (lf 16174686353)) (node (lf 16577650839) (lf 105561572720704) (lf 16577650839) (lf 16577650839)) (node (lf 3195163) (lf 1130517866685792292) (lf 3195163) (lf 3195163))) (node (node (lf 2214830107) (lf 7896107267041817853976) (lf 2214830107) (lf 2214830107)) (node (lf 106115288703129) (lf 900818888634728500) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248821409) (lf 1117002667207360584) (lf 17248821409) (lf 17248821409)) (node (lf 3424599) (lf 5534689831825006821388) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 94561892663307) (lf 6272631657866327261206) (lf 1122313)) (node (lf 99517413499013) (lf 1026906483658801180) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843529) (lf 1026920777310224438) (lf 15503843529) (lf 15503843529)) (node (lf 7584211025) (lf 1035951066711900256) (lf 7584211025) (lf 7584211025))) (node (node (lf 5436088337) (lf 109960491647048) (lf 8781442906086034505770) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 8412526040109193527340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1035951066443415610) (lf 1712209) (lf 1712209)) (node (lf 14093884494345342271550) (lf 1130500273425743892) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118209782145171) (lf 774702702684110872) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856916) (lf 8486529189186280128556) (lf 169328347856916) (lf 169328347856916)) (node (lf 1646745) (lf 105561572851776) (lf 1646745) (lf 1646745)) (node (lf 3162411) (lf 1130517867088445482) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 8265105198911463276568) (lf 6375612447) (lf 6375612447)) (node (lf 12953559197) (lf 1116991671688183860) (lf 12953559197) (lf 12953559197)) (node (lf 1603336999258325028) (lf 1035951066443415628) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 6272568601973985820684) (lf 3391851) (lf 3391851)))) (node (node (node (lf 352267) (lf 98965375369268) (lf 6051252716781923729434) (lf 352267)) (node (lf 127005875298467) (lf 900805692481929244) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1035927976967716918) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 1080989263351119972) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 126450682920971) (lf 909831590682116158) (lf 5570207763)) (node (lf 12819243183) (lf 900814488306401324) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 8456585274) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 1130517865746268182) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 9150395792063801491480) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 794653) (lf 8486466154184659615816) (lf 794653) (lf 794653)) (node (lf 3424565) (lf 1130514569895690302) (lf 3424565) (lf 3424565))) (node (node (lf 87046201075363972919820304) (lf 9150611964845915668504) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 1116991671688314932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805726941351) (lf 131949851967564) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375481) (lf 7453223273088327909388) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 7453250294686092181516) (lf 286725)) (node (lf 106113677893777) (lf 1035911485635477528) (lf 106113677893777) (lf 106113677893777)) (node (lf 12886466734) (lf 864791188308705334) (lf 12886466734) (lf 12886466734)) (node (lf 8121016421) (lf 1080981565830021206) (lf 8121016421) (lf 8121016421))) (node (node (lf 1663115) (lf 1080962875944468532) (lf 6272631660065350516762) (lf 1663115)) (node (lf 11208532105) (lf 8486403079600620503068) (lf 11208532105) (lf 11208532105)) (node (lf 1646729) (lf 1116992771199942710) (lf 1646729) (lf 1646729)) (node (lf 2023651) (lf 9150666050922397696102) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 117657073041494) (lf 936856486981271620) (lf 12013707411)) (node (lf 12819226791) (lf 1116987273641410604) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898621072) (lf 900825484630753344) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3547567) (lf 1130494776270176282) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 819738700165857304) (lf 10268893321) (lf 10268893321)) (node (lf 11437512780695877238806) (lf 8855256909476329340980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1008916274136957000) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473719) (lf 1130534361507938372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 83572212318232) (lf 6051225691885624573972) (lf 1597579)) (node (lf 11476967587) (lf 7379508363183486566428) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 8412580088802280210486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177957) (lf 9150666042126304673878) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 1116992772475125814) (lf 8781442900588476366880) (lf 139275)) (node (lf 58827026571307) (lf 1026906483659063324) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263322349706) (lf 109956263641146) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800663) (lf 138001058430984) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 1117015860944044043) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 8855337969871575646252) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470487) (lf 963875879414054976) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293455) (lf 1130511269347491872) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1116976278525132824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 8265006135112823734324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212558) (lf 9150611991234194735176) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 828750301493461000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 1026906486276390940) (lf 7010555462912068419604) (lf 11074084997)) (node (lf 12148056227) (lf 8412535038512355262492) (lf 12148056227) (lf 12148056227)) (node (lf 55530505183301) (lf 1008906378532192310) (lf 55530505183301) (lf 55530505183301)) (node (lf 110621361578709332567638062) (lf 131948912394330) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 136348770959418) (lf 7453277329477995986980) (lf 1695919)) (node (lf 26941055082509) (lf 1035913683316555804) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 117653784674362) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 1130511268005314572) (lf 2105595) (lf 2105595))) (node (node (lf 30238650343447) (lf 7379400274593406222360) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 1026915279752085548) (lf 3959857203) (lf 3959857203)) (node (lf 1761481) (lf 1008911878103760960) (lf 1761481) (lf 1761481)) (node (lf 3244321) (lf 138001058676774) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638235) (lf 900803495471939608) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 1008905279020564532) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1080981565829988428) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 6272559594774731063308) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205143287027277830) (lf 94567328858156) (lf 7453250300183650320406) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 85770363158556) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661570236610) (lf 100064014581814) (lf 117661570236610) (lf 117661570236610)) (node (lf 141303419363505) (lf 123153758896224) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940557) (lf 1080973869248479239) (lf 7453340383171314171946) (lf 14026940557)) (node (lf 3288719399) (lf 7379517379178834346028) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1035953265466703930) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952513) (lf 1130525562193559572) (lf 17248952513) (lf 17248952513))) (node (node (lf 117659959222418) (lf 774702704831594520) (lf 117659959222418) (lf 117659959222418)) (node (lf 103915996995733) (lf 1035922479409578028) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867253129368) (lf 109957203198024) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3375405) (lf 1130511270421233712) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 1035911484024766488) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8855446060660679245876) (lf 1564735) (lf 1564735)) (node (lf 125909249589412) (lf 125351439925324) (lf 125909249589412) (lf 125909249589412)) (node (lf 3285391) (lf 5903651734897633214476) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 909828289194442764) (lf 155659)) (node (lf 123708011454617) (lf 9150666008041444212760) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356162593) (lf 100061598400566) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121016393) (lf 8486511197877514797142) (lf 8121016393) (lf 8121016393))) (node (node (lf 42334217805837) (lf 864791193341919286) (lf 7010528444612839030810) (lf 42334217805837)) (node (lf 12416589989) (lf 900805695837372444) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 1116992771602710582) (lf 14027399305) (lf 14027399305)) (node (lf 2056403) (lf 131949851967594) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 123151745499147) (lf 999913478834339920) (lf 14161207443)) (node (lf 1450033) (lf 864785692495446060) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 900825485704495168) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 1130507970409906202) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 8486322012608304431128) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091735) (lf 98961147248692) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 1080973869248626760) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 1130525566220091472) (lf 3391803) (lf 3391803)))) (node (node (node (lf 873787397950750852) (lf 1116976278524854279) (lf 7010456383720266088468) (lf 873787397950750852)) (node (lf 12013854883) (lf 8264952078723155656732) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 9150449851752004452406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 1035951066443415642) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 5100748807) (lf 936849888300892192) (lf 647185)) (node (lf 90068884478223274941366282) (lf 85770363420700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1035937872303685690) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 1130525561388253192) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 126452293746699) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686289) (lf 94564040409132) (lf 11879686289) (lf 11879686289)) (node (lf 1540295950055694358) (lf 9150548936441364922432) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3227925) (lf 1130534359092019232) (lf 3227925) (lf 3227925))) (node (node (lf 85772310036618) (lf 8412580072309605793816) (lf 85772310036618) (lf 85772310036618)) (node (lf 136901614297269) (lf 9150449850652492824628) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338081) (lf 9150620998433449492552) (lf 6510338081) (lf 6510338081)) (node (lf 3162443) (lf 7674611221371986198536) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 1116978477548142599) (lf 7674755343157132083220) (lf 13221601413)) (node (lf 125906229436579) (lf 819740902544556060) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 1116992771199696950) (lf 15369543875) (lf 15369543875)) (node (lf 131957436235982) (lf 131949851967578) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731789) (lf 105562445135936) (lf 6494019617145101828134) (lf 2214731789)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 123151745499194) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 1130534357749841932) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 8412417942723020161048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 1116987273641672748) (lf 12148170915) (lf 12148170915)) (node (lf 16711950551) (lf 1026926276613275712) (lf 16711950551) (lf 16711950551)) (node (lf 3227941) (lf 1130525563401519142) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228692) (lf 83568924131352) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576050203) (lf 1080962874132234292) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 125351037190220) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268844169) (lf 1080958477897957420) (lf 909828289865531414) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 864776896402423836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200178882) (lf 8855446061760190873654) (lf 126458200178882) (lf 126458200178882)) (node (lf 1153054011731837136) (lf 8855473108646722584676) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879587985) (lf 6040420363) (lf 8191291210914331230250) (lf 11879587985)) (node (lf 4228243499) (lf 8264961094718503436332) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 125352782102586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 1130493676490096662) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 9150359763266782461976) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 1080958476085968940) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107521051) (lf 109958276939848) (lf 6107521051) (lf 6107521051)) (node (lf 3211569) (lf 1130534360165761072) (lf 3211569) (lf 3211569))) (node (node (lf 35736342732825) (lf 8486511163792654336024) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356211743) (lf 1026919678201331764) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927719) (lf 126450951569484) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 6493947545257412608012) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 7231979437793722482700) (lf 548899)) (node (lf 1008911880453062808) (lf 7379472334386467536924) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 175926222913568) (lf 100062672142390) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121098313) (lf 1008923972731666518) (lf 8121098313) (lf 8121098313))) (node (node (lf 81000834017453136196747268) (lf 1008906378532012043) (lf 999900282681540634) (lf 81000834017453136196747268)) (node (lf 828759099600830600) (lf 1035913683047907356) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 105559156588602) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 1130484879457419272) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 136347495645195) (lf 8191237178713918963774) (lf 1220629)) (node (lf 62125695672337) (lf 9150449846254446313516) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 963875879145537600) (lf 14430134467) (lf 14430134467)) (node (lf 3178765) (lf 1130525562596212762) (lf 3178765) (lf 3178765))) (node (node (lf 10805780617) (lf 900803493190123544) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841255) (lf 1035926877187293236) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418591) (lf 8486511190180933402696) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211583) (lf 6051162634893771505672) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 810733704162213916) (lf 7010483405318030360596) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8855247889082935050268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574823) (lf 123153758814298) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647199) (lf 123154631229498) (lf 8781587015776552484896) (lf 647199)) (node (lf 783720904639398026) (lf 8855446047466539712540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 109959619084346) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781943) (lf 1130488178260787212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 9329164394) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 94565114150956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 105560230543424) (lf 14967038103) (lf 14967038103)) (node (lf 3293463) (lf 138001058660388) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 9150449835259330035736) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 8265042163909842763828) (lf 12416639129) (lf 12416639129)) (node (lf 123710025113761) (lf 109959619362888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244369) (lf 936849886690279432) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 810742500255236140) (lf 6272613643467817746454) (lf 73735)) (node (lf 12148056197) (lf 963856087936090140) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 963870382929657910) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 8855464099248444571744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 105562445267008) (lf 828759099868315690) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827023) (lf 136347495645242) (lf 1827023) (lf 1827023)) (node (lf 1720444884563640414) (lf 1130493676355878932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 9150287705672744402968) (lf 100615582834835) (lf 100615582834835)) (node (lf 819754100241744018) (lf 8855446056262632734764) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040033) (lf 1035933475868033088) (lf 2040033) (lf 2040033)) (node (lf 3260711) (lf 1130507971483648042) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 1080947480969445400) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 8412679166894570913844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 136347495645260) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 8781316788803793485836) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 819754097556504628) (lf 7453367393773962166294) (lf 1138699)) (node (lf 12282355879) (lf 864776897476165660) (lf 12282355879) (lf 12282355879)) (node (lf 4899512329) (lf 1026920777712959542) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011731607728) (lf 1117018059967381604) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1204243) (lf 125351037075463) (lf 1071957878195994672) (lf 1204243)) (node (lf 7449600047) (lf 9150404810258172526636) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353737) (lf 126452293746746) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 138001058545686) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527668744) (lf 8264952076524132401176) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 828761849185206420) (lf 1080958477025542188) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 745549) (lf 963880277460566088) (lf 745549) (lf 745549)) (node (lf 3326257) (lf 138003608961118) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293657) (lf 1008889887871205400) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576148511) (lf 8855473082258443518004) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407143526567) (lf 131948912394316) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424627) (lf 828750301761896460) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 136348770959367) (lf 5903633724897170210836) (lf 1335429)) (node (lf 2617548835) (lf 8412490002516081475612) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 7379562420672666271798) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076604459) (lf 1026938371241181270) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 100062672109579) (lf 7010528447911373914144) (lf 702640716170477700)) (node (lf 101166882275464) (lf 8265105201110486532124) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 105560230330426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 1130493675550572552) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1026943867054456843) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 8265042159511796252716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14161584277) (lf 1035933474257207360) (lf 14161584277) (lf 14161584277)) (node (lf 3162383) (lf 1130496975696117792) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1026904284635545624) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 7379562419573154644020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 1008916276150272072) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375425) (lf 6272568599774962565128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 85771235721244) (lf 6494019607249497178132) (lf 2483200005)) (node (lf 55528894275589) (lf 7379517370382741323804) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 126450951569498) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 7114014731) (lf 828755800930730020) (lf 1433745)) (node (lf 1417261) (lf 1026906484061798428) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 126450682921018) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 1130496974353940492) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147925125) (lf 6346382606463792283672) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607889) (lf 963864884297777196) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038163) (lf 8412724209487914467392) (lf 14967038163) (lf 14967038163)) (node (lf 3244315) (lf 1130525563267301412) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 900803494398197784) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 8855337974269622157364) (lf 136902151184565) (lf 136902151184565)) (node (lf 1153045214564843680) (lf 117653784674380) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490135) (lf 5682263784414951669772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 94567328596012) (lf 6493992586751244533782) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 1035913683047759900) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 1035927976699183158) (lf 15503909065) (lf 15503909065)) (node (lf 7584210993) (lf 8855473106447699329120) (lf 7584210993) (lf 7584210993))) (node (node (lf 5436219409) (lf 1008916274136809479) (lf 855785095679164458) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 8855247897879028072492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 123152416636986) (lf 44535523156041) (lf 44535523156041)) (node (lf 17249018097) (lf 138001058529300) (lf 17249018097) (lf 17249018097))) (node (node (lf 100065759912082) (lf 7084324427007554584600) (lf 100065759912082) (lf 100065759912082)) (node (lf 1387137825643986964) (lf 1026915280154820652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2039961) (lf 9150666030031676768320) (lf 2039961) (lf 2039961)) (node (lf 3195179) (lf 1130525563669954602) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 8412679151501408124952) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 98964502954036) (lf 12685058221) (lf 12685058221)) (node (lf 130307497681061) (lf 1080987063388209228) (lf 130307497681061) (lf 130307497681061)) (node (lf 3441003) (lf 6493929530858903093260) (lf 3441003) (lf 3441003)))) (node (node (node (lf 614411) (lf 1008905281906409524) (lf 6272613645666841002010) (lf 614411)) (node (lf 127005875364007) (lf 7896107269240841109532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646789) (lf 8855473083357955145782) (lf 1646789) (lf 1646789)) (node (lf 811091) (lf 1117018060370149476) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 9329000524) (lf 936853188446388286) (lf 1812127763)) (node (lf 16040468655) (lf 94563100737580) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670280) (lf 1117024657037197370) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3416479) (lf 1130525562327777302) (lf 3416479) (lf 3416479))) (node (node (lf 88520954929289) (lf 810731504266543128) (lf 88520954929289) (lf 88520954929289)) (node (lf 30239992635415) (lf 819754093328646196) (lf 30239992635415) (lf 30239992635415)) (node (lf 630813) (lf 963880278534307912) (lf 630813) (lf 630813)) (node (lf 3522869) (lf 1130517868430622782) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919787536) (lf 1026904286380720152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96114251522628260181950494) (lf 98964503085108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911015) (lf 136347898544204) (lf 16040911015) (lf 16040911015)) (node (lf 3408249) (lf 6272640659568023879692) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p39498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a443428f01074647e41dc83ab0a162de457086a122520d1c27c87fd10261fca8f8d1e91ec247ac8f891fb88363de28f8c40d23d23d845848b73055621cc03e80b11ede47647c886cb0d8e102c1d8842f22863e4c8e5920523c147a604291e8a3d747ac20691fb016201f48f88f93240e02fc06180c705c60c1c17e8f511ede016c8ff520780fa1034205837d07323d4402d822305da09a43a887550dda1bd43b68723240e3dbc902831aa40f02c419c841f1e5e481c06484bb099a02ec06e8f90a40f3cbc365808101063b3c0e88f19037620d28f8c07d23d647ec05891cb23e2102c1be83991ea2016c11182ed04d21d5437a87230176032c902841f1e5e033c06e8ecf1f2202048f180c91e3213242b98f8ca40b032c7b780d101ae3b3c75892038102480602180a0a3e3030c06391e323e147ae8f591fb81623c048fd8f932402101c06383030b563d8429291f9a3f2473e07b80ff239d48068fd8f931e020164058840d23fa02fc06180c705c60bf41818f6f1ec201f48ffd1d323b23cbc8a18f90a2bb021c8ae51fb9e02016405891cb0b1e472403f85731e32020c0da91e901ee3d848fc840d23f647f620583b11ef147ee04181b1016202fc06382e305fa3dbc8e991e11e5e03440e28ecea3f30164202840706fa0b8c18381551ea247de39b822304d247d637e8758a3e7082c2df51f19e3215cc2548f8ca3df20543eec80f0fb947b63ac80bb0dfa1c9a8f5d1c7080947a618182b88163479c79780b11e32077c7808f7903430e3c20e84048163479c79780b10156020c0d881c3036e07147748ecf0076024438c86f10ede479c79780b501560684203840d083e0c6c7b751e783ae076478c8f0123cb020c8f151d7844609a20d0c0c3018e0c1c17e830323ca3d447b78f611f26088c2d381a1080a475c78c81b502163c040ec85b51e5d475e0ef8b23a38e3c020d0c0b5016202ac20691e706363c643b681d70dda3cbc3ae820b055a06940d08a1a90df21bc202840d22fe475c06180c705c60c1c17e83031ea23dbc7b0805b044601f459180ab06361db4376875d055a47947c985a723ce3c640d281d703423cbc1058a1aa3cf06c40da820b02163cbc0ec8f00a3cb079c0f18f011e32478e08581b4964710348e98f2f23b23e448a18f932396478406880d71d9e3ac459180a0a3c30c6c8efc0bb23bb1db48edc80b0e3d476606f831b0eda1bb438f80bb097a47228e9c0db06361db43b986ed0df21c7c3a480bb23963e4c2d385ad03fa06dc8e981b11e31475e437840aa3ab10dc2f151d3836e06e40dd8ee91d9e4736025809ca397130c8e4d1791f1945fe05f840a90df21bc5b5c6c70d0a1fb61dc86c48e071c0c3f64b4d817e03ac5a4c42f080d2c8e364868d008e01242f4486f8d921b1c34685e316d64724591886f0cde12242538b1d164a3e3424b8b1a96471b2434685e30d0a182c591860308fe45fa437cb2710de2dbc5a6844d23962ce2591cb2310d62d9c5a4844d23962cd28e4c6c90d8e183c30b91c90cde47445b451c98d1a1a148e4914496d71a3436485e3239a2dac59451c9a392180a5b5d1d116d547364388b4f16e211348e64b6b96d61b24363860d16ea451433751d18d1a1a1413d8602a39f470c78c51cd9676472e25584971f19471612c9176a387020c0da470987ce2d948e18b630d3a1b6440887090ffa47128e4c38d1ef1471e1c78f78a38b46945b251c38aae46328e0c30b080d46fe36486c708020cec8c9c6710cf21e2e26786588e0f1c1c3c54231a3261e32117c22f04621a628ded19f235b46b440851bb80e60a7a8dcc15b074546de34e86daa31346243c651b5868e46ce35f835d23631ffc8d7c80f0ef546b638487fd0d7d46ae1a68374a353045c1ae51a78dbe1b128d2c69d0d7d468e114802ea3431c243cf519f8d521b6a8cec1f70825466e384879f082546662099197870a1e063cf877d90261e02100c2010262073a380c77d08261c043d151959022464e4098778a3230d141ae518f82920e128c6cb530af62cca3fbc7f70d05462e089873b82221a62382c7050e75462640987fca30f1c043c283848f77204c3dd518590061df2195c33f065603228c1c029005617528c0c1490a550ad618182b4a2ff182c13d8b228a0f0c0415b44ff89fe0304283517d8d520fc41c1517b8a8614fc08a5179810e134421e84aca2ef0eec8bac3d906e545ce0818140a2df45bc8b8d1710c0a18446f951719bf6181c6f8516f9bd637a43058de4a2db32f46628611198545ae18e91698ea2459e405876ca2cb030410a516381d2062c03a51618fce1cd2115c0c5005d08a6114822b0d31457e2688466a2bb134c256515b81e2065c8acc48f00e9455e074817f0425455626d80c889db12f4276515381d205fc10a515181d2065c8a7c48d00e945368a19148a29716dc2668504a2933aac2b98eaea28f09642f544a7810e10dc2535145899611f421a8468a28716dc26685a6a283132c2428468a27f03b489ec48b00e9129e26484a6a277132c2428466a2730f8c369513787ba1b4a89ac305057144ce11682b48fa3203c3e851318bfe447a27cc5c50d0513c627884f9019144be36c912d8ffa44ae4098810a2531a8435f41af822606ba893c6a30d7d44962898515005d448e35f867d06b544861a483e907a1447e11683010501) (ReplayFast.packedGroup 6 0x101c20583b1073209ec7b186c70d9610bc20680ab05e201f476182c310d60c6c3b6876f0dda1bc43ae871916d2450c0789235019247f40e184c9036e0244003803b055e187c7714b698d921b1c33a865f16932da45bb8b6e90eb02c49249225242247a41838b4909c2101c205839904f63d8c761840d058648c425d84c1098e21ac06480f10422169c7c7486b90ea21b431d886a96ef18ec5bb4b49860e1b2c3638b49060e491a918c07d058603449185249a44a48448f483071eaa491e1c6840aa48b45e4789524380be00140a7431f81be130418f47758eea130475652418c3e3dca91fc719247b20343b7522b810e13240645225a44a0a149155233a46602ea6b0c7fb0e65354e6b08d590c76354a91dc6c90d8e19c291cc733246f1fec39152338e4a45840a7522b860e05e49128081243e02c436586c7080e102c064840d085e0e648e9922b057e48ca3bac2eb245a3ab418fc0bb0cc21c9c18f86fd8dfa1dd2919d23309ae48d691a8f1703ce3baa91ac1df03c63bfa919cf63245e12ec91884cb050e48b2918c2eb063647843b6800b00b21bb4779875d22f20abc30f8efaa45f01ec03e8f08a45b037c06b8eaca4570134914c081014148961838081243e02c436586c90d8e0b64203840b081a0e341cc8179085e03248e992251eaa3bdc7b18f0d05e2077c03d84bb010201648f080d724023a9a913cf0b03be3bd2912cf632447488c79b51cd8102072c8e6522385823d52910c80b0e6147e602c91f8a427016401b80d502de476e02f80bb23b61c2a8fdc7e70e8105e636586c701c62d22058c6cb0d9202c4909808102f20ccc18391fb05b2487e11682bca43311f422c51e788360e34202433382f23d047a8821f00b602c415f86cb0d920ccc05580b523ce3cbc9058f6f05b20c0c205840723e30df4206921ca39f45a418d433381620ccc7b78b2385fa21be1968406866705e47a08f51043e484c04080b1057e1b2c364830f05b20c0c15e802923863c6403d83330e12036c79784e11ef10cce181921301020ccc25d80c88e130b9c02d80bb23c21c8c20686f5080a1d541be826882f3484c0bc81b7009a0ccc27cc081013d0b4e27c875082f321bc0b4921316463cbc8e98f190e120df490f8eb100ae02c41698f6f05a23d8417281790dda1cc43a891d71ea20e6478091cf031b077c0a7417990de05a4384921301620b4c7b7921f1d62035c02b8b231e5e0b447b082e5057e1a44342870b0eda017c0bc831b006a10347748407031a0c1c1d1486f8e120df490980b105a63dbc90f8eb101ae015c5918f2f05a23d84172833310de101c109830703963d4477491d7006a1d44376870b00be3de40b6838f1e0121be591886ea3a707148fe470996463cbc384840482f3015c0b4817900be00d47744b239646487c7584b23a42602c41688f6124320c1c7a8822305a63dbc172807d1646101420691f09647484c05882d31ede0b447b0822305ca0df48e98b22a43f0a4c7bc521d863645a4134521b90161d4290cc1eb242602c416986cb0d8e102c20383b1085d47ee17e91fb080d485e406873ca42702c490882fd080e02c48fd92118d961b2416e82e1010a0c0c909433381621b2c36480bd017e101c199921105ba48561709213844e0af2908c0b1017e101c1998f6f081a45fc06080bd057e1b2c36380e701c603842548f911e5e10bc7588f8d23ce0e3402b807f1ea20b9c8ec520f81761cf4906c80d0e41482e17e841f080d02c60588f78a4131d140fd4b4d8d961b1c5a652078d96020404181d1109a0aa441d5205880e032420684bb03f247fe05d91db0e8947f604181b09697102c17e842e816347a47b08b4b09c23cbc0588f6f083610141be838f071a3c047a8805904460bb4147829504d23d047588751006e03540b791c78dda1c2c02f44e1883a101a058d1e91ec202c41608f4105863b3c026808105ca2d2c79791e705263ac427081b7013a45fc0d8837d071e0e3478c8f011ea203fc11191c6a3f303fc05d871f0e421c8c37686f10dea1d1439e873303f606a42c2815089c30b9403e840b080e0e3c1c6840d1e023d440b7822309c12d2e05891e91ec201f405f80c305c60c1c17e8f511ede088c16082c31e823b3c026809d036e2d2c202840d083a3cbc8f882931d6147c6270816902e205bc7748f0123d7040c0af44e181b6479c02d81f90e8a1d1c3a486ed0dea1be438f87510e1e1dcc05d826b00ce017c19085ed09c200e47c891451f0d2d2e05f80c323d23d8405882fd1ede0b047a082c31d9e013404e83071ea2088c171837d071e3c041498eb123a63cbc0e281cb1695474e02d82690ea21bb438580d723ce471c0b7800500bd471e02d816f029e44b61348b518e6a1f9c3ab4b4b9e3203fc0ef805b1dd20a4c758816d006a035c570c14f00be219639884f990161c2a058c865080a471c27c8b5110ca101c1838405016247a47b086910d0a0f9c78083a323f20ee43538b4f0db244b48944865881a47a47b084f916022d2c155886710ca02c403e91fd017e031c17e8f6f23b2474c7c88f2f22863e4c8e591e101a2035c7678eb110e7010c8ad44f9816247a47b0807d23d621cc43a8b0916e60aac27c840d23e202fc06382fd1ede474c437cf2f0e1310747bc44f9880a471c8f48f6123d6101c183840516e62c24058886f0e12)) (q (ReplayFast.packedGroup 6 0xf141db84048ddb1bb405880a710d61b24363868d0d0a19c4301865f0bde390474084971be14a4e0ec81df1e054a463af928fa47a0c72946c1b703514a2e1608ebaa2c701148b1477b9912321431b8c7c8ddb21ac3768f468dff00d402f46ed816221ac05386f125163d0c30f83e70dda3c7420e840507720eac36486c70d1a1a1433886030cbe3a0467c8e8d17f6354c3038347082639d43d085e50dfe08e43bd835a8ddb02c443580a70de24a2c7a1861f1de20164262807f05d61b2436380db03b202ec38f86ed0eda19c432f91df06420b042068f31080a0a4c1db8ea102de2822945cef100b2131403f82eb010a0c0c15c82bd057e00a48e18f0703be1f9478e928981b649be32f91de8fcb1a4434284e10746102a378c86b24de21ac37887e5250f45e47a551dfa3be0c72942cb690ce91f9605885ef0fc94a0e1be91d68de347943f2886b01621bc42f78f06a4ff020449846f581b6037c78e91431e991bc605886f10c3e1f942b786c90d8e1bd293dd2691f1d49b69348ecc8deb392c31b86711c8d1bc68f2922f0fca02c405382eb10d63d0c784805b22f249a49368f5b1ebe13140f1857301761c7c39087230dda1bc437a876d0e7a1ec43aa927b24fe09a41be8405081a0c84940c6370c62392a93fc2bf22f23d6c26286c90d8e004c00b821f0352129424f8f33036e18c431d808f1c9e246c75f867524fb039c026809ca4f7016c26282eb01761c8437887b10e3e1bb43b68709063a005c31884a48fcb479405880a705d621ac8bc92690fca49bc7a18f5f1e123d6c263927380fe49b402d92691ebe078c93980bb23c21c8c20686f5080a1d541be826ea4db032c06d80df01ae034478f8f5d1d4649b475f5273a4d23d7c2b981e300fe016c8f282bf24e602ec06580df01ae03447ae8ea31d7e496c2429250a4e70afc03f805b0e421c8c37886f50e7a1ec43aa826f04d60df4009801722fe102c0d4849f018606dc04780a31d7d49be042830305720af42058245071e0a623f2d26923ca02c405382eb10d61f94937861f24f23c1c9398f4ea4f301f402d822302f249de157875324eb20343af5273816221ac05387e524de187c34686850ae649c63018e3ea4df01f4934917923ca3c4c7a58f8b03c6088c26387090196036c06f80d701a23ca47c48eab1d9249b60bf804322b11f9632f87e4a46f48dc3aa5267841610ba498c0e701411f9693491e505d6499c262861f0c8a1f9437a875512623d3c935c05b02f124c636486c70ce224c472381790ae63c1a933c2c305820afc03e926922f247941758ec91e263d2c79d8f8b00b605e402684c703c61d4c3aa86f10dea1cf439187e50176191406f82a924ce3e22934c4d724a9499e040917923ca3c4c17580e70996027492a81b71f16131c0f180bb034e036c07d8f29239a3b8a932c04d0141489e9138e80a4c73d2c755817901ae45aa930c0870951497e5b38b6d0c662d2292ec71f10161c5a92dc0810086027292cccf70c6633c2928c6cb246201d40bf817b039d48c63658043008a074a912c087099212a25b4c4c924611be639180ba8343087415e4179844609aa053c86b01623d145b48179014e032c37c91e524b63c2c7a981a124a23dac06e8f21244a3db47a285ef0d1a1a148bc8f690c06187c2b98e3ea4a3010c11182f524a21d4c3789258a4a30bd402d925083433a9406a8f2103420a7a92cc0810ebe132c9188f690c3e0abc929c2bf014148c604084a88df305e406580ab16d202c44358f4505ea016c77a925b1ea6088c9298ea501aa3c848e992311e1609a407f87570df21cd40a7816902da3d8c76e841d0396084a929c86b16d2496c0bc80cb1ec6010c04086cb0d92478e14991e2a44f0aa467951e385b202820bccb69010221ac7a280b124b2496c7a98179018e478c9139252a3c7088c17a805b24a24794785924f05ea016c3aa86f50e4602ec8f181e31e422ddc7b6417990d63d140588b6924b63d4c111808124b2493c17a805b0d221a14203840b07620df40bc83a304d203248f287551e161bd439180bb03c6135c7b6525b81020c0c15c82d1080e102c1d88298a4b301ec03e8f0b1ea6470c181925780520af2929d24f05ea016c05d87230dea1d54929837d08160c0c7a9822324a1494e02d826923ae08747a98303057948c61be92310809489e04091e3244e492e8e98f2096d302c4927886b1e8a0bd402d92111d8247a403c8f5316d2101492592530176102c06180c723c63c8492b8ef5244e079c8fe8f6d0416169a8f1c1d703b23c2c8f18ef4a4af479478581e31eda49562a185aaa4a7088c17a805b0e461bd43aa92518bde09aa925cb69080a3b040678f21246310747b14b6990d602c49188f6b1e8a48448f48f5304460bd402d837d04d21d5437a87231d8201e492786910d0a2da405d80cb019e3c8492583a3076e0ec4923524f898a49368bc8f68a4973b0403c914301e23db426380bb019a3a94265924b0802032400d915aa49705fc924c0f1248f16ec10d4b6996d2479478581e303ae3db48a18f20a4633d1490891e91ea6088c17a805b06fa09a43aa86f50e463b0403c80d3098202ec5b491e51e16078c0eb8f6d1e42489626b8b778b6a169a5b4c6910d0a0e8c77a83b7076207640f384071e423db405f88758b6a086a435c0b1060e4894908924910ea) (q (ReplayFast.packedGroup 6 0xa3c7548f65023e3b141618f572597089c15d411f81ae4b6c8f28ef903923b8407c816d0dfe4b2c08f4b8586fa0f34787893197ea102a1e6c2bf0d961b1c1f383cd12620df41a483f907d224dc6ae8b851e120aec15c8029045a0be4783842707020f140af8eea970b24dc1f382bf0d224bac8bb8bff170a2eae15d802923852e1634686c925ba3cca498c3cd07ce0d2c3c688130ef20afc36586910d0a1b1c5c292e307da2eac498808323ca0e846158427064e0ae47aa52e3879a0f9c96b91e512614b5610e82ba97571a3436492d507620eac5d5835b0472179497952d58d1a1b2461592d506b608e49714b85879a0f9c348868517090d2e348868506960f9c1e683d706922e161a3893123ca4b5c1f692ed170a0a1496a83a718552e168f280830d961a4434283a1170a0dd408281b4a5db1a4434292ed25aa45dc1d08b84a5db1b2c3488bab18560eac1b94931857e3c2404282bb0572007c11380bf05f23c1478582c701423ada1e6c2bf054a0f3497892ed07da4bdc78692d9050a0a3c74d8f071e16015c06b91d705861d4475b880b010201343b683210cc624c478a52f988ee00e403152f79e0a3c3497ac68d0d9217949798c2b18ee08f496a52f387620eac5d5823d1a954bb634686c919124bcc78292f507564bb297ac6cb0d221a34364837325d94bce7868937057e0a3c1d88f0b1aba0b0c2078eb725e63c0a978c3cd07ce0afc36586c707f20fa449b8d5d25e23c341478f0b08560b0c75b92f381c64992978c6910d1a1b24782917725db2ffc96ec23d0bca39e21e6c3cd07ce4b741fc83e91aba4bac97683c5141a1a448bb8bff23ca020c34686c9036a041497785e51cf208f476b8f1aa5df0a8c21191d325163b041628f34a5db1b2c363842923a63b0c1628f36a5d7392c04186cb0d8e4ba421481b1041615d473352e984720f1c1dd8e9117fe4b9e1ad92e58efe1e9c96fc809224d4b768f283cd07ce1a4434292d707da4b7411c92e5050a0e9c61592d5078e321c1ad869d25bd4b968f280830d961a4434286c725c94b768f280830d961a4434286c725ba4b961d08c61185610a40d8820b0aea31b296ec69125ba0eac8bb8c2aa5bb479496b868d0d924b745c28c2b078e321c34e92e125c708f42f28c76a5c30d6c96fc77f0f4e202435f52dd8d221a3434286c9074e0ec41dc827b1ab617946a886071a954b5e348868d0d0a1b2464483a1074e0ee4142827b1d221794742872d8c0e39e21a5c6cb0d220f4c1ea834b06920d1c15281c519122ffc1d5837525763c3c5fa92d6838b1cb40e280a71d363c3496cc29505263c2c1608f04838b0afc7878ea923ca3be496c8ec501c2496c0e481c51dc23c940b591e51df2038492d81c51e4a07640e48ee100b2053c398873510161f9c3958757023e475c01f8f49050e3ce296cc2c505863ce41488f648e5b4b64787808323ca3be496e8f25036a474c0828ec51dc203340b6872ca5bb479477c80d502de1cb696d805700be1c2c386880b101a1d4439691d71e92047c76282c505863ce41418f64823f020c0e48ee1023e06dc0d841c98106072296dc083006600d47628ee1039304140e481b2a5b32fd405392d7880e3c3496ac3b107762e12053cbf50d96020c95d81b12582453c20380a7011207549058f6297eb0c2c17e86ec814f479495d86cb0d221a14053833b064e106c2058375074609ec5fd865117ea4b4e31b80b0814f1b2c36380a71d820c2c8e992d1a29e10ba960d1e50d221a1418786ed0616453c205840725820e8a967c34907f20f4a8e6c0e323994b360b7816d1daa474c7594811902620448db52cb8e5a203438652c99e12187c7894b4d81d22d328a4d1491d35164e27384971f11069625d84d5099e136c0d291e101be3e3c7c485731e2906960d285931e2d4b0e33c8654a56f0c3c376830b08164adc961830f0dda0c2c36586910d0a1b1c36483a3080e10bc26c8655053e0a6433c80e902fe011c8ac52c7899e0322962c2e505ce3d0a961c30f0dda0c2c8e0840b258309ec8dfd1bf0ca14afe2619286a57b0e3c20552bb820a470a95cd2b925763acc0dc8eb6a57707040dd8ed2a5733b5478181bf1d713b5e76b816b1ddd4ade95b830b229d4ade18786eca56b3ca40ec8efaa4bf0d1c92f5293a5263bac0eb8eeca5673c7c0eb81d91e124794779520d817648343af52a390161d72945d2a325163afa958d1791eb51c26042830305720af415f821d0e114abe2068320a55b02ec91b91d6a5571fec3aa52a99de63b6c75192a782da053a952c0d701a23a52951c2c705863cca950c747253f1fec38746ff80b61bfa94ec61f1e95498e0b781f8a44f131494346f180b202ec91c81548ddb21ac37686f1250d2d263b683208de345e43784a0381be02ea378c6f10dda3dca378c05b0dda1bc405880a705d621ac36486c70d1a1a147408b49052619c430191791df63aac32f85ef140605bc79484e106063d6c9139262a4bf0d6c11883d2a423204c3c64b498dda029c43580b10d961b24363868d0d0a19c43018b492422197c2f782d91e66489c92f4b498d1a1b242f2829b1d022d22908c303229f4a642034b49a2f24a7432f85ef169239bc90885db01c2010c8a78f84a53b0afc16091e91eb54a6e1818406a5330ec4205529781b6035c74e52959aa2354c31b8d5c9d03) (ReplayFast.packedGroup 6 0xb6493c82550e59125608f8f0b038a3c3c17480a70d961b245828c1719f60e04775815f00520af478482d924f209543038ce885633c1c02d811f1e16071478782e9014e1b2c3648b6f1e0613c467e8cd3160a230445f8c9f07e2305c0d08f0d0eb21d541d583b70f961fec5cc89a30df61d841588f09057a00b410e822705c2038c10981cb1da612ac660811d02323c4c24a801889e32dbc78181c510de3c1c08f8f0b1e1e029c348868518560e7c1db88d70196035c06f80d10426086c74d8f151d6e494404084f091af30ac1be805b05d2235c1f683eb126e06843ac87510f96202c393876d063a196c5b8893501752dc625d80c90caa03c478c84c11e29068602d81a091af016c46b831b0ee21fec3aa81a1a3ae09a40d08f0896df07144378f0700b6047c7858f0f05d2029c0ed840f01b6235469b8d5d23c216445b3d2691e2d21be7838f0f0d221a1477583a7070230ac60b41c5823e071495b8f0a879b0a1416c411f814e1a44342811f17ea0f3443791e51262453c20383a3065a0cec13d8b6f0ca24b4c5b3486f814e047c437840515e7106c786486f814e0f3408f8bf50d0a1b1c437832d08360cec8f48b6f1e122bcc13d86c516ce182c5b84af39e0e0bb493c85ed0c6e1944199486f814e047c387cbf5080d0f3608f8bf510de2dca08fc11f0d221a3434286c9079a3c3c5798331065a30ac38783ed1d1e35441cf828304f6179474286051cf1354634686c9051e0ee42f28e910c2239e2387c11f079a3c3c579832d18560c8c19886910d0a354413d870f073d354632892951e312bce1e68f0f023e1a4434686850d922dcc1f683f9162a2bcc19d83b116de0e7c141827b0bca2d9c3028b5e879b047c348868523ca0f3414483a71aa230ac1968e8196e60fe45794c2b98560fa41fc8d5c985732241f68c2a9aa31a341e6828f0d9217948f286910d0a0a241d3870f1aa22bcc63b8331190a184c3088c3b0ab6321a6a8c11f061e0d243b383d28e1f1a3414786c90bca1c3c1448685162a352c19883231ab218141a58d508ecf10448d0878c8e1f0cb41e3833b16de2d7c3088b70879b479408f86910d0a0e841e6832d16e61c3c57943cd8d221a141d0811f079a30ac6ae870f87f23dc21e6c6910d0a0e8408f8f7107da0fa4644411f8d221a1467e8b0506620cb41918cf9193e101c08f91e5079a0e848df43cd99f21a3434286c905120a3c2f28ce90c0a33c41a5c6030597136432a411f99fa1a343648f0f07e2305c786828f0772179467d861119d1029e3488685014e33f41a5811f17ea0b2c8f28931229e101c1d1833b04f633e4678865125a50b2e08f834b014e3c349058f0317ea3a0414a92bd0596268a08fc34b014e33f4348868d0d92047c7878f0d051e3c142f28ce9047a2e648bb83ab193e0dfe1f88c16823f33f4348868523ca047c1d08c1706fe1d9c64f437f9182334c67e86cb0d8e10a4193833b067233e40d880c90416337c2c38f77099a3dd42738cc0823f47941878cfd0d221a3434286c905120a3c1d385e5182e33a408f8c9f078e0cec67d861119f1047e15f8bab23ca0fc42088ef91eae3d243d082ed06fe46bc08f434b814e33f4348868d0d0a1b241a583cd23ca4b2c3878f652362327c1f88c17074e0eac1428b991e6a179411e8ce8a3630afc5d58f5323ca3bd47b292cb0d961b1c1d8842b182e4bbc1c082851e891c3e96582bf17561b2c363870f193e0ec41e383bb0856305c67d8b99068a474c945823925cd464e8d8835a8e1f4b2c8f28cfd0d221a1436386c9062a33e438783f1182e0e9c13d827723251c3e1898311057e2eac8f288bf117a3be47ab921305820b0c7a48f391d8a088c14981c905663aa4770876125b605b43fd870f00bd4b2e8f28cfd0d961a4434286c7084e0e8464f91bf982e1d9e1f88f70879b3c3478580a706963c3c46082bf079a02fc3b38f0505820b1c7848eb70576007c0504767814e0d2c7878f0b079a230415f828505263a6c06b92cb1e0e031c7878f0b05d222fc45e8cfd1e120c3411182b30ec21d7c3fd880d0eaa1dbc8eb817907e217b4270c3210cb6193a1e6c2e9014e22fc46088bd19fa0afc15c8f0905824b647828e9b050a035c783822305661d843af87fb101a1d543b791d702f20fc42f685ef06423c6432d865086970afc8f48bf5038a3c247868e8109c24af496c89a31e060b2e775816f1d3507165fa92c1229e3d8a053c6cb0d221a141a5878d10261d9c3bc81c517ea0f3496b91e512624aec1d18375080e09ec05391bf0dd9029e04181b1126209ec5fa840725824aec365868d0d92482c141833b03aa1794328808901620b2c05392e3047a39b431b8e7485972ffc73c823d05954b5e1e68f0c970b1a9c2c486da879b0714152cbf5229d07165c283cd06961e34409879f038a3d94152828f1e72104497a42a5879a3dc20e2cb85079a3c3c8f28ef9057e2eac7ab82a525ae0d2c3c688130ef20b041618ec503923b8407c81c525c70d1c1ad4b85879a0d2c3c688130ef20afc1be8349170a24c45d58f57054a047c7a48f7124270a141448f3905823d9208fc37d12620afc5d58f5700fa3dc408f82c1058a3d9476282951d5203948f28ef9010606d48e9802b1e4a076490984bb019212b417f92dd9efa13147c14bab81062eaa08fcf7101060afc79c835b0526)))) (q (q (ReplayFast.packedGroup 6 0x4cfe7128f5725ae4b3299ed2b1098a3d8299bd2cd266d4cee7c091790ae63df299cd2b10ae63d7a99bcf5705e23e0a99ac0bb26671c7c405870b00c54cc678f81b91db54cbe02b816f02a14cb605392c91e314cae30f84a4a6531b542b98aaea59b0bbc96653278c3e3572992c2ef079e005400b81ad093a0aca991c6d501fe15cc0d4857d0b3535762b78cd28c7318d431c8d5ca64305bc46b531f82de2ffa98ec2c11ead4c6e38f80baa633103c1e78afaa62f4b641748f56a62b02ec8ef871f10161db49658f5705823ce2989d1dd01754c469178f09044647b2922c4c324894c3e05d840f23bb4774190530d879e333a985c4c3261345e47be5307a60e0bd417b8f48a60f3d441798f82a60b45e47c55303881e34f297bc70b25ed4c06301846ca5ff1b541e7856d19b14bf630f8cd2a3db47b41355295898a4a5297dc61f1ead4bde234847100c54bd609e85228feb203c3fa8682a5434a84979c3e907e23362611cc231a7a0fe464b419380a20dbc0c98140a5db015c97643fd879e0ff2978d29f0ee1019e02b8066a5df064c0e752ed806e017a975c16f01aa0b9c57052e99ec20b347a052e780ae476a96cc2ef05ca3d928e3c057238d4b5e2ff8658a5a7187c7c541c9806600d475e81c91db14b3617b8f60a597103c19052bd8b6213ba570c05724861f2c3ac82690026001c570524380ae1c4c39b9242a397131c8e55237a46e09ba950cc6707da303a94ad1791e51471e8e3871ea51f130c8bc8efaa513130c05d52779eca0e0477a526f85fa102a90fc0ff03be01f41e78381034e2ffc6b0873ea4270c7c64f51ff8e4e0ab43b2c7cb0ec946fe17f8658a343468478c42cd844e0b328d8c53702c146861e78f60a3370be47a142cf81020b3c15c5167a4ba02ea8a7c72101753a3e17f866e9d033d4c1e78f649c4b02144364d5190de105a166c085059a0aea678d2a103f1322663f83f91d110d2e3468685069531860b68ede97ff03fc0a74b9985fa101a5b9c07d05592dc63c680ba96cf192c36386c916cd2dbe8e1810503a92d9e265866e962b0fb420849a385f20af249bd1e52576067249ac8150f1f203c3c748d780ae03540ec81f9029e35843a348d58fce1d8a0d8c6cb010606c48e1810503aa02248f292cd1da205c4776489fa4163c2a437c4f10f4521b6116830105791bee3e586fa900347fc0fe478d8fce1c923aec6690ca91ce620d84048e5b466c3c644f19006200224ac72701750f3678791e51df10ac677b81c5a3ca3c320d2c7bf0f9e206a0bac16b06b9047e1a3835c814f029c08f81c502ea47941588ef9079a3c940ec80591eca069436581b5036200a4015810503aa13c47ab84950e5a3e0c39c84bb098a12b47be473985ca01f4944472d89b21b1c36480c90caa039c33c44959eca3d5c172807d01b6069406384ad1efa12541848f4924f2088c2f682af0c9e1d7c32d928e892b3d947ab82e500fa036c24a8f8289e3479477c81d901b6016415e80c705c60c142548f831efa01fc24ac4c524dd0f360d282b123ca3be402c8f65036a06c48e98029005604140db8ec51dc201e4068803b01221c6438b880d10161c843b7875d079a0af406382e3060a12b418e8f831efa19842628f7f0176450c0f38f80879b3b1403c8f651eae0b94157822304423d2479c82851ee10dfe7b286cb0d8e103421581b50362474c0148105036e3b14770807901a200ec0488719101a1dbc18d82e305ca0af47ab42b1a3ca0694365868d0d0a1b1c364837f079a0ac424a842708560f1c1dd81b523a600a416e82e1057a0a1412a83050c0613c43968bff19120d1c974472d89e20fe46438c770c0e31f2278ccfb19d2181c67843cd834a1b2c34886850d920e9c1d08277243e0a141d882d910d90dfe0d286cb0d221a14364840d10da0c7c1d383a104ee487c1e64175838a3c3c2788175063f1034615837f19f905d605381c51e1e13c4158811f1e160ba436586c70d92125421381751e1248bc39682d91e0e0a4c1118e9b055e035c0d0c75d22ce0c6a0bac6c70d96047c0e28f0f09e2125421581eb084e0f141dd81a11e160ba405382a306020c147838f1900b6235c437893517fe2834644834707ee0e041eb831f0f1a3c5440991430e723c5c26391e101ae05d2437c2e907f20fec36a889f1e2e0c7c8a18f1489e3068405f811f1e16071478782e9014e1a44342837d04ee3c1c1cf83a700b60ec41dc83ab076e13c415183051e3221bc781840f1aba1b545b3486f9e323c2c174821b11ae21bc6ae83fb0daa3c5c8a18f1511aa0c7a46bcf191e161b1c3648cfd0daa3c5c8a18f150cea22fe3308cf890df0fb45ff8e91068e0f5c3c688130ffa44a42a28e2490db2c145b983ed162913c602d8f09245e088c93b91d68343071408f80a709e2068478344f19e1e069436586c7243e1cb42788b0516e60fb458a83b1084d13c636586c909e11cb678786cb0d920ac4278c2d9050a3c3224acc2b193d0ac67408b048343029c08f81a5038a1b2c363826505621034213842b07620f1c1e281a0834b1b2c364808501020b7443641a180b6047c78581c51e1e0ba4053849509e2322444f8c6103421d44405876d0636032c06f80c91e2a06948a18f190daa3c5a278c495023e3c2c0e28f0f05d2029c36586c907f20e045b98e911dd6057c01482bd1e12) (q (ReplayFast.packedGroup 6 0x32417c8f5d26a611c49805353a6ce120c6c95329833e1b2c07980e501de4e6479581d103764ca2974c1e100f6015c05d8721101a1ec43af873d26ce3e4497491c901e60f3c1119325093e22d40d582ad011e06dc15f80a31d9d1d2e17f86550cd20cdc7a68f5d05e6088c9a9424183c200249b3807b00ae031406384d9260e02ec38f880b0e2e1c2c3a584cb1f1e3e4436a8cd9079e3d749cc82cd057a0ae40198f3d003e00a410e82bf25da0904048816906b2046c0db81411dc94f061e793bba64a06ac2bf849ea66720343d8400980124ccc9b9538b810a0be40645351879e22d2999c4d700113d669c5849e80134d9c03d805700124edc7ac8f811e92078c8bc8f7d27764c1c7c180bb0e3e1c84405880d0e161ec49998431002e4e2c2389350a7770bfc32a8659066e17b47ab847905da4f0a9dbc4bf097a4c127acc1e100124d9c03d805727924c1c05d87250fce1f1c7ac8f4f1ea21b5466c891b0b360f3c2d88f431e3a0be49dac0ef01913d668bc807b03c2015c05d8721101a1ec49b38f59276a4edc1e78cd92776078403d93670e42203439e83cf035a03dc986934b03064ef629d8160a76f1c943f387c70e4220343d881e126ce01ec9db92e8a76b11c403d81e100ae10c400b9351a6a211a27acd1790e4220343d8873d0e3e202c38581e126ce01ec02b93bd1eb20f3c66c81ab035a06dc002806102d24ed49ddd32b27814ed698693bb1ef13d668bc87250fce1f1c390880d0f6207849b3807b25d24ed436a859b1b263d6417c92f7066e127c2738e4e9eb34ac424f847f095e3d629ddc0ef27754f260f0936700f6015c17f86550cb2196c2f6833727923d3c7a1847905de0f3c05d8cd919521c7c22f880b198e1ed42c484eea793078403d82f3278f11e49e1c05701761c7c405870b00c6001c8f64337810a0ae419b80c8a66303bc10a4009a6ce01ec02b80c5018e12ec9988f8103c645e426c8f7d260e3e0c05d871f0e42202c40687170f624ccc00493c31eae4f1630f84b109454f0e16782b91d8a0afc2598094a6674cac24f8f5709660b3c762533189764d9c03d805703c2136498380bb0e421c9440687e70f621f1c8bc9333277e4cc49db83cf265633649e0c6d51f154ede9da86d50b36138c6ec53b59f163d7c24f82cf09663b32998c05726ce136425d807b03c24c1c05d93bf0e42203439e87250fce1f1c8bc93b5266611c439187fb0eaa10c400a8017035a0f3c998852508d617b4135533183c212ec06380c526e2167c77f8f5f057a14ec9db9330a77f1c84406875f0e7a078403d91c925d24c949df53b583c212ec03d8f4f1e963d4436a859f0b3614942d685b126463c749da8ef0a66745e4390880d0f6213749b386c70d924ef49df93330daa392c6c9845d1c8a18c43378e4ea667078425d80c7018a4d9c03d9332a77f1c8440687b10e7a078425d80c1018a4d9c03d91c925d2127c1e784af096606ac7c38ecf036e013c04f5333a6663e2c9958f5e8b3f1b542cf53bd8e3e202c385938aa777108c109530d89ba1b1c2df93671f263cbc97485b126194ee676282cf1ead4ede014818302c14ed60c180c10d221a140b2821b08460e7a998c6910d0a4cc40b3816103120e7a998c1e1018e031403d802901ee040c15e81ad03520f3c99853b3899a03229d8c0ff265d4b467c1830b080e1b2c363914325a14ebe2d586910d0a0bf4203840b083614dc1d153ad817648e40a852c38d8e1b2418592c2a7573dfc8a18f24a753067c0eb92931e4a4e9e1cc840aa4b3450c9058f7e895b021c2564cfd8cb633f431b8cf3a4b233ca9d2c66123bd4e8e31d8cbea7430e0430f8c16a73f0bec064539d9e42450c7b5539ba732450c78f82cf1d714e6676582cf1eb94e5e7b082cf1d9d4e5618492c2a727103c64f5391a4f63bf29c7c05726a14e369348f00a6e3078403d9370a6a7015c9a9538b80ae002403153898b5a13ba9c3c4cd09b63e429b3d38326cd4e1610e91eca707135c9b9538185ee01ec0f08f4324d2135c77985ab01fe0e0429286f0a6ff16cc2d352e98e461fec3aa871f10161c2c7b0808510da3d441f3930700ae4ba417c821f25da0af4134816900520df41c0815f1e014df618492d6a6f70e04570537985d20bcc7a253778d8e1b24182865526ae19e29bac4db26e714d42d5537181fe0e043785367a2f24d9a67cc63b19f10b3e17c82cea6cb0bf49b28406a6df0df4205536d810e132407980c89f0702c47c1535d81aa035c9ae8f28a6d7060492353699f121b1c2df8f290b62339297bc057010a21b415e8f4b005a087411382f51e7602ec01b871f23da202c2f692f6a6cf15b42b78f8aa2d30c848b491d6a6cb106c7bb533380ae21b415e8f4f044e0bcc9998f3ea6c7035c0668ec0a6c31ed4275535f8b6222da9aed20b1ed14d6e76482dd26330b0c98c53578d961b2404282b9057a03241139356a6b3196c19052ad9f1e01ec25e93591ebe0bb495653599f1e12f403d808505721c241968f6ca6af039c1705355810a0c1415e802d09aa12b29a9c65926a317b48f644a9810e13542545333817600dc999534f8b7614029a6cf5f1d7e3d742b98b691eb54d2e7808f8301fe0f3c0d653499df23bec9a3d32526554b4e36a92d2a68b1ca405d53439dfe15cc77d53419f2615cc8e4533fa67e0bbc17892d71f05) (ReplayFast.packedGroup 6 0x499433a9367033e135c97e928d093d4c9626b866926ce499426e80090d8e1b2433a8f5922f24c1c06380c500f6015c9928f831efa198472391df0c3e0afc15c8f56a64b4d9c93284dd00121b1c364867509ae031c06292e9057a0ae410e82bf25e63d449d48f4ea5e701ec02b80bb0e461fec3aa936723c24bcc13452e980f6015c05d8721101a1ec43af873d0e3e202c38584dd00121b1c36492650cea4d9c0cf92fd2752127e8e48f6123424c949748cd509ca127a9d4c6610daa393a7acc4dd00121b1c36492650cea4d9c7b28f6f275245e47b493d526e63db436a93d303c201ec02b82f701761c9c3e587e90e4a1f9c3e38721101a1ec438f880b0e164d9c36a859b0c9213a42738f58a7ab0024042886d1e8a0bdc0f0936700f6015c06384d7057a3db410e86d523da4f4e72586311c9d499626e926500124f4626c92c2a4cb13740049265250f13649ca526589b249948f3c1e103be479a932c4dd27a21364004807b00ae4a1c7a4937705ce3d5c111938f0cb2193c06180bf0cb6477c15f82c305823b149328f38a50f137400486c70d9219e403d805709ba4f4417480bb0e4220343d8873d0e3e202c38584d926ce193c9e983cf25d206b466a8015002613949c7849f250d4f4e26e93d109b21954182847927994f46004807b0d8e1b247b281e109b24ddc9be8f531e8a4de4111938f0cf2193a9e7c661263d4e5636386c927294f3603d805701761c8c3fd87550e42203439e871f10161db438593671e863d5c9e180630bda0014003864f035a09a432d83e906414f2e7be861f1c8d4ba69b3807b00ae4ba29d4ce811ede334c66c933f8c663352991c1b7013d4c7e7278e470c76390297dcf65277e3dba5ffd2c505da3d1246bc6790ca100269b380091c4a0bec46b84bb17fe4b5c97d8f83098a496407980c9123618f448952fba3964c8a92cd2611f112ffe25d84c1097a4df48e448d780120bec5ff88d703c24ea490592590cd1235e5ff800905f638949b3807b033e015c36592fb2416101c205840d06fa0e6499f92d70162235c17880bb0e461fec399931f01e64db406480811226074430f88431e5206ec76448d79eba3c7c77980f302de03fc06488d7010206ec75f533f80f6015c98693b105e202ec39187fb0e66132c98fc0571e564c7c77e52fb97fe002417d8e2526ce4f1496b93af267e4bec9e453af9efe3e0c079936d275e03229e4cf611eae3d7436a80f3123603229e2c4d709b24c349d8874b25fa4efe1e786d519b14ec626c84cb1f214c362658f5ca5f70f3c66c88b50daa03240798f90a4ab136c2678f8e97ff002417d92fb17fe07840ef93a92416479e33492551df12ffe986800905f6102c1cc837d23ce482c1f392fb1c4a2ffc9be8f82a61b4bec004930d26fa4cfc9c18f80a75f4b4c7be533f9c4a4c8e9b3938325fb3d7c7c99179079e4bf47c5530d80f6015c97d800905f64cfc05d8721101a1ec47129367275e4c3499153afa5f64df4004530da5f6002417d8e2526ce067c98680ef019222d448d86d523414c3639287e70f8e160c0048e2526ce4c3436a8cd90b360f3c2d88f1ea6cb12cc47852fb80120bec71292fb07ce482c20591e727520df41cc84d901622ffe03d80571eaa0bc405d87230ff61ccc77b8bff02de3c8a9a9ccd9199e162466352fba5f6135c33452fb8012389426c933726ce01ec02b80bb0e4220343d892fb26473d5c7c19179278a3df297dc0091c4a136499b807b00ae02ec39287e70f8e1c84406873d018213749b386c70d924efc94692fb079e334c66c86330cde335297dc4d71ebd4a36712807b0daa167c66c859b0a4a0f3c2d685b125624c8c78f8ef30306058410a80f725194ba60d6800500c519a60f081e31f010026348868500120bf4203840b08360e8c97492fb26a649a4334535385fa02c48e584c524f64db49348f8aa5f712ec9d793b6a5d300249b392fb25d24d4c05882fd080e106c7ba917901e63dcc06480851226187c7aa535385fa101c20d875d1ee94ba697d800905fa101c90593670d8e13749d785bf25d23c747a785b11c6e38c4488832b0caa38cc31980b0a5d3482c25182fd080e0f9c9748f8326030cec32a52fba5f6002417e84070836132c7ba52fb8012482c97d938309454bee00484d901620bf4203841b1e8e4e0c974d2f709ba0bf4205837d24161b1c2df92e926c94bde17e84070836482c79152e980f6015c17a93670b6238dc718863b246f48dc05d44a383c6075c796424185da475a004c00904823dfc25184bb0eba466e8bc92dc894700241208f7f00f6015c2518f81275613340eb875d0b564c1c29280bb0e4649a43fd8ef90e664ec2251c00904823dfc079936700f6015c0f1919b0eba4c1c7c180bb0e42203439e87b122f23df496980c905f23d5c30f932b094600542bf81a8a5a7021497d89128ebb0bfc3ae519b801209043a5c4cb1efd0906004824109764dcc33491cb1f261314982466989760bfc32a91790cd23e3c2618f8884834e0c0f0800926ce01ec120874b25a63d3c7a68f510daa03cc66c891b01920f3c8cd52d383c201ec02b800904821d2c98380bb0e4a1f9c3e3936722f24ba497b83cf19a64b4c66c52f7a2f2078403d932926024ac417c92f6a6533e3c7af80f327154c0603d81e10e964d9c34686850daa167c48d85252652))) (q (ReplayFast.packedGroup 6 0x49a421583a718474a8461151c9802a12ec00493670d961a4434286c72392472c90e924f24e6131499e808510da4c148a1842b252a45e493483a71efa49f62078c22a4e74dfc7c95255876e0e7a927c015093e3e4426291791f1148769278f6ea39300540048f3d2562130c9ba8f5e9e7b12ec9bb4f319ed63d4c2cfc30526ad005600480150b3e1bb200bcf5d0606005a2cfc015093e0024185840b1e623cf4267865904f600541858009093e47242cf82e51e623cf426786550cb6101c206862f07ce01ec02b92d11e9e078c9894f3da50e3d32798d1c90b3e0b9400a830b08160df4203840d093e01ec02b91d70eb21d443e5880b0e4e1db405d832103c6196c92a86548b3f005418591c9093e005c26792d72392002424f80150616005c26793370cb217b42548f5b08160df431783e700f6067c02b8f4325a24b1491b92732469005e205837d080e103402b8f5d010a21b48f482bd1e9a0afc10e82e7243900568e4849f00124d9c03d805724fa3cc4712931701761c84406873d0ebe1ec479e859f253a3dfc7c191791efa4b4c30f932b002a005c0d482af036e0afc1618ec501ce028a94ed3c5262e49f403d83cf116a06b40d5929d002603ec07f81b7055a0afc16182c124c24b549a493bf24d24bf296acee91d9e3d0402892f8a53b336466986c70d9219d499f8f908b3f3cf424f927d00f6015c8e480091e62389498b80bb0e4a1f9c3e393670d8e1b247b08f57278a167c2d592fd25031b54338865f1c9d167e7b093670a4a14d42cf92fc9e7b127c93e807b00ae47240048f311c4a4c5c05d8721101a1d7c39e929d1e7a4a047bf4f3d893e00249b3807b079e22d40d681ab002603ec0db82ad057e0b0c16092811dca3b2c79e939500a2030404e529d9c4a3d74940c4cf26f93cc624f927d23924d9c03d80571e624c1c05d871f0e421c8c405880d0ff61c2c3b6873d0f621d54940929d1efe3d247c191791efa05e499585ed086645147bd529da6ce127c15193c5260e0f3c669926125aa4a747a852d5893e49f403d9367079e06b400280f719b2015c8eb817900be0df4974816902be4d2a940c49f24fa01ec02b8f31260e02ec39287e70f8e1c7c405870b00124d9c9408f7f0e963d5c9ab80bf251a45147bd803900c611c423685010a4a14d42d685991f014a3634686850c054a06798800926ce1b1c36492811ea24e0c9468f4ea503127c93e807b00ae3cc498380bb0e3e202c3b691c900124d9c36386c925024c0c04292d5268e031c2f6932525d2392c31886711c9d4ba631d863725d2334a992d1c900f6015c05d871f10161c2c992806308e24f4c23653039e62472424f800926ce1b2c363830d1ec24f149c092fd0daa246c06480f108564c0c78f52818d8e1b247ae86751f224d1c2f69281263d4d1e04280bb0e3e202c3b6923723da0df410e92a105760afc18d52d5810a4b548e452f981ce0272979c2bb057e477a96ac2bd25aa0ae2798c49f24fa002403d805725e64b6405d871f10161c2c9a38f311e92088c9c7914525f23dea798c07b00ae02ec390880d0ebe1cf426c91c926ce0f3c66c88b5035a06ac00981b7055a0afc16182c11e62138602b80bb0e461fec3aa871f10161db48eb938f07e213829a3c49f24fa01ec02b800925e64b6405d87230ff61d5438f880b0eda13648e493671e9a3dfc11191d7271e0df432792a126b14bce26c800925e64ddc7ab52f3a5e6127c93e84d9239200249b3807b00ae1a4434282e901761c7c405876d26ee4f3423893470cb60c84965840d25423c7c1d3839f01e24daa9a3c4d9268d49f60f081d7275619a2798cebd24fa3cc29a3c655017e140a979d1c9093e3d347ae8f7f05e6021418282bd0572078496ac21d057e4bca8e4c00923924b54376533786064d5a96ad1c907ce127c0048f6b00f6015c31784cf06164d5c20586591ea60df42f692d71e8a4b441768f6d03c648da8e4c49f00123dac9b3807b00ae3d940f091c91ede0bdc05d8721101a1cf43af87b1249a4b5471293471ea54b562658f651ede4d9c36386c926e63db4946c6d50ce2392c346868524cb393c31891e78c0639128e4c009093e3dac267937d093e00247b584cf1eca07849b3807b00ae4de405d8721101a1cf43af87b1249a4ddc7a98e812775127e24f8f87898212f49db937523913d661e78381181d127e00492650dda137400486c70d92499433a93671eb24a347c38e252796127c9d4937325f9127e9328f871c4a4cdc03d805726ce137400486c70d9219d47ac93cb03c202ec390880d0f621d7c39e871f10161c2c0cf849e9f0f4a348f39265260e3d6426e80090d8e1b2433a936700f6015c7c38f831e924f2c33093cf010a17b48ef91ed057e4b527c3d265260e01ec02b80bb0e3e202c3b68f5909ba002436386c90cea4d9c7c386611c9e3354974c3ed06413e1e974808524ca4c1c03d805701761c7c405870b1eb24a347a8932500c611c423a8f87086a119c9e9c5250a764dc4780532580f6015c05d8721101a1cf49b38031000a001c01981a925e63b3c0db82bf01494ba693293071eb24e0c974528d9eb2137400486c70d92499433a9367264a389499b93cb03c24a329e5cf831eae19848bc93caa51b01ec02b80bb0e4a1f9c3e38721101a1ec43af873d0e3e202c3858e250182137400486c70d92) (q (ReplayFast.packedGroup 6 0xbe404181b5020a03dc8f28009014e015c00b8b6925524ac49828f4b1df63b8c11186d5070205b460e814f05521cd457c87e7064a1d5c646863104e14aa604181b5020a03dc8f28009014e015c03f84c50c3e3d0c76d8ef302da0e040a787350fce1c9405d80d5019a3c7c8e98ebe96d3002400b8083036a041407b91e500ae3d847c9928f00fa472c39a87e70e4a2da405d52a7a4ba021417c82b9065f0cbc0644b6981aa03345b4524f8d96493a92ec00926591c9e00480a70e4e497471293b1261a187c8bc84cb1f11499677993211e3d4976004872724ba005c06380c50fe24c1c93291e5036a00a407b8105057a45e491c84cb239149962658f14a4bb031c0628009014e13349c384d31e2a3e240da861f00520af47ae4727818e03143f8800909ae005c9538e25259a49748f281b50052041493285ed1c4a4b34004801701b212ec053805708ba4aa403e80bb0e3e1c9c40587cb0e161fa4962861f260a1b5432e8648a58b036402b8f011dd200d40b6847900c14aa636386c909ba19bc7b08f5f0daa197423c8dbaa54f002426b80170fe24c1c06c80c7018a49748f281b5005203dc08282bd22f248e625d8009014e015c91c807d01761c8c3fd8733251e187c7a58efb1f0e3b8a947c0571e023ba47c38f50a47312ec06380c500ae017424f8f431de601fc1c080bb24724aa292ec0d90976031c0628009014e015c78c917925923c4c16682cf057201fc7828eb7057e02ec01b84b324ba0252938c1e51e023bec92bc61f1de53e1e1c092a696d33cbc8e98ece8fe3002436582ff16d21d7417f80090d96136492b84d90fe2002494392711f0e4a3a938c2ff24e21952947c2ff09b2195432c85ed0fe21d748e4800900ae1a443429383066e0cac00b8c23074e479478382f326214a1e0418081010e3adc9b28f12a4e30cf49cf52658d221a141408289074149661798f428fe30bfc00486cb0fe22da6787808323fa06d408284d916d11fc63ae82ff00121b2c26c87f124af3c54927c08323fa06d40828b6996d203223f8c4d926fa1d748e484d922f20bfc32a86590bda1fc4177807d0012015c9b98017276e02ec38f880b0f6a493c9e38f4aa49f196c3ae91c90012029c24b847909d5472600480d5019a03647958ecb23a63c528cdc0351e6305b402f47f18eba002436587f11c4a3c2404191fd036a041426c939f16d3039407781d48ebb133c3ae486d80123c3c7ab808301591fc63f882ff0012136432c86550bda0cdc9588f5d1e8601fc25e82f308f24e0c00b93c28fe3033406c9398893f00247898f5b015b495c0da401783ca07a477f91e51e2d002600480cb01ae036400b80ad26c63dac04086ed01730c2c96340ad802e002406a92f6802f002406c80d701aa4d9c00b80b9015a4e7497d8f6c815b4d9c00480d7019a036400b80ad0fe20bec24f84cb275d1fc605c93670012035c06680d9002e02b4065868d0d0a127c7628f8301022da47be861f1c96132c06483291c8e18dc938449f81720a8c9b3800901ae033406c8017015a03541e78cd322f2127c9df861f25fa450c794449f8012032c9b380b9079e22d406a80d9002e035c06680ad09960324194832719aa325c33287f103571e9c3d2841681734d9c00480d701b2005c06a80b926c64e747b28f6f1ea602047b6886d0daa3d140d585ef1c8906ae00480d70172005c9b180811ea621b494640b9a6ce002406b80cd01b2005c05680d527364ee405c8e2505f63d7c26593c88173002406680d501b24e6c00b939726ce032c346868501724ca436a8e4b12360324194926481734d9c00480d7019a036400b84cb015b3dac7bf8f9127320f3c9df8cd31f1e187c7c484d324b1005e00480d901ae032c9b386cb0d8e005c267875d1e624d8c7b28081079e03241848f45015a308c6078427251e49da056c017099e1d7400480d901ae3cc47b283cf26ce032c9b1808101920c247a280d51e4202ac056807b00ae1a44342837d074e0e7c8eb83b103024b143ac40178012036406680d701963dac76582ff0102005626c80c8801300240d586ed0356005425d849f001218bc18584070816196432a840d06fa196c00b919b095209ec1f380b925a247248b492bf1e9d45a602b9168a3933da42618f6ca337002400a81ab09764b0a00bc62f07ce12ec7988f3d002e12a47ad84c325a23d7a0d5c01500124d9c36586c7239206ac8e5921d249e466c1e78cd319b218f47c9914308563cbc93dc40f192d466e00a919b0357005425d937d002a12ec0d5930b26e63e020d5d27b00124d9c36586910d0a1b1c94381aaa49b308c5c8d269074d06ae5c8936723920f3c93d924d002a002436586c71e9e06ac6078c230702109c77f928f878a14ec0b241ab879e4d9c7a780b7017201ec02b86910d0a0df41cf91d707620edc3ac8c970f96103c3a18f2d035603c40db82129723005425d926123920f3c9b38cd9002a162c6678595198e130c95f80090d961b1c96a8c0f18460e04213842b0416083c1dd928f14b2266c5c8815f0236040c77152d58d221a1429d83a6a58b1f2c1098743036e06aa94ec2c3160149ee8e480150976127c00493670d221a147bf9395079e3d348bc8f8909864e4493d8381074e303a926c01509764df40048f65093e3dac00a93670d961a4434286c7249a130c7b69287a286) (ReplayFast.packedGroup 6 0x2e405580b50126002402b8f071e16072404291e906060af415f8407081608748f841c9801202e405580b501264974784830b080e102c206837d22d2196c16541b1895221aa05cd1790126002405381c91c4a0c1c203840b081a0df41cc80b923924d74168808323fa06d443681b701ee482c3ae92650c3e02c205cc09303920c1c2058399071a101c71286cb0d8e0ac424f808323fa06c4435842f040e02e49e880928363127c04181b501ee47f40db809308160df4203840d0012029c02e86c72416493c0d8893724ca0bc415582a70162266c4ae875d09b60cd42df8999134a164c4ce449f8126101c00480a724ba3c2417282ab054e3c2c26c865506560cd442f42b181260724183840b071a101c02b86cb0d8e1bfc04191fd036a4aec07b8709085e081c06484bb056202ec03e807f093d0ac6049830708160e341be80570e461fec39982b118c2053a158c093060e102c1c6800905611c2604181b501ee47f40db809325760c1c205839906fa101c2068e2500ae482c92781b124ca030425d807d240a02ec76a8035238d1bfe04981c9060e102c1c680091e19072604986910d0a072416891e510da0c965cc926f08360e8a168c0d701aa024c004889f1e05072604986910d0a07241718407081610341be82d1010647948fe81b50fca0e8c0db802901ee106c15e8bff24c90b4604982e3080e002478382e715e63c2a0e4c1c501261bb416884bb0392020c8fe80932576071418580c923ee4b0a168c09303922fd404181b501ee00a48fe81b723ca024c02b840708161f9415e840d06fa06c4932807d01761c7c391880b0ff61d1439981f9029e3bb20e4c1c501260f9c0048f0b1e263c1c0e484c3098a12f478b92d11e2907260048f1300fe024c02b80bb0e121c8c92e8f090ff60c2c3aa92830815071604980090d221a1417e84070816106c0e283a2812700240e48f0f010606d4015809309563df2049c00903920f347878083036a0414770816d064a21b496d80a700fe024c7a48e251eae1fc430f8f8305a24b9c0f381d91f023c94270c4db22864e52168c4bb26f9024e03f800903920f347878083036a0414770816d23fa06dc192886d25b61bfc386880d0e320b440f381d91f023c949d591d31d8a12cc04942d1864a07247b28009079a3c3c04181b5020a3b840b6886d0dfe1c2c40587310e3e0b9c03f80f700ae02ec0a884bb098614942d58f80839345e400480a709c20724712925d23ca49c427081c91c4a497404181b5020a0c9443691e5259a015c1688efb1dc63d6c01a816d00fa471c05d84bb23964dcc7c542d189c20724712925d010606d4082832510da4794966805700fe1c9c05d84bb05a11c9e00480a71c4a3b9402b871f10161c2c393861f23363b6a393c71f10161c2c02b919b1dd1072600481c92706005a0e4c32509c24c1c7698083036a041443691e5254e138498383251da6020c8f2886d036a00a407b81050e4e1a4434283a716d20724168c4c3098a12f49398f9083932eac03f8083036a041407b886d23ca015c05d871f0e46202c3fd870b0e664a3c7c382d103923bc47988ed885a301fc02b80bb0e461fec3aa871f10161db438b82bf0012029c18e91e10c624a848f6826f092e001c10f8381012a3bbc1688eb49f0f015c77a8edd1f0e3d125b4c083036a041407b91e525522da2769c0091e3249747858f131e0e01fc2628ed32473079400b92691dd53b4e06b80850012029c02b80bb0e3e1c8c40587fb0e161db43aa8ed31dd60e0491b82690c6208749794ed381ae021400492390052040c15d82bd1da60afc05f86ff063a0c6c0b481710cc2103478192471e2948e6042800900ae48e4976805f1e0a00c401c8227005e10d4788523982d24ef2772d2571e0133667b48f530c3e3dba393c0c7057a48e2270c4d926fa136419284e123ca3b9419284d909c2020c8f291fd10da06d408292b1060a03dc9bc8057249616ac2928cd91e863bc476c8f4b00fa05b40a887310e6a202c3f3870b0e4a1c9c05d4cd989b2492c2d3832509c2020c0da802b0d8e1b2466c864f08d24b1627b867899b3136492585ab0a4a0c94270808323ca47f443681b5020a4ac418280f726f2015c2f68cd902f201f41118759271e1f2c38987370e4e3bec95fc38102a91c9e3488685074e0c9400480a70d961b1c25e849b0e4e308c8a1842aa4970c9426c84e1010647948fe886d036a0414958830526f2015c9258f4303923bc476c8f4f00fa05b495f91daa4970c9426c84e1010647948fe886d036a0414958830500564de466c92c9258a492a964c64f0d8e1b2423484830cf14b16111807d00ae17b49c7817909861d6477f8ee70f960e040b69242a5631b1c3648655019219e48fbc6cb2561336676d91f71de513869bc80091e263c1c9b9800926ee3c2411180a700fe3c2c06b8057002e3c5c922938f09c2193c32d91df055215ac66c52b181e2039c0ea52a79e96492e77d8ee323ef0e040b68ae09dcb00240f281db002e2ddc776486d81aa035c92593628fe34b6498b8f528e4f47247a68efd1dca05b437f43258012029c3f883251f061c9c30f93088e4f0c9443682f91ead0c963f88727064a389417d924f24c24972192d1790fe24c1c39386910d0a4a9c8f2924f074e4dcc1924b6980ae3c047b08f5103ca0e048fb928e864b))))) (q (q (q (ReplayFast.packedGroup 6 0xb2e36385bf1ea63c7c7af8f5d081e15cc2d88d30838b1b1c365808b08561a4434281d10596136c2d58537074e0712165c6cb0d920b7436385bf0e4e0f3c165857314b232e46678c971602023c0f98eb88e4f1b1c2df8f531d7e3c7c7af8f5d0966103c2d88d1a82ff4de40f0807b00123a847568ea31d4a016c06f84bd079e088c05d87210e4a20343f3873d0ebe1e6c15682bf05860b0474a8e9f010201340bf91cd01c63a5c04e80fb036e069a0bfc3cf03c2002474e817f081e136c2d583fd070214dc74c47098d8e1b243378f911d9e12cc8b746f78c3e484a24fc05b243d0cde0048ea11d323ac48a48eaf0702127a167c573277e1c220e2c6cb03a20b3c1e780d3066e0e047a68f1d038a3af219bceed1dfa071475a42cf9eba3c7c7a18ebf1de612cc0dd838114810b2e7668f2d1f1e07160dd84b314a905fe36385bf001245247578ead1d3a16c466740d3982e1c9c607408b811600240e2408b866e022c04282f900121b1c36480d31d523e0c07580c9270621b4946933b0e9619bc32e931e81a701ec19b808b010a0be415c82bf059e0b3415186910d0a1b1c36481e1270621b4069817f074e4a3433782cb1e963e347c493050cba17bc36a8e8885971b1c364866f0596227c44586f707024c7c32e8f4c9117222c3bd863b0c62323244fcf5107023e449cb934109663112069c00901a63aaa436c0f30363132c064417f8116021417c82bd270600a416786cb0d221a143638295073e057c0bd817f03a610a495c81b110d9034e0048eb1098a3a8402d80d29117317c63e8497189521b65278a3b07da28f239ac0f327650cde04584d905f20cdc32a42cba6863bf475a84b3197237641fc8c4481a700247508ead1d3e3a54179803d0966034c04ad1670129022e04582cb24723c3a165c1e103be19a4158d2691df1022e917800905620b2c996886d0fca1a4434283a7054e0f3c0458f4b1df63e3402d822301fe0e0460e8c170daa18ec7c5827109ae16ac3ac85250f961cdc0aa408b879e1a4434283a7054e227c075808b0ade334c772861f07023d4237bc57326860e047a7408b879e222c4468c0f182e126c2b98ee50c3e127407f8f511f26135c11185ab0a4a4dc40aa87350e661f9c3fd86f70ec61cfc00c82ad034e00c404582bf036e027476747e58fca3aa249bca3b07e2294244fc0091d423a649d08eb090db0b2c99686910d0a0ac41d382a700123a8c7ab8f431de63d8402d80ff070221b426b85ab0a4a055439a87e70eae0a44799821f04d121b67af9339093f1b5463342cb8d221a1415883a700120bfc3ae849f014e3c3c7898e9b1e0e3bac78a80eb0702136406482cb250d127e158849f09b24e0c3ae82ff0d221a141d3859301d60324040886d1efa4cec7bf93651d8921b61e7888d116a23044589343092e0e047a547e5852a3dc2393c4971815164e3488685074e00247508e991d5245247ac449f85fe1a4434283a700123a8c7ab8f5b1e863bcc075838109b2032445088930597125c44842b18596127c99686ff0b260b2c24f932d0e4e49a437f80eb0fca3df4792933b1f064b4c30f80c910da121492882b1155606ec762486d9f023c9436385bf1efe16c471847e5a4d24cb43f2886b25fe4c12435c3cf264d1f961e7926901d63cbc9a088b501921c242429251056229640dd8ece8e133e4c36387088f630c9c064473186520322384c5bf0e123e42393c49f05961bfc39385938a76164a393c2cb093e49a426587271efa3e2c7c683cf0daa4da2393c6c70b7e1c9c7c0856f25f91c9e2b993c50e123c947c185b10c3e38c2384c3cf277e333c2d88f2e8dff00247548eab1d620f3c30f8cd324d2452224fc2cb00120bfc24f80ef09b21964064926900361c2437f8e9a8e1303bc0bf859308be01d237fc00922924d44754459382fe1a443428165052a0e7a254c7b10ebe1cf42b9800927823aa224fc75d05fe0024363849f014e3c4c74d8f151e0603ac26c80c924d24a1c2df8f17092e16c447a449f8eba0bfc16582a7245e136432c92690bda127c7a78f8b1e5a3e3c02d8223097a03748f6449f8eba1b1c93485bf05fe002424f9149267615cc07583cf1f123ca49af80c8893f1d7436392690b7e0bfc004849f079e3aa47bf8f2501d616c448880c8893f14ec9a942ef80123a7406e8eac85a31c943f387c705a249a47af42d180123a8c7ad8f61098a3c247ab86d50ae6166c2d69153090e4942165c0091d460a547aa42b181d64944191925a854f0a9c17782ed1e910a9e92c8f56838b3a6c14a8f0c83630df40048c2322920a547b985731eed02e61568013044606b47a585731e9d024e1a586508013024c05c81c5060e101c205840d06fa0e6400481b124164a4c15384d3249d06c600481c50362024a004c09305624b040e28093001221ac1588083060e47f420386c70d96102c1c6842f040e032426d839901723bd40f38f6c80130ac404981c5060e102c1cc837d080e1034712920b249e002415384db01610ac604981c5060e102c1cc8e2501724a4c91a925d241613820e4c4db272907168bc81c9038a024c15886ec801302e400480a72566187c95a42b1812647940e283e70c5e0c2c203840b0fca10341be82a709b64b4496142a7810606d407b91fd036e479405c82a72642079c79642a79dda077477f41c9838a) (ReplayFast.packedGroup 6 0x16c0bf8f6d055a010c07084d70f350b3e02d826a855b3b0406781c5018e16ac292937124d23bd20e2c0850d961b2490a82b882ff4de40f0807b0d221a142b986d51476308c69e83a7030a27ac0fb81f50b3602ec3c687c681731b1c365808b0856028418684a9017205fc0e2808101c2135c06441c58116028436386cb085612a40e881c5079e1b2416e856f16ed07169bc8f431e3e3afc02d840f03762ffc2ba8a6e82ff00247588ea31d3a187c1e793928173022c05086c70d9610ac254817f038a25741e782cf01720ab2167c95d038a4de43a582cf1e9d12a666c8e811ab9028604586cb0d920284042830505720af411382e10952038c00a44a981420c1404282b9057e022c9bc81e100f612a47a58f691e52016c20780db1e7a4782254c08b01421b243658085060a0ae415e822705c20afc9bc81e100f6002479e84a909b6032407085911d4912a636386cb08564de40f0807b0952164407080148b2300247508e9d252e016c20791e0895300243638ea51e423db407085730192133c2df8f6b0b6234c466783ed1c6d0b2e04582cb10b6164c509899a85971b2c36482dd0d221a141d380091d463d4c7a18f5f1de615cc1c08a3b15da0a4c94542ad9e9e15cc5fa417f8d8e1b2c045842b1e8602e416540a181164de40f0807b00121b2c364817f1d563d2c7ad805b04460f3c25482ad01420b641498f728aa306547b944df81d24562240c0df097e02ea156cf5b1ed2002475586cb0d920b7476482c301a22c041568b090ebe203439080bb0b223e2c8a18f8915fe137c25b8afd09023e12254cf5b079e00247558f690d961b1c2158f29081e0c7c0708043113e0ff664b8ca500123aac7c5858f0b0e32542a88c98863f3d6c7b486cb0d924d6a0bfc08b02fe0c7c8a1873d1426216c43980f12286022c9bc81e100f60024750859322923abc02d82231476130c2548181101a1d4c3cb83fd2506308a1fec081079e078403d840d07fa0df40af801d01ee06b43a087e70ec6494c156485b879e022c9bc81e100f61b2c36482dd1556294416180d11602216c582857309363d3c05d822323fd2aae0049149253a3a52509c3cf01e2450c00486cb0d923a947b68573147622d414982d91e6a2c0416292011d811cf6078914326f2078400486cb0d923a8c7a98f431ebe016c261857314761cf4040804323c51cf60048ea3032a03c403d8ebf01a202ec38f87211016203438b873d142616ec10a4a1381a201ec0db81a9052600149458090863f022c36586c708560c7c7a18f451e3a1d861e78aaa863f1b1c365808b085605fc267937900f61b2402d80b90b56149461583cf0446284c6498c7d18ce0c7c6698c6106263c8c15687610ff61d5413483f116120a4c16c431f8d221a1424d831e99a74dc49348eec9927002474e8aab881e327c5558c969427022c0bf80b926f21b1c365842b099e169c2d68a1301ce020400486c91d4a010c8f18f62863f327c93483a7063d30ae26785a70b5a1b1c365842b26f23d4c78f840f01b631f46158c6098fb1a44342924c9857078403d86910d0a068c0fe87490fce1c9405d849b172230aa509c05b03c201ec36586c905ba07445ff83cf0446284c5bb8c7d1d720b0c0688b05055a126c9064c7d879e2ddc633c40f18c3327c555c4971925284e1e780091d4a3c8476081bb14260b145558f3497ff078403d8f531d7e3c7c0dd80d1081e2dc60fe8a7714de1d2424d8b7096d31c9405d40b980b61b1c365808b08564de40f0807b038a25745b483cf17fe2fd42b98f2d081e036c64f849b01761c84406873d0ebe02e41608f3f05263dda5fac0430d8e1b2c21586910d1a1a143648a3b1846325c1d3840f030a44fc14985e91e4e2fd478d4bff80861a4434686850d923db42b98a3b18460e9c0c2913f05263d9c2f48f3517eb176c6684b698086022407686c70d9610ac26e86910d0a3d4c78f934d24fa28ec1d3818522b1257636586c905ba07444ae83cf16d22ddc2b98f2d26323b325bbcc971602103c1618eb896d33c847608f6d037615cc52c495d9ea63afc78f8f5f0376103c2b98a6e838b00247518ea51d3a45241e7927a82ff022c36586c902fe25747a183cf038a2da405082d905263d1a5b4cf451e863d3436586c905ba3af425982c315fd26964d28f4e838b25747a183cf01163d140bf86cb0d8e10ac0e28f1d01c2010c2078c970ae6227c7a7495d811605fc4ae81a715e7136c5bb4a03897a280a050c043010203a40504aab85263d8a0d3c05b26f207844cd8aab079e088c4d28f8f097a069a4d2c99b0086020407486cb0d9226920d3c0e900f63db406f80bb0e42203439e875f055a0afc92d91cd036e3b9c07d81a69557010c04080e90d961b247af89a58ae6478c51d499b8d961b2416e899b079e29444d28f6b1f1e0b0c2b98b0094a31b2c36482dd1d823b342b98b0125160a4c51dc6cb0d221a14363839f084e308a4d2c4b315fe32e416185731ed9266e36586c905ba1a443428f531d7e3d7c7ae857309662cbc65c8dd925160fe4149839f18892576045817f26f21b2c363842b038a0384021874b113f136c3cdc5a70b5615462a8854d00e91d2e02d81e100f60b2c1e782230e961c84406875f055a0afc393474b8e963dac7958f8f01b64a223a5c4bd0176037c06e8f208e4f010c29bc0e12451)) (q (ReplayFast.packedGroup 6 0x2475482931e72087c173805b0d8e1b247bf80df23da17b40bc830511ad05e67b280df1e723d5c160866323bd02e6050808b1efa02e42b78178834f3e042b981799f063d9434686850d8e1b2433886030cbe4c7a05ccf711e924dd479281d700f63e0426180b9099e167c0048ea9099e3d9406d805b05ce02ec39187fb0eaa3d5c0bc8293262905e6173805b0cb6193c2f6817881733c940eb807b1eca036c02d82e71f02130c05d871f10161f042b98f7f0b6206f42588580814301ec045800903c24de405080b9034e450c0fe8eab1e963da47c68f8900b6130406f866101761c7c405876d0f6a0b2c2a880e90426086c91885ad0b210b2e9578f6883fb022c0fe856f147507f604580a10172069c8a181fd0dfe0b2c26286c70d9219d49bc81e100f6002439e87431d421bd47a680e9032a1984109821b246216b403a847109de1ee43ce87291406230c1f6893a8e87022c05080b9034e450c36386c90cea07f437f82cb0e7a1d0c074819510e91d0e8a180090d221a1475686610e86038c3a583a71d320e0460c83ed19191d2e0c088748e8700247568e950966330c1f68dfc8e7b1a3434286030cbe354a069c0d307da314237bc3cf0ded1bfe9bc81e100f63dbc7a88f9100b612f406f80bb0e3e202c3da8f7901be0024758859b81d20654109821b246216b4331859180ea0cde23884ee83fb1b1c36491430cea4de40f0807b0d961a34342840d084e07f426282cb066e180c32f868d05261b242f283c7076216447498e7d0c0e3a222c8c59107f233e4679459198fe18ec3bd433780123a849168ead00b60b4605d866123b90b2e36386c9228619d40f5868d0d0a4e74301865d0ade4c7a156c0091d463ab41e7861f117d07f6206914300123ac47b78f511f2203a414984bd01be3d0416581fd1d9e0afc160925b1ec2082c2c885a6834f028404581a71f1a3e2c36a8f8d1ed23d2c34686850d8e1b2416841a7834e02e4050808b0b360ab419b8f4f0d1a1a1436386c90ce2180c32f85ef1aa633cc1f68e88866f1a3434286c70d920cda31cc0091d4645249df8eae8b374de40f0807b00121a443428eb11ea23e4c074805b239615cc51d8c23032a0a4c1be83a71e82455c10f821b036e09a42d687590f961d0c3e481a90b3203dc2928160834f0284045868d0d0a1b1c36481a71e963da47c68f8b0daa0b4633886030cbe17bc74441a78d8e022c36584270172028434686850d92069c168859b1e9e0cde3388603066d166e16882ad0d1a1a1436386c9076219c4301865f0bde32246794593858e03448f043378ae61b5498f8e4b061b18c472242d1855a10349bc81e100f6002434686850d8e1b247588f511f260654149805b239615cc1658ecf00860ec433886030bca0c341c082d11e010c3662f8c630c0a3172168c0091d6202140af802905760afc8ec915b1f210b2e7a080d1058e07f2156cf6f1eda15cc36a8f6f1e8a1a3434285ef23cd069e363808b0d96109c05c8009055a069c7508f43134a21cc42d41a78116028405c82ad0b26131418686910d0a0b2c04080e305a20e9c19b81b1034d0b4605c84c50596038c04080a101160c3406482d10dfe21cc0d342d180123a8c26581a68597016c04580b9055a02849bc81e100f60024165885b1d7e3a8c06880e905a202ea2c9c0090d961b247588f6123423e4c149857305b23d04254c2c116010ab60048ea51e8a3d4c50981a683fb3d4402d91e0838b3364740921282ff187c7c940b98d8e1b2c045842b01424de40f0807b001202e47558f4b1ed23e34794805b081e036c0bf808503fa3e2c0e282ad0b4e164c3a487e70e4a1dcc05d863925950ab625d874a838b3da479480db00f61b2c76481d1038a06ec0638a7b14ee169c31e85ad100107f60048eab1e523e340f0807b0d96472c36a80bb1a7a329438f81a3101629ec3a2923103a207f40fc80e10b6205a48ac8f8882ff3da4794840f00123aac7c686c70d9610ac364830d1eb60c7c1e780810086038464f8ca507fa032431984cd0cea328205cc6c70d96022c21580a126f2078403d800901720ab40bf84a90b363c7474e8f2f008603843cd805b252a021406384cd05723cac15f80df2749166e042937903c201ec004840f01b6166c7a88ea1244e135c2d385930e921f9c39280bb00b249a4778459b81b6103c04281e100f6016c2cd84c501761c7c40587450e7a1d2c2c985a68e97016c04280c705720afc8f0473d83c201ec06d805b098a103c004873d0b5614949b892691d311cf60428009018e133415c82bf0ee9166e02d80db081e02140f0807b00123ac42c885a70b5614942c987470ff61ccc9c680ff257d164e2d680e100864c8c0fe459180b60214063938705720afc8ec44a98b064de436581d1038a031c2d385ab0b5a14942548f1d1e5e4a5475c80d119a512a60f0807b081e036c2548ebd037620f45b844a983c201ec02d8b7103763b3c262937124da3ad20bfc6c70d96022c21580a10952164c20785911ea2489c7a78573119a05fa2c9c6c70d923cbc79685732501164636386cb0856103c2c8856f1a6e34f4319923b1a71164606d805b26f2078403d8f93239615cc05d8a3b24fa1c8c1be87fb0eaa0a4c134821f1e8112a60048eb11d3a4524757840f0daa34f2156c6c70d9610ac9bc80091d4a3d14790921d1ede) (q (ReplayFast.packedGroup 6 0x308c24d849d23ca02e49bc8317010606d407b810501763c7478d8ed50702087c01f826902f3006437d87588177020c0da810523fa06dc0f2937923ca02e40bc80db081e02ec8f0871f057e202c5d5874503f205ac76b82c11db505e605c8f451dba3cd493b821f225a05e218bd1e51dda3bd477781db01b6103c8f082bf05822eac779417f80123aa475281c505d205fa0e2c07f23fa070c0db91d323ca00247528e99254a3a5474b82e900b2079401d81c501221c644068721140602ec75684c322863aba0e2c009057e0b0c5d58ea281173894469808b1dc905fe8f280091d4a4a5c74c8e9d03ca103c95d8e9701f205ac00491e51d32016403f91fd036e07e43a387490ff61f9c399872502a202ec29284bb098616ac757417981f205ac0a740ad801202b4144828b1d4d034e0bf8f5e815b005c8f280090d221a141d380ad0fca020c0da8029134603bc0cf80a723ca07140bc831701a505e68f2819f014e07140bc83270676024c1a58f7311163de20e2c423052a071218bc08305df0bfc00a417982f23bda156c0091d4d071661180091d423aac74c8381038902b600480ad0fc907260e48c2281a73dcc6118ee5092e034c1c08f430c3e3d42056c017015a0a5436586c70852005c8f286910d0a0e9c7b98c2323ca067c05381c9892e3bdc0bc80d2838b125c069417987023d1a069c0d3184102e602c805b1de102b60cf80a723ca020c0048ea11d563a7474c82f303b60e0405c8eb10c3e3a8c17c80ac817301fc02d800905fe1d7475682ef097a02ec39187fb0eaa02e4138821d04460af475140b985fe17b4050c4d90cb1005e004801701423a6c1468f0c8143005c00480b90142005c71286cb0d221a1436386c902f207140e4828d050e109c16c8f73055a138493483a109010ab61e78f631eee15cc58082c11e6d07260e283cf02f2028400b8e2500120ab40e48317050a3a9a18bc0091d4a1b2c3648e9f05b212a20e4c009229245340e442ad80123a9475586c70d923ac431c91430cea0ab20e2c0171c4a0024751828d1ea905e600b828b00120a2475340a18142005c00480b99d520a347b840a18d8e1b2c050842b002e389400486c901723aac7b48f291eb60c7c20783cf008603846528c9f07fa05e47c686330ce232820bcc0431c4a1b2c36484db272a0c6414382d881731b1c36580a10856005c36480b902f207140768485099619c428142b182ae04520e2c179002e028436386cb085602e471286c907f60f3c158828705b20c5c29b81c4862f12f42628f90838b005c71280a10d8e1b2c215817907f60f3c0e288b3117a125c45741c58d96005c71280a10d8e10ac05c8287051a1a14362817907f60f3c0f087f1245e137c18b827b038a198c7ba44df8d1a1b242f28709062e187c67e44818dee3de21fdc6c70d9219d47a98f611e3e3d7420786610ade34e218bc31707f63c840688eb887f7036c0678ec0863303b4914431781761c7c4058717062e3c8479a8ec1037600f41628090862f4a2c8ef42b1808a010c91892b914b2298424b8a54817338940048ea31d4a1d8474e40a1802e002405c8017001202840bc8017051638940048eb110d63a8a0bcc08b002d02e61458ea881430a2c755408b89b24df200bc6c70d92022c0508f0f1e263c2c9bc807f0172005c8a18f15097a037c5798f190cea19847868f191e0e016c0048e9b0d1a1a141498f050c06087c2f78e8923da0fec679401781720284789807f01163c3c78b80171e321b540bc8f0d1e323c2c0048e9b0d1a1b1c3648195052607f478286710bca3c4432f85db1cf905e678c86d51e263c2c05386c70d9219d478a93a90cc2125c6fe40179e1e0ac42408f0d1e0e3c2c2678f17248a005c0048e9b26f21a343648195052607f478285e51e22176c0bc831701a23adc02184de862f087c02d91ed23be17b416084ed0cb105e678584cf0d961b2432d81790caa0c6418b830505b22c4a240cf071e163c5c9228f0f002e002474d805b26f21b2c363840d084e0a4c782859310e63ada158cf17248a3c3c00b8f0700b64de478580091d363c5406f84810e3e202c3da82b10b363c32276c3051e110ac678780171e16016c78b84810e3e202c3b680df081a198c19040b981423c1c02d8f1300fe022c78793791e16029c36586c708563c0c0ed840f01b602e4158932d1e32021426280bb0e3e202c3b691e125960afc318938505750ac67878f07014e1a4434282b109362e4493e42b181b6076c03f82b10cb6198c0bc8f148563036c0ed805b261d069e04291348173022c0508f0f0d8e1b2c2158f0726f23c2c78180db1e2601fc0ed805b1e2e491405d871f10161ed43b6840f01724b2c32d81790cbe3c620bcc05b099e195432783050bda4c4205ccf171e06036c78980a70d8e3c542df85b11a62125c33184ec8143022c03d80a11efa3d247b280b903d605e47c192dd034e4eac06f82b10b3e3dc2158c1df0561167e0048ea905263ce410f82e70b23016c2f791ec834f069c0bccaf302f10b2e10f80df097a0b9c02d8a0323da1c7c2f6880b0c9e19643b6865b060a4c7418e41799e9201ec3348f81098615cc7b880091d5203a434686c9032a0a4c0bc81fd1ef617a41658085060a0af42428551803e01d2165cf391eca1b2c3648f5705b20b042ed8b4683fb012489f41799eca) (ReplayFast.packedGroup 6 0x121c03a474f809648a2336c2ed044601f402d86f925561d3a335c66d0cd61b4a3d2c0c70a011e760b0802b08cd1e6e17385ef0cbe19123ccc30b22a91e5e5a8826e8f2b135c233478d868e0f423c2c4cb08cd1dfe1ad91af0f4210423bdc4cb0a011dd605f84068ed714d42334763805a11623b0c2e70bde197c8b582ce8e5704840a892210e551d7e2c992088ebb164c9b047598052098a3aac127048e00ba3a8c43508dd1d3e134837d08051d3629285ed08dd1d2e114826285b74a7c03140158616005216bc2db0da20b5a3a4c2e5252206b23a1c0e324511d06014810d06ea098a39ec30b01911cce20684028e5f1c1c1e641a180fa0b0411081a08e5303c410a47258a0e104a21cc43b08721a62391c30b08111c863be87788e3f03c4280471d8e3605820c6c16f0319027e025809e8e371ae41cf43a58a76119a1cec39d0d160e92045c05b01151c660f191f883430b940d0471780b647b2384c05b246d025e02d80968dff12fc95e46fb85d24b2a37bc2f326e11bd60ec932e855f0764975406380ae018a02fc05700bd019602b806480c3015c030426980b609a20d6c07d055d06a603d81a8812301ec0d6407980f20242250c07f094109b602d826c84e3016c138426f80b609ba0aac05902a9054602c815082a701640a9414f80b2053a159c07d0565129603f84a48de7200c3fb46ef90061ef2341c8030f0919a640187d28c73203c3d940198ff600622cfc7fb0e9d166e3fd872e8b27202c98d458190161f8a29bc80b0f5d141e3d387a48a0b1e9c3ca44ed8f4e1dfa270c7a70ed5137e3e787be89571fbc3f044a98fde1f5a251c7ef0f590dfe409837e893b1e743f5449b8f3a1f6a24cc79d0f9912463ce87b889031f2c3f4442d8f961f62212c7e70f8d0ffe3f387488667203419943fd901a1eaa1fdc80d0e990f363fc868286ff1fcc341434b8f86160200cc6f300310cce3778018832b035402b81948483016c120418d81fe01640c64325810a141a15ac08505690c7e078914a814b02040524319810e12aa15ec08505790ade04282b68573021415c4317810a44ca15dc08505750276040809c8147020405141af810606ba0d9c083036500ee248803a861b10f48af42cb80924542004c0091d550a9e0048ea484d7002474e41f980123a620e5c0091d2907260048e9a838b0024754409f8396027a0d0c1a1055d06d60c0815e832b33c402f418587b60b62069c2e901a505fe0c2815e81a7036c207831a819f48f43af40bb8086038427c409f8102038c04f40b98b761412056c8d50e81025e17981e1079e475c1ff87550ff61e6204ac42d0d9e1092049d0d3070241ba01dc0170d221a1401d91e5064900ee00b82fd0816005c17e840700760cb48f4403b812e005c342869100760e8c056809524d2029c17e840705fa1a34342833b0522024c30180b1017215cc725931f0c6e38fa05ccf4f1ebe3b3479f82ed058a17bc93c40ad81d6480c5918016812b1a14348803b074649a400b920b05fa101c36380951e063c5c784932d1d6e1d7478a85bf0b6212cc65d82a9065a2cc204ac01724160bf420380ad018a025478f861f26020cca04ac6cb03a202542b98843116a06ec75f82a9065a219a04ac0c51ebe034c04a8ecc815b005c905809701d60bf406480ad1e3e187c26c8332815b005c17e8685080e0df434680ad0676024c30180b1263e18cc18640ad85fa482c25184070ae63d3c0698ecd00b61d7406792ac812f00ec15640958caa06ec19a9207106900ee00b82fd0836101a00bc03b002e3dca045d1d70552473a00bc01700763dc200bc08b002e47f40e191d300fe067c348868523ca00ec1d080a70d8e02b43658427038a308c24d8497012e38943f88ef700b2079405c828725163cdc76f8ec3007e034404a40b9815a00ec7b1408b80763dc400b80ad00760ab403f819f0d221a148f283a1014e1b1c36584271846126c04b8e25050e1fc404587f11ec63c8c0f2805901b6103c91191e0811701fc8f28eed1dea0c5c207808a812f005c0cf86910d0a479401d83a1014e1b1c05686cb084e072201dc0ad002e4794004803b1d563df47b48efb051a0a4c9bc80591e963cec1c0821f04d21d643e5871d012e474c8fe8ec9036e01e406882c7007a024204bc017015a00ec0048eab051a3d2c1498f3b043e3df49bc91e51df601641c082690ea2202c3b686910d0a0e9c7b4819f014e1b2c363842b1e52036c2078c0706360aa415f8bab1eb500ee0cf80a723ca020c36586910d0a1b2403f817f051a0a4c1d380b90176474c074819523fa06d417081b7038600745d5837900ea0a9c01d8097251607e4206820b06fe01fc0f2826b23c212ec261849b0b4e3d3c1c08aec84d71a3436485e501be034475e8ecb1d760e040fe8af10bb63b1a0fcc21b0ac20f2a04bc2a70d921b2c17080b90d221a141d3807f1e8a3b747608f351ea649dc01f82c5043e09a45768759092e1f2c38e8096807702e47788ef51dde3ad4768928b043e034401d80910e361c643fd880d0e9e1d543b7824304d605e6302831c8177479405c817f033e02ec1e68f491e4a3d9479c81d901b6470c10f82e700fe067c053802b01ee0414770803f03f247b4135849902f107e603f85ed0bde3e0c26c914105963dfa05dc6c70d9610ac8f286910d0a0e9c03f819f014e)))) (q (q (ReplayFast.packedGroup 6 0x197c3ed8b48905b20b496f84ed25c615ec43d482d850a0f74678820b083a222447a482581020aa441683cf1d3e2092416c2a91d3620964508ea7110920861dd83c51d0202040418821084610744168825055220e442a8e9b10660a14751808f11fd2156011801b028202040d183cf10aa3f34161904690730aa44504825883a108c011801b02820204042883910ee209408d8fc7011e224241cc023003605040408085010620dc0d18ea110aa3f1c163883890ab20a408d887c9073229c820903907020a1481e48379fda414c846908f07020b1c8458285210d20b60408085010620e441b8349105a3aa41eb8fed211a1e44163884da30a4b8a416c087010a215442183f9109a0aa42b790e69043008c1e2801b077605041e3808d1d0220b441c88211152244c754c2a910993a9e97292e2922720dc4898ea5a5ca047a489c821018a02f4043801b010a210c4899057029205b44208fa50a8e01d2489c16b02e2419c7cf857300ea41a42a385550b4522a60428083109a0aa4829902902d641fa416c023078a006c1dd81411d02020404188a90552244c7528ea71fb23f9c0b5882c92270f141dd80230036050445482a912253a9e16182c503824204147907c9d4b02040418fbf05860b14815828f204d3a8e7ec8feb07023fca750c081010a40040df903e9d3f0b14160900a9d3b1ffc8d792e29d37020404182c505823fba74cc2a9115302144548e99037606fc8194e99915202040428fc703723fd2489c9131099248e10581d09113021c0428899122222244914e89a18241741c090ba9253045c0e948a7914e24a420e9024925340747de81bb203d229e81083cf2039207e356918e811b231c046881f10a6068c48c48898552125c87390670702434240fc3dd19e2082c249c9290aea24621fbc5c50552125c312408d8102020c046885307ba207c249887107ee02040428083106624cc1548fed058e4232419c081010a020c7f490870586422240fc3bb1112229c11c8e8924bd124e1ee8081010a020c16b83f788460742046c08d07ee06dc04080230036021404183c5077620cc0a0888902363efc81382c520510fde0db80810046006c0428083078a0a3c1dd88330282222408d8fbf20560b0c814408d914e0d244388e9b07ea0fdc1e288710102021474c883310e206dc40f840d010e020403b80230036020c14782510282222408d8933120a3efc818902b011a124c8f04e9b810202141e98791230a0cb416b823925c60eec4444e99865a0b5a74bc62905b93a5625587929d130fe449e48a9810202140418fed20fe0704814488f9d1222a41f6888e9d130fa41fc88d89227068c4894cd38102020c661ccc319a53a0601181670a96057a6aec6a31ab9330e6619037037e3fe2725c78f0f0536968c3881699a7334c8424d3d9a7a0e126aec3851aa71afc69ec707101134de148842e99fb0f7410181d099f31a8c1a4835d0e420e12465c8cf0aee232a679c6a306920fa48cc4cf18102020c0e84cd98de6205a469c3db11a5334e81781c11fe5330e0dc81bb1f9932962c388b4994321940a74c9f8cf619fc2944233846608d434c4c9780fa0b9424a4c95a4fe0f8c27c45b58b6a16a2649c0ff1475322685981bb213131fe03f84c30b2531f617981e90df1319e25784b72031318635286d898a313642364c2b8826308e3d087a3235e13c48914c21808e01d25ffc6150c2236b25fac60b0c1e181c6d2481190221ff25d5c54504352e462e285dc96ef12cc2578fce8fef1fdc8934b7181e2038c7e94b478c3e1d22591c5ff05012bce30f86469557021418180c894c303e407f8fbe94a304448e14a3b80b24eb2509c055005d280e074819700e926962e889a38d6e1a62067c2e50636033c5b9499b85ca088416081ac92bb48fc18e493b8216059a497c53509ae11b245ec4d1117924b61a683e106e92486181840285ab0b54072922891fb46143d148d7855218cc87548d587f246f2469c32d085d23460978374919b09441b948c3826e0ef41ba48bf820a06ca3fdc6330db11fa63fd87e90aae24b245ec43d08d122ee36f86d290eb189c33c484989da0d6a41ec6950bd11fa63f488fc87ab0fb41ea47e990ea1ffc3f489210f1e15fc424883d117522ce1de837a915f1ae41d0489f8dce0cec338489d87b209641bd488b8dca1b4a441c34507e20e1243ad1a5125d21ce1ec86d290d70d341bb485b8f22461408f483d925e01ec03e83d7259e0f541a3889d07ce0fb444188d107520f843748813841610a2407c6d10d9e19ba406c6e7067610ba405c7ff0d7d19f633e835c900704ec29148018b9e1734017467d8cfa1afa3fdc7e912411fe610485be8fef21bc2094209841203223f9c13d06f11fc612c83728fdf0d1c1eb47eb844e0ada3f4c57b11f91f9e19684268fcb13c435f47e38b8a18923f0c30308151f6e03f84c50b251f6621a847f08cd1f5e07387d3809e13e229fd0f905d244720d7c4d70a7e06bc10485a28f9f03c49d947cd8072035c23b80628f97030405f86548f9304440d942298d3208a401785cd04c51f1e20781db03291e5621a85430f291d2616082210e911f0e02792288f8317d42fd86988f7f110421f86988f7b0f841b942d385a60b3a049c09321f91ee626584688f67120c23647af8906119a3d6c6870d891eae1a683728f4f) (q (ReplayFast.packedGroup 6 0x3d060f981ef13d93c361ed8f0c9e7f068c5424ebb9d761afa79ec6110c2a2efa79dc6110c2a2a2a77fceff14e5254e0f989529e7316247014f3583de3caa799c6110c2636d23f2c69d0fc93cc61d8839c9e5f0fa43fb4f2d83e63cae1f887f69e530d141af4f278dc21b4a792c30f082d35466a886be9e470cc41704f218d520fc436c423184621e32221c44323a908d611a82270bc93c7e8ca86d89e3b1c048c84f1b8d4a18dc36b4f19832e085278bd0f3214616c487a4dad8c6618ec6d64f15829241d2789c6330c76397a75dcebb0ffd3c462c78e0e8ebb037c3ae4f0f8dca16fa3f7c7ef04624b8a408c8110d7d189637987df0c493c3619682e09b5736ac6d94ec19d82449a785c4ab10321b62784c1f30fed3c1e31b8c609e0b183c7294f0384aa17aa780ca8d0c222a2a77fc1f1135d3bee66e863b19c93be61fc92cf126a1b6246ac6a911a91d5612b87548e83040c3a04ef789aa12b263ec05b18f923160f188c497ff181c5ff4ef585fa4ed2779c6e525891bfe06e86fe8df7036c37d48d187c22342755c6e71d55230e1ec88c296470c245914ef187e2467a64ac0e7192922761dd889c90c70f7c4314899825e2262477c5750af623ba777c04d04c53bb618280c89dd7135c29a87d8975710745d54ee981ce028a069c2c101a519de11186768d571aac35086a71d1539c6309860d0c2e39c26d7cdab1b6218c46db4dab8c6e18cc6d54da18c0a184c3088dae97eb369c5fa8da09dcf2d440a94ee58ba600ba771c4350f093b863738674864b08b419244498226470a020c04108e6176c224483d87be20f2762c3e30dca3b12328c2250501193e32780c70ca13b7e8d686d69dbb076406d8a3a9db715641094ed9a226443430f90e08e7f15b40d445b9883a100a2cdc5b90da50486090859b0e7d3b5e34985229dab159c28885229da70e041574ed18c4e2242767c2a922413b3631b83f118c13b2e06b82e70b2628ec385800500bd3b2611187169d8f0bb49354ec58c521b4a761c03b00113b063ff91af23213afe2e585e49d7b0bcc9bd4ebba35e0d8275cd06d02de42aa75bc69d0dad3ad610f89429d630fb48db4c9383be324a757c701023d3ab631385e29d570f6c19a842e876b1acc1da88229d5318ac369477f868a1dfa753d2f106393a961f383a69d4705ac7d04ea19d4205bc0b890229d4340d40b690589d3f09c45a881549d3705bc8584e899f7241cc0b6904c99fb0fc48cf8b498822256e283881c8f13137c3c4483d8c56097c41e837292870b9c38b49298f02104a491c111020e073a3dbc53b030e058216dc21f05ea0b3a070c2db0f6d010e02180e100e9244e1158468921713642344909860e4e9a47fc0c1017e1962462c573012122e602c81e7092919de17682708ce719cc36686769153043c2a08166914f07940aa48a5833e0f4a450c95b011e250a44dc5110d721a6244cc3ad1259224e1e388228e9f1b440e8874f039d22462e585e2911b0d440958378911318c42e38620889b113422a802e910f0fc42094885809e0292440c6af1045212642487d490af215c03b486381020214315825f05bd215e0408085065a210612882d6907709441bd407780ee210445b8821107615e445a42d385a6018a420c575116901de42085571082208403b803d10e2214c0408083120a023c42b8918908301dc420849290af068c7f84855858e400a420c03d10ae220442083dd018a020404280830a92074443185a32026425c87083cf0586440420f90f49083220442b803d0a9221040628083120e168c42a4881807a1b8c42b86c50d6221e648389090b0e242a43bc8771fca12bc7f04877896612d483c48698d5e1b1242cc8591222162448d48598b0a163c49548578a4a0314013855b08cd21560d1909690471b8c362407780ee208c421c85f107f210c2bb883e906f083c21748239042208c44c48358c4e1b4a411c6a310420f74040808303a6045c09e91b510fd01de2be8077104615d442148238102020c1ee81d3022e04f42ba8ea510f90fd6040808319f9023681a902d03763f2a01ec3c7011a00f441b885510b2219c1fa88210aea21a21fac3bb10ae0f14411834907ea20d242ac32d10a9217e2bf857911e1215641683db0102021416e82d70c5608e442a88a507763a9c443485584720eec42a86bf0ffe46bc9718611110121563518611113520de01e83c7011a0204042885f105a2314308832d1172095416b482d87b6020404283351d2d20961a2811b06b90336040808303a500f61e3808d007a0334446482187ba02040418922819b0f141dd882710f20d14066883b07eb046c972835c819b21e41a2808101060f7489387ff235e24a41ae403d878e02347408081010a020c1dd882107ba33c4211841d04162094066803d106d033644c80778aea224a01ec3bb07ba33c4211841d104a030c043808100ee0214012882d019a00f41fa82c71fba0e047ff43f5a0c20e04867403d85020a3401e40cd8102021486c82c7200900f62f681e107ea0fe401e90071fba40047cc805901ae17fc804865f107100f62f682c7007a41847d690db00b203342ff90dd0fb620e4385861700c520e6262864909021252416c3bb07ba33c4211841d104a1034061808701020214012882d21823a2482e8ffb218642f40f083f50502016406885ff218a) (ReplayFast.packedGroup 6 0x173c1bc9237824e00ba91ac34f06a200ba77dc3e1089e3bea917c353245d48c62678500a45f0d5401744cd899a1402870c6590ce5127e87090d520e6425c24f9100a3831b9444586712382005a87cc69d21f13b7e34e8ede9d97016c7654efb827a33ea11ac2351df619ca916cca307f230ba913c5891c113bee3d282bc9a4b101c1cf4cdf9a4a15ec6a34cc187da33042bd8cde99f722341bc834f005d337e77d8cde99834e8c6604cf599f618ec67a5223827a0dea90fc627060a08d415e521d8d7214641aa86988daf1b6436b8f2107da30442c38c0ea3731ae48dc521582b60e72097c12f06f5484e79092090d4a3202904cf2124121b62906c3e91351276e4ed89e50b1e27724f5c9eb13c716144f1520b87e248261f68c1aa40f36ec2718dfca40b1a0c40b41098d6647fa083c10702121a62901c0c1043548060cc81d4a3ff0d541cf51f9a5c60fb411851f7868e0d146084c1d9ec630728f8c40707392e965d2858f17451a7e34f8e20a3df2f3c2718bbea3db1ad430151e79a0a307c0a489aaa3cb2c6c2bb8b1ca3c735bc2bb8d8ca3c32ed42bb8bb0a3bb1a743508e28a3b31a743518c8c97a72f7c2bb8bd2a3af07548c9c0e70f8527a64f4857713b12f665d78bd9171225f45ee8c050b1e142c8c94409817e10228eace490aee37e28e9c43508d5300660086131781434626a90d0a39f0a7c6108298a3971824743452b8d4e14aa8c0c58f230147261dd880ca38f1adc30151bf87e210428c0c50b230146f61df8428a36f256c36c472587e21c9479051ad818216aa8d4c57b17914686373832b085d466e2bd8c44a33318545cf51958d6a1a64772c5d11dc93a967fd802e8a571eec895850b0b1e14ac36d81431d49464e35381491de2461e0d2852a90231a744084f7d8dce3df23f2cb850fca205a424c8491721450e8a18522a2d7091c12b802ea2d30f1440650cf8d72433a8b3c517134937ae2bb8deaa2bf037c33082eb23bd202e351880aa2b70cf427d8672a2b31aa43568e169ef30fc43198f78884b2da421285989b8315dc6e051578ab62eda8aac58f1b81454e62d83f11c6d434604380c89e273c4c8688e6886bf14241af5151833e073a8a6c3c71101452e09e8374a29315ec5975143888a17728a0c5870b12381a89fc5751c9d44d677891951ec5276e2c3858913b5349e2c38d269e173c2c899c5c50c4544be47e835ca25b15ec6f351238af635aa4b5c1f712d544763df846ea21b18b436950f9a25e1afa87ac1f712cd23461e088d08fe30f0c3f850f384b2179a875c13904c20de2873c3c7101943763a1804f03a50f261e486c4a1b718cc79050d988aa179a869c19925dd06ae0d5881ca1a318c47305019833e4062867c3b7237143162e585e6a183189c75f50bd8c4e17aa3a1c1cf0e86074a85dc0490535268e2e589a2a167096c2f550a3868a1a8c1c150998d3a1a8c34f8c82a11f05841ce508d8b9e09242f4508b89ce13a45d84201826208043e181d2a11304a42914fff9ffe148a843c57b179942062bd8bce978b2f145e3507f8c2e2eea5fdcbfb0c2e2ef25e2c57b0aea2f12678c0bd043633c283ec0c10b4541e62bd8d22a0db34ec2bb8d22a0d3073c0e980e30435419e2bd85751889415e17c82b6a08f096c2f3503d8d3a46ca81bc6331d6d110e22184aca0670a1436250318af636fa817c57b1ba940b6103842aa0571adc13d85cb0c05407e2848681203d349e2c48d26a053189c45d4b4996921b62813c58f1d6d409613e90238c06408626c8466a03f46a4291501d98b615dc623501983d6073a6d9c149078e41ca6d1cdb30c22185c6d14db39cea18546d94dd38af615d46e94a35946a15fc5e6500b8c5e19c2804c57b1add3ce62c38f38a00715ec2ba8dce947315f451c500187e22e1278ec11b03de3c725e8cbdd0aee2f426f0d0010aee15d46f050019c6a15ec6eb4fff8262159a7fdc6b70ba61a6270ac58f0b0e38525e3cbc70aee2f6a7fccbdf0aea2faa7f7cfef0aea37662bd8dd89feb0d148d94ff398d215d462e4fef9bc615dc71b4d1b9fde346c2bb8d309fdf15d42bd8d189bb7376c2bb8e2c9fcf148c08b8eba8cd3163c706435fa30a19a41af8fe70bb93fae2e782490bc93fa635a86989fcf111408b85229fcb3f9454d857b15713f962bf857d1bc138764fe854b1c393f861f891271e561ff42d78fd9a256467a7cfcf9f0af615f454a4fa19f423e9668d857f14e13e862bd857d14d53e7e6ed857f15612a7654e8de30afe2aea54ec57b0afa2a727c9ce5b1f2315ec6f64f8f9f1e2f1c2bf8a2e9f1f15ec2be8a2894632f242bf8a309f1b014429144438c4e110a7c5c3c706760a623bfc3f10efd3e2631091ef1f0f18ec35286d690170d143fa880a9f0b0cec3394f818b121b5a7bfc33d0cf13df619d84269ef718bc7b34e8f9d1e19e27bccb491e413dce8df86789edf1adc1d14f6d847a3d167a291269ed70d149704f698dbe1fb2398c33d0e611fb635987ec95d708f45754f67861e19ca7b2c23d1ec70d141ad4f6184723afa310c5c70c7618827afc4f70cdd3d7602684f89eb70d147a74f5986620b627abc30f05b13d4e1988f469e3b0fc478e4f5181ce13e27a7c23906b53d3605d82e09e97132426a86749e930cc433c47258e4a20727a3c25505b13d161a291929e87047c1ae83451825))) (q (ReplayFast.packedGroup 6 0x9441504c1d808a01d2466c3df1199301e2f18feb08992f661ef86d2974b03c49634b8b8c4e17925bdc34716df046c8d94a0d85fe4ed24d4d12f249d23667b9866e915f0d541a985cb08b61134823922e90f3161c8cf48598c4e024c1f082590bca1a543f947ef8d9e19e239dc1570745199e1a383ed0e0108d6194864d0ce5024e313809307c609541988f530bca0b8434680991116487c11a44c98b96110e35b827b204508a62e6844f0bc508061ee820b1019071e154878c8127189c04985e1038e3b4410086e50ce219e4325864d09fa49fc29085bb039a020c0644201838e080432584430c9a18bc76885210a36189c0498b6f089e172c2f08feb09921b3c3658679246249fc38f80bd005e08a40e644c98b961d0c2038017238608a6088869913461a6c9268de08403071c76885210a36189c0498b6f1fd60aec75f8239089e172c2f086710ce61b1c367927f21861d0c0ea802f033e301c0f580f10e3e492408884cd0992152c900820113461a6c11488af244d08a67f786bf1012141c3ff866716f5071e2f080930c4e3fac0e386e50ce219e427a873b0bc61a4c2e685230cb204a4061802e838f024c3138feb038e1b3c93b41c78c4e024c0e390c324ee1b1c2f091250e7617ac2f185230d2a1a1c09482288e77024c22787b88ccf493c86b45e18c4e127e22b90b2838f0f74373889f16de19e410584f524a610aa049c6670c4e178475f828f05060a441248239067a3b443e18457089e172c194833b061e146c290849f0ab21514811868b0d361adc20287ef03d6071c2dd8165022a203c115862f21a21cec0498d5111b2082239dc1eb0e761b5c104473b9aa23b7c6608b8b068e2e9224fc5e11da2148428d86670c4e3afc14782830522092419e87c308ae113c2e5927b067606dc39d90230ace1a2c35b8169080a26a40e38183022a08ac01785b5093e216443c49a9839a24ec0ce473b8676178476885210c4e3afc1478283052208e419e87c306520c3c2a5853b043647c43f746678c4e178475f8291051e0ab4141824904720cf476887c308ae113c2e5927b06760c3c44586d30cce47b4301927924fa135c34d86b7045604a43a181d5033e042c0f5873b080a024c457ce151db2440239dc6bf1aa21ffc5bd8cde8bc3189c19d83290bc226a4457844f0e7526a62f585e305060a3c69248af8bc249ec194833d115e307429089a8915f115c22783290676189c062922f080e28342278457018a48bc1158bd90ace1ae40ae88af05120e9a5ecc3b702ae2f6260ec6590a02203a5ecc39d0506179434a8687074126a622b844f067a0cec4d48c1c941b173c1248273046d17863138a0d0bc2178c2e6873b8a8a11aa36bc9050aee24622f0c6d70bc20a4414782ad0c4e2834445833d04b60a0c11c832906760c3c29092290ab20ab420285450fde1aec0f581650a3616ec34c880f068618bc868873b19822f641ad87792256484c8364cc1a34a3b7c3ff8809235e141c1ad84171749283636b824904b60ca419e833b0c4e28342f186930b9a148c0948131045600bc32c8501101e33c2506c6d704720cec147829104b60cf41878a0d0a4248a410d87ee983b48a410d81d4941b113c4d4c54b08d51cee4d480928403430c100802f224a1cea36bc329067a0cec31385eb0bca115c2e78281141a156436b4a0d879601d414e46d786760c3c7f78de1213246943fe88092256141c68d86d7198210424d4d09918391c3690b870c8fdf073493887ee92ff17f434c497187ba082c0ea47ef839a3a840cf926d24a226a450689710fde25fa928d1a50ffe20245bd8507082246fc4c0c3ed13012dbe1ee86e7246219e410380e716dd3bee22b8efa9db33b6492f52279a02323c6b18c05068e0fa438050c3819a04c4678424d8b9e09342f24d258d2a1a1c6924e358c9a0af270ace15244e38d27d3d2511ac53e7616682bd017e031c18286aa9e3f498400b46ab8a0219ca34fc6ab0d3d10564378414824f0f840ea81d1024e430a4d2c34d13493a8e1f68f1f25c50f5615483d485930aa41644ea19d423e9c7518f9c983b1afc3ff8bd3235e3072153d2b7054d3d2e7a58016a51f0b04208528d889e4a2e2898522a1af435c65dcccf0aee32ea86bc5750af632e2863c2c10f19430e041802ea17f1b3c0ea4ffd9ffa431c16190c290ab435c42a90bea51323fc339526b810e49aa943c6cf0ce12b8e1f883ed15c54a0e1f683d2a5030a9c95b8016980f1dd43d2840696f71e3c8d78b8b259e4b8c5bd4b8b97163d14603527da3da0c3293dc2f9057149e68f68466a4ef48c447f8670a4e7089c15d52718216057a936c9a7141625f44b787ef85521fba5b7cb6f03a149ae21b802ea4d30c642e684370bd14996185840aa4bf335c1fc8c64a4bb03e40a8525b866a0b8292cc4ad002d482e0b083a29db3482c70a8ed91ab530769718c1c8e031c041ad52578f1e1fd42b883d2a4a70c2c32c523ba4762de2441c6a91105494668083e9191d493e1f684128e3b1c741ce47b98f72242c33947219ec61c844414f4b9e964982918c679246219c269ec69d1a7a46928fcc2a923f1493635f87fd22563fbc36b8d1aa4971adc9178698a45b482c9164093991e3a446ff8e51092e024a923c3ed1811491621a9234a47f0e8c91ec10f0d3148ee74882a91a0148e62f286950b9a) (q (ReplayFast.packedGroup 6 0xadc38183b915d11c0e2af8963056e048c56c86ad02920f1c586870307d22bfa381c345232e467221dc64b0c050ade0918ad9167a0adc36286b30d622ba459683450abe155c4b18b31029249f41fc8afe856f2cf436686df0dc21b8c59c8b31161a156c58d86130c1a2ccc59a8891056e0ebe2a48b2c856f2ce458d86131666183459a85cb0bca08e40918ad90a4a162489a8ae9089e110a091c12316760adc599843b0dbe2ce430983ae8877048c59d82b716660f0c36286af166a18241d7c55b16350ade1e18259056e0dcc36886cf0f5a179215bc68b0d2a1b1436685e48247048c21d40538782014a091c12315d20ebc59986110c2a2ce458d870310322c3459e824704ae22241f882b712c6158c59887e50aa62cb215bc8611fc22cc427b8235101e19cc1478b37056e117c22d9179165a00bc0a4874120de41d430f9062911318bc59e884587e243e240cc86107b20cec1dd8f7d103219342054819a2b619cc27980c9060e1fc6242829e8e071c0c58683d906760eec7be82990f8b09e4205470395d215742aa8963166207dc2a38b2d029233cc57f43af84b2172c2f390c11672185c2288b1a8247048c59d83af0d661b1436787ab235601443e28b39069a21843f88b330c26181458d8b3508b609ec8b587410745048e091843b88762cd2091c3ab069a218435b827b073e0e8c1f388051666184430a8b391636048c22d89630e06095c8b5874107b20f845868a190eea2cf40f7821310220c64597856b21591c0e8bb8702900b09642e583730da217923e2c3af234d1c0e14c86658652101a21dc6070c1e182c5998b1b1672096431384510bd5048e7b48b3b069a0f0443080531666181c30a8b3516361adc13d845b00e60e8c14e815722d5014e31382591fd6451c2f283770876014c091802e8bbf04f449645998aea2cc2258ccd90db512a62cc81a9242e1f120c7ca7109521b440c785df100a2ae433284b1156d19961e3833b21ce0a840748f1889632a4c55a86cd0da22acc422830f0c6e0ed452284b1256a3182258c81510321f74381888909621992422c3c7085e1814558882305421a1c16585e6900b177c55984a9100a182c55b48058c4e181c55845df8952063c3688a71229a2ae42ef86290676189c50e8ab1145e3df414c827904f6102a2efca710952063c55b914d1572177c55888050c2e2a0a402c5cb08a2179a2efc6111571063e53882390bbe2ac40c78ab3229a2ae44028611156d20160c78ab3229a2ae436886cd108a18a419d8a1d0c2a2a0c5178805084d28be1d883bb148a3db4517480587ce0cec40688050ce61b7631790f8831f1b4436686a50b86181455b833b156a18ec78d8607084e2ae41f3818f1ed228bc4118a450d620d1454f86dd06b53c6e1e386071571177e36886cd04b2189c2ef8ab5145e2adc7ad8ab31e360d1c52d4f1b8b8e1a9412c8a2f1e9e1de4895837f1e3615a45524f5b84b228bc11c914d15723d6c7a28a449eb70ec413d86b70c06136432a82ff0802109a0c7d14d0da20cec8618f7d10461a2c1ba818f22ca085492980f10ce5201627980f10192085418391ba8be70f6495244a994e24abc3ff8805235e12a489e914d15661a947ad8ab10b864ab42f98605156d17ce8a68ab30dc60cec7c5867104ca18bc2f952ada55e1ffc8d78f5b156245345598605255a2ada7adc3c7076a208c522868b0d0e47142f28f5b145d4ace1ec8259254944f689e8a70a56309ec14c513d95721a7495787fd22561ffc3ee913d1562184455b86e7067619c431786d9156a0f9c8998a5b07f20aa45228a1d07620f6c213513d95724abc3ff91af25622adc89e823904b24ada958c60b0c2e2acc8758a82a55f4abc9588ab725662ae4305861115663afc55852b3a29a0f1c4118ab30d0e179495c52b1a55e44f4558833b0dce19e49598a8325762ae430392b115654aee1e3848f05414ace30486151566453455c513d86761b9c86086790ce217ac267865911fe0c2414c829b078a012489e52afa5624acc55b92af255b0cec3738ab304720f1c7b488230cf219c452286870d6218bc54f92ad156245142f152ad8d4a170c95683d914b628bc1a383f925c61b763bc912b0efa0dfc36e852707094ace9588ab30c162ae495992b98c0a2ac295bca5b25c628ba959c23904b228bc1da92b3148a205478392b587f2296a959d1af25c6296a958d14d255f469455c52ad908a45341e386e31566109c2178605156e19e433892a986162e92953c3a923554a961d487aaa4d7015493547218d521c826d2c6a91b4a467a950c05726694a762578040a52f021418080c88f2b11f43ca40fb81f6075c0d444cd891e03b42d984cca52b035c0315293865a0a6a948c6a1236949fe3888060a4fb1a9c6d28b84a4ef067c928526d92b6493a452c34911493a6e8398e9b1f71497e1a28b6ea4a30d1c1e9524d87ba06ca919c16b0825489e34a86870745487e1a3837ea42746bc1a3901f06fd48061a483e9070547ce31486e7066a19c28f8c4f905c147262288eac9daf18ac76b85e8a25f189c875c4511121434611982bc825f0f8409750c387b24722836c3e121d5411e37491f29ee718ac781424d8c56093241cc07f10710aae02c923281170aac045471980f61c6276cc47500720182692c7570e22017c00382ce992701ec6494cc18662) (ReplayFast.packedGroup 6 0x1c2c033806302d200c40b0810f249516d622f84d70b690c7e2ff8fc505ce17b4182864d1f8e01f4111871716120c7c7e984bd255e3f42584c4d708be16a42db8af99fa612f4579d1791fa12b960b388a9021a1f02571c2851f9506260c48fca836b2b8c7e081b50302042c0b28fbf03c23f3420e840917552b8e0eb8fbf031249c242dc85b24a126e619e867901da0a824d4c5791b9d06fe3148331257502360df808c9327327467b83e91905260e63d8d4f07d233ba4c0c981184e0fe464d498187e20fb46094539993a0fc41f68c148a6314e4298869892cf259c5728afb07f22c624b3cae315f20fa4584491b918248344dc49118ca20a82460c8c11325241e9168fa6920330941fc8c9891f7035493148f592ce15d44b448f191e20b141608fde91e33f6c161905e91db23b40df903491db103c0df904491d73ae47d948dd91ba413c25a8fd291bb12dc2578fd081c3036407084eb895e13aa46dc2f52785232e1788af2918326044c148b597022bbc11e8c6891630fb41f88c1090fb03b460e487b87e2491a433c1ef0e49217e6cf857b1ae9211e5db811f1955210e4dd857b138120fe618857f147d20ce2888fe8824f23ac1f688ac8127024c0408083108604c4093449384f60a7a093c1270399105e1d6886a840b096475f4127840a105a049c0930926049a416d1272312448232cc2a9010e02040428083011e401c7f68497034623021d4c2592181049e04080270036009442f83a9024e20fa249c0930926196408b84170a8a20b42bb88b52522241a416c8b1252223b232cc081010607344214093882e024c2498659122a185c2aa88dc8cb3105c04984930aee240430b855511b5024e0498417882e23d42ba88f0882f15dc2bd8910812707ac249865901260c3c46584170f4613c442343a990fa15dc43d4093817a196410980930752006c012882d04c60f8c74b482d8cb2024c1d481eb105a045c042808105ae021c433891b0aee23ec43d823d1065246e467887d116a26a448d482d810a020416b80bd0cb2084c372801b01061d0c36885bb0cf1196619d8093003600941d4882d04c601dc06280c3017a006c83783b1054201d427b90e08127024c41680770676189c37280c50186009c77986710cb2212e2e585450885211e2a288470aee44a44764847a252241a049c627017a084c37283a909261af4062809309ee44bc46c43a9817a0ea4109871d87c204f406643a990ae0d3442b83d9254e02f41d4813d04290ea642b85f307521c7495988468e3b008c20f82830e39211e10580bd0aaa473c13d885f0926212c30388468ac3415477844938ac240ec24952c18d9e33c281dc0c5004e156c2a484668daf0b14161903a8ac3031401386d70a9e158423350a9866219c2824c28905ad3eae15487669d2f02040428e969f3742a40b7906a9f3305b482449a9868e26a2433c2b70aee219a7cbcf991f563e5c1608f9a9f570b0c1628faaa57f0b047e451439f86176c7e74ffd8186101a419c8330ade3ff27d6c0c3018a19627d4c0270036116201ec3b100793e667cc8fa9058e3eb27a4c6cf0da23d2233fc5090cfe450a2a8c27b066218a414c829b076e010c17082d70d9e19e433880ed0aa238d245dc6291175296e52d8ccf0afa296252dc5790aea296a557caaf0afa38da5c7cb8f198a3d1460552bd85be039427c52bb87be094416c51b787da46dc92752b981d2308255dc82d00ed09b610f826c831f063c55d52b7841e45a2194c32904ee0a7a5d2c64d174927ae326867093b7276c4f589f685a3037c16852b58d6e0e9a1ebc34705520f5a958c3bb1ef91f9e1e387e69eaf0fa4890841105463d5a957c53506191d8e00f8762a55b27442bf894ca54b095431585e4a4b303a410a4a0d89b628328ddc299053601cc1e551978aaa11628c3c0d901aa42927a7cf4f25d945ce2c38eb6a2b71a9c8c386da886f496421b80169fe30fe41a483d08383136c7c541bf838206fc7f847ab87561eaa0e0c1c11fe144f6179826e993b355c64e83f9185142b61548ca7092e32a2841c305057941d6265846c8ecf44841f48766a0df0ec495850638d061bbc1c286810a5941564ad88869fe33fdc0dc8ff0837f06fc841436f87b20dbc2174f8b861619527b5c0290281286e2bb8a1a9eb70f740e84f4fa5e20c6a78dc1db20a907268fe81c89e3303cc2814cf388fa3b8a66cc6a30d4230ca59bc01d166d2ce61a483d285a30bac16840cf84420b0406741a19f923f0c0d08fc6966f00ac22c4a43948615dc5204b3382d63f2a4a8cab312a207dc53a4b31951e2a0c2c38a80965b042c0b04b0d808a45ca10dc0e904352bfe268843d08dd26b62f782db0eb6126c30d494b935a07dc0f9894a935b26b40f88a6c95d3189c44f4ad980b2016c1c34a7180860a5a0c2c629030928be6b080190a1a49724b1c3c51ef91d0608181628b3304dc1bd42b7856e048e59d81231672185c2cc8b1a82470adc59d8741165a1a840918ad90b322c6c30a860f16662cd431385cb218208e47b58ae90452110a444c0d71d4e018a2ccc5550b31218618486509033080c1ee91688f5b118c91791b88e83151c0918ad9056e2cec58d861716721854599809314322cf434e854b12c62dec57f470384723d12275c4bd09d516662cc8b2e875f015413142b7875e0adc2ab8b30856f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e720acc02b02d20564033847108cd186e95987a9005600740148773098213148a78fd31fa217b42a187850f2a3f7c2388fcf1f2a197c3e689ad0e161c4c90d86fd085a09bc18e861b06fa0afc2eb81651f960f04131477380b64acc322809102163efc03d87a9092a1bf43b98fcd12fe3e541658fc10cbe1bea4bfc64502163efc03d87a90122031c015854308de119c2f6847127851dce06380bf0c31191604880c7017e042c7df8023016e078c0f08fd51f9a16463cc858d8c323f5a048caf301223f342c6815d081516363b98fd7098a008c2c680c9019602447e68c9d1f8a042c7df87a9005611bc2f685910c891dce2c680911f9a043c0868eb30f82494a2c8c07b03c64dbc384458d993a3f143b9858d1f8e088c25d810b1f7e01ec3d484d709b23f547eb81e30b211dce06c92708123042c7df80f7005244f43b991fb0122136c26a897f1fa945762568fd0812300ac95f809122ba3f42048c10b1f7e07843b991fb01ee00a415e8fc7079e15bc04852bf82163efc015877323f603dc0148fd5095a25fe7e888c5079e25fa24dc54309351dce89e92bf02163efc0f08c9d1f8a016c03d810f021a1ea40158eb316d24b0c7ea8773097a3f442a187c115fd1dce015810d021e44f40858fbf03c201ec3d48c9d1f8a016c95f8b69004612ec06492c31faa1dcc3ab80291fa62dc439a8fc11f92103c190865b0cae17b4763897ea5873acc25f87c1208a242a95fc0230196036406484cf1fa544f6011913d253b032c06c80c924e3132c7e9513d9fae32747e285ef2279453e086810b098e13147ea8fd122f62bfa89ec10b1f7e078464e8fc500b61ea401482bd1f8e088c1e7913d0566187c7e88b19005612ec256513d80f61ea493a9143229d327664e810f021a00a475982810bf317e4300869892ff0af47e341b1804603b40d847a98f5225fc7eb82eb1dd925fe26c87a905c6008c01480c9057a3f1c1728fc90ca717fc19e8652917317dc4bf48a98a4a1f623d4cfc505da3f1c171858d80520af20dac1e9036a0e3c7e6449d8bde0bd4167875b092212742c6421d8ba618bc01680291d6608747de81671152119435a845f045e49e210ec5ed043a09d47e2421d8f52036410e802505ea22e403e807f1f8e3f4417c822709a23f0c7f480c91f2a03bc7e082cf02de486c38592ec91730bd426080d9043a1c5a3d4c02503ce07640f28fd51f823f3426b8ef4886313042628fd326da3f420cac16f03b203dc0028a61141a065217bc4c105ee1be2020c2e705963f0406d84d903b2016c24383fd0bda11a445e892f086210d47e88fd51f9e31fc5bb87a900810ff617380db043e0b3c3a991f507fa44f47ea84bf117201fc579513d89b214d49578eeb08ce3f447e784312539133617f92c6833744f421e84351f9e13347e988dd08e6066c4dd513d89ae1daa773c3811dce44f206ec02100e9036606c80dd24e11f3e17a87cea577120c45e524788f2491a959c0db01ae49c67e082cb1f291e6e175879aa48f12fc9505143898e13042628fd51fa63f4424192ae9e9f0fec7ca4eed9daa3f2218bcf951f9a103c17480d515c63f0c7a782bf05820c5c7e34ed585123f2a3cdc65f0641186604980c915560b8c18382fd1f8e3f147e48223248e0b3c3ad849d0f36187c579458d85ea12ec26b84cb09a219247ea8fd31fa211e406c8b090b1a13ba24dc4d908dd0b2e16583fb851a3f2a165c0e91f8a126c0cb82cb090e3bb45018c211f8e00840188fc32286088c48585ed1d8e1d4c1fd8fcb04860a5495f449b85963f5c9388fcf1f8a17bc0cb92b31f86450c4d682db08e211cc3ad8fd3093616ec30c86bd1da94ace0cb80e9090e3082938c65f1d7126b67e1914313591e5e3cb8152a4c711c423b8469086a3f3a776c4d901d202147765247812617bc00a8fd681bf0c047e3807d05f63f241848fd700b20b8c06380df098219849a2849d0c921b54322c5ab1fa90e967eb86610982037c2f682e3018e149422f83a51f7a01640f282711f8a0c047e38c9709021914324861f0daa3f449238fd484e3079402c83811d3e1be437892ab002609c274fc00f00223a7a1d2c4630749250e03e82231285491e231915c8ebb19843ae523d9fae131c916c5351fa948360ec81db07333ef41cc8fcca0bf043491e5055a71216a2827c16902de057c7de473385ca0b043998f4ea08b120c7e9503b89823f4a224c4490606102c26b8eb3072e0e6c34c85f90a6a447281acfcb050a3f0a803c5b51f853fb600982ce9fd303ac0644a0d836e06ca0c0c1811f95021e05780b7097a12fc2608fd11faa3f5c0438aff141a0c7c7e44fdf887a44ea509c43914253f6e75992ed00be3f0c0188225007200bc21c8fce9f4f3f2c1c98fbc9d9303640314eb99f920a547e54e9785820c7264ec3931f9532661c68fca963301f47644ae592423f1a0cdc19b1f95236e32f85ef056a01f40088fc70ec20c0c15f82b8856b0b9c02d871723be087411182bf056a3f1a3e7c5ef05a6236a2dac2931f9501767e985ed05ce0b4c049805d061e3acc9e184c1097e3f5c7ea831f1f8203d43cc8fcd1da63ef42a18ae506190b4e001801105a50c7e2f684d70bfe3f141738093063e1f3c0648fd301d23e5423c8b091fa216d49574b0980fe12f49e14ae588b6117c04985f50bda2b941be913d2436) (ReplayFast.packedGroup 6 0x19423884771dc63f3a0aad1c31f7d054694b8fc70e261bf4385858100ae024c064939f06120c1c7e48fd71f9a4acc32f84c50fb61e6c1f988ca82273af47e240af812602bc17f8734815f3f047ca8fc902263f140a88f95021e02ba0a8cfc11f2a044c7e2810f1932102a089c10f055e3b4c1be840b1f99043e184830b1f8a3b4c7e640f780fa38947e340af82de0c5a048c0911f7a01643d48eb3021e05542f680af01ee3f142ff8fd702263efc03d81df02a2125437e848103623f3476a8fc90cbe1e6c1f886488363055407b8fc504f206c20a8c15501ee3f1413c80232539044e08881130bf103de07b8f9502aa17b4087837d01223ef4015838102a23f347e580ab03ce07640a38fd51f82135c20e89211f8e3b1c90d870b00ce11c43b541518f5202bc0aa85ed01223ef408783811f9a05440d8d36f021d054617e83031f923f1c9598b1881ef043c0488fbd0556066c0aa80af01223ef41658fc103b203dc0d88fd301b217b47598fcb052a0a4c7e48fc31d6a236c03d8fd71f7e17ec2fa918a81ef17b417e827906063f247e28fc72566250a057c0af1f2a043c0488fbd01ee0544155cfcd0702066e1fd8fc482a302bc7ca84bb0056008c0a880c9061648f47eb913b2075054603880ed03363f4c25f8fd481ef02bc7ca82cb1f8205542f680911f7a00740b48487166601d414a828d052603b48a18fc91f8a3f0c7e983fd1fad02be087837d01223ef401480af02de450c7e58fc11fae2c8c7e28381099a3f32057c2ab015e02dc25d81550bda02447de87a901ee00ac033847108ce14940a891611a4a3f142ff91431fad0aae57c802b097603dc05b80911f7a1c2c91081510a4a1eba0aac02b02aa11a4822802b02aa11bc91680d90056055423480911f7a079c25f82ab090e3e52155c02b02aa11a4238846f0a4a02447de87a901ee0aac0a88a3b22c2000c93f42ab805605542348471021e0df40488fbd02de11fc7e58fc11f9e00e42188fc507020aac7e68fd7099b107439144318f52447c7e3807d25410556087837d01223ef43d480f70056007401480c7018212ec26b84d1099613641408fd51fa23f4c7eb8fc503ce01fc06c83811f9a3f2c0aa8a3b02d20aac235807517563e540b78fc0855711c424387cf1f2905562658fd301b202447de80590976135c7ea81e70f5213447e8807f0b261c2c087802b0a4a0524235847f090e3f3c76c8f94821f02447de80590f5203dc015810f0976135c26884cb09b23f547e88fd31fae079c03f80d9268a1bc4248852502aa11ac238847f1f9e19742754155821e135c7ea80911f7a12ec0f384cb1fa6036407b87a909a23f4403f86f1055605a402c93450922125424084d91fae030400e85ed08ba01d47ca84790cba13bc2c48648821f02447de87a900560074218846708d214942f6858d1fa6043c7ca82cb036203b47e0807503b209e40b487971f89043e0878fc90b1a3f4c015843108ce1464292846901223ef407b85351faa079c0aa9161099a05bc7e08b71269d133695985ed01223ef43d48eb31a4a3f142fc85ff02223f5c7df84c71925043e2c68fd3005610c42338023021e03cc266923c8b1b00ac2188467245a0364015843108d217b423385190a4a02447de87a901ee3acc0f384bf0de201ec74f8fbf1f8a04442fc44318b1a458438884871f2a19147e284311f9211fc24dc7cd1f9d10c6011810f05f64e7c218849a8c8b121c7ca858d22c21c4439b91f508e21ea433b86451f9202bc087464588e21ea432280628cef4a54322c00704d1163623880911f7a00ac75986771f9a1d3405580b703ce07640ef8fd51f823efc08881130c8a3f1429a846f0eb61f045b8858c8eb7043c7e487a900563acc23785ed0f8209bc7eb875b0cc2124482a4645860e19123a6c6771f9a11c40488fbd0f5203dc015802302aa053c292848708de3e542f6816f0fb2120c7e08fcb1f9e3f4c77a803901b2021c7e486530cc63f1495085ff071a19cc451467788e202447de87a901ee00ac0f288a7029e149423785ed090e3e540b787d909063f047e78fd3010e00e406c810f0ca63f247e286630bfe4a84339827b1145194e1698708821f02447de80590f5203dc015865305f60bf417c8fc51f9a3f1c0f2807d021e1be406c8fd30906119c23485250bda229c5a886768ca702447de87a901ee008c064886d1fd2032c0778fd31f2a3f040b781d9029e0aac8b080030e2211e40304645804603240488fbd00563acc0f381d903be3f547e08fbf035e04442fc853508dd186e76a8fc48937194c7eb415981de3f040b78ae0821f358495581550e9a19da085c38104d102463d480f70056042c7df807b012219140ac8fd705fe0c2c18283091f923f347e38fc525660f3c02d810f09363f5477b8fd1118a130c907410f82b23f5c087810d1d661f020acc09102b23f2417c82fb1f8e3f1430d87530ee617b47634773812205647e482fb1f8a042c7df82fd1f9a0be47e383cf021a031c015846f22f63f5436a85ef19ed186e0858fbf012205647e482fd1f9a0be47e383cf05f63f1411180c70f5200ac93a82b30c3e45720acc1591f8a0244063802b04f214ec2374159a56619140858fbf00f6186c7ea84c702b23e542f792b31d6a401a0acc64500b6042c7df807b0f521be494f8091018e05643e784710a76)) (q (ReplayFast.packedGroup 6 0x43c29d8fbd03ce48b2087c0b91fa6017403280b31f8a0b9c0208f95256602440c18fc7021e3f3c01c847501be4a84169870b00fe00442f6921b1fa222f457f826909a20df45558fcd07023ef42a9815e821f060c7e3808501723f4c02e806501663f1417380411f2a4acc02b8435021e1be403f8fd109a22aac0648fcd060a3f5c0bf85ed074a0b4c238830c82ff02cc7e285ef0fd1043e0c18fc7010a02e47e9806502fe043c2348aab0192119c7e683050749043e0bf80b91fa6017403280b31f8a4acc26c84d11fae3f44330807f031211ac2f6810f056a3f320c4c0411f2a015c03292b301663f1417384d11fa2135c7ea8c7f0eda02e47e984d91fae1984190840d03063f1c292818925363f320c4c06501663f1417392b300823e5402b805d09a23f4403f93450932135c7ea8c7f0eda02e47e984d91fae1984190840d0daa1bec2ce8fcb1f8216b40cc9202830702e47e9805d00ca02cc7e282e700823e54959805700fa088c58c8c970df217b43b28481253e037c7e7843502fe22f448584691fa23f5c063861f0cc20b441598647081a0fb43368fcc82ff01047ca80b91fa64a7c06f847f1f9d037e01c84751d9102e602e806501663f1417380411f2a4acc02b84cb0172024c06483051f8e01f406f86f916324a7c2f687cd228a3f3a06fc0b90996024c064830b01bd05460ec8fc0821f017403280b31f8a0b9c0208f952566015c04887170e12001c1be838123b6060c7de40b981723f4403f8fd70996017403280b31f8a0b9c0208f952566015c32f85ef0c323f3406f88390fb61c241f8876d0f35037e7e684cb03ca07a40ed8fbd1faa3f042a185b70b5102e695d85ed090602cc0328fd701723f3402e8fc505ce4acc186852504e214ec7de40b98996186402ec0d91f7a12ec03280411f2a450c7eb805d1faa12fc2618fd31fa2120c91588bd021e193405c8fc080bb450c7eb80d91f7a02dc03292b300823bac29a8fcf00ba3f4c24180af063e314202ec0411f2a02dc03280b31f8a12f423a8fd100ba2bfa06cc09103124ef2059c0b301b20c247eb806503423f4c1838fcd06023f1c17192b300823e5423c817f04f23f0c45e8150816703641848fd700ca06847e9866109820c047e3807d060e3f3417180c3256601047ca809108e205fc7e1822501663f540c085ed08be09fc0b38fbd03ca037a059c0411f2a015c04881e9248e164c01887b5016505fe03e8057006e0b0411080630e161c4c95186fd13362dcc0bf831b07d618d42c941a181b20c047e383091fae019495980411f2a197c5718fc30e9205fc30f87711fa24a7c253849a82a3089403280411f2a036417180c7018602447e881510f9a3f3c02a8195886a00ba06cc0d91fa6132c04980c881c303847e540d980ca0c3c04980c9036201047ca8065256602442ff84d709a211947eb8fd51fa209ec13a816701b206520cdc2bf064905fe1728e9681c306d406cc1e71f7901960328fc8819f137423a88dd01c210cc76486310e1614dc2504097a09e3f02032c61b00ca024c2f782ef1fad01960678fd7012601047ca80d91f8a0bd40bf938b01923f1c03282fd00fa3b1c7e692ab24361c2c0cd806702d2025c7de81e50702450c329419b80823e5423b8fcf1dd6450c63e8fd481b3066c0678fd7012603649cf418382d2057a06cc4bb05f6024c048886d09ae1344230846508ba3f4c7ea8fd101b200c4115827d0439036603f80411f2a0bec049886d1fa611e432e80d900ae3acc76480e10e261c5494f8fcf085a124430e86ff09de1af47e085ad0a36159c2fc81831f7a079c17b8fcd083e0e5c201419b8c36033c7eb8093008205fc9c580c91f8e0194763921b0e1601047ca926300823e5403180391f9e10d423f846882ff024c0208f95018e21b47e9865d093a088c7e382cd043e3f0a067c09305dd02ce0178435087a3f3c7e8847309d5022e17586f880833ae42da808b1fae024c0208fd301da132c0648fc30336197c17192b305963f042f7821f059e1d8495582c10ee23f1c37d83031f99022e04980411fa603b426580c925660c3c1658fc101220c24182830b1f8a3f1c7e6840f0b6a3f0c14c81a1019e022c1be838102fe3ef2020c19b012201043db8fbc80830b2c7e081d905ce016c33192b30166121c15584950dfa1bec7e68fcb11b60a4c7eb80411f850aae25e84bf1fa24abc7ea40b380fe3f4403e8fc701660b2c7e081d905ce4acc243830d117a14942f68e9f04e20df43f08fcc83633f2433192b309b213447eb8fd1036208941168fc3168e3f1a0d8c4d11fa2135c7ea84d91fae4acc048828103623d3c0cac479032906c60f381e90731065602b807f05d612ec3ae92a116ee00c421a822a83033bac23c85351f9e2bfc01c8fd11daa3f2433180e0815702ac90681eb06fa3f24959809119323f3420781811f960e4c1ca838b1f7a3f6c0ca8ca083033f347e380831f7e0f3c41388ab076e0252055c16f1f4d017626e82e7256617b4584805d1fa101967ca92b31f920bec7e282ff1fae0be47e382fd1f9a03547e080650302025e048816102be150c1be8fd50daa025c0aa406581aa3f049598fc901b23f4c7de8fcb084601940b4924880cb4acc7e482fb1f8a0bf47e6838105fe3f5c2f782f91f8e3b1c90d870b0eae458406c8fd301563b9c0a78525000a) (q (ReplayFast.packedGroup 6 0x1a14030862922720cc43738673184a18bc45890f880c32bbc030833b0ce618bc636913305523042030cc25182222c458a8f7b21f1017608b813d170222d41b04057986e216430b8c6e80831a54343839e807318ac12a8ebe806f036c04540319182246c1f883f91329004e1ee842a802301143d3400f87b24a9a003c5330a7a08ba002cbf517fe36846dc400380063f1476a800480073f2c00182f31f9a0b9c7e48739000603647de80411f2a001c7e0816f00ba032c0078fc325da1c2c90d922105e63f3405a80c11d660df41c8838902a609b429285ed2239003e00182e7051e3f22003c05d01de00167e4800305d23f341728fc705d63f5c1738fc5193244c2001c05d000600145b88087097e48b2002c0030082003c02e80f5000e3f447e080d91f7a3e540098fc5000a1c2c910921b09060c3445e85250bda3fb437a400781b23ef402084c50986001a002cfc100263f1406c8fbd00823e540b7800f00ba03d400880cb00be018424180051f9e451477185ed0a4a34948b086f4802740d406c8fbd00823e540b7800f1f92004402e80cb017e4bb438986fd00263f1c06987331f99004e38986fd001e3f24008805d019644c47eb865f0f361bec20684091f99003e0088003016e03647de805d019601047ca80f301de3f4c7e0800f02de3f147e587391d7a3f32008c003016e03647de805d019601047ca837d00223f140ac800306fa00447e28013097e3f5426e805d008203d429a8086802703647de805d00823e547e98b7101e63f041578fc880230df405b80d91f7a017406580411f2a2b8c7e1800f1fa62dc40798fc102de4bb405c924301561c2c53086fd2442054c29280111fae17fc2418c50802301740078fd301e63f245b88fc10cbe131c37d8fd508923f32007c0411f2a12fc2608fd51fae17fc0c040079fae02bc7ea400380063f1400780d91f7a017405f80411f2a001c0b78fcb1f820e342dc400781b23ef40038151000e003c0018fc500220e5c02e8b7101b23ef40f38fd503be3efc0208f951d6606040d785f88023017400380d91f7a077c7df800f00063f1407b80111f92032c05f80411f2a02440098fc70e6640d2009c1b3040e2482003c0031f8a03dc02e80cb00823e5402b91db006200e401b80651f9d000e00780411f2a03647de80031f9605bc7e0841d00c5000e00780d91f7a017406580411f2a019c20680030e2201ec1ff8fc103b223ec2be81fe8007017406580411f2a017c0098003000d01ee20e8fca80cf003c031c77500b9004e02e80d91f7a07647e08b7103ce3f5406580411f2a3b647758fce800f004c7e480d91f7a017406580c100823e5402b85930df2476c765870b2556001c2928067059e11c42f6846c8027003c06c8fbd00ba032c0208f9501de3f040ec8ae11f960df420d801100fa2b92008c0d91f7a01740778fc103b2032c06080411f2a015c8ed8005007228ec4548fce801f03647de805d019601047ca8fcd03ca003c7e480ef1f8205bc0898eed001f017406580411f2a015c06c8fbd1f9a079400886f9255635842c9870b001e03040308fcf00c63f141c08709021617b400988a70a4a1d42031c00f01b23ef47e681e500823e5402b805d019600442c9870b00c23f3c0318031006e01967e1822500ba02f4048819480c7003c06c8fbd1f9a07940208f9500ae017406580110b261c2c04891db209e3f040678b7080c301047ca803900c500460078fcd01b23ef4048807d00fe000c0088fc71fa201847e1822724d63f3c031870b2436042c5718fc480c7017406580411f2a024406f805f16e2025a030c30f008208e414d805d1f9a003c0308fc116e203c40208f9500fa3f1c001830f0196447c2f6866308f2018c38587130b021bf421685ff064218747eb86730c923cac451406180823e5403d8fbf000603647de809102de28343e3400f81b23ef47e681e500ba032c0208f9501220df40328fc5016601f403f800f1f8e3f4411680611f9e49ac7e180e116e23f040b780b881c30174007800306fa03647de80c1019e1c2c91088a9114d033e0208f9500ba032c23c80628173053c43292ec80c302cc007800306fa03647de81e500ba032c0208f9501723f2407980ef1fa63f0423a816f1942018205cc0b300f63efc03e8fc7001e0df406c8fbd00ba01047ca809101722dc47e0840f141a4c8205cc05d019602e438986fd0cc6066c18e40b98082037c7ca40b386fa03647de81e500ba032c0208f9500ae164c37c870b0e8a358405c80b301be3f3a05cc0d91f7a079402e80411f2a02447e98b7101e63f047e4818d081e3efc50688fa816703647de81e500823e5402e80cb017a02447598fcb07160e540598fc3006e11e495040b3844a284a032c0d91f7a3f340f2805d019601047ca8ebd06fa03647de8fcd03ca017406580c100823e540b78fc116e2019405987d91f9d02ce01c80df08ea4a843858011243609a2032c05d01b23ef47e680cb0122149437b815480bb043c02e84d701c23f5202ec10f00ca3ef40f28fcd00ba077c7df808303ce16447ea406582fe02e47e9805d00ca02cc7e282e700823e54048816702c20df40b481890e16486c120826904de3f1c00385ed010a2bfc3a880c91fa23f3c18280cf1fad06260bf80b91fa601047ca80652566037c0338fcf08e2060e21a846682ff) (ReplayFast.packedGroup 6 0x17a165c2d1059518d61d5892c8c630eec10046238d2e144c28a916b00fd186e34586950c0517e636786d1215117d62bb8aac8b6f1b3c36885b684bf097c20945b7866219c41f186cf0da209542db8f028b730fa4396853281b317d430d85b90bf215f48da857901b117e6311854507c617e430d85f50b72047c27688090a8a0f8c8d28575155d188e1f186230c3315f430c46238a8a0f8c2a38a830af2361a30ec87b196d186e2a283e307be3e3a2fac54507be0f8c2fa8f8e8bf318543078ab100722aca2fac54b0bea17e41f186198aea15ec54845fb8af62a5a2fcc57d0beb15141f192ad07c6151408d8aa50aee2a4a2dcc3e30a8a296a2dbc24d10ea1f5c15945b599a6214a2cec59d14de15dc535459d8af215fc68c45939a0e1854699459189de24da2c0c24504a600ba277c4ef0b0229ea2c6c22f0bf209ec1ab458187f228f22a9cac30c262b422a1ca8f0c2a2b1229ec4130f421e8c8d784f10cf914de670860b19b914d62bd857f156d14ce1f48b388a333cf460044ef87da0fa452744eb83e6493a26ec4dd214a197c85b44dd8cc6197485344d1a1fe43c43309102899b1a9431d91b6898b4b3c49a919e87130e246a08ab503de27c2261c9f3136a07cc4aa41b98372493a260c3ed102112fe4c08982897b0fb492844a18d161a4434b90d0893b3cec560449b8d2a1a2c34886970466389484186028933142c2c78528892b0fe48cf44818d461a7462c447f9c2a3942065c4e90195100e71684471b9904d606380c5245e100a092c125026a00ba23ec1f706c111be3538f8088d30f74816444987b61f9a219c1e30e7d00460c88010886305ec586442d81ae461a0c2c335030903ee0dc80fa87d71af41f543cf8c520f3a215c4d922f23e2c00b440f87c248e2113c2271f390ff61aa923e87f713048af43f38d4e46021f5c69d0d3d0f3e1ed925a875b18ac7a943a586a63fea1ccc43525150e566bb8d930b12361a1c9c911053d0e4623e877a81a301448d1407981a2257403c438d827604a4772438b886a48621c4c38903e207dc53b438992a626ca1b0d24f10de4692190c62922710c7e1f4830486371a0c1c1431787ba0ce4103842e855f47cc157813285ef05241fc834924f90b9e173908717c90b9e17b82e6860b0d2440f42fd8d4e0fb458a895b0db50bde17b82fc8607045c8a8430184f63cc217ec55517f50be635785cb1d7e40cc81142f7946a0bdc1738bbd0d7a216430a8bee85ef2f342bd855517c90bbe184829e85db07bc894886f249d0b9e2ab8bfc85a718ac1ed832d1e8d025e1ed86e7012d0b0e8719015058643da168c2d11d0e18ec74642d18c6618dc74142cb9d163a4c3188e90856b3e6c7d842b3a1060b5a157c4cf07b63df440680f10e790aae3748872811302244788fdc84ff0994187829884e3155c58f857b163509be183828084db155c58f42698e4e067212fc7810705083610681d084830d243fa422d87da469440888090b5e141c9274225847a088e74e91a484430104301421d87da2e120ffc32b0dce004a0cdc4730335076e30986111b79074619c842e838307640fd41b58d2a0d541a9844d1d5906c636f90a8835f1b8c1ec91bc835b21dc83b4089811223c482e82c720c106a63df8466834302fc109419b896e176c6b540e381c6028a0ccccab03ee32420cac3e907f23452025c1d10096073a026c051009a074a0c6c0bd043106261db8277080248520c0c6231d2a0f420bfc34d134a3a920b3c3df04be33ea0acc7bf08d5055670a8e6a800b001473881550c2a183c73741559ce239ec2eb8e71239504be1e0812e82a720042f341518c52094c791414f8a22144c221414b980e3fac400844d216504ce3738629066a19e2090c5e70bd61a54368837882270f64459410f8b964362085c3d90be6014495340f9869a0eb4099837681ef0f8c0e740d98d3a0362070c705100d037e1a683ad2371036671b80d38d3a1a842a28e0a819f0f7c12887aa819713946e640b9954a15fc6e640b7805600840a040b58d9a1b4421340b3a0e2412c0b68fb68163161471440af9c0a162471740ad9c66450472740ab8dd20f744094097866a109a048c1c10161021e1768b1880cf18ac2f4405780ae3fbc35a86af0d361a2c0338cc9010e024408b813d236a2f52048c689011711fc291408787f2021c8d287ff235e1e3c9718bd507c204f41ba8567114a434a043c1b7047201fc5ea83f90692159c4088d5d236a05a40f3803f01f21caa03fc3e10fe5019e033807f133a3fbc02b869b22521ff43dd9181199d01fe03386af0aba32ac30a8cdb10b2185c670406780ae3fbc0db86b506920fe4031807f234a357440887ff029a052c2c791af0f1e019c5ed929124a24b8c0d4803f024101fe1fc89db102101f606d91de80f73fc496781ad015a06a2033c68b11a1018e1fc8349029234f2030c2a91fe101768d283f1101243e4283862f1ece104202bc6b70d5e1a6c343868900ba31a402b84510a46179c08b813d04723aec5c0405d8d6e1ad462986890bae185461b91290ffe46bc030806300ba0196244852280c71adc3088c6f0c2a30dc7f786b518a615744c591291012141c44a88970d0a0afc31491390dce309460888b1249e2c5487c881101b607b4175859523bd01867f786b70d6a314c89488090a0e1ffc3ee861118de)))) (q (q (ReplayFast.packedGroup 6 0x294c7968caa898332445298f35132d0b9638a926f015503de07b843305ca130233fc2650c5e47b2260c85f234a1ff489587cd0dea0fe43d8867f10f2130438cc3f9234a1ffc3c78bb504463db43c68239114e2c72260c3f9234a1ff4895887906921df434e838304ca43e43ff862f0fa21a746c685c50c7609042608d8a8cff0d248d287fd0efa1a741fc838304ca43e431787ff0fa236642e2863b0482365c2608719176d130609e867f0472186c03f42e581ee10cc45582e5098246943fe877d0ffe1a8c2ac85ad036e204487c84c70a8a22941a48385106e18c445989c7137a25cc2e28527101522ce0f383490f1e1a8c03181451afe2ecc2e2925124ae12a241bc9c300c635ea172c559196e0b941f383dd139a082c3188bc3106e1e061a48149103e33e43c181170f0122ae07b843318820b941f388110a8a30cc2c78c34914f0a8c0c244c187ce0b9619d801281ef065426080f7114a229c1728d0911aa161c68348a9872a161c2c78d78908f1c7431142e5869206dc893836105ca35743ff81eb02d611f48d7878f108e4a0c1f0813d22a1229e26088a5032a03dc2ac88a71356018c2a28d04914f06dc0f4c5ad0692449c46a884505ca35743ff81e9098e018c0a2878f250615146b28577095122966538577195103de65b8da91a2a22946cf91271e5e1ffc0f581f70f1e273459c8131033e073c07b83e116563db45e148a5996e15644e683491aba052441b4719a35e1e3c7b292e31fe22c7c11c82a30c520f8c7ac42e58692449c46a884506c235743ff8809098e1e3c2838ff125062c541728718898306546208c09183e130461b847d0fca26142a58c3289831514260489585523c2a219c433187e36f444a8d909147052493e4895996a0d241fc85751b3a15142ac8d8313961e260a4858f1b491d9665a8dbd1b221d942ba85591b391d966898c3f13961d946c185451b3a07dc2c385608ecb0fe41f9878906091c6606d871888671dac219876503b6228c780861107f2225489348a388660b4244bca8f0afe35d244ac7ff0f1e2ce40d18d8e906f15146c24765907e10ce3b581b70eca001421981da8ecb1dac3b281b71b5230e421980048fbf0cb45388f0c80271ba410580128c4b1ba441b408787f20d2434e8845224e3cbc3ff87fd101223540ee878f0efa141c2638ff107062c5406d808688671aa41fc83490bda1afc6ae88d50ffe1ff43c7877d16720f441c180ff1d8e1d4c90b84328c3b3cfc6c441db9b52076c6dd41958c3a307c30e8195192113066208c3f183e302461a8c330b1e130230ec61d07d221ec620423384660aea24bcb3703c10d7e15485c507ee125c3ef835f0c4921de07891a0907715f45db47518ea220ea439c57d13811fce3f98a8a822704dc089486f987e44a461948658a22465241dca810aee29f212ec25d0afe15f46b4425d950615ec53e424b87be148c38985150a260974125802e9073294c413c57f194d0cbe191832e902702fc184807505351fce2bf8d70896f35cc2bf8a8c896b29a42bf8d028967030410942199db60862257c4b5096e12cc257900c896f441425b900e896b404488584b5220d1f9e8e181d28fc3470c7ad47db9ae615dc6c847cf9ada15dc6c547618ec235aa3e6cc370af630c237ac6f519551f1e681857b1a111f161f481f712520c123a2c7451b2d1ede6b9857b1b391ed65db857b17611ec68918d948f530a743d482988f5f0a7414c80490f5303ac03a47a7965a41a23b5c76b19691e6e09e8634829f1a4c0a7479786721ec23cacd690aee361a3c2c1ef02363aba3c0c78f24ee073a3b9cf6915cd1db67b48c088ebb0eec1ec832d04a21d723b5ccad0c2232ca3b2cc3d0c2230fa0d8c62903611d862bb8d888ebb194c1509163085d1d6e2bb8d8e8ea315fc2bc8d668e9b1ad42b347458af635b239fc3c501291ce609c92368e6f1b947af473584fa471a399c10302c11cae82f81608e471a2c36247178dce21d238ac6e907ba499a389c70906f11c2e09e870a8b63426c86585b1219107a60a381e91ab91c4620580b48e1b18ec785470b80fe1c2634b85228dff094403f46f987d24a3c89046f78c563d5a378c13d07c2148c34b83748daf18a45ec469f86760012089c55f0aba156408983c50ca60f648d582570dae1bc434f86f90dee1bee29a86111f3d1bde1e2855f0ab2044c12b86530ded1be61e283d923560cec4068f7d032e1f1414f46ef8dde327a106c3c504191a7e002869f067645a40cb829e8def1bc47f246f58af6329a378c3d9026e0ef48d5854b0e86080c0ea8269927609a236bc34f11851b561a4834717011aae0a487208d3f0a0405f80c706120bec355451f820e147c068467d805618d43aa87aa8cef39541548cda8ceb389416c466d99fe184c65a46699b4639dc7998e8c8cc729a40d18d068cc342c480981bb212d1206350848083cb18a477941e1a24a148a0d6c877035a3f8c25b907a8123024400b418f8af615fc0c741df89fa19d207dcceb1a9a3ac473e405f81f61c3402f41d783ae077c0ec81e52109075e33081d703c2416a330cf1b20a119767cc8fb08ca70f7c41d46499e26398a2c8c32523d20e7a29ac535153215f46ef40d781ae3a9c3e644ef8b2213bc53346478cd2396a322c5870b0a3612168cd6b0afe2a1206ac6d70005017e01a80d502e2) (q (ReplayFast.packedGroup 6 0x118c3d8845f03b61dac28c869d0312469411187ff0ffa08e42ec87af2425062613d80930312433c30d84650f9603220bbc06d0c2218540bb8d9b1a2201b430a86bd03b60474308854b139211f43b541778a8e047608e81770d7a1d5208ec06d0c2205dc30a82e904f601b430886150d7a04741d881ed03b606946c7411d8f6e047403686110c2a1af40f681db1a222724176876a81f30d3407c92551dca20da0d2c50b0d6e1cec2c78695034907b62aa8176823b09ec35b817700da184435e8093023a0ec40f6867d093a28dc22d87b08cfb024c20a867d0a3107b608e806d0c2205dc0f683b100da184430a86bd012619f438a81db0ed60cb41128b26823b05dc036811d0c221854174c5551b0104760bb806d0c221edc08e81ed8aaa127208ec17700da1af420a811d0aaa146208ec17700da184430a86bd0aaa076c47488e71a2227243b5801980320d8201bd1af068e4b8c2ec87f4803307b489488090a0e1ff489587ff235e1a848da92e31d620fb458a82e9023a046411d85950db200dc28680188f6f15640bb42e9a5c6176490f417780da181c30881771182397a0bbc6bd02ee159c03686110c2a05dc6cd86bd04f636040ed83b7044105de03686110aba1edc35b809304f6116c4018e1313e61a840bb83b10f6233845bd8be682ef1a8430889f30c2a350c89481ef100e20246a887050a0e104c1f382e9116a0eac5f3811b1d7605dc11f823d1111200e2be87b780da184413d855d0f6e22f41d888d5156e088455145298d2e48bc2298802834b1a7435b86030c5e14a40d28eb691ab0ec435b827b118a18bc21590f907ce232e18080410e5522f63db806d0c22157445e8ab712aa29e423e8a62917b01b430891a50ffa44ac462862f117a350c2378d2c918b09ec35b80930c061a4c1c6808a917b43e476f83ed19c2162466647b780da184489f8e688c6b42045f340fb8af6371a036c06d0a8a18d43db86bd01f622f456047b78c6a39f446286351c361edc4fd86b70d4203ec560827b076233ac5bd8bf1069a1cec71c48c58c6a1edc4fd8d4d01f62b0470d8e7d05da33aa461c12b005d18d6305863501f62af435e88bd8afe45ba44ccaa70aee2a5231ac61700da18d42aa8d7a8c6b1a8431a86b70c2e03ec03686bd04f60ec43db855503b62a143b589c316f62ee41a6873b1b111ede2ac806c82ff1adc13d83b706aa03e40bf473b8b1e142c1cf83a307ce050c8ad435586aa1cea3d6d2e311fa2c523aac555000903ee07d86bd0eaa001207dc7ad1cfa386c350806d012610545f880fb07ba0ec4374820b0cfa10a42178ceb07ce100419c8347019238e4285858f09621704230844281f71eb470d91290ffa38e48958e7d0b1e03ea3d6c61700da1af4049863507ba0ec4374820b08520f9c33e81db1af636242c788108cfb0f7410583b10dd210a4200867d085d18d630b86bd0eaa076c31a8d0a8eab1554036467d86721174064465f87da197a31ac65f07da32b2036c06d1bb5105635b889907c20d3404986350cfa0eac3d5827b0eaa0e8c231816087671ebc291406d80da04b62bd8de880db3e7c3cd86bd117a185c036845f224501b613d8415076204b430b8f9f0d7a01b40ed82211af501b603685751c0501b603691a884431adc110406d84f61adc1d8806d19de08862c48edf102218bc1f3822082b704a4017406d868e1a8422d827b0d6e0f7404983b10d7e46cc3ff8117235e4b8c11c906f053a01b4917839f0746107c59681ce825b10547cf86bd117a080c1d9812d0c2e1edc2ae8bb8825b09ec049815b0f5a04b4035819c8f6f09ec35b86bd118608e414e807303b61edc6bd48c39186387c1118cca918709ec35b91290ffe46bc9718cef0f6f1f943db83e70c5e186c92a4415882a230635e88bd8af645ba455c1432569229e2bd89d289e3308c20844158c2e13c41db88bd1f221054452c57b1a39105635e841507da15ec8b644f18c2e22ac45e88b507ce2294453841509e122f635e876b03b6342c23e89c2916b09ec1ce86b723fe117c0b048ab84f61adc455925504f6186c31786170d7a15743b581db1a1622ce1f690f89157185c35e83e71156076c32f8d0a915701cc5cc849289e307dc20987a309e244a42a38e1e882b10540fb88a68cbf4694404850721f2197c2084415a1f2469432f8414914f27fc3f2845f13bd229622f8d4f0fca34aa243c27b0d6e0d341cf8b99090e124a3d8c34d001e1ec408183a2906f1c3c3df8442904f0ff490540f984ae03e2405cd950c2e395a3dbc5891dbd1ec68b585f28a2f145c8ca41d1842207423b2cd6f0afe2a2225bd0091b3110ce50b857f163508c60f484b703d21edc33184330dce07a461f8cb51b7a0fe46d38631178236d419d80130e322ca47b282a904611c6631489312271198e0f487648c3b0cec38f867289d745fc10a41e9886603dc0f484eb0f6246943ff878f1016209c1fc8b390346187438c8113137e018c6bb85450afa198a413c8271017294c46a8b310ab2251c031854514fd1ec607b88968e7f0f64958420f841e1cfa275c0f7107d07a607b8195107e225c0f484ea8cc7068c6c344eba34a20443d887ff10121e3c2838b391662068c68384eb1b0d07a641f8195234a1ffc3c7880b1672198c8d287ff0f1e2ce479581e903de068c2ac89be9017156426047b19922) (ReplayFast.packedGroup 6 0x1b4107c09307620cec23483a7012a083c26780f109ee032418491ce8877121c1f3843b0c5e43e47f7435f934225ec4b689e713aa28041a3823d06bd121e243806d07620cec7be8095074e0f74394448780da20642ae811c887701b41d8848708020cec21d867289e336a43078e72893b191c71644878762121a025c04b24523d6a243c06d067611a637380b50ce110ee373809310da132c33880c90da221da1d3c6e705d2109a1c7c6e70c5e192c32690f9065603241f3846882df05bc1d1438d8dce024c19589eb01910ba636887ee8443449492541ed89e613ec064417382e619ca0d2c6d1250d05ce9ca88b882df0d341c7816102060dd208ecf9f0c2a097207cc13f11850386838816f1f6d034e35b806d012609ec069846301c20ec419d87b1055e0a642498047245e0e7c1d184010a8211940648b4d0e95038603680d301f203840b981a5082a01bc0f6811d030e11f408d41ed92e618544bc40e180de03820b9c173034a03e428c80d30d6e09ec29481ed0c3614ec1d383e71022161c2c941ed81f214a48d287fd225618bc8b9859282e705cc0d2c54501a505ce03680d300de03e41ac86b704f6196c049817323da186c34985d303da469440485070a760e9c1f3881121f2104c20884c703ba0c3c06d82eb044246740f782e90c2a2a0c47088df03490ba618785d30d26196c049891f123a2ac40d2d1df071a0afc29183af03490886174822113810ba68d288090a0e104c2d78810844318544f641ed81f219f403680d300de15340fb827b02e647b4349861b0d6e14ec1d383e7185614f411c81170a4619940d2c67303fa0a6a0b9cfef0c5e43e41f690d68287015485d40f98a8e034a037c27b076e433c90a806f0c36193420340d380da050c0f680d30442038407c811da3322ea207cc06d0286034c0f6822101c2061c0d2869d01f21b9408e82e909ea19cc18785bf03d6354208ec62f21f20fb408dcb8d0c2a2e52070c27b0d6e0472069c06d028607b4069851901f209ec07081a5023610ec317817305d110ee8d287fd22561cec8138592834b160c76f862f09ae0ba208dd1a50ffa1cec35b811b0c3614ac2c9411b80da1b94049864b0c9a121a070c06d028607b4069873b0a3209ec1db81a50b25034e0f6806d028603e413d822101a6038408d862f05d2135c0b9c4f509663c3a08dd0f907da0f9c8d288070e0a1a7408d817314ba1854529411b933e18544cb40e18a9a150c340811b03de14f41f386a1225203840b940d380da050c07c86e50876192c27a867309ae0c3c2df81eb1aa21a7435080d30aee372a21dc06d028603e40f686e501260ba4317864d08763b7c2c184878ff2116e27e80c8887707b434091290ffe1f748d7806d03da0ba4317843b0c2a36dc65b913325c60aa411c8551165510ee0a78cef2522045c3ec852285d309ec35b91d10c3606a2110c06d0286156407c41e5866207920f6c06d0286155407c414384f61adc04983b106760abc8378493008e050c03784f12572430c131406f87620cec249906f008e09ec35b809306aa07b40378ee5080210ec0644143808e0ec413d86b708b601cc3d884f104c503e635e814301f2159a08ec34d0756127207cc143023a09ec1db80f9030e0ba41108415976e18545f042e9976618545eb4187978618545f94143823a01b40c3814305d210545d342e984f61adc1a683ab05d20e7a20ac27b0a5e2e8a0c3c11d0d6e09ec0c386b9090e2f544ee8e11069a10541d580cf042e2a7c1cf91e9168233240f782a92139121e08e81430d7217642438f8e8bb3176446246b9823a050c36e86b9090e15f451546dd8dba050e08e8143090e2faa0a1c11d028628e4243c3ab090d050e20a857517bd047613d811d02861464294852f0e7734ac30a8d048a5334fc30a8d08828704740a185291a5215f453688c50c5e349c76f45298286047436e91a50ffa3e9422d827b0d6e024c294852b1a611b7613d852e8287337c08ec11d0d7a050c2b3452fa34a1ff43dd912b0d3a1f94237858907ce14ba340ce1f0c2a361233ece5b0c2a367a2a6c9ff0c2a27320a1c11d00da3fbc8d288090a0e050c1f390f9082218bc18784830ce5050e8d288070e0a1a7413d867d0286153454f89dd02e7046c5b781ef02e60d0c455454d92960d842be8a56828746943fe87bb22561a742a692ad0286176631785d882871a7489587bb0a9a09ec35b861b256a14ac0a1852d0d022dbc55245d9a34a1ff489590f9204e176233ec67d0d72332446283ed0db91ae68d287fd2256231431790f922e60fb4663467d84f61adc8d287fd0f7644ac34e845b0126153446285290c5e14ac87c85d987da333a2a6c27b08de1624297c62f0c364ad40a1852e823b04740c3854d0c2a1f1a2a6c8a51a7d146668a86151a9d061e03681ed076e01cc1948406823b01b40f683e7076e1adc13d8093023a06440c3806b07460e6491744f180520d4c905449d873e1dd45cc91ce85db132c0d442e99732101c2498485046907b61db827b0d6e024c92a861b09b21934064873100de124a07cc3b704f61adc1aa809301f105de3b8831c823b09ec249829d061e08e4278406d8d7a04740bb80050a9a01b20edc5771c8101b603681770c0e184472f86bd0af645c20c4c44b005d05de08e854502ee047435c806d0c2a1af4049827b0762))) (q (ReplayFast.packedGroup 6 0x46943ff87fd235e1e3c3be84d508b612fc87c88110a7a079c264811a83cf3d1485183451e860b6c6ae875703ce458492e453d9826309c5c1854315e1116e1e2845a89ab185c30a80110d7a19a463c8b6100c233aa264c0871751116e049896306760ba40d2841b974a025213ecba70af62e8200cc5cb012608a42f1902304fa00621a0c0c106810fae7a6829a841f16dc1d641b59a0a185c69641578b9610d4811405580aa0ada0a7c57b0aea359c30b8dd480ab15dc5a24019889e055a008c01900aa06d400884510686151c107814f0c1615541dbcbe30af62f2a0a7c019002211441a18055036a2f3c2aa857b17cd00460da805500321af41f583a520560edc0a784c90c5e113c23080110a9a3e2c3ce83010836185c5e18b8d0cbe2e7a20dcb9b180622cc5d643eb84b2106a1d2c3a50c1641fa1d2cbbf0c1e2fda1a1c25908b506d602a80190a7a17640da820f0aaa0fac35f87fd2256182c1a183a5085715ec26a43a59bde37d46ee8589206d0d0e6e2857b0aaa383a17fc2ff0af615fc2aa8ab285ff2a5c2be85551bb906d62ec853d0c2e182c00c81b5089e132417f41b58bb214f430b860b036a0bfe6be8db11b5e3b7c2c78d8a836b00642ec853d0c2e0154815814f036a10ac4d1852304720d0c08b903d1d761a846c241938afe2752008c0930b9640ac0a78443036a10ac3e583a50056008423080c903c20bfc0c980110925176629e86170c16015400c83b70a8e362c2ba85451b2d14f602a85d9003211442f2853d23ba180c6fe857b0aaa39a2301c6bf0c0637dc2bd85551cc5180e3ff87fd22561f742e386211f0e484c2b58cd48bf7067c1eb45e58a8e176602a853d0c1e173e3ad8d708a7b14f402a81db83b637c22c9c57f1be115362ac8ffe8a7b015400c85cb076e083c0a791dd088606d422782391fcd083e81586b704f613647c5842b012622bc92a820e899f09643d54465865a1c5220dc41b0da21eaa22fce5f0af637c21dbc0930b9609ec815845f08c610ac232921d076e137c267865489bf096c124802e899f0bfc86281431025117675f8feb04b600ba1dbc27b08ca40ac1db8f8b2429083e2e586b70c061174107445b8126179c09085cd0b9e03e2185cf8f1fde088c86b422189be206c36d420f8d6e3e2c39592b4836b172c35b80930bca43143648457089e409411041578b96115c110414b91b2136c08ac4b30b7d015602a8555022904961f0888a822b1af400c885900aa1b9431381250cf219bc08a833d0296136c10c85be82971b9431388d90c4e08a442541258032015435e885909ea189c114884b0a8a1b940a580190c4e024c39886710c5e04920a5c7510c1e133a092c1250c1e1d42092d1a50ffa44ac0928aa1204e2aa2092c5790afe374208ac6e501260ec419d8ae9041e21d418592a908b610ba02ac0190c4e024c02a8feb0296007422891252112015400c862708a2451c049814b003a3fac892811502ae0494291411580aa006404981b50c4e052c8978451003a3fac89290bd0a8e0fac11c914723fa045408b8ebb1f1d10de3eb87d301ca4a2220dcfeb01260eac1a682590bca0ddc2e680f8865725440f781f313dd015600c86bd10b2097402a80190d7a2164157c60f055e0d7a092c1030282014409242b19eba0b72100c6e707ce106c80590f8824b024c2f585e508ae200204bceab012647cc09992a9012d01be19d871680ab1af400c88590c4e3b44860806f0ace01542e586b7012608a4811922f04fa00bc892812523fa0ac2037c01904023b4486080550b96189c049846500de08a428884ad24961b1c21b8775246201d413d8ec284033b4486080550b961adc3138093040208a4811827d04422d9c23342018dce3b4486080550b96189c049846504521444925843706560e3433c80ed054d07d6519857f179501b62bf8d1e803307d42aa806d040207d429e801901a71b94198862907c619e491291c08033034c10080190a7a1e6c27885190a9a183c5dc8b210a8632b22a6cb5d17da339c2a1d1a51012141c3ff878f07da088c8638b148a7b00640fa80d30aaa14bc30782d08a5f2af42bf8de4803307d410080d30a5e1e6c2ac853d0aaa181c3f486151b6223946868d7d138a2eec00c8cae8a7b15140fa452f8c2a181c0fa80d30aaa14a6543857f1ad914666a4860f1a1510ee30a8f0486c315ec6f241f5840201b432d843b0a32183c2948e5b1a7e3654297879b17c214f44f685471c1a44a43ff88090f1e141c66d83ed04460d8458a90f90f1a07d431d87488a7b10ec29485190c1e15746ca4529887614a47c9452f88763e7a294c529087608b4295c57b197914a621d82011149146621d80d319ce10ec0698e7301a608046a48e5308fa27e41f687e50a9638621afc35f156510ee30380d30876377426ac5771c5d10ee06984d50c0e10ea26ac4d501a6181c116857b197d135610080d30c0e15ec68f443b8af637d21d3c57b1b890d7e2bf8ddc855f15f42fd420180da034c049843b074e10041d8833b055e080422d92b7101a084407180c909ea19cc31784d506be003c2aa85210a3214a430784af1ad514a62578de48a33181c30a87ce899f2b342bc8e4486bf0f9c2aa854507d60d7c87c84f086bf181c30a8a87195e0d7c5bd8bba88b70cec04986d105d2227c267845a890f007491443a78876) (q (ReplayFast.packedGroup 6 0x43743648a5110650f3e280806300221f345be820b15ce30ec1ee8c410d3a0f3c604412d878a04b2280c0630ea1039e03180e6895b07a4860825903d214f435e81e910b208de031825c844f00440da41e98022018c0dac6bd03d10476325867281cf004441f406380c600e4031811d01ce185c30a801118f206d46a691270ffa1df42ac89fb0a8a386c18f8cea836b004463c91d907b61ba419682270eba2fc492f8ac10416004c1f385451c361e0467540638022018c30b80e70c2a116c11b86bd023a15641e591d90a0215140da854d05ce12b456f454d8d7e1ff43be83451e8a08e486287af04ca0e1c1c181490061140657a8c2d170e30642a18c8c846f172c049825906863afc22b844f0da233ec91a81a781f209d411b81a70cbe0ae2256cbad0c062e6a0dac1b5199a2d0c3018e2288b739d463c8b6119d6180c6a6438da35a16fa031c61701ce18541c6830b01ce047403186150c2e0e34008845b095913266a990a288b703941738adf1736116c60140e584160f747608f45022e08e40ea90c50f8602fc072840b002512b630b80e7023a018c1ee820b002247646428af5170e30641e7d1b50d7e045c3ff81cf0f1e17ea031c3cf0616039c30b811d0022156426484ad0a8a1404551895514c6018c56945018d4615fc92f89d6899331342bf8a4a895b2f3c2bf8a36879f185c0738615071b132473e42278ab227ea08ec11d0072089a19acefb06850c2e0498343113a4714134c44f069e03e2113c0e70c2e00448ec814f16ae31bc7318ce11cd20aa435f91891fe1061e2bd8c4c826309642cc412d87ba152c098820303aa09a40e7411d81ce185c30a812d1015039e08e8039023a039c37286290c2a004435e830b080a12fc19886710cf218bc27e82b3044e156461083cb21f20ab463d81871d8a1c1436e42278dca00442028629066219c415986bd0ab2089a159c6d7037e4d5400b4227844e0f2c159827505310c2e31491f30266192c27e838c81cf047401c811d01ce094408e80e707be18a419881bf0bca0b8471280430535089e1e5811b80860a82073c11d06160cc400886150d7a024c25f811b09021afc3ff91af079e08e41228253224a039c7ff82270c5e43e463d8f63030d089e679867281cf0f3c00884bf066218a419a90f90c5e17e4339822705ba039c7ae43cf8022120435f88090a0e1ffc3c784bf0c520f3c31790f91a9e31ec677833507c63d5a1e7c3310c5217e433982e101ce1dea19ac0111a9e19f45628f0918f5046e30a811d06160cc431486bd0022036428886b5080a12fc2a583cb03ce3dc426a86a321a21afc16e87fd00861df414f826521460e0c1a4811a864338f42c28e1e8617047435e830b02661b9c1e7833506421a3c6798ffe879f004408e91f30616192c3738463095a0cd41908719002d0cd608e91f30c9a04cc19a83db0c52091412982bd1ea20b72185d1f30c9604cc1e780e70a010476185811d075214f686086270dca3b4435e8859047200442a286470c5e14f42a68f4517a515367a2854d145215dc516454d8d7a43e41fc857f171d14f60088a4308fb00442bf857918890c2e08e90c104b20c2a1ebc8330acd0c2e35e811d10b2430411c830a825f15f409743d59e8a3e3a097c57f188d04760088615023a0f5c1ea8093025e04f4311852308fa18841f0813d0d461afc4048507108a18bc8df8f2b061e07ac8eb8672825f047430a83d7025e156400883d50d461afc40485070ffa1df423e862100221af41e586150bda0fc442291bf010e18bc187867309fa473c13290a3172911f635186bf0ffe1e3c1198d4e87ab2bc463b8c7b0d3a1afc3ff88090f1e141c29e813d07c2309c63d84bf1826104c80c83d4825f0f5c08e86150bda004425f812f03ce1a8c31086bf0ffe1e3c11987290d4108ce5898d4b00c2326a0f3cc2718d231ec4c6847d182504be0f386bd0126152c311812f11a2153412b924483cf00442028615097e1af42f6853d0d46188435f87fd22561a845c281e707963dc42b386b50a2208cc86f87270e531fdc04381f7133d1c9e5898d4b0552326a350cd3f010e336a1ebc11d038e156430a86a107ae287c55f8a730c0629721ebc3d70afe274c79a8dec87af15fc68e41c78c2a3e7a08ec11d0226004419d873f0776176208ec615038e1a8c35f87ff0f1e047456e82e7030e01845ca411d838e04741eb841586761a8c35f87fd0efa004c1f390a304ca3d147fa8239022e0a6c393897087af18541eb91a908290f5e08e81c70d460f7430a86bd1fea045c40c85670a22148c86e819f07ae1c5e8968e5487af1a8c35f87ff0f1e14ac1eb918c8a5714ac66d41c7823a18540088af106761c5c00983e7038e1a7463d41c7970631dc35f87ff0f1e071c6094717802218547f9411d8c2a1a8408e8a310ab22264382c6a324be15fc4e946b996ca1ae458146dd958a297435cc3f921f11a8630a8011148e15fc624468187e246fc4ad87fa8ccb398c6a18c6f16ae180c670465f818e49e2323ccf30cdd01f61f8884500fa2042310cd4f1cf22d946778603855220b229ec53d18f501f631f91271012141c42284c71e5646fc0ee807c8bcb09441e081bf09360dca2ecc40b09ab02fc13c91ce8993004435e81e90c2e19a463c8b6119d6116e893918900c10b6e06d842483cf18540b485ed0022) (ReplayFast.packedGroup 6 0x325205dc03700a602640c984fb066218a400886bd012619c40d286c7044a076c1299125055e01948c181070a8e1aea04cc037066218a413e8f490ce6079c04c8251037e07a424d86ff0175026601b805304fa3d24198867303ce192c11a813300221af4049855d07960ac404c80c8856302ec2ff829e855f15740a0802f0896078213ec48300a508ce25f8607031d089e19886290072095478183ad044a447c099848b053508968dd911f05b1017e2b9805e82a30f8c04d8150840f0cc431483df037e447c12883ea83ff089c87c41e98cea0a6a0f3c3310c520b8416e82451c69076e00f824523e106161ed8629056206120c7c539132500de029818f029e00da09cc0930271053e31380932392114424f86932112200209cc259081d02be05785871e2100de0298555031e00dc0a7820100a6024c0ed822d1f2604e43038206829f014c2aa818f006e014c0ff822704fa079c8d290f90ffe1ff4317878f22561df4157814f046607a411242af81260f8409e807d0c460194291867308a6112c1478cfa84fb157402941ff831e00dc029809303fe08b48d287ff0f1e053c112827d0d7218ec5af427da34a1ffc3c7852b00c21c5a112cb5d19ce0184736414f8022181c0a782b70af62d520a7d1a50ffe1e3c8d7814f1eda01845cb41ff8022014c04981ff045a15ec15b8b7f18160894624422d877601f20edc2010022076c3038b6d1d0a355c3018cf683cf00440f381ff0c0e30a41168c14849f123c33941ff802207fa113c011097e181c29c418f831e08362aa8052840f39cc7b68bf88403004463d86071905063e0c78a9c83ff31ac3038c68831f014c008818f08a20d0c85e823907aa03da0c7c037031e00447cf8fa101ee181c7f0835e831f00dc2068f9f031e181c6ee857d152d07a61f88f210c7617bc85182e683b7188463d408b86760a8414f865106120c1c234405d8f9222fc1ba403780a6155402e8053006e04f40498623011501f609e83e10de20dd402ac453089648d201bc053225e17b432d80371fde014c008807d0aba015413e8087045a2e0202ac01103b60adc2bd805483b7088c8d287ff0f1e08f42a1823303cd01f629581db00fa09f47f08b9280fb46943fe877d0d3a0d147b68ad9160a217403e8afa83b730442bd8c0a806f00dc7f74139967a15ec5ad40378022014c02e88190a8e120435f87fd0f761ffc049833b225e0e3c3398bc521ae46d408b80650a1200dc8018e0d1fe638b41f989ec825f04e412b8247025d053e173823d1e8a4b8c60b413987c21ef41bd8139246904be1f08739246a0dd208ec33b1efa102c13c87f1046901ce05f80c1040e102c0ff405d80a6155454e807300a63e8400880f70906017207bc12f01ed0396450898680e70394029801107b2430c1dd873f00e61554275407386761b9c0498073041a0a7c13c81ed023a0322072c053225e014c07285551f1d03de520857b148903960728053002203dc0a785551f3d053e02985551eda0adc2bd8a1c81ef29042bd855514890396029857f056e11f42aa8f6d1f3d018e0f6867280a7018c029814f0d7a001407280e784b2024c19a40e580a6039c0318053029e1af4002825901260cd430b80530c1e07a2029c05301ca053c00886bd0126089c07b40538126018c0a7820101ca076c12c8b8b0d2a4714029824f0eca12d444b84c10c0610ca127c01101ca20fa0edc0e500c614a430382d081cb018c0a782010126076c07282278c4e09642078b8b0d2a41b2072c14f00c608040ed860f0c2a004463a8de50af610ec31880e4840300440fac3df0c5206fc1288331223e0b8414d82990782010a0edc60f0c2a053c0318011012614bc3138229093e48d48e281db0afe29245638a2114ea180c52f41db9bde0abc625414f83b6053c0fa860b0b9d07d6031814f0f9d039e03180e70fe615fc3058d6c83b7076c35e8859029e089a0edc751029f018c35e86150c1e053c1d28bed10b2183c0fa414f8c1e185c031814f03b507a603185931591053e30a806300221af40a7824f0c52216419881e901a613c41728201002507a630786150d7a21640f4424f829e1af442c814f049e183c30a8063002231d4072860f0c2a004420a8c74849f053c35e8859049d0abe59a8d1f0c0632fa127c60f0c2a018c0f4c3610875064e31483310b6e3c0c12a843705c1053e031814f03d2183c0318193152e15dc55441938ab2018c351925f032507a63078011149215fc625414f80c60aba096c2b105b1039e543860b15150396307861500c62d747368ce70c061462031c063007207a2031c06300221af411880e701ca096409640e58022039435e814f00c608c418585590796172c0ca8405049e1a24289902323c6479418c832521fa42b486f424f849e018c00886bd01ca053c2ac91e1032a0f2c3518ec11e8a132408b823904ca0eca185c545029d093e0a7806301ca1af400884ad15ce30f460f83150a8a21bc4048507032a10420a7c063095a053a11bc24f2249039e0728063002212b411b854519b2039c21984b50eca1fcc18a8681112d039603180110d7a08c418580e4825b024c77d90c481cb04b403180110a020f3c35e823101ca47820a7c14f0f2904b603180110d7a14041e783dd0a7a159c008812c8a7b1af411887b50a221a8c2e58ff51e8a045c11c85231d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x10ba199d16306f50cae19d82a083170ef437383d90522062c312842f084e46ac42b832b24ca19ca195d2a9056e1872191d10120e60e0486a431990e6251a185c0bf04290c26316859a82df0f641a686b7073e0d3435b816e85ff13e405f90d085f71efc11581a8806b22a41ca86451b3d00ce01a803300050b3e6d782ce85e70a7c137842685cb10bc27584268307135c0c14285850a408a158c2b108f211cc7d942e3984201d409f837a83a31ba40e842df818201d20d7c1130acd02c62ab81ae815b02c405641af82261b8c1df83d905be06bc998842685bf45341da82b708d90b7634a85d10ba60b4607c8374859f36b46dd42bd90da16fa056ce131cd2163c05640b1a28202c405642b7818e102a0c5c18b1a6d0ace2bc8e4885633edc23b910682cf059c41e42af9b5636da13ec6af07861b12130c42b1ba215d46ee425b84b615fc50d425b943215e4597424b84b615fc125425b997215e452a41b9897a06e408f425387f23c1a125c57714b10926946871308ae33ea0a6c3ef029a0e12122c83b144d08de0f88b10846b07bc1004129827604a44004233a0ce4072116c1751105089617d8280825b0964431862b025a08920f6c1ed0cf1089e3139146844b41b4207421f908e4bd20adc94d0af62522033c62b04aa019c76b908d0b9a04ec0ad420d845211aa103c62904a20cc41ef82e10dca222c202801705664a12100ca7903ee2ada036c951065601b20b3c44f08ae14840b3413182623d0477f8d3e83ff1c7411641df8dca077a0f4c6a70931044e1ec811283cf174c39a41e58dc611220f1c101145d076e3569062834b078c254416790c6059a0c2cc430af6314a098ca73129e07dc5584113877604c4089411b8776194c09f832d030a389408d419383de221a0c4c4632469061e17082df06460af20c2c8cd04a20a5c0218075108202fc250417f80860b8208dc251023621020bdc44f246905ce34b85150a2645ac1bb40f1a2ca085407480f102e60a7a08ecf7d067604742ec4151a4f60a6203ec71d00fa159a0a7c70b00aa01fa08cc3e12445041613d839f0746041420b8b9902f60a5a082c3ab0d6e09ec1a6839f1ffa0eac1a686b704f60e7c387835502fe10fc8b540fb869a1adc1d5827b074605748b3916a813349148ca406581f245ac1bd40578dd64432029c20b12e204147ad403f8dfe1c2c446834f08a6062201bc0530aaa00fc01b860b0022015c635857b1895015e07d805308a2431411c810f00ca43ac36485cb007e00440498099049244940f0811702520d5c34c869b00ae3aec2bd8b7e821f043c07dc0530aaa00dc01f861100223fca01fc0530aba00fa05dd0031bb500fe10680bb006e182c308814f02a200fc45389ec807f1a8c35f87fd01f615ec6e18de7179223e447b803e81f71a8c35f87fd17c2247448f8e551c1a00fe1a28f451d8200fc08c80fa82a3151c029414f841a02ec35180370c22014c049814f027a0f8435f87ff0f1e08b4311852308a6112c91a86ff21ba14ac0cf85331a35053e10680370c2202ec7cf41338c6611ba07dc77d0292207c1c3821f05e60b3c3a983330b9214341bf40bb80a6083405d810f08a2431411c8f45178902ee02980370c1608340878451029e0eda01bc0530aba00dc008820d02a2014c2a38133006e083435180bb0c6a03ec0c280110d4602ec35e83cb1e8a08e41a286bf1012141c3fe877d006e05241c38265030e15ec690829903ee3c920c3c6a30d7e1ff43be820d006e350c18f8ce0826700dc10686a3017618d407d8133030b27cc2bd89d682671a8c35f87fd0efa05247a282390f761ffc8d78133203e14b207dc0fb1c2504ce1a286a3026600dc0298149070e09940c2857b1bd23db415b848d252506163518133041a00dc0298e571eda2d5c19683451cc6171422288490472123414d8265070e38cc3c1850b0fe902ee0498053017600dc106813d02661afc3ff87d107c20044311822d0a461114229844b19f608e4128866508b62e446e94133841a00dc008813302a3061c6374133812602ec0298451026600dc1068635029f3b047a281170472148c34985e6826704f4385852304c208da096c695069e0d4422690f2821f014c06cc45106850196106806481af22642bf89a88133096c08740659f1e0264305805300ca0bfc2288011218a1c0c07b40bb80a6155404cc0370a69019637d803780a6024c01b806507be026409e824b08a6112c1288cfa8133004401b8099040e019604c80370c52014c00886bd01260cc403281331e9219cc1128253048a44942ae83cb0176035c0948523091a218414f40d780a600dc0328f490c520cc435e8011013204cc11282450ce6024c1138253213208e431781e50b02112c0f081170d7e07fc3ff8201235e3ca47fc40bb91fe04b2032c053006e026431484fb09e601948f986e7244a02ec89b9253002d02ee8f983db066218a40c281db2105019601b8331013218a415f865b00a6004435e809301760f8c0a78151044a091489280650aba04a41e585810896123c14f865104de0b8c11990f121f6035c7d840bb80a600dc19880990c52004435e8093032602ec0d28253048a44940f386cb01b20abc03291830d76041a0f3c0370d7a0044029862901320cc405d81a5048a13ec096d0830259069611291bb223e0c2416b8281003e) (ReplayFast.packedGroup 6 0x15140078037080a1d0448382b500ed00260078009017a3ff417180659d02031410b85a700ca0ad474d888f116e32944644065905615d441440098012194c466834f01f204fc34882510d2e1a2c1538cc1001e10141a8852100ca15240b182d701ca169407489db0062446c88b84751f7503a6329813f02ce01942a488cd001e085c1a8816305ae169416140e5919a1a4412886970d160a9c66084fe80cb23341a782510ace118c0a9400980ca00dc00483750d16469c7f2400982b6095c052815b06d2091c12b82d104b201940078217001221f407280e905ae06ec2b391a70d5e41d20ddc02b080a00dc2a48517031e0ad44b789a7142227f45058a050552093a072c405038a072413581cb037613ba004c15b06d2091c12b82d100564494007840500ca00dc00482e3052203043398f1f11fe0b7423182fa80130da40158259048e003c202821705320b5c21e844100121a6429885a505ba11b40638281031e0ad44ed901b0646039214cc2e502c5056e0ad8064849f1a9438640b18162319c644901682b70dcc34591a7023101960ad82e300ba0194123825705a21f2c1438291008609640078405042e0a641ba861b0232152483e824f03150a66060803706d20a6416e82e520fa10140c5818f03290b962a48fe48533101478f87be831702bc880415b80ca091c12b82d10056003c10b818b05323a84052815a8533019412c82990d0a0b7400286c122190b76357874c853301941b4800f048e095c1688405035a07143df41ad89de15e42be91531f41062e16880e98056057a032c373069e2234032837b027e148414c82e301d21f2c1a7818b017e06b20c5c0430f92003c20280eb01da118c83e818b09a202b4880418b842e13bc0c580ad0cc10a661bd852106e60d3c446806501d20dec00791eb05320b5e2028217032a0ad418c429986f60dcc00791eb069e04fc27f829902a50b3e06383408533101410b846108c6169c161803113b60a62161c4051d360ad40568613097d0a9e171804301d602fc085418f831e182425f429982de446a0adc031080a085c0d98cc302b5093e27788ed1f4106b614087a8831712fc309819482a7054c3d441139bfe15fc56a40af815e02b2007c113001d047625780f1953602c62bc8dd680ef255c2bf89d8801f003c2aa803a80e706b425781491b91003e1dd80730316094401d83d906ea003c03b869700aa148a039c13d0076156c03980111fc901ce0c5825107b200ec1dd807701620cec7be807307b20eec058880d0676062c128807706d2095c123803b224a03c2039c073056e047439e824f011508561a481ff855218ec0c040f1842a0c2c0788071072502c60ff82990076156c05842998776220408c41ff83fe00ea057c299015e181479c8320815f02bc72285851c410a6614c860509390a660578e60832315e472641559c2a055423f85851c55062e01d81ff077645d43458823023300dc7f240b18a6a3f943058260807702c434886c700760f641dd917706ea0a448b1836e81630eec058410ba1a20b5a058c03b01620f640c581190be6003c0858291050e458c19a80df00ea133c05e80fb0009062e861803b07b2458c08d818b06f5046608c811300760a4402383d9023601d48bf8094823300ec1ec837b22c6046414c83950129046601d83d906f60114075819100e900ee153803b0776094408c42ab855e0b0c13842a780760f641dd914b06a200ec1dd83d9027a1bc48e190dc83131974835403b831200ea134cb630c262dd2118c66d19d906262a280b080770eec15681888013005c00482a7050600ea0c4c0b10a9206241ec84cf055600142f980b1012603ea0c4c1890a9202c20c4c85707b20eec0c4824704ae0b4421a82ab04b213fc118418984d2062419383bb22ea0a741a7828084d3215c1dd80b107b2118c16e883306a20d3c0324189877602c41ec8113059e0dec123826907b20dec12b885707b206241ba42cf859e0eec1b482a0859f04ac09f885702260eec05883d906e62194123826885570cec08983d90dce0eec21780b10616459410a871f017a0aac1a6889b05ba4382155c3d90dce0eec172426f94a20de2079c0f30721074656185791c7506be3cc8ee082374ae419940b1816206bc1df811b0de106be05883bb035e1c5405585df24dd054e11282a081630eec0584121939226ec27389c081d3048409f81528163044c1ec80b105c60ce407481d1066a159a134c29f05e60e4c13786e9059d05be1ab89f309ca274208dc3d910461a2c290837481630f6408d80b102de17cc8ba837b00ee1a44155836104d20cac316436182de0d8414e42b385662b3a1b0c0b102de45d434882ab07b21a542f986e902360d842138395860e102a1b0c33b0bce18b20b7c3610676044c0b7829f0e7e091c1ec811d04dd06b60d68a9b198a2cec6eb82a90346414a0b7c3610162044c861833b02de16ec6288672871f12bc6fc416f84f605ba1b0c0b10aae096400280b106c2096408d838f053e0c343168ec305550e3e37483d9050609e420584268703283c30989fc86c302c412c855702260d840b7800486c309ec002435f895e313a08dc113023502c608980b10acd0b3e1858094855f0b3c15742d1a46a0b421abc4e309d2275a118c2b104610d0e05680cb09d245520dac1b513950cd61ec83bf0dc6)) (q (ReplayFast.packedGroup 6 0x3341bc868b0d2a151424d92450042026c824902280bb021c02a807f07c2001c1e083c3001e02242a28037080a198c483805d04ae10d48cb409989b616aa02ec1c506f2223424d81630c5a1b4c2de805c811304f403f4087843e01fa041cdeb1c7501fe01b800707820f0c007807f0105017602e89e8810706d46dc8a8d1a2636f461f8db50c66219a040c08902da3e5a03fc55303220742032ca4d0afe313a02ac0070786001400380550526019403f821f0e3a01249224065800e0f0c1e0805500ca0db42b3851108c6148c024845880cb003c00383c3078201541498405111a01941bc8697069e159c2318037120e042c01780490a4501964468405008a0d8c03a80bd01823b9478f83d680ab001c1e1800f0dd60f04202805507c204f410f871d108e159c01b8907038a1b4c59b862d0dfe126c03281d51082480c19740658136026202ec669046209a41549041213e05ac8324055801e001c1e185ed1fca3e8454e80f7010e296a004cc5120ea19ba003c00700120f842ac855f0231001e02e800700aa09645c5869506ed01560418081091a0274041855b0012001c2a386bb001e0f842aa808108961b2c032805502e60ddc34c82470ba9020e00486d10d9e017404e808101d2020c1ef83e1110a001c00784050d9603947d48763166e059c82b8365142606cc05286b10aae058c10b82d71d42063c0588cc31289029604080090da21b3c02e809d01ca3ea4074876302ce1b2c59b83651426029412740e584b21784072411d806e241a041c67105de0e4a040c05d000e02048d386890a450206003800f001210141f082b9006e020c04080bd120e214c10c8cc2800f148400340e59fd626e403a816680e730740b3400780120dc402e809d0d961b3c368813f000e15542ab85450d7626e43d4807502ce1474117400780120f84039800f006e0024367805d0da20dc44dc83e1042e04fc85e809d0d961ea403a8167005a001c2a4846a800f101433189070ace001c29282b5140a182470e409d813a15540724115809201d204ec00900ba039404e85450d9e1b44323864b0a8a1f6204ec0e5001e0024367827d00ba00dc4838405013a024c15c409d801e1b3c13e82270cc615141ef803707c21b2c368836706e204fc3a089b90f5201d404e8325022a0a9c28e8299101d04564b789fd13b2111c09740e9809207f47bf807481cb0a74004405d80ba156c127855500b9031601b8b79006e3a446808d631d9e323a04fc92f20ea0454236405d813e155c02e815a8187115c0bd40a58a8a1aea02ec09f00121b4400781c900ba0814331405d80ba095c123800906e2003c1ef809f03920214367855903c2029495c81fd1dd616fa052c00f0012027c0e483df010a01741b8824704b2095c2ac81e10a8a2cdc004837104b20f8400780e4810b00dc06180c501090176004809f03921b3c007805d014a01242a28559140607f41c68074814b00dc48384050a4215141bb855906a2058c074405d80121b4475f809f03921b3c00785450586029409f813700ba01d48b181c6814b1c241bb405d8a8a00dc48383df080a0f8409f81370e820294153805c814b00dc052811c8587027c2a2830c857305cc29142a78b760ad20c8c6150c26064214cc8b90f5106b667682a916c5027e007800907c20a6412c829d035a10140028549013d0a7601b83e10d9e09f47f2429980121b3c12782990e460dda14cc00905321b3c127827d053a00b4235429d801204dc09f82990d9e093c13e816705be11b214cc549049f00241f0811884571efc115911c844b3c3c8d691c30e9d072e0ec875e82b7193c0078037080a056a0e3c87d071904be87290cd058a405a004c009025e452a0c5ca0b134e27f4508889512dd04be004812f038e062a0e4c6e104f904be38e812e810b1954042418b8012194c1a880210315071e09e8008810b0214202893310e2231c49e8939120e235a0ddccf51a0106866728d4707d231ca0c6c0bf0182195a0c5d1c30e85062635486d90636205a07cd2bd05b10026004855901f1059e15082250539046e01b82cb1d1635547908c8081f3002407c855f1fc9042e0c685b481f300242cc8259001e1af42ae81c70cc502c60188405042e16944ed88f5216a43a41548388813f16940c54065880a0192004c0090aaa01ce2ad811880bb027c1c0400980e60b8c060800f0812010c78f80bf01d6002446682510d2e1a2c085400980e60b8c00480ed0182003c2048f1f017e02f4075805d06e60dd412382590fd603e428e8521016219cc3e090e0816303042a2855708123c7c33180b121fe10f423687c108e6439488c91150c3e19a2058c4bf0c2a241a02ec07305c600242a280ed023601748d68f0e80bb01cc17180bd00d248d41cc807305c603b40078043017a01a491a805d001203ac08d80c10a4210242ab80bf087a195401b890721fe13440588ad082b7241c1659102813f185c30a89fa80e701cc329800f0012155c0b385210cc6056c25985bb013e00dc930811c82b7003c10385570ca615143a08167080a00dc48382b50701054e01b89e880e7002400785450aae01cc1bd837504b20d4433180e582c61014072890701d306244f440e58c2a035a039c0090aae1514007812b0a421d0407281a10b7606cc8e682b9006e0c341af89e900e60e3a072c0090aae) (q (ReplayFast.packedGroup 6 0xd5403582631dca00b422140fb9ede040c905409f8732160204dc09b013d037e13d86b701bd03de014835304e6482a078d1af0f1e0392075cb4b085103a634286d2817b0f741e280bc81cb047c181925081c701443ac814081bf0c048ff816081af0cec83740cf800e163200cd0eb0031033602c81e281473ba4071808f01450276263809c80a7014c02540bd840610ba052c6930252148a04fc01d02761f9a029d1c3090e014a025c20b07ba012a047c6e90b7e15148d64089a4d2005a029c20b00a61f8203ec32d0dd9018607582e0809b13a46cf84e51bc500fe3138ef2801f01343a1400780c2152400380610d6a003c01f83ab069a09ec1cf807d1ffa001c1a6800f0d6a0eac13d839f1ede1c3c0ae813f10c901f6007800700c21ad401f834d075609ec1cf870f01be033c087892d10d603ec05e885310e2231c49982131d3101860038061078609f435786cf007e0d3413d8f6f2356040c0be920a80c30184003800f00fa00fc1a686b7020901f6044806100fa03c4044c559007e003c00386b7069a018413d839f1ede1c3c402882724161ccc2e98023003a0332032c72f063d001e03080650f36001a043c287014a01d203bc0bd00e90196032810f0a8a0b92032c061000e01dc3598065069a04ac09b813f241609cc36286c7045501de0878089001e043c03b825900ca04dc7f280050dca027a03bc10f00c2001c00787ab00ee023c0438fe4811f019409b856700ca04dc03080070f561b3c007809e80ef0184032810f00ee1d546f04077800e1eac368813f0256043c06780f7100203a2032c061000e46ac36787ed00c2001c43591ab0d9e019403b810f019e03dc12c8257048e003c0f084451fca021c2ac86d10ace023c11c825b0496035c07287d509c2473c18782c905650196007810f00c2001c43582590b3a0b2c32780050aaa15740aa85a5042e27a403290b881f306b473b40f79266214c4638871120a196448c40f1821e3f92074c5210bd1039e078857f0be903962ee8b910b863a0a066c555092d03160b781208163035481c40a58eea0e7a047c33d00a9021e37286d1010d01de3688277050601dc3c582e8810f1cdc27b8563029501de141867080af07dc02b4061875600fa02bc1ef143900fe03b806104b200fc5c5868d0752015c0fa4077801e001c1e1803f00c2096401b890717161a542e086271fd60ea485e840507820aec0528087110a02c403b8b7915aa48ec6ff808f200901de03b80c5019a29346438c8103de1332066c0e50692033456781ff1595039657b80cd1449031660d8a650376219a058c037120e2c5c6aa8d5b185e358c10a8ca2814b41b409c4087800e0f0c08c406583ee07bc55c4061801e018400383c302390186052800f007e081c01b800f000e0f0c0308d011cfe2de40628e911bfe1e4c25583f71ca1018600383c3006e018462783c30aee3192030c03f000e003c20280a500ca021c0db8061016216b407280e703d600fc1f080a50aaa151409e821f03aa2cdc8c9822481cf0d2435484130b7215848db87a30ada131c3418305070a05140d240e5800e00dc1e18cc50aee335a043c6e5024a005c0e29225052a19e2032c007078600dc03280610162001c1e18037014a16b404380cd159e213c4288a2501ce2b0a066c1ef082616e43d181a30d060c142a28e0880c302c401b80a50b5a001c1e083c3134e25bc4188991105e0d2435480cd036e282c0c58061055218fc31e87910f1e1d9c34187a106260e140e58412819b001c1e083c3006e01da058c0a5007e003c103800f000e0f0c01b8c2f1946358c1e089b7014a02c43c88683060a151469740a5801e001c1e18037120e00fc1e080e5014a39ac06682a3037e48ea052c0e5001e001c1e18037120e00fc1e080a51cca338c63889251cb227d449386a90692039c5ac81bf05463fc43b38f0b0f221e4c282878f0c7e18f434184ab103a1e8440f83850fc6467c20981470ad60b6a073c3490d52018415487910f2614143b38f0b0d0612ac40e8313062218f440f83850fc6467c0a3856b0849029600383c3006e0292072c00f000e0f0c06cc03720f23512066cd011422323c0fb872d2241030e0d088b1120102962bd85751bad027607f81a4810b454c698405591fe077a01fc00707820f0c007803f04b200dc02a8e8d141e357c6458e930d5233fc04282cb1e4246dc40a881d03de1e3c2838ad100c20f8437b8b74810b33fc64586a90b9600e45ba80610f221414341881d063e4804904867f1c4d015601f80d900a9015e12c83df0c5604b47b992a5049a11543498687030e0bfc07c4055807e039c00383c3006e044c0078007078600dc48380850782027402a8f07103a141c3068056813b00dc689860d1aa9021601f8259000e0f0c0078ebf0b96431401c86d1010a030c22781a70491015601b811b12b6015202bc9cb187e064c5464055940a32040c98aca807f015402b825107be0274049803e80af003c01b8055000e0f0c052829306d6101448381c500ad02c601b8d5b185e2c5c0308ca2814b003c00383c300aa02140a7809d800e0f0c01b8055011315547f240578aaa015a043ca650afe331202ac00707860154002407f818e0a0202ec4cb1e31015600383c100aa010c149807f07c204f413781d280ab0154003807f07c2021c02e82510112) (ReplayFast.packedGroup 6 0x56400c8039024900662a480ad0b9e0aec00c8cbb19222bf4658899702660c540cc81aa8033152435985cf02ba006458f8b0b01ea25820aecd99138e03d468740198c660aa487180190c9d056e089885e802300443ed41599ed2216401f825c82a330c40a88037187d05462bd8557186d053e18280ac826f09340d89083041d035635781570bcd020606a8be705ce00dc5f4814f170204dc8a68ba701023de45f5414f806e2fa42ad803717d2053c2af87ed0d8e0ee443f8154829f00dc5f4887f026e053c5c0810f8772043a0a7cbeb05ce03545f3803717d204dc8a680811ef22e9a09bcbe301aa2f9c01b8be90c1a455a06ac2e701aa2f8c65d803717d21abc36f8adb1ed245341e481371701035665d82e7006e2fa456d8f69170203545f54137974e039c09b854917a9052e313811c828f0fe409641458022338c2ad8145006e338a0a2c151116e051c0a583b9021e05120a5c007172647dc0a5914d0abe15240a7414b828e052c670414782a21b7c313854904520be40a34151800e2e4c0ac8ce302a205646718cdb19563da43098ce082ab152401a41518abe05548a6815082b3336c30a8caa82ab05140a3c00919b6051c66e40098a9200220a2ccdd19c214dc306814519c505462a491f7029f33244ce8c1119ca030c3c48cce8297156c655860d19b900262ad86270dbe08a417c8008828f18240a2c55b195505062aa8502827f156c2aa8de081df15ec4cc40e792ea15ec4bb80e70aae25f2073c6bd006e25f201fc557007e216404cc03701cd00fe04c86e5007e13dc2df40998a8a1b942d98627013219ba01fc6e50c4e16ec049866f1d1e00fc26c8208807f1b9431385bb0cf200fc1478291055a20d4166820f0676001c1f2403f8aae00fa02ac6a5169100fe2ac803f00aa03bc109855510b1015619d803f8dca00fc02a8089a17a21d40fe82a080ab189c372841d0842022441a403fa18200fc313885900aa084a09ecb0716f20fb458b4139861649641c94021805a008413140d58b8e18ec06a4137863e392c767413187e22d2206ac2a906920352097c6df10d1034608380d0825b0aa431983d10302141433d881d0ff504ae164884d0ed101f68a680c703ca193c03e4129862a1dfa047c08f09850486917871a823b047442c411f8762234a08dce430aee37ca08cc55709fd02c600382e681032e9c5f3831515b5000e04080030161007e00f8f6a8213135c1fa8796820b08e413f40ff8d520e0c902919e81f7172c357828481eb07dc06e80df8a9202b206ed26d043903561fc8180818f0f1c04b40afa1ce065c04540ad815a35942bd85571af102b601b8d8281472df411e8ae680ef006c03b409f8a0e13b428281b8811f08040f882351a8502367da8fb90ae63e8a00bc405002d01ae11e8347109101a60d482ed0241014e901871e809b02fc3d2404588da11ac06080dc806b00d42b386b31ed20114084804d01aa1a5430d902308c23e2a026c0ff0a461ebc07d8b37013d011600280350ace11b40638407020900d601a8f690acd00d602285670d661b1436686cf00d609ec27f8005009a00d429080a2806b159c35986c50d9e1e9c01a404d89fe0014026852101e9013627f812d00a500d627f85a500d202cc7448035015a047c026406b85160a1c0bf4053842e169403580351f7241340b88842808b09ec2b386b3000a13fc36280af05160a1c0218045011e458c09d852100ea41f40c680df064a014c04682aa80a7014c42a86770b620b0478b408d8c12184c22f40458ace1acc04680b70862011491783a10eea01d2046c5670d660234291869702b1023610b80430ace1acc024845900ea10e483e87c9024a01ac04681310c12254207ac2b104b9037e84d8ff72156066c85740af84f613fc8e980a385620492047c21b217d01ae05790b080d3169427f80c513b6443a029cb1312d62d4a028d27302a10016002855500a100160088005076204a408d805300d604a2002c0510aaa0012028c3b500223782002c3b1000a09ec0288069067201d400e802102c2489c221406980a20014094827b0762473c076808e80a3037c1d8800502521ba405188d300d20ed402884190f2e135c18485be80a30ec437488d30d6e03dc13d842f0e2a0a5c11c82631dde00740288161249a3a840468957128a256411189408147001413d80df02520ec4108841f239d001606f8129076a04ac34f80a307621ba4200810b085e001408c80ed05d1028e34f83b10dd2234c200810b0e2a001408c84fd014603d2095c12901be08441d8841f239e037c1cd839702b100a6014801d04c5037e1d883b50256037c1d8869f012904ae09483b10b7604ac35b827b119504ae1da869f025504b68e982b0825704a437483b1076a109c174800482530ed42b341258b4a193c15780352225048626b85be823f02b42728342823b114405285e2823718ac12a82d31c4a1f7a08cc0c909ea06bc78741138dc21fb2035c6e90fda039a034c27b0d6e0cec06b806b0926473c07b806904c5043e35986c50d9a224475f86c70b9609ec1fe843509bd03ee359854901ee03fc13183af1f19035635b80fa8007000c06a82c7207d042613d839d02124ef2085c6cd0da210ba082c109211d023e108808e80a71ba418b805281ff1acc3498697104d01ae19d80070d6e025c13d80d70926)))) (q (q (ReplayFast.packedGroup 6 0x205c40e80070f1e1a0c2838ad701f2493c12a8f57037a0f8c51340a387f20d2403d80810d4a062c3b0817300fa02b4003855f15ae04940d881490c5e0e149028c6080fb15240c5407b8102062c051807d01a600243b0855f024a037c2e183f9068a1a94182878902921e0c3838da5235e1e3c120881d0b2e3d8c412878d0a1e318411d82f10c7601ea069c0a300fa0fe42e78253102e1a0c0c58549015a0c14063c55f024901f6040818b04e2028c41c80c70b9e18dc1be85ed0dea0f8c057818b1e4e193c03e81951f05031e0c5855f018e06c40928c910c5e1c9478e819901a6294a051c18b0266173c3b680810266173c051818b0d4a3da42af80c70362049460f81950c5e46dc630878503d6205451f83e301e1028e3b9818a8103028c2e780810267181400c41318316044c3da40a38102062c0038f6916fa028c1a38c088147062c7b480070abe049400a8c1f057e00243b080a316fa0d6c3bc912b0a92155c0568c3710f62e12040c08102621d840b9800706fa1a940c5855f024a00545cf8f65068a1de4895877d0a9202b48f38557070e34242f7846e810304c43b08007057e062c1f8855f024a04cc7908725102a205c0fb91af0d063d94040854f029e2e32099c007031604c43b086050b9e1b7c1f886a5015e18bc2f78671061e10443d087a3235e1a0c7b29201171904c6352818b0012173c31b8133062a04c2099c18b0012173c0c88707103a094c0998c908323062c07c8133031e049406f834506fa065440f418f8abe062a099c18b015e1b8c44980e907ba1d4207cc18b000e02bc5cf86e3112603e45c6854901d202b41ee8305032e0912057c151000e1ed405781910da2062c36481330ec240a42e786cd1d52064c0cd857b033a2c9458f854f0ab20064056818f024906760c986d10d9204cc3b0818b2052173c18a80191ef2155c25b419b83261b4436686c902661d84754818b2052173c6b78b1b062a3de400c41938da2062c36481330ec240a42e786cd1d522cac6db831503263eac65b41978aca04920c9c019026704cc0c98b2b032e31047b28779242202bc68a8db71d9e32da0cbc6cd032d064e05781931a06064c0998b1b047a35bc8fc8ca6832f1fb40c54193826602bc0c581930b9e3da42bd855f024a15240568151163e342461b823d0d55064e0c9857b0d9a062c3f68133031609b418a823d0f5a1dfc60441938af602bc0c585571a1104ce0a884b702a2217c0a88193032e35a4368818b0d9222ec2e78549015a04cc2af881d024a141c0fb924f0de9065e0c985d702a215ec47186d103161b2445d85cf06b21524056855f024a063c61b83b90069063e0a4818e832702bc0c8c1510f8d063e86d9205110505462ab818a815f1b440c780af0b9e062c8a683c71b5e193c44986b102a2157c056818f024a059478a40af8076062c8a683c7002a02bc092418f876a062a0c6c0070f69062e01b87da8213010c60e81d481cb0fb407240bd821202f20c0c54919e505760ae8bc681933c8477884c707e20d1428384ed0e0e10442098f6322fa036c0ee80c882df155c0b7417d82de155c0c3416f874e383a00ac3c70029058e37c8f62825704ac65d41218aee35d203ac69100ea3cda07ccbc307f22e32010c0210ebd03b601092e681af008421240cd80420332068c02107f503260108eb4816f008476e40b5804228ea050c02116d1025e01091de81173a840ce89e88113422c8f7407190d21b3475f406f961e43d45a240639c5a15ec6e74047808e00dc728405189fe41c2023c5571bb238da012c6a91df1008601b80210aae245c2bb8902804323bc487857711e500560b48097002a01440378021004a006c55d826301ad00860b4801500a201bc04b806301ae011c038864b0c9a0082037c06f03fa3b42010c04704f61adc010826302de48bc2e981211ede03245a685410d3101c681581e704c5018e00a805106761b9c0b480630ce219cc388848509a9018e00a833b00a21b9c325864d0e2219e407680c880a3005419d86e705420a7c249827915761c4444f86790bfa17dc20d82ad02d22424954880d1d420f7405b851d01a1005619d801500a20a8404b806315d200843dc4063802a022c19480a080a31b9c0be808b0652025c19d8051113e3eb40f64051853e09cc19482a10c4e098c00d80c909b2018a00ac05106761b9c24286790ce602d47d68071002901460c0833b02d2061c0288c21017e030407690e080a305a4021809700a2060419d86e7011200dc0b1885501f2182465a82a91b69061e01b811a830305a47b48881234e1ac4045804511023da40458abb06761b9c0be848f0cf23e1405a82b70e790146192805082ff15142a48087806e378202fd0ef2142410c8488faf00be43b203ac08705590186021806100e905f605f80c109f60cfc870407f82920492016c46b08da00b403f417ba2c6148a0b9c6050c12173a0b7c263076203da0b6c007178d058e594860916c5015e02b893f12be07cc4b4405780ae08dc50a415da5c632ea0adcf131cb903be0ad855701dd056e01b89a682b3001c1e540ef81de32ea0a6c3b9000e15242ad8034824b04942ab884281ab172c06a4125806e272a04dc3e30135021e0238086819f180406740f58d5a053200cc76102a2004600883b90a92157c0ad87ed0d9a3fac1da8b6b0226) (q (ReplayFast.packedGroup 6 0x3c601b8bd081cb00dc09e40df806e328a06ec0371a89035601b8d5e81a700dc6e440d1806e348a065c0371bf502ee01b8bae817300dc5ce40af806e2e22056c037162d028e01b8dfe813b00dc6804085806e3312040c037183501fe01b8c0480fb18240084075806e4752037c55504161ba408f832d00260adc10586e9023e0cb4009917f065a004c232806f054a3b12037c17f0a0616ac82340638d2216447aa4061a21244142b9909280a3014468b85570af634a2028c0371a5d011e5758c5480331acc3624015802a034c0308d1a802b00642a4806300ea05a406f801901a60594037803b0022011c62d8e010292014427280151c65014603a80d30032037c01d83c7002a0142023c04701a6169403a806f01be00ec008801909c601fc03e8589078e005427f910e80fb037c00c801100fa4534306816e80ff037c03a8019007601fc8a6801502de1814703407f81be004400c804701a6169403185890c1201fc8a68c5e80ff018c03a8169003205946d940758032157c040406f8032155c00c85490abe018c6228cb91b9a273c6df82f7008d018e00c83b500c200641dc86b3234e34e40318d3501be031a031c061119e0064031810f1a65018e030801900c6044c69840638032175c00380a30b5a157c03f4061800e018400c855717890186030855f00310186031806100ea020403781f7008e00641a286a907e2026c12f88a3047209942a48e030ab60352031c06100c6466c0374061810201bc0fb8061008e08f404d90670bae0d640518019081a01bc2d6807f8fda0ee42ad86c72582055203ac061010201d403781f7008e08f4333807f0136335400c8f69181d01fe03a80ad003101d6040806f03ee011c00c8075068a0fc444388a30f3e1524895817d1e0e01f203ac063003202bc62f855b018d01be00c806f00c601d42ab8c5a80eb011c030806f0032034c71680091c660c547bc8e3080df034c030823d008e01bc7198129062a316c3d6814480df01840408047047a0d6400c80a3036e32ec0ae83470ef244ac3be92111ed2027462d406182fe034c20680a300de0f8c678807f0032021403080b90102011c03a81f70cce331a05cc081010a018c03a81f7008e037406f80110032184c7b48cd481370d141f88700810b01d48188075010207dc02385890ac2466a03ac0d300fe011c040840d00323804486807518b602141a28149103e156c6d287830f0e1c1c34180110b2e46bc251881d0f46464479084130822100c0b880d108f501d603f80d3081a028c03783e319e2006403a806184720ee41f1855b029a1b24156809b00c101d600c86b301a61034051806f07c633c403f855b077201d40a6406f81a6011c2068b4500de02e459f80dd160102e62a4801880ff034c04085d700c6011c00c807f15da2d141a283f1114602e203fc0810bae018c00c8009008e18ac05d834507e205fc2ad8165002213fc03f88a3206101fe051817f003201fc70080cb02923bf483886c3227102ee03182328173152459f4081939e00642bd855713c9018e069801900c602047b48e388103018c0408019001240bc03fc0191c662d1409b8e2c80c70204031807f01be0044065865b08e213fc023865b003200e41dc864f222218343198e3e8103034c04080bb0172004406fc55b003102e600c80930c1a043c1304081817238e448a80470032043c720808107da0d1c72385c703fd034e2ab801881733da400c40b7894a12e203fd1491689006601b8de100fe02e46328cd7008e0fe405180b702fe38241f1800717ba0d1c6f080190f061a0c07887a303d6082c9278d3a817304fc0088cd701ca046c6eb80b91c76111c0038bdd068e037c11c80d281cb02e43048e3a81bf02dc09f80b91c7600442a886131c99027635483f9092a006496786d9013a0e1205bc0df016e378206fcdd7017238ec223800717ba2d3c11e8cd7068e034e4248e48817302e431580a31232034c08e8e4c81a702e401c811b1bc21554063c60d002102e60518b4f0172393466b80471c92001c5ee8347025a051c1f383ed18ca34ec1d880ab1bc102e601f8de0816f155400840af98ba002463140a38132155c05140ad8c26156c00840a38c3202e2040ccd10012335203fc55913d101f670180091c0d009606d81dd012d0086483840502b23dc476240198d4e0fe48c7401182a200440c64005800e0012008c02103160ed43e380250e8a0064206807d0316008435983b90abe004403a88ad029901f601080af031608e475f83b900fd0066010837d031601f411c83b90032175c040807f8abe1fb413d86c70f52006c0a6407da5c646bc3d0802103160ee420687950d66157c008812500ea4674093814c8043062c040914d0f8e217c0c587cd00fa00845418007178e3c740634021831615243e6807d000e2f1c1a2807f036e237c04080af015a00848d780a31ec63d843b0402187e21e0c3d0881522fa207c07a84111de23c8417a80db0b2a0082051c7cd00fa001c5e3807f03d646bc3c78f65163e0f8c0728cba80ff01f43e683f108261e8c3418007178e220c0c5817f0abe01fc056407d8f9a063c09281f70ac2162403e80ac810300943a2407b8a4e02da012c0250242011a012c02500f6001c0988b7c804b009403d80071719009603d8081015e062c05180090b9e18dc1298025102a) (ReplayFast.packedGroup 6 0x351a00bce1f0b0e3832009c011059d003e002855f000a155c0bf8015001e004c024400f805205fc18680050aae00440bf8017215e00ac00780b302d2085c90185a3006100ae00285490022001400b90af005205a40b0802b0aae480c23340178052003c7db816902e203848258103236214ec1868b2d005d003e002855b000a155c0b4803b007e005c825817f183a03042d48467061a00ac00a91c3001d00fe0028549000a00440b48b2d007e00ec8578f750aae156c03b804302ca05340e68f69021e023c063806c807f05fc399403b800a155c0088169043500e60969206800700440028d4700061b7c0048e5b00fa398435787ed000e0f247338c73178e27dc2e2834502fe385c65d80650a16005201bc55f0009000e00380031cb604a47344003953a2f1c734892b0006029401b803916b6179c7338239025500e64958066806f00446a3892b062a019c5ad40039cd2031c0018e608067155c00240298ab6001200fc3b90009000e002800900050046002855b02fe00448a691d280230014008855b0076157c1da83c7229a224c3448687005200cc01b810b012a178c291917f01c6007c0394037800a224c344855b0abe0ce401b8c1d0a4500de0028037076a49ba01bc005006600a444986870d1245341e383b50022156c01d855f0dc610a436885230bc6007c071816680670014008855f0aae4cc4002855f0022155c18588930d1245341e383b50ab605ec1c94029800a45341e383b50022157c2ab86e3065a04e44694011800a0f1c00286e307ba0ed40758005006600a437186c50d12148c2ad855702fe458c00a85a5002100ce00283dd0dc61b140748033076a156c2ab80370cd601343884037800a156c08c4011800a05fc2ad830d038600440184033800a00a42ad855f0dc61a3c2918317007100a600283c7000a156c440817f23a500860028003112100764f78a070b1205f2009c01313c627da009c58f0b0e2772002c007000a015c078817f00a60d1c00e801300bd0076043813f0039004e02e86a707da01d4010801d0ff620543c783d3002a163c2b780128043001402b8015006615dc0918577010a15dc00e817f010e034c01f8028803b021c2aa808700421b9402783e7003a18a41988f4b02410076027800501ca01d400e804f009600dc051809d023601aa00ec01d07da014a027c05d02fe013c02fc0f501a5013e35380150b1e08840f4402981960c540274021806e03d409480ca803b026402f8555006e0014068802901be017c2ac811b000e02ec00e8239025204f406a85510041017e00280d88053001406880dd000a034401b80070176155408d800501be00a4056405d8066005202bc0f501a1014e07a8084809f0bf42c7801480970014003807f023e02ea002c005010d01262d2910e807b15d400a4031838600be007801480230184008808c805308f400ec3470239004e7c48082801f003c88540058ab20074014802f000a1c541d88013208e45fc15b81408053001438a83b1002600bc82383dd041600c4003803f09ee13f4084804b08160c1c14d8029238500c62ab803080733074156403180de0262017c557000e00142c1803907620264018801307ce45fc025819f005e01fc05784c5017100be017885b0ef202747ec8080807300142ab8715013100be089835c800b155c017803906760c9c19c8099009602ac0cf8005081500be017833b0dd2155402e85be8073108c01e83270dd21e5c26b82bc800b1ba405e806f10420ec438a879709a616840028685014e024492080628063045c2ab80310aaa02642ab854512e2082c1ee85590086073c596808a806300bc01840338aee028a018c3c50a8a00c41d8816480631ba408b85550a8a00c429186890d1e1a5c0344031822e0f142ab85550062010c4b880988063045c1e2855702a600744b8803104d605ac0fc4031809e01bc374913705aa48a400980bf253100be105801d8aae026200bd07102d642ba007d10f0ae64252001c093021e003c049851b0b961abc227845708a200742af914d0072085c442854902ae09d401780170d32041c08680030d9a3afc20280fb050e3a84062803121fd000e01c86af02ae024c1928275005e043408885cb002e041c8a6821710d203ec146828908ce0c348108183097604d40eb80491f2e000c099842d006603b402f82f10a7d012610b805712ce13746618a22802f1b24024400f8072024c087851b229a005c2e586af001e1a6200bd179002d003e2e586af089e024c34880530d9a1b3c75f845d0a3e044400740538d2245342af86af089e11442a482f908ce055c36892031246033a024c6c705f100760c08137028e02648a28125094e007413d814319e61514079401d824a0124244914502a233cc09d801d0a8a152c029815902be022a0a8c049003a0cec94081430a36033a092c093024a0e2a0a7c3f1200205240ed881682971f1467b4147891213fa0a2c98d00fa263a09fc03f01ea032a09ec18700fa00da09bc54519e5004623a8010826711e4008413188e60042096c4e9002104a63098010809701bc025412789961eca092c009029504867628098823f0fb405c411d909201d208dc4470021044e1a3834501010196356806481f3138c00840dd8af6037207ac5770029020e01c8186806f00dc0414021806e0082045c0370115))) (q (ReplayFast.packedGroup 5 0x3456c81890f0618dc31d86390fea0c7403c876f0eee1bf42ed807d266612442d7856906960cdc05b401781b6003c0ee8345012e028476683ff0b5e205440b81fb235e1a0c116401383ba0d1435484c70b163c8440a8817235e1fd43419191110605ac06687470381003e2e183f1068a1aa489a8ef101fe36942588561047608f411f881504ce076406d91af232205d4066877102f100160198037001e004c13d800509260ab4032800f00ba0e74020853b0e5500160148013006e05fc007800700ee00140348034802705fc01b8029000a005c2eb800f00ba001c07b80130069001600786c70009005e0148017001e0184366820c802f00a4007805d000e03dc2d28015002600d47bb8019002d004e00d8023004e244a007c17f006e0594014800f002601ac366800900660082009c037005e003c0158255003a1494004802d08da004c14f402f803a1494022402b801e01bc014802f1fd617ac0b3803700561eba017c029001e01bc00e85250d9a00ec34391d30bcd007600780090066007403586cd004100760bf817d005200f400e402b850202fc08a401d801e002401980c71c25003e0038037001e039c0bf802b006600744ef898d009227b42c48038803b001c01b800f01ce00a40bf802b005e00cc0a2807d007e007401c400f806e00a40bf802f0066017c01b802902fe00bc02280291d421484475804d0262003a026c17f005e049a015c029009e00ac0178033000601cc0fb804d00da01f463d404d806600a402b817f0006013471440578052013c033805700fa387a039c029009e00dc03e89fe80db05a4292814920b2017e02f846c809f00a4027802f006e281a027c02b005e00cc641804f02fe05f2027c14b00050136096804c805700cc015404d89fe003a015c03d005500be014802e80730d141f8913519fa041407f402f805e00cc03684ff009a003c07c812d007231341a2804f07e205fc03988a31b8d013600384ff0112003a017c037006600a4001802f009a04a4634404d806601b40398033005205fc00a85a51b82052400c9072805f05fc019806d18de27cc709802f029201348354073806e00a427f80c5001d01c60ad86370c9100be01783f118dd00e601c8002803316142c78002800b0064002400980120012037c071000901b6097800480d721a40024069821e0012008c0110185019e8d3800480cb00445cc406383620012030c7ed0009017e008920280bb1acc00240578d620012029c0111a9501460088050809f0044690404d80221012025c0111a99012600889ae808700446ac403f802226c201dc6c5000900c60088b12805f00446a1402b8022) (q (ReplayFast.packedGroup 4 0x2c665401787e200dc0bf8017102a004c8d78f6512c9005e0198037002e17141a286a90bda3bc406483cd0ad2005200bc17f18ae278470883f1002621e400a400b8f1e12f42b680148003000431d80b080030004014807c800318ec0008053000218dc31d800a800318ec31b85ed0002002401b80171412053c0198070802f00240bf8e22800300041a2863b003645f400b8ce880370fc41a286410c861a942f8801d0f221e3c8c286830f42220c20981750035007635286430c82000402d85f1003a00dc01080ef1fe2007c1608cfc80431a9432186410002016c2f8801d07e218ec0098ef119d2007e1f883450df21e8492b8014803b0d141ad809b0e4244d43bf877903ba0c4c908837f0202149c05a81f701ae15c4967817f1995006e1f883450f2214143c791850de620743d0919101fa3bc4209807b0821005e3c18683235e1e3c3d18162800318ec31b862f0002002c02580630061002e004804280030d1431b86430d4a0fc400b80590002002c0548ad90e421a0c12187a30b3e05dc20840178c6e0fc41a286410c861a9400b85ef22f9005e3838683103a1e8c36d8413004a1042009c345102a205c40e91af0d06141c1ae92331105001600f8004801f099c1758188801b170c007823b047e036c009823d07e20d14354801700b6) (ReplayFast.packedGroup 3 0x2803d000200cc0084001800200cc009400182fe001c0018051001200040198e1700162f1a000c17f000605f4019800700a232ec6298e17178e1b5470691590002015463091b71d46003c40e809f0019004e0bf800300a2385c6299159000e2f1c709801700261fec7084003806605b401991f70052000c00a86a70a16006425886db0dde205a00bc03702fe00cc00d400b82fe002c019803700c618bc00b83f11e42004c00dc03d13b9005e0bf8184801700dc019800902fe002c4c48c53008e07dc3338c0c801700cc01b800902fe0fc400b89df1c1a004c8ce8ef10f42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39498 : (runProg 6 (evenMask 217) (s39498,get4 s39498 0) p39498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z6971,(R u1 Z3 1)⟩,⟨Z795,(R Z4894 u117 117),Z795,Z795⟩,⟨Z1584,Z5415,Z1584,Z1584⟩,⟨(R u99 Z2659 99),(R Z5789 u109 109),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4292,Z7296,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u67 67),(R Z4994 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1848 99),Z5501,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u57 Z2947 57),(R Z5863 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4544 u102 102),(R Z7738 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u102 102),(R (R Z5586 u93 93) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3333,Z6232,Z3333,Z3333⟩⟩,⟨⟨Z578,(R Z4799 u93 93),Z578,Z578⟩,⟨Z1358,Z5320,Z1358,Z1358⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5677,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3572,Z6592,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3976,Z7041,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4932,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1644,(R Z5432 u102 102),Z1644,Z1644⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5810 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4356 u117 117),Z7429,(R Z296 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5024,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1894,(R Z5518 u93 93),Z1894,Z1894⟩,⟨(R u57 Z3021 57),Z5980,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4655,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1207 u20 20),Z5252,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5605 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3384,Z6308,Z3384,Z3384⟩⟩,⟨⟨Z602,(R Z4821 u93 93),Z602,Z602⟩,⟨Z1390,(R Z5341 u102 102),Z1390,Z1390⟩,⟨Z2432,Z5693,Z2432,Z2432⟩,⟨Z3615,(R Z6754 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,Z7109,(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z4955 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5453 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2842,(R Z5829 u109 109),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u93 93) u117 117),Z7503,(R u71 Z322 71)⟩,⟨Z1077,Z5044,Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3103 108),Z6060,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z487,Z4735,Z487,Z487⟩,⟨Z1232,Z5278,Z1232,Z1232⟩,⟨(R u99 Z2230 99),(R Z5634 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3446,Z6400,Z3446,Z3446⟩⟩,⟨⟨Z663,Z4842,Z663,Z663⟩,⟨(R u84 Z1434 84),Z5361,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2507,(R Z5718 u102 102),Z2507,Z2507⟩,⟨Z3742,Z6886,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z163,(R Z4212 u102 102),Z7227,Z163⟩,⟨Z910,(R (R Z4975 u93 93) u117 117),Z910,Z910⟩,⟨(R u99 Z1803 99),(R (R Z5484 u109 109) u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2888,(R Z5846 u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),Z4487,(R Z7649 u28 28),(R u71 Z361 71)⟩,⟨Z1128,(R Z5207 u127 127),Z1128,Z1128⟩,⟨Z2036,(R Z5569 u93 93),Z2036,Z2036⟩,⟨(R u126 Z3302 126),Z6136,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4772,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5300,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R Z5651 u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3521,Z6492,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4872 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z5397,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,(R Z5736 u102 102),Z2596,Z2596⟩,⟨Z3806,Z6909,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z6981,(R u1 Z7 1)⟩,⟨Z799,(R Z4898 u117 117),Z799,Z799⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5419 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2669 52),(R Z5794 u109 109),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z247,Z4308,Z7309,Z247⟩,⟨(R u84 Z1001 84),(R Z4998 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1855 108),(R (R Z5505 u117 117) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2956 121),(R Z5867 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4596,(R Z7745 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨Z3341,Z6248,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z582 108),Z4804,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1368,Z5325,Z1368,Z1368⟩,⟨Z2407,(R Z5681 u109 109),Z2407,Z2407⟩,⟨Z3578,Z6656,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u109 109),Z7056,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4941 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,Z5438,Z1655,Z1655⟩,⟨(R u126 Z2813 126),(R Z5815 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4368 u127 127),(R Z7444 u28 28),(R u7 Z303 7)⟩,⟨Z1032,(R Z5031 u109 109),Z1032,Z1032⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5524 u93 93) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z5996,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4668,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1215 84),Z5256,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5618,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3390,Z6328,Z3390,Z3390⟩⟩,⟨⟨Z621,(R (R Z4825 u93 93) u127 127),Z621,Z621⟩,⟨Z1421,Z5346,Z1421,Z1421⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5697 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z6794,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R Z7128 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z4961,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1735,(R Z5458 u102 102),Z1735,Z1735⟩,⟨Z2850,(R (R Z5833 u109 109) u117 117),Z2850,Z2850⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4420 u93 93) u127 127),(R Z7526 u28 28),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5048,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z5552 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),Z6080,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z503,(R Z4740 u102 102),Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z5287 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5638,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3472,Z6416,Z3472,Z3472⟩⟩,⟨⟨Z683,Z4846,Z683,Z683⟩,⟨(R u84 Z1440 84),(R Z5367 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2524 57),(R Z5723 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3755,Z6890,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4228,Z7235,(R u84 Z179 84)⟩,⟨(R Z938 u20 20),Z4979,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5488,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2914,(R Z5851 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z365 71),Z4503,Z7657,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5211 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,(R (R Z5573 u93 93) u117 117),Z2047,Z2047⟩,⟨(R u126 Z3306 126),Z6168,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨(R u46 Z2296 46),(R Z5656 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3530,Z6512,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R Z4881 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5401,Z1554,Z1554⟩,⟨(R Z2611 u122 122),(R Z5740 u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3824,Z6918,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z6996 u28 28),(R u1 Z13 1)⟩,⟨Z804,(R Z4903 u127 127),Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2677 52),(R Z5798 u117 117),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z268,(R Z4328 u102 102),Z7338,Z268⟩,⟨(R u84 Z1008 84),(R (R Z5004 u102 102) u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5509 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4624 u109 109),(R Z7762 u28 28),(R u65 Z430 65)⟩,⟨Z1184,Z5240,Z1184,Z1184⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5595,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3355,Z6264,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z587 108),Z4811,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1374,(R (R Z5332 u93 93) u109 109),Z1374,Z1374⟩,⟨Z2415,(R Z5685 u109 109),Z2415,Z2415⟩,⟨Z3593,Z6688,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z4043,Z7062,Z35⟩,⟨(R u65 Z853 65),Z4946,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5443 u102 102),Z1659,Z1659⟩,⟨Z2826,(R (R Z5819 u109 109) u117 117),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4380 u93 93) u102 102),(R Z7450 u28 28),(R u7 Z308 7)⟩,⟨Z1047,Z5036,Z1047,Z1047⟩,⟨(R u46 Z1926 46),(R (R Z5528 u93 93) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3047 121),Z6028,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4709 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1221 84),(R Z5261 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5625 u109 109),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3422,Z6352,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4833,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u84 Z1425 84),(R Z5352 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2463,(R Z5701 u127 127),Z2463,Z2463⟩,⟨Z3663,(R Z6839 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,Z7173,(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z4966 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1752 106),(R (R Z5463 u102 102) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z5837 u109 109) u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4451,Z7572,(R u7 Z337 7)⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5560 u93 93) u109 109),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3208 126),Z6104,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z515,Z4746,Z515,Z515⟩,⟨(R u121 Z1271 121),(R (R Z5291 u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2275 108),(R Z5643 u117 117),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3498,Z6448,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u110 110),(R Z4852 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5371 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z5727 u102 102) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z6895,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4248,(R Z7252 u28 28),(R u84 Z186 84)⟩,⟨Z943,Z4984,Z943,Z943⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R Z2926 u116 116),Z5855,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4524 u102 102) u109 109),(R Z7688 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R (R Z5577 u93 93) u117 117),Z2061,Z2061⟩,⟨Z3320,Z6184,Z3320,Z3320⟩⟩,⟨⟨Z557,(R Z4783 u127 127),Z557,Z557⟩,⟨Z1331,(R Z5308 u117 117),Z1331,Z1331⟩,⟨Z2308,(R Z5660 u102 102),Z2308,Z2308⟩,⟨Z3547,(R Z6536 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z771,(R Z4885 u117 117),Z771,Z771⟩,⟨Z1560,Z5405,Z1560,Z1560⟩,⟨Z2626,(R Z5744 u102 102),Z2626,Z2626⟩,⟨Z3832,(R Z6922 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7003,(R u1 Z18 1)⟩,⟨(R Z808 u79 79),(R Z4926 u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1634,(R Z5428 u93 93),Z1634,Z1634⟩,⟨(R u52 (R Z2688 u20 20) 52),Z5802,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨Z287,Z4344,Z7362,Z287⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5009 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1883,(R Z5514 u93 93),Z1883,Z1883⟩,⟨(R (R u121 Z2964 121) u122 122),Z5964,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z443,(R Z4644 u109 109),Z7775,Z443⟩,⟨Z1202,(R Z5246 u127 127),Z1202,Z1202⟩,⟨(R u121 Z2125 121),(R (R Z5600 u102 102) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,Z6292,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4815 u93 93) u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1384,(R (R Z5336 u93 93) u117 117),Z1384,Z1384⟩,⟨Z2423,(R Z5689 u117 117),Z2423,Z2423⟩,⟨Z3609,Z6719,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,Z7083,(R u1 Z39 1)⟩,⟨Z864,(R Z4951 u127 127),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2833,(R Z5825 u109 109),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z316 7),(R Z4400 u93 93),Z7487,(R u7 Z316 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5040,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1947 u54 54),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3060 121),Z6044,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,Z4724,Z483,Z483⟩,⟨(R u84 Z1225 84),(R Z5265 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5629 u109 109),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3432,Z6368,Z3432,Z3432⟩⟩,⟨⟨Z653,(R Z4837 u127 127),Z653,Z653⟩,⟨(R u84 Z1429 84),Z5357,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2497 108),Z5705,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3696,(R Z6845 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4196,(R Z7192 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z4971 u93 93) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u102 102),(R Z5480 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),Z5841,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4468 u127 127),Z7634,(R u7 Z341 7)⟩,⟨Z1124,(R Z5197 u102 102),Z1124,Z1124⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6120,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z523,(R Z4750 u127 127),Z523,Z523⟩,⟨Z1288,Z5296,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5647 u117 117),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3505,Z6464,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z4857 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z5388,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2564 52),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3799,Z6901,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4260 u93 93),Z7267,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4988,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u52 Z1837 52),Z5496,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2930 u116 116),(R (R Z5859 u117 117) u127 127),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4531 u102 102),Z7726,(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5221 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R (R Z5581 u93 93) u117 117),Z2074,Z2074⟩,⟨Z3324,Z6200,Z3324,Z3324⟩⟩,⟨⟨Z573,Z4793,Z573,Z573⟩,⟨(R Z1339 u122 122),(R Z5312 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5673,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3563,(R Z6568 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z779,Z4889,Z779,Z779⟩,⟨Z1566,(R Z5411 u127 127),Z1566,Z1566⟩,⟨(R u99 Z2655 99),(R (R Z5748 u102 102) u117 117),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3841,Z6937,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z6972 u28 28),(R u1 Z4 1)⟩,⟨Z796,Z4895,Z796,Z796⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5416 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2661 u116 116),(R Z5790 u109 109),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4295,(R Z7297 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4995,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5502 u127 127),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5864 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4547 u102 102),(R Z7740 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5229 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u102 102),(R Z5587 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3335,Z6236,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z579 108),Z4800,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1363 u28 28),Z5321,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5678,Z2401,Z2401⟩,⟨Z3574,Z6600,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3984,(R Z7043 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4934,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,(R Z5435 u109 109),Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5811 u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4359,(R Z7434 u28 28),(R Z297 u102 102)⟩,⟨Z1023,Z5026,Z1023,Z1023⟩,⟨Z1895,(R Z5519 u93 93),Z1895,Z1895⟩,⟨(R u57 Z3022 57),Z5984,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z469,(R Z4660 u117 117),Z469,Z469⟩,⟨(R u84 Z1209 84),Z5253,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5606 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3385,(R Z6312 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z4822 u93 93) u117 117),Z609,Z609⟩,⟨Z1391,Z5343,Z1391,Z1391⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5694 u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3616,(R Z6769 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u109 109),Z7113,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z4958 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5455 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2843,(R Z5830 u109 109),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z325 71),(R Z4409 u93 93),Z7506,(R u71 Z325 71)⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5539 u93 93) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3116 108),(R Z6064 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z493,Z4736,Z493,Z493⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨(R u99 Z2233 99),Z5635,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3447,Z6404,Z3447,Z3447⟩⟩,⟨⟨Z679,Z4843,Z679,Z679⟩,⟨(R u84 Z1435 84),(R Z5362 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),(R Z5719 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3747,Z6887,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4220,(R Z7228 u28 28),(R Z164 u20 20)⟩,⟨Z915,(R Z4976 u93 93),Z915,Z915⟩,⟨(R u99 Z1805 99),(R Z5485 u109 109),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u52 Z2897 52),(R Z5847 u117 117),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4488,(R Z7651 u28 28),(R u71 Z362 71)⟩,⟨Z1129,(R Z5208 u93 93),Z1129,Z1129⟩,⟨Z2041,(R Z5570 u93 93),Z2041,Z2041⟩,⟨(R u126 Z3303 126),Z6148,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4773 u102 102),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1317,Z5301,Z1317,Z1317⟩,⟨(R u108 Z2286 108),(R Z5652 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3522,(R Z6496 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R Z4875 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),Z5398,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5737 u102 102) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3818,Z6911,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,Z6983,(R u1 Z10 1)⟩,⟨Z800,(R Z4899 u117 117),Z800,Z800⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5420 u93 93) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2671 52),(R (R Z5795 u109 109) u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z259,(R Z4313 u93 93),Z7320,Z259⟩,⟨(R u84 Z1002 84),Z4999,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,Z5506,Z1857,Z1857⟩,⟨(R u121 Z2957 121),(R Z5868 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4620 u127 127),(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5235,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z6252,Z3351,Z3351⟩⟩,⟨⟨Z583,Z4806,Z583,Z583⟩,⟨Z1369,(R Z5327 u93 93),Z1369,Z1369⟩,⟨Z2409,(R Z5682 u109 109),Z2409,Z2409⟩,⟨Z3579,Z6664,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,Z7057,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4943,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,(R Z5439 u117 117),Z1656,Z1656⟩,⟨(R u126 Z2816 126),(R Z5816 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4372 u93 93),(R Z7445 u28 28),(R u7 Z304 7)⟩,⟨Z1038,(R (R Z5032 u109 109) u117 117),Z1038,Z1038⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5525 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6008,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4672 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1217,(R Z5257 u127 127),Z1217,Z1217⟩,⟨(R Z2212 u44 44),Z5619,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3412,Z6332,Z3412,Z3412⟩⟩,⟨⟨Z623,Z4826,Z623,Z623⟩,⟨(R u84 Z1422 84),(R Z5348 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5698 u117 117),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3633,Z6795,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R Z7132 u28 28),(R u65 Z66 65)⟩,⟨Z895,Z4963,Z895,Z895⟩,⟨(R u106 Z1740 106),(R Z5459 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2857,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2857,Z2857⟩⟩,⟨⟨Z334,(R Z4428 u102 102),(R Z7528 u28 28),Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z5049,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5553 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3199 126),Z6084,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z509,Z4742,Z509,Z509⟩,⟨(R u57 Z1254 57),(R (R Z5288 u109 109) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5639 u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3488,Z6428,Z3488,Z3488⟩⟩,⟨⟨Z689,Z4847,Z689,Z689⟩,⟨Z1443,(R Z5368 u102 102),Z1443,Z1443⟩,⟨(R u121 Z2535 121),(R (R Z5724 u102 102) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z6891 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4236,(R Z7248 u28 28),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R Z4980 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5489,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2920,(R Z5852 u127 127),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z366 71),(R Z4512 u127 127),Z7659,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5213,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,(R Z5574 u93 93),Z2053,Z2053⟩,⟨(R Z3315 u127 127),Z6172,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z547,Z4778,Z547,Z547⟩,⟨Z1325,Z5305,Z1325,Z1325⟩,⟨(R u46 Z2297 46),(R Z5657 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3534,Z6516,Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R Z4882 u109 109) u127 127),Z758,Z758⟩,⟨Z1556,(R Z5402 u127 127),Z1556,Z1556⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5741 u102 102),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3825,Z6919,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z6998 u28 28),(R u1 Z15 1)⟩,⟨(R Z805 u79 79),(R Z4923 u93 93),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2678 52),Z5799,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z269,(R Z4340 u109 109),(R Z7354 u28 28),Z269⟩,⟨(R u84 Z1010 84),(R Z5005 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1874,(R (R Z5510 u93 93) u102 102),Z1874,Z1874⟩,⟨(R u121 Z2961 121),(R Z5872 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4636 u109 109) u117 117),(R Z7767 u28 28),(R u65 Z431 65)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5596,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3357,Z6272,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z588 108),(R Z4812 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1375,(R Z5333 u93 93),Z1375,Z1375⟩,⟨Z2417,(R (R Z5686 u109 109) u127 127),Z2417,Z2417⟩,⟨Z3594,Z6708,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,Z7070,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4947,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R Z5820 u109 109),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4389 u93 93) u109 109),Z7453,(R u7 Z310 7)⟩,⟨Z1049,Z5037,Z1049,Z1049⟩,⟨Z1928,(R Z5529 u93 93),Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z6032,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z480,(R Z4716 u117 117),Z480,Z480⟩,⟨Z1222,(R Z5262 u102 102),Z1222,Z1222⟩,⟨(R u108 Z2219 108),(R Z5626 u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3425,Z6356,Z3425,Z3425⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4834 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1426,Z5354,Z1426,Z1426⟩,⟨(R u108 Z2485 108),(R Z5702 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3672,(R Z6840 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,Z7176,(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z4967 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1753 106),Z5474,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2874 u117 117),Z5838,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4453 u117 117),(R Z7591 u28 28),(R u7 Z338 7)⟩,⟨Z1114,(R Z5055 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6108,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z518,(R Z4747 u117 117),Z518,Z518⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2277 108),Z5644,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3500,Z6452,Z3500,Z3500⟩⟩,⟨⟨(R Z703 u110 110),(R Z4853 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5372 u102 102) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z6896,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4249 u127 127),(R Z7254 u28 28),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z4985,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1830 52),(R Z5493 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2927 u116 116),(R Z5856 u127 127),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4527 u102 102),(R Z7692 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5218 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,(R Z5578 u93 93),Z2062,Z2062⟩,⟨Z3321,Z6188,Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4787,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1336 u122 122),(R (R Z5309 u117 117) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2310,(R Z5661 u102 102),Z2310,Z2310⟩,⟨Z3548,(R Z6548 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z774,Z4886,Z774,Z774⟩,⟨Z1563,(R Z5407 u127 127),Z1563,Z1563⟩,⟨(R Z2639 u35 35),(R Z5745 u102 102),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3833,Z6923,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z7006,(R u65 Z20 65)⟩,⟨(R Z809 u79 79),(R Z4929 u109 109),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1637,(R Z5429 u93 93),Z1637,Z1637⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5804,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z290,Z4348,(R Z7401 u28 28),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5010 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1885,(R Z5515 u93 93),Z1885,Z1885⟩,⟨Z3018,Z5968,Z3018,Z3018⟩⟩,⟨⟨Z452,(R (R Z4648 u109 109) u127 127),Z7788,Z452⟩,⟨(R Z1203 u20 20),(R Z5247 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5601 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3375,Z6296,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4818 u93 93) u109 109),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1385,(R Z5337 u93 93),Z1385,Z1385⟩,⟨Z2425,Z5690,Z2425,Z2425⟩,⟨Z3610,Z6720,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4068 u93 93),Z7084,(R u1 Z40 1)⟩,⟨Z873,(R Z4952 u93 93),Z873,Z873⟩,⟨(R u65 Z1695 65),(R Z5450 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,(R Z5826 u109 109),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4403 u93 93),Z7489,(R u7 Z317 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5041 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5535 u93 93) u102 102),Z1977,Z1977⟩,⟨(R Z3069 u127 127),Z6048,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4725 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1226 84),(R Z5266 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5630 u109 109),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3437,Z6380,Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4838 u102 102),Z654,Z654⟩,⟨(R u84 Z1431 84),Z5358,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2498 108),(R Z5706 u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3716,Z6853,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4197 u93 93),Z7193,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R Z4972 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1794 99),(R Z5481 u109 109),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2878,(R Z5842 u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),(R Z4472 u102 102),Z7637,(R u7 Z342 7)⟩,⟨Z1125,Z5201,Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z5566 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6124,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4769,Z529,Z529⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5297 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5648 u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3506,Z6472,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),(R Z4868 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),(R Z5390 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2576 52),(R Z5732 u102 102),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3800,Z6903,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4272 u102 102),Z7278,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z4990 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z5498 u127 127),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u57 Z2939 57),Z5860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4532 u102 102),(R Z7733 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5222 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2075,(R (R Z5582 u93 93) u117 117),Z2075,Z2075⟩,⟨Z3325,Z6212,Z3325,Z3325⟩⟩,⟨⟨Z574,Z4794,Z574,Z574⟩,⟨(R Z1340 u122 122),Z5314,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5674,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3564,Z6572,Z3564,Z3564⟩⟩,⟨⟨Z780,Z4891,Z780,Z780⟩,⟨Z1569,(R Z5412 u117 117),Z1569,Z1569⟩,⟨(R u99 Z2656 99),(R Z5750 u102 102),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3854,Z6947,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z6973,(R u1 Z5 1)⟩,⟨Z797,Z4896,Z797,Z797⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5417 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2667 52),(R Z5791 u109 109),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4300 u117 117),Z7298,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z4996,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1851 99),(R Z5503 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2954 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4548 u102 102),(R Z7742 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,Z5589,Z2081,Z2081⟩,⟨Z3337,Z6240,Z3337,Z3337⟩⟩,⟨⟨Z580,Z4801,Z580,Z580⟩,⟨(R Z1364 u28 28),(R Z5323 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R Z5679 u127 127),Z2402,Z2402⟩,⟨Z3575,Z6608,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,Z7044,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z5436,Z1653,Z1653⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5813 u117 117) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z4360,Z7439,(R Z298 u102 102)⟩,⟨Z1025,(R Z5029 u109 109),Z1025,Z1025⟩,⟨Z1897,(R (R Z5520 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u57 Z3029 57),Z5988,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4665,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1212,(R Z5254 u117 117),Z1212,Z1212⟩,⟨Z2189,(R (R Z5607 u102 102) u127 127),Z2189,Z2189⟩,⟨Z3386,Z6316,Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z4823 u93 93),Z615,Z615⟩,⟨Z1392,(R Z5344 u109 109),Z1392,Z1392⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5695,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3619,Z6781,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R Z7118 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),Z4959,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,(R (R Z5456 u102 102) u109 109),Z1712,Z1712⟩,⟨Z2848,(R (R Z5831 u109 109) u127 127),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z4412 u93 93),Z7511,(R u71 Z326 71)⟩,⟨Z1082,(R Z5046 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5540 u93 93) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6068,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z496,(R Z4737 u93 93),Z496,Z496⟩,⟨(R u57 Z1239 57),(R Z5285 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5636,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3469,Z6408,Z3469,Z3469⟩⟩,⟨⟨Z680,Z4844,Z680,Z680⟩,⟨(R u84 Z1437 84),(R (R Z5365 u102 102) u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2512 57),(R Z5720 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3752,Z6888,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4221 u109 109),Z7229,(R Z165 u20 20)⟩,⟨Z917,(R Z4977 u93 93),Z917,Z917⟩,⟨(R u99 Z1808 99),(R Z5486 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5848 u117 117),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4493,Z7652,(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R (R Z5571 u93 93) u127 127),Z2042,Z2042⟩,⟨(R u126 Z3304 126),Z6152,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4775,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1319,(R Z5302 u127 127),Z1319,Z1319⟩,⟨(R u108 Z2287 108),(R Z5654 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3524,Z6500,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z4876 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1547 u93 93),(R Z5399 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5738 u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3821,Z6912,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R Z6993 u28 28),(R u1 Z11 1)⟩,⟨Z801,(R (R Z4900 u117 117) u127 127),Z801,Z801⟩,⟨Z1606,(R Z5422 u93 93),Z1606,Z1606⟩,⟨(R u52 Z2672 52),Z5796,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z262,(R Z4316 u93 93),Z7332,Z262⟩,⟨(R u84 Z1004 84),Z5000,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1859 108),(R Z5507 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2958 121),(R Z5869 u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4621 u109 109),(R Z7756 u28 28),(R u65 Z427 65)⟩,⟨Z1177,(R Z5236 u102 102),Z1177,Z1177⟩,⟨(R u57 Z2097 57),Z5593,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z6256 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z584,Z4807,Z584,Z584⟩,⟨Z1372,(R Z5328 u93 93),Z1372,Z1372⟩,⟨Z2411,(R (R Z5683 u109 109) u117 117),Z2411,Z2411⟩,⟨Z3589,Z6672,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u117 117),(R Z7058 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4944 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,Z5440,Z1657,Z1657⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5817 u109 109),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4376 u93 93),(R Z7447 u28 28),(R u7 Z305 7)⟩,⟨Z1044,(R Z5034 u109 109),Z1044,Z1044⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5526 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z6012,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z477,Z4703,Z477,Z477⟩,⟨(R u84 Z1219 84),(R Z5259 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5622,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3413,Z6340,Z3413,Z3413⟩⟩,⟨⟨Z625,Z4829,Z625,Z625⟩,⟨Z1423,Z5349,Z1423,Z1423⟩,⟨Z2454,Z5699,Z2454,Z2454⟩,⟨Z3656,Z6818,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),(R Z7134 u28 28),(R u65 Z67 65)⟩,⟨Z897,Z4964,Z897,Z897⟩,⟨Z1741,(R Z5461 u102 102),Z1741,Z1741⟩,⟨Z2858,(R Z5835 u109 109),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R Z4437 u109 109),Z7531,(R u7 Z335 7)⟩,⟨Z1103,(R Z5050 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5556 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z6092,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,Z4744,Z512,Z512⟩,⟨(R u121 Z1265 121),(R Z5289 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2273 108),Z5640,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3489,Z6432,Z3489,Z3489⟩⟩,⟨⟨(R Z700 u110 110),(R Z4848 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1458,(R (R Z5369 u102 102) u117 117),Z1458,Z1458⟩,⟨(R u121 Z2541 121),(R (R Z5725 u102 102) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,Z6892,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4240 u117 117),(R Z7249 u28 28),(R u84 Z183 84)⟩,⟨(R Z941 u20 20),Z4982,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5490 u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2924,(R Z5853 u117 117),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z367 71),(R Z4520 u102 102),Z7673,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5214 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,(R Z5575 u93 93),Z2054,Z2054⟩,⟨Z3318,Z6176,Z3318,Z3318⟩⟩,⟨⟨Z548,Z4779,Z548,Z548⟩,⟨Z1326,(R Z5306 u127 127),Z1326,Z1326⟩,⟨(R u46 Z2299 46),(R Z5658 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3545,Z6524,Z3545,Z3545⟩⟩,⟨⟨Z764,Z4883,Z764,Z764⟩,⟨Z1557,Z5403,Z1557,Z1557⟩,⟨Z2613,(R (R Z5742 u102 102) u127 127),Z2613,Z2613⟩,⟨Z3829,Z6920,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z7000 u28 28),(R u1 Z16 1)⟩,⟨(R Z806 u79 79),Z4924,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5426 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2680 52),Z5800,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z270,Z4341,(R Z7357 u28 28),Z270⟩,⟨(R u84 Z1013 84),(R Z5006 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1876,(R Z5512 u93 93),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z5956,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4640 u109 109),Z7770,Z436⟩,⟨Z1197,(R Z5243 u117 117),Z1197,Z1197⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5597 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3359,Z6276,Z3359,Z3359⟩⟩,⟨⟨Z589,(R Z4813 u93 93),Z589,Z589⟩,⟨Z1376,(R Z5334 u93 93),Z1376,Z1376⟩,⟨Z2418,Z5687,Z2418,Z2418⟩,⟨Z3596,Z6713,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4056,(R Z7072 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4948 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5446 u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2828,(R Z5821 u109 109),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4392 u93 93) u109 109),Z7458,(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),(R Z5038 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,(R Z5530 u93 93),Z1931,Z1931⟩,⟨(R u121 Z3058 121),Z6036,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4719 u117 117) u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1223,(R Z5263 u102 102),Z1223,Z1223⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5627 u109 109),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3427,Z6360,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4835,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1427,(R Z5355 u109 109),Z1427,Z1427⟩,⟨(R u108 Z2487 108),(R Z5703 u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3689,(R Z6842 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u127 127),Z7179,(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R Z4968 u93 93) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,Z5475,Z1754,Z1754⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5839 u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4455 u117 117),(R Z7594 u28 28),(R u7 Z339 7)⟩,⟨Z1118,(R Z5056 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z5563 u93 93) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z6112,Z3231,Z3231⟩⟩,⟨⟨Z519,Z4748,Z519,Z519⟩,⟨(R u121 Z1277 121),Z5293,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5645,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3501,(R Z6456 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z704 u110 110),(R Z4854 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5383,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R (R Z5729 u102 102) u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,Z6898,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4252 u127 127),(R Z7256 u28 28),(R Z189 u67 67)⟩,⟨(R u84 Z947 84),Z4986,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨Z2928,(R Z5857 u117 117),Z2928,Z2928⟩⟩,⟨⟨Z386,(R Z4528 u102 102),(R Z7694 u28 28),Z386⟩,⟨(R u7 Z1148 7),Z5219,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z5579 u93 93),Z2064,Z2064⟩,⟨Z3322,Z6192,Z3322,Z3322⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4788 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1337 u122 122),Z5310,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3550,(R Z6552 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z775,Z4887,Z775,Z775⟩,⟨Z1564,(R Z5408 u117 117),Z1564,Z1564⟩,⟨(R u99 Z2651 99),(R (R Z5746 u102 102) u127 127),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3835,Z6934,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7037,(R u65 Z21 65)⟩,⟨Z811,Z4930,Z811,Z811⟩,⟨Z1638,(R (R Z5430 u93 93) u127 127),Z1638,Z1638⟩,⟨(R u52 (R Z2691 u20 20) 52),Z5805,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z294,Z4351,(R Z7424 u28 28),Z294⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5011 u102 102) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1888,(R Z5516 u93 93),Z1888,Z1888⟩,⟨(R u57 Z3019 57),Z5972,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z454,Z4649,Z7790,Z454⟩,⟨(R Z1205 u20 20),(R Z5250 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5602 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3378,Z6300,Z3378,Z3378⟩⟩,⟨⟨Z593,(R Z4819 u93 93),Z593,Z593⟩,⟨Z1388,(R Z5338 u93 93),Z1388,Z1388⟩,⟨Z2426,Z5691,Z2426,Z2426⟩,⟨Z3613,(R Z6738 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4069,Z7095,(R u1 Z41 1)⟩,⟨Z882,Z4953,Z882,Z882⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5451,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2839,(R (R Z5827 u109 109) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4405 u93 93) u117 117),Z7501,(R u71 Z318 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5042,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6052,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z485 106),(R Z4732 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1227 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2225 108),(R (R Z5631 u109 109) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3443,Z6384,Z3443,Z3443⟩⟩,⟨⟨(R u46 Z656 46),Z4840,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1432,(R Z5359 u117 117),Z1432,Z1432⟩,⟨(R u108 Z2499 108),(R Z5707 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3719,Z6884,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4199 u93 93),Z7203,Z141⟩,⟨Z907,(R Z4973 u93 93),Z907,Z907⟩,⟨(R u99 Z1797 99),(R Z5482 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 Z2884 52),(R Z5843 u117 117),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4484 u109 109),Z7642,(R u7 Z343 7)⟩,⟨Z1126,Z5202,Z1126,Z1126⟩,⟨Z2030,(R Z5567 u93 93),Z2030,Z2030⟩,⟨(R Z3237 u61 61),Z6128,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z535,(R Z4770 u93 93),Z535,Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5649 u117 117) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3517,Z6476,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),Z4869,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1542 126),(R Z5395 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5733 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3803,Z6905,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u109 109),Z7293,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4991 u102 102),Z958,Z958⟩,⟨(R u99 Z1845 99),(R Z5499 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u57 Z2941 57),(R Z5861 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4535 u102 102),(R Z7735 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z5223 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2076,Z2076⟩,⟨Z3326,Z6216,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z576 108),Z4797,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1341,Z5315,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5675,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3566,Z6580,Z3566,Z3566⟩⟩,⟨⟨Z782,Z4892,Z782,Z782⟩,⟨Z1574,(R Z5413 u117 117),Z1574,Z1574⟩,⟨Z2657,(R (R Z5751 u102 102) u127 127),Z2657,Z2657⟩,⟨Z3858,Z6953,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z6976,(R u1 Z6 1)⟩,⟨Z798,(R Z4897 u127 127),Z798,Z798⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5418 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2668 52),(R Z5793 u109 109),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4304,Z7308,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),Z4997,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5504 u117 117),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u121 Z2955 121),Z5866,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4592 u109 109),(R Z7743 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5233 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u102 102),(R Z5590 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3339,Z6244,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),(R Z4802 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1365 u28 28),Z5324,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z5680 u109 109),Z2404,Z2404⟩,⟨Z3577,Z6628,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3996 u93 93),Z7054,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4940,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z5437,Z1654,Z1654⟩,⟨(R u126 Z2809 126),Z5814,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4364,Z7443,(R u7 Z302 7)⟩,⟨Z1027,(R Z5030 u109 109),Z1027,Z1027⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5521 u93 93) u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3030 57),(R Z5992 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,Z4667,Z472,Z472⟩,⟨(R u84 Z1213 84),Z5255,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2202,(R Z5617 u109 109),Z2202,Z2202⟩,⟨Z3388,Z6320,Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z4824 u93 93),Z620,Z620⟩,⟨Z1393,Z5345,Z1393,Z1393⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5696,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3620,(R Z6783 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,Z7119,(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z4960,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1724,(R Z5457 u102 102),Z1724,Z1724⟩,⟨Z2849,(R (R Z5832 u109 109) u117 117),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),(R Z4416 u93 93),Z7516,(R u71 Z332 71)⟩,⟨Z1088,(R Z5047 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z5551 u93 93) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),Z6072,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z499,Z4739,Z499,Z499⟩,⟨(R u57 Z1242 57),(R Z5286 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5637 u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3471,(R Z6412 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z681,(R Z4845 u117 117),Z681,Z681⟩,⟨(R u84 Z1438 84),(R Z5366 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),(R Z5722 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z6889,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4224 u109 109),Z7232,(R Z166 u20 20)⟩,⟨Z935,(R (R Z4978 u93 93) u127 127),Z935,Z935⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5487 u109 109) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2913,(R (R Z5849 u117 117) u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z364 71),Z4501,Z7654,(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5210,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z5572 u93 93),Z2044,Z2044⟩,⟨(R u126 Z3305 126),Z6160,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4776 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1320,(R Z5303 u117 117),Z1320,Z1320⟩,⟨(R u108 Z2293 108),(R (R Z5655 u102 102) u109 109),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3527,Z6504,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R Z4878 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5739 u102 102) u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3823,Z6917,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z6995 u28 28),(R u1 Z12 1)⟩,⟨Z803,Z4901,Z803,Z803⟩,⟨Z1614,(R (R Z5423 u93 93) u109 109),Z1614,Z1614⟩,⟨(R u52 Z2674 52),Z5797,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z267,Z4320,Z7334,Z267⟩,⟨(R u84 Z1007 84),(R Z5001 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1862 108),(R Z5508 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2959 121),(R (R Z5870 u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4623 u109 109),(R Z7760 u28 28),(R u65 Z428 65)⟩,⟨Z1182,(R Z5239 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5594 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,Z6260,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z585 108),Z4808,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1373,(R (R Z5329 u93 93) u102 102),Z1373,Z1373⟩,⟨Z2413,(R Z5684 u109 109),Z2413,Z2413⟩,⟨Z3591,Z6680,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4041,Z7059,(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z851 65),Z4945,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,Z5441,Z1658,Z1658⟩,⟨Z2825,(R Z5818 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4377 u93 93) u102 102),(R Z7448 u28 28),(R u7 Z306 7)⟩,⟨Z1046,(R (R Z5035 u109 109) u127 127),Z1046,Z1046⟩,⟨Z1925,(R Z5527 u93 93),Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6020,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z478,(R Z4707 u127 127),Z478,Z478⟩,⟨(R u84 Z1220 84),(R (R Z5260 u102 102) u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2214 u35 35) u44 44),Z5623,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3415,Z6348,Z3415,Z3415⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4832,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u46 Z2458 46),Z5700,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3661,Z6824,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,Z7158,(R u65 Z68 65)⟩,⟨Z899,(R Z4965 u127 127),Z899,Z899⟩,⟨(R u106 Z1746 106),(R Z5462 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5836 u109 109) u127 127),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u109 109),Z7567,(R u7 Z336 7)⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z6100,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,Z4745,Z514,Z514⟩,⟨(R u121 Z1270 121),(R Z5290 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2274 108),(R Z5642 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3491,Z6440,Z3491,Z3491⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4851 u102 102) u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1461,(R Z5370 u102 102),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R (R Z5726 u102 102) u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,Z6893,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4244,(R Z7251 u28 28),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z4983 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5491,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2925 u116 116),Z5854,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4523 u102 102) u109 109),Z7679,(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5215,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R (R Z5576 u93 93) u127 127),Z2055,Z2055⟩,⟨Z3319,Z6180,Z3319,Z3319⟩⟩,⟨⟨Z551,Z4782,Z551,Z551⟩,⟨Z1328,(R Z5307 u117 117),Z1328,Z1328⟩,⟨(R u46 Z2304 46),(R (R Z5659 u102 102) u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3546,Z6532,Z3546,Z3546⟩⟩,⟨⟨Z770,Z4884,Z770,Z770⟩,⟨Z1559,(R Z5404 u117 117),Z1559,Z1559⟩,⟨(R u52 Z2620 52),(R (R Z5743 u102 102) u117 117),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3830,Z6921,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,Z7001,(R u1 Z17 1)⟩,⟨(R Z807 u79 79),Z4925,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2683 52),(R Z5801 u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z272,Z4343,(R Z7359 u28 28),Z272⟩,⟨(R u84 Z1017 84),(R Z5007 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R (R Z5513 u93 93) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z5960,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4643 u109 109),Z7773,Z440⟩,⟨Z1198,Z5245,Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R Z5599 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3372,Z6284,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z590 108),(R Z4814 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1378,(R Z5335 u93 93),Z1378,Z1378⟩,⟨Z2420,Z5688,Z2420,Z2420⟩,⟨Z3608,Z6717,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4060,Z7073,(R u1 Z38 1)⟩,⟨Z859,Z4949,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2830,(R (R Z5822 u109 109) u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z315 7),(R Z4396 u93 93),Z7482,(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),Z5039,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,(R (R Z5531 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u121 Z3059 121),Z6040,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4720 u117 117) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1224,(R (R Z5264 u102 102) u117 117),Z1224,Z1224⟩,⟨(R u108 Z2222 108),(R (R Z5628 u109 109) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3428,(R Z6364 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z652,Z4836,Z652,Z652⟩,⟨(R u84 Z1428 84),Z5356,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2489,(R (R Z5704 u117 117) u127 127),Z2489,Z2489⟩,⟨Z3691,(R Z6843 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4192,Z7190,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z4970 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1758 106),(R Z5477 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2876 u127 127),Z5840,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4456 u117 117),(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨Z1123,Z5196,Z1123,Z1123⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5564 u93 93) u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6116,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4749,Z522,Z522⟩,⟨(R Z1282 u93 93),Z5295,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5646 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3503,Z6460,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R Z4856 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5384,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,(R (R Z5730 u102 102) u109 109),Z2560,Z2560⟩,⟨Z3789,Z6900,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z194,Z4256,Z7266,Z194⟩,⟨(R u84 Z948 84),(R Z4987 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1834 52),(R Z5495 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2929 u116 116),(R Z5858 u117 117),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z387,(R Z4529 u102 102),(R Z7696 u28 28),Z387⟩,⟨(R u7 Z1149 7),Z5220,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2073,(R (R Z5580 u93 93) u127 127),Z2073,Z2073⟩,⟨Z3323,(R Z6196 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4792,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),(R Z5311 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5672 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3551,(R Z6560 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z777,(R Z4888 u127 127),Z777,Z777⟩,⟨Z1565,Z5409,Z1565,Z1565⟩,⟨Z2652,(R (R Z5747 u102 102) u117 117),Z2652,Z2652⟩,⟨Z3837,(R Z6936 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,Z7038,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4931,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z5431,Z1640,Z1640⟩,⟨Z2735,(R Z5806 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),(R Z4355 u117 117),Z7425,(R Z295 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5022,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,(R (R Z5517 u93 93) u117 117),Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z5976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,Z4651,Z461,Z461⟩,⟨Z1206,Z5251,Z1206,Z1206⟩,⟨(R u106 Z2171 106),(R Z5603 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3382,Z6304,Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4820 u93 93),Z599,Z599⟩,⟨Z1389,Z5340,Z1389,Z1389⟩,⟨Z2427,(R Z5692 u127 127),Z2427,Z2427⟩,⟨Z3614,Z6752,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4080 u102 102),Z7107,(R u1 Z43 1)⟩,⟨Z884,Z4954,Z884,Z884⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5452,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2840,(R (R Z5828 u109 109) u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u93 93) u117 117),(R Z7502 u28 28),(R u71 Z321 71)⟩,⟨Z1076,(R Z5043 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R (R Z5537 u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6056,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4734,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1228,(R Z5277 u109 109),Z1228,Z1228⟩,⟨(R u99 Z2226 99),Z5632,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3445,Z6392,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z4841 u109 109),Z657,Z657⟩,⟨Z1433,Z5360,Z1433,Z1433⟩,⟨(R Z2504 u110 110),(R (R Z5717 u102 102) u109 109),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3722,Z6885,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4200 u93 93),Z7204,(R Z162 u20 20)⟩,⟨Z908,(R Z4974 u93 93),Z908,Z908⟩,⟨(R u99 Z1799 99),(R Z5483 u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2885 52),Z5844,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4485,(R Z7643 u28 28),(R u7 Z344 7)⟩,⟨Z1127,Z5205,Z1127,Z1127⟩,⟨Z2031,(R (R Z5568 u93 93) u117 117),Z2031,Z2031⟩,⟨(R u126 Z3301 126),(R Z6132 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4771,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5299 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5650,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3519,Z6484,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4870,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),(R (R Z5396 u109 109) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2593,(R Z5735 u102 102),Z2593,Z2593⟩,⟨Z3805,Z6906,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,Z7295,(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4993,Z961,Z961⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5500,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u57 Z2945 57),(R Z5862 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4540 u102 102) u117 117),(R Z7736 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u102 102),(R Z5584 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3331,Z6224,Z3331,Z3331⟩⟩,⟨⟨Z577,(R Z4798 u127 127),Z577,Z577⟩,⟨Z1355,(R Z5316 u102 102),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5676 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3570,Z6584,Z3570,Z3570⟩⟩,⟨⟨Z783,(R Z4893 u127 127),Z783,Z783⟩,⟨Z1579,(R (R Z5414 u117 117) u127 127),Z1579,Z1579⟩,⟨(R u99 Z2658 99),(R (R Z5752 u102 102) u127 127),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3859,Z6959,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39498 ok39498)
