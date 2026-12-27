import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 137999044624410) (lf 90117)) (node (lf 2214846487) (lf 1116998268757737483) (lf 693635711173345300) (lf 2214846487)) (node (lf 175926223028256) (lf 1116978477951549468) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497435301) (lf 136347898544186) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13490135177) (lf 3506553) (lf 1130525564072607792) (lf 13490135177)) (node (lf 15369281669) (lf 1035951066443415563) (lf 747682205236772890) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 100067638198324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929871) (lf 8855491107652069310536) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812111379) (lf 963856087935844363) (lf 7969669054559328321544) (lf 1812111379)) (node (lf 130303739076749) (lf 864791194214334488) (lf 1071967769371164742) (lf 130303739076749)) (node (lf 12544182333624451366932) (lf 1080962875072053300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 1080983765792981082) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638421438472) (lf 12214919252) (lf 8781650052977196253192) (lf 10330573015638421438472)) (node (lf 1387137825643986964) (lf 9150666008041444212760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868826) (lf 1117018064128245860) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 1130485979237498892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3195211) (lf 1103500666699710496) (lf 1138823)) (node (lf 53330676293661) (lf 109960223506504) (lf 7969759133148945661972) (lf 53330676293661)) (node (lf 5033746499) (lf 864785690750566444) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 8265123235300205346880) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652997285959254020) (lf 702645113813434392) (lf 138002265882694) (lf 9887652997285959254020)) (node (lf 11879637157) (lf 125353386295396) (lf 972865486348402720) (lf 11879637157)) (node (lf 1941645) (lf 1053941275965210676) (lf 1941645) (lf 1941645)) (node (lf 1080995317913796814) (lf 1026943867054456916) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29138736029701) (lf 85770362912779) (lf 7231844327605877866504) (lf 29138736029701)) (node (lf 7449468967) (lf 7896071238244798824472) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621101266) (lf 963875885588070464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105581) (lf 8634112179761805312100) (lf 2105581) (lf 2105581))) (node (node (lf 119307817394313) (lf 131953610252400) (lf 6051207673089068548108) (lf 119307817394313)) (node (lf 135802505322647) (lf 864791194482769948) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 1026926274868150330) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 1130534357749841932) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 1103512761596231716) (lf 2483134469)) (node (lf 1008911880453062800) (lf 131950724382804) (lf 8191048005539336503318) (lf 1008911880453062800)) (node (lf 1026930679425286276) (lf 8486403088396713525292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621357445350457416) (lf 9150639008433912496192) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 385055) (lf 963853892201398296) (lf 5682227753418909384712) (lf 385055)) (node (lf 58827831861283) (lf 128652189614186) (lf 882796791127900198) (lf 58827831861283)) (node (lf 1695945) (lf 1008905279020630068) (lf 1695945) (lf 1695945)) (node (lf 974899) (lf 128651317035092) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 1116987273641295883) (lf 7969741112153366380552) (lf 810733704834072708)) (node (lf 62126769446957) (lf 1026904284635758616) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 1080973873946427464) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248821441) (lf 9150666053121420951658) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 119856096297018) (lf 7969714092754625363980) (lf 120407060603027)) (node (lf 2040001) (lf 1116978477548388380) (lf 2040001) (lf 2040001)) (node (lf 1585320401457315872) (lf 126450682986554) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 134700107087892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3260783) (lf 1130507971483648042) (lf 1105927)) (node (lf 8338730055520019054755) (lf 1008926172627337306) (lf 8191210135125922136086) (lf 8338730055520019054755)) (node (lf 4899528713) (lf 981879285223211052) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 8486484168583169130568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214731789) (lf 774704900767711243) (lf 7010429355525432049672) (lf 2214731789)) (node (lf 24741897609229) (lf 819749700382326808) (lf 7969849220534656024624) (lf 24741897609229)) (node (lf 5839167571) (lf 8855446060660679245876) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 9150621006130030886998) (lf 2056371) (lf 2056371))) (node (node (lf 963870386017198214) (lf 1035926879402246196) (lf 7453340364479616499720) (lf 963870386017198214)) (node (lf 16174817457) (lf 981868290106933272) (lf 16174817457) (lf 16174817457)) (node (lf 123709622395033) (lf 1008926175513018458) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 1130496974085505032) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 105562176651328) (lf 8191327223218675843084) (lf 88521223397525)) (node (lf 1564735) (lf 1035913683047972892) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 1080987063388209210) (lf 7181459523) (lf 7181459523)) (node (lf 3195187) (lf 1103489670912180246) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1130534358689366042) (lf 155659)) (node (lf 4228112411) (lf 109960491597896) (lf 6125039689778361270292) (lf 4228112411)) (node (lf 12953575601) (lf 100067101327404) (lf 12953575601) (lf 12953575601)) (node (lf 9003074083391570215076) (lf 8855337980866691924032) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3416479) (lf 138001460543550) (lf 221195)) (node (lf 8412526040113556504708) (lf 1117015861950873696) (lf 909811792090808346) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 963870387895713844) (lf 14698504387) (lf 14698504387)) (node (lf 69826438324303) (lf 1080973870188331080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 1026906483658555403) (lf 6125012661583527231496) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 981884784526180376) (lf 8781650096957661364312) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 12214501434) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 8855464099248444571744) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929289) (lf 117659959124054) (lf 6051198665889813790732) (lf 88520954929289)) (node (lf 12685058213) (lf 774704901707366428) (lf 12685058213) (lf 12685058213)) (node (lf 794715) (lf 1117019163639873638) (lf 794715) (lf 794715)) (node (lf 3195157) (lf 1130493675819008012) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3342667) (lf 1130494776941264932) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 119852807913483) (lf 7969849205141493235732) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 1008900880973905964) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 9150566950839874437184) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293049477) (lf 810731505138958360) (lf 138003608223814) (lf 95118293049477)) (node (lf 11879637129) (lf 1080990363466727526) (lf 747687702794911780) (lf 11879637129)) (node (lf 5302214727) (lf 8633941016587685855284) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 123153758814292) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801122309) (lf 94561892663307) (lf 8191075019440519381000) (lf 46732801122309)) (node (lf 12819243183) (lf 8855301930079440338968) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568621101206) (lf 1035933479626129472) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1941693) (lf 8855491123045232099428) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 136351656640523) (lf 5903651734897633214476) (lf 1269787)) (node (lf 12282405017) (lf 981884784794615836) (lf 12282405017) (lf 12282405017)) (node (lf 105785658223678075989245982) (lf 105561572507706) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522845) (lf 1103469879568367636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 1130507971215212582) (lf 4630814725)) (node (lf 2885984291) (lf 9060728916) (lf 7010483406417541988374) (lf 2885984291)) (node (lf 56630687883331) (lf 1008900880974118956) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098570) (lf 1116998269160849472) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 1026904286984699928) (lf 6272523563778688778248) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 131950456062064) (lf 8781559997477323096102) (lf 90068884532267569981440010)) (node (lf 16174932169) (lf 1116991671688134708) (lf 16174932169) (lf 16174932169)) (node (lf 1666396739890462770) (lf 8486484176279750525014) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256524826167014998022) (lf 100067638829108) (lf 765686708141637640) (lf 10256524826167014998022)) (node (lf 11216124826914795126800) (lf 1116976278525345816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865737) (lf 119858981978196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 1103458883646619656) (lf 3195139) (lf 3195139))) (node (node (lf 119857170497674) (lf 126450682773515) (lf 747674508655378444) (lf 119857170497674)) (node (lf 34638576050203) (lf 8633941003393546321948) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1026938369496236090) (lf 15101321377) (lf 15101321377)) (node (lf 3244331) (lf 1103512760522489876) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3457393) (lf 1103500667370799146) (lf 581639)) (node (lf 10773132750418740527108) (lf 1035947770391609434) (lf 999881586957139990) (lf 10773132750418740527108)) (node (lf 5973286921) (lf 8634103141776224976940) (lf 5973286921) (lf 5973286921)) (node (lf 15906726117) (lf 8855446071655795523656) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 100066028216348) (lf 7969660047360073564168) (lf 3288604689)) (node (lf 1351104630041640972) (lf 8043555118842196099096) (lf 8191327243009885143088) (lf 1351104630041640972)) (node (lf 5839151123) (lf 8634103146174271488052) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 8486511200076538052698) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 1080962875944468532) (lf 7453367386077380771848) (lf 13745439023113)) (node (lf 3959857203) (lf 9150593950447406153752) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570648) (lf 1080983769551077466) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227913) (lf 1130507969201946632) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 981890277923356679) (lf 7010438369321756573716) (lf 103914386186389)) (node (lf 69823350956063) (lf 8265123215508996046876) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 1080989262411497530) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 1130514567211335702) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 1130494776672829472) (lf 548883)) (node (lf 6375858207) (lf 1008916276754251848) (lf 7453205263087864905748) (lf 6375858207)) (node (lf 12953559201) (lf 963870387358842924) (lf 12953559201) (lf 12953559201)) (node (lf 6913024039) (lf 1008911876090396736) (lf 6913024039) (lf 6913024039))) (node (node (lf 1269899) (lf 3441023) (lf 1130525565012131902) (lf 1269899)) (node (lf 1324114368157466630) (lf 1035953267681312868) (lf 7231871362397781671968) (lf 1324114368157466630)) (node (lf 129207314768067) (lf 1035927981933772852) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 1026938369496236116) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 1035913685531148316) (lf 693629114103578632) (lf 14161207443)) (node (lf 3288719403) (lf 1080963976328511512) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 125356540198970) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018073) (lf 8855473106447699329120) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307280507017) (lf 123157517262944) (lf 7010429357724455305228) (lf 119307280507017)) (node (lf 12282388647) (lf 9150359765465805717532) (lf 12282388647) (lf 12282388647)) (node (lf 794653) (lf 128655075295338) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 1103478675124649996) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1130500274499485732) (lf 1597587)) (node (lf 88521223381137) (lf 125351037141003) (lf 972858889278636052) (lf 88521223381137)) (node (lf 11953940559313576148996) (lf 94566456180780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121098343) (lf 9150593972437638709312) (lf 8121098343) (lf 8121098343))) (node (node (lf 6346382602072256233604) (lf 83566776221707) (lf 1130525565817438282) (lf 6346382602072256233604)) (node (lf 1351817) (lf 1117019159478976523) (lf 7969786163542802956324) (lf 1351817)) (node (lf 7449731143) (lf 8265042163909842763828) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 1117018059967332436) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626131) (lf 981879286095626284) (lf 7453223270889304653832) (lf 99516339626131)) (node (lf 16040452267) (lf 8265042148516679974936) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 105565331112000) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884563640414) (lf 1080989263351119972) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50029725442067) (lf 105557411708935) (lf 693631313126834188) (lf 50029725442067)) (node (lf 1499289) (lf 1116992773615976476) (lf 1499289) (lf 1499289)) (node (lf 1008928926708973774) (lf 1008916274136809530) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277089) (lf 1130494775867523092) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3539301) (lf 1130514568285077542) (lf 13221568645)) (node (lf 11476967587) (lf 1008923973604081750) (lf 6493992586751244533782) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8486466138791496826924) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 1035937872303784008) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 1053925885017407512) (lf 7453115184498247565320) (lf 1433739)) (node (lf 783720904639398026) (lf 819740904289173528) (lf 8781442906086034505770) (lf 783720904639398026)) (node (lf 1974497) (lf 9150548929844295155764) (lf 1974497) (lf 1974497)) (node (lf 2007251) (lf 8855446079352376918102) (lf 2007251) (lf 2007251))) (node (node (lf 10256777031044682629126) (lf 864790088797028363) (lf 8781415865796572561416) (lf 10256777031044682629126)) (node (lf 12953460911) (lf 8412679151501408124952) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 128655075131476) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 1103464381204840456) (lf 3260675) (lf 3260675))) (node (node (lf 2214830107) (lf 128652189450298) (lf 792710504929165324) (lf 2214830107)) (node (lf 1414164371814563866) (lf 8043681221830785957916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345441441) (lf 1026940568519524410) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440941) (lf 1130491477466808342) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3424627) (lf 1130534359763107882) (lf 1122313)) (node (lf 12148056227) (lf 1117012563684425818) (lf 6051252716781923729434) (lf 12148056227)) (node (lf 119310502109321) (lf 9150620983040286703660) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974509) (lf 8634103157169387765832) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 85771235573788) (lf 6051207670890045292552) (lf 1187981)) (node (lf 97318390292621) (lf 774702707247513624) (lf 999903577189695550) (lf 97318390292621)) (node (lf 14698569923) (lf 8634112153373526245428) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 8634112174264247173210) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 98965107228724) (lf 909801896486158344) (lf 48929945346057)) (node (lf 12148170915) (lf 9150611964845915668504) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 1035951071812173920) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 137997836664840) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 1035933476472012864) (lf 8191029990041315360788) (lf 103914654638221)) (node (lf 105565935550638) (lf 9150593952646429409308) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442819) (lf 1080990361923141690) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 1130491477735243802) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1103489671583268896) (lf 1138821)) (node (lf 18143888220177) (lf 1080973870792310856) (lf 747678906701889556) (lf 18143888220177)) (node (lf 9445602264933595480224) (lf 1053942379906416684) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 1116998268757901376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 24740957921293) (lf 94567060045835) (lf 1103500669115629636) (lf 24740957921293)) (node (lf 12282355879) (lf 1117018059967332359) (lf 7010528447911373914144) (lf 12282355879)) (node (lf 1663117) (lf 100067638755380) (lf 1663117) (lf 1663117)) (node (lf 132507192058063) (lf 1008926169741606996) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 1080949681804935196) (lf 6051252706886319079432) (lf 1220629)) (node (lf 3154468903) (lf 1026904284635545624) (lf 3154468903) (lf 3154468903)) (node (lf 135804653084887) (lf 136351656640570) (lf 135804653084887) (lf 135804653084887)) (node (lf 2105595) (lf 9150639026026098540640) (lf 2105595) (lf 2105595))) (node (node (lf 10268876937) (lf 126456051843083) (lf 7969660049559096819724) (lf 10268876937)) (node (lf 16577454263) (lf 8633886960198017777692) (lf 16577454263) (lf 16577454263)) (node (lf 69825498701915) (lf 900825483422728250) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 134699570216972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1130514568150859812) (lf 1409359877)) (node (lf 123708011454617) (lf 126453166162004) (lf 8191327227616722354196) (lf 123708011454617)) (node (lf 15369576645) (lf 8633941012189639344172) (lf 15369576645) (lf 15369576645)) (node (lf 7584129097) (lf 8634112159970596012096) (lf 7584129097) (lf 7584129097))) (node (node (lf 385041) (lf 900803497686532120) (lf 1130534362850115672) (lf 385041)) (node (lf 32438747504683) (lf 1080992562758418538) (lf 765703200816054310) (lf 32438747504683)) (node (lf 1958095) (lf 8855337974269622157364) (lf 1958095) (lf 1958095)) (node (lf 16175177905) (lf 1117019159478976596) (lf 16175177905) (lf 16175177905))) (node (node (lf 6641530511650192507012) (lf 1035922481624170540) (lf 7010510420318724866056) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 8855337958876459368472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 1008916279908368456) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 1053968765098475622) (lf 17249018097) (lf 17249018097))) (node (node (lf 85231410240267290920763402) (lf 5637619723) (lf 6272613637970259607564) (lf 85231410240267290920763402)) (node (lf 16711688373) (lf 85767544586268) (lf 16711688373) (lf 16711688373)) (node (lf 122610177982670) (lf 1117002666804314170) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162407) (lf 1130500273425743892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 1103512761730449446) (lf 11074183301)) (node (lf 12013854883) (lf 1080981567373705302) (lf 8191102048734865047574) (lf 12013854883)) (node (lf 4899528773) (lf 8412697176895033917484) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 109959619182664) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 1116976278524854279) (lf 5534689829625983565832) (lf 1695919)) (node (lf 1053937981793255562) (lf 8264843990133075312664) (lf 972870983906541610) (lf 1053937981793255562)) (node (lf 15101141137) (lf 981883683269722164) (lf 15101141137) (lf 15101141137)) (node (lf 2023635) (lf 8855464093750886432854) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 963869285364187188) (lf 7453277314084833198088) (lf 118209782145171)) (node (lf 16174686381) (lf 8265123213309972791320) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930391) (lf 1035945574254035030) (lf 136904298930391) (lf 136904298930391)) (node (lf 3350935) (lf 1130491476527284232) (lf 3350935) (lf 3350935))) (node (node (lf 2214830101) (lf 136348770959418) (lf 882782497476739084) (lf 2214830101)) (node (lf 12685058221) (lf 9150485866255372320796) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 119855223881786) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 1130496975025029142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 3408249) (lf 138000521019440) (lf 9740205143286557491204)) (node (lf 11611185285) (lf 1026943869403299936) (lf 720660607472500762) (lf 11611185285)) (node (lf 58829174300739) (lf 1053936879261270060) (lf 58829174300739) (lf 58829174300739)) (node (lf 1941677) (lf 8634112164368642523208) (lf 1941677) (lf 1941677))) (node (node (lf 1319057) (lf 85770967351324) (lf 7010438362724686807048) (lf 1319057)) (node (lf 97318390243469) (lf 8486313005409049673752) (lf 972885277557702724) (lf 97318390243469)) (node (lf 5973385285) (lf 8855491096656953032756) (lf 5973385285) (lf 5973385285)) (node (lf 8523800679) (lf 8855491117547673960538) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 12214951994) (lf 7969903241739952013320) (lf 48930482233353)) (node (lf 819754100241744018) (lf 1035911485635477528) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 123157517156448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1130525561388253192) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 1080969471201902603) (lf 6125012668180596998164) (lf 846764701413228684)) (node (lf 12819284142) (lf 8855473069064303984668) (lf 12819284142) (lf 12819284142)) (node (lf 6778806309) (lf 1117021358502264890) (lf 6778806309) (lf 6778806309)) (node (lf 3211583) (lf 1130500273828397082) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1130514567479771162) (lf 155653)) (node (lf 4228128799) (lf 1116998270033264704) (lf 7453178241490100633620) (lf 4228128799)) (node (lf 1441187619047604256) (lf 819754099771080748) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260036) (lf 900825484228100160) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7379382255801213173892) (lf 3539321) (lf 1103512762401538096) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 1053965467436007520) (lf 765696603746287642) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 864791196093382708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 9150639012831959007304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 981870486713761803) (lf 8191029983444245594120) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 900819991233363992) (lf 999917870841004102) (lf 6936768500368374268044)) (node (lf 1761367) (lf 1116991672091082804) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 1117012562812010586) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 12214501387) (lf 5534689831825006821388) (lf 84122774184073)) (node (lf 169328347742228) (lf 1080947481909264408) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331803290) (lf 125356540412004) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 1130488178260787212) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3244363) (lf 1130522264463933472) (lf 1204359)) (node (lf 35736342700049) (lf 117656804573268) (lf 7010555462912068419604) (lf 35736342700049)) (node (lf 13624713411) (lf 900814488306401324) (lf 13624713411) (lf 13624713411)) (node (lf 130857387704486) (lf 8486484164185122619456) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 95118293082253) (lf 702645114081869848) (lf 134704670638150) (lf 95118293082253)) (node (lf 1368229) (lf 125353654730852) (lf 999887084515278880) (lf 1368229)) (node (lf 15906414733) (lf 1116991671687921716) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796782) (lf 1035951066443415636) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46730922074117) (lf 810742494416699403) (lf 720650711867850760) (lf 46730922074117)) (node (lf 7449600047) (lf 8043645190834743672856) (lf 7449600047) (lf 7449600047)) (node (lf 999917878962176150) (lf 981890284097585216) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105533) (lf 8855473108646722584676) (lf 2105533) (lf 2105533))) (node (node (lf 14563942553) (lf 131953610063883) (lf 6272568601973985820684) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 900819991501799452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 1053947873035026490) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244315) (lf 1103464382010146836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1130534359360454692) (lf 4630618117)) (node (lf 1008911880453030032) (lf 136348502523988) (lf 6051252714582900473878) (lf 1008911880453030032)) (node (lf 47834058006599) (lf 9150485875051465343020) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068073544) (lf 1053947874377547840) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 647199) (lf 981868290979348504) (lf 5903588682303826657288) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1117024658043895920) (lf 909818389160575014) (lf 90067113590792198824411146)) (node (lf 1843407) (lf 1035926877187506228) (lf 1843407) (lf 1843407)) (node (lf 811091) (lf 1117024657037197396) (lf 811091) (lf 811091))) (node (node (lf 810733705035423876) (lf 1116987274916986924) (lf 8191102041038283653128) (lf 810733705035423876)) (node (lf 62125695672337) (lf 1035911484024717336) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332425) (lf 1117002670965456968) (lf 53332287332425) (lf 53332287332425)) (node (lf 1157561459784024256) (lf 1080992561886003306) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85772310036618) (lf 123154362794042) (lf 7010501415318493364236) (lf 85772310036618)) (node (lf 2039961) (lf 85770363158556) (lf 2039961) (lf 2039961)) (node (lf 15101321433) (lf 128649974677562) (lf 15101321433) (lf 15101321433)) (node (lf 3326247) (lf 137998641971220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3285391) (lf 1130511270018580522) (lf 73735)) (node (lf 1351717) (lf 1026940571136852058) (lf 882787995034877974) (lf 1351717)) (node (lf 5973286981) (lf 8486511174787770613804) (lf 5973286981) (lf 5973286981)) (node (lf 9224435015574619766954) (lf 8855419050058031251528) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 810733703893778460) (lf 7231790284410349322248) (lf 3288473613)) (node (lf 26941055082509) (lf 7379472332187444281368) (lf 8191210149419573297200) (lf 26941055082509)) (node (lf 5704933443) (lf 9150593965840568942644) (lf 5704933443) (lf 5704933443)) (node (lf 1859795) (lf 1035945570495938646) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 1035926877187244043) (lf 7969849198544423469064) (lf 963870385950048390)) (node (lf 16174686353) (lf 8412724187497681911832) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930329) (lf 1026940574022533210) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 1103478674856214536) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 105558753935371) (lf 5682272796012252938260) (lf 88521223397517)) (node (lf 35738356244511) (lf 1080949679992766492) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 1117015860944044090) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 134700241305622) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 1103472079396962336) (lf 286731)) (node (lf 6375596059) (lf 963880280480464968) (lf 6272613642368306118676) (lf 6375596059)) (node (lf 12953575585) (lf 864791195556511788) (lf 12953575585) (lf 12953575585)) (node (lf 1099008066820014244) (lf 9150485886046581620800) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3359103) (lf 1130514569895690302) (lf 352267)) (node (lf 1368103) (lf 1117015862219309152) (lf 972862187813519386) (lf 1368103)) (node (lf 15772246211) (lf 981884786405228596) (lf 15772246211) (lf 15772246211)) (node (lf 69826438291535) (lf 1117002667207360584) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 1026906486276390940) (lf 6272586614173472079880) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 1008906382290452504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 47834326425623) (lf 117659958689850) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 9150612004428334268512) (lf 2039929) (lf 2039929))) (node (node (lf 10805780631) (lf 119858982379610) (lf 6124985642184786214924) (lf 10805780631)) (node (lf 12685058197) (lf 7379472334386467536924) (lf 12685058197) (lf 12685058197)) (node (lf 745557) (lf 126456052039782) (lf 745557) (lf 745557)) (node (lf 3227925) (lf 1130494775330652172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1103475378200330276) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 119856096297044) (lf 8781505944386189901844) (lf 87046200935750735069642768)) (node (lf 1017928978064244931) (lf 1035922479140782124) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7584145509) (lf 981890280339488832) (lf 7584145509) (lf 7584145509))) (node (node (lf 10537246853) (lf 100065759780888) (lf 134706147213382) (lf 10537246853)) (node (lf 1368201) (lf 1080990361923141643) (lf 7010528450110397169700) (lf 1368201)) (node (lf 6375989323) (lf 9150449850652492824628) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 1035953265466703956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83417800140907063963435012) (lf 94567328596012) (lf 6272631650169745866760) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 9150449835259330035736) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 1053947878135644224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058959936815292) (lf 9150639028225121796196) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 32437673631771) (lf 136351656796280) (lf 6051225687487578062860) (lf 32437673631771)) (node (lf 1581239) (lf 1008906382558887964) (lf 1581239) (lf 1581239)) (node (lf 123710025195735) (lf 109956800512058) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 1130491477332590612) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3375461) (lf 1130511269750145062) (lf 9463472261)) (node (lf 2886000675) (lf 8456405003) (lf 720658408449245206) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1026915279752036396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 963880277192114248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 1026904287253135384) (lf 6493884492663606050824) (lf 1187975)) (node (lf 96218878664867) (lf 131950724497520) (lf 8191327237512327004198) (lf 96218878664867)) (node (lf 1843401) (lf 8043744285419708792884) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 9150566962934502342742) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 100067638861876) (lf 7453250292487068925960) (lf 84023517438318590189256710)) (node (lf 11216124835161333678096) (lf 83571340115992) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 123157516910676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1130480481410842632) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 126453166161978) (lf 7010528436916257636364) (lf 1286173)) (node (lf 32439015923739) (lf 9150449837458353291292) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490593) (lf 1080981565829988410) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 1130534358286712852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1130522265135022122) (lf 1122439)) (node (lf 10773348923200854310916) (lf 1053962168901124186) (lf 7969903249436533407766) (lf 10773348923200854310916)) (node (lf 12101460469257547055112) (lf 9150611975841031946284) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941739) (lf 9150593976835685220424) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 100066027339787) (lf 8191020976244990836744) (lf 9731940489)) (node (lf 1351106279510409228) (lf 8264916047727113371672) (lf 882809985267433534) (lf 1351106279510409228)) (node (lf 14698602707) (lf 8855464075059188760628) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 9150593986731289870426) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346069) (lf 1116991672695062580) (lf 7969876220142187741192) (lf 48929945346069)) (node (lf 3959840803) (lf 1008889887871205400) (lf 3959840803) (lf 3959840803)) (node (lf 1117012018962432152) (lf 1117012566570106970) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3260681) (lf 1103489669972656136) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 1008911876090232843) (lf 675621312663830548) (lf 103914386186381)) (node (lf 69823216705567) (lf 8486484144393913319452) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772475619) (lf 1117018059967332410) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 1103500666028621846) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 1130496975696117792) (lf 548899)) (node (lf 1318945) (lf 1035937874518523976) (lf 7969714097152671875092) (lf 1318945)) (node (lf 12953460897) (lf 981884785868357676) (lf 12953460897) (lf 12953460897)) (node (lf 7449927751) (lf 1026926274868314176) (lf 7449927751) (lf 7449927751))) (node (node (lf 1400971) (lf 3473791) (lf 1130534361105285182) (lf 1400971)) (node (lf 1324114368627269638) (lf 1035953265466703883) (lf 747685503771656224) (lf 1324114368627269638)) (node (lf 8634058124478159274122) (lf 1053942380443287604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361574202983892762670) (lf 1035945568885194836) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 1053928081825431563) (lf 7453178234893030866952) (lf 12013756563)) (node (lf 3288719399) (lf 1116992773347541016) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 126456051843130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 9150621011627589025888) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563877015) (lf 125356540485732) (lf 7231790286609372577804) (lf 14563877015)) (node (lf 12282388631) (lf 819754098697338908) (lf 12282388631) (lf 12282388631)) (node (lf 696349) (lf 1117024661198012528) (lf 696349) (lf 696349)) (node (lf 3277079) (lf 1130500272888872972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3359063) (lf 1130507971080994852) (lf 1597603)) (node (lf 123705863938201) (lf 125353654517844) (lf 999880487445512212) (lf 123705863938201)) (node (lf 13490495683) (lf 864785692092792876) (lf 13490495683) (lf 13490495683)) (node (lf 7584145481) (lf 8486529200181396406336) (lf 7584145481) (lf 7584145481))) (node (node (lf 139275) (lf 864774700399067160) (lf 1130534361910591562) (lf 139275)) (node (lf 1450121) (lf 1117019160754192486) (lf 7969849213937586257956) (lf 1450121)) (node (lf 7449862223) (lf 8412616116499787612212) (lf 7449862223) (lf 7449862223)) (node (lf 17248952559) (lf 125352782102612) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657349) (lf 1008900883859898412) (lf 7969732104954111623176) (lf 86321931657349)) (node (lf 12819226791) (lf 8412616101106624823320) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 109963377279048) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640382) (lf 1117018060370149476) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738724379) (lf 105557411708939) (lf 7453178237092054122508) (lf 50031738724379)) (node (lf 2039991) (lf 100066028142620) (lf 2039991) (lf 2039991)) (node (lf 123160269373654) (lf 1026930672914726970) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178789) (lf 1103475377126588436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 1103500667102363686) (lf 10000375941)) (node (lf 12013838499) (lf 1026938371845161046) (lf 738672806958759958) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 9150548925446248644652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245347) (lf 1053952271081701448) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695883) (lf 1080947482513244184) (lf 7969624018563054534664) (lf 1695883)) (node (lf 8633859947400709554314) (lf 7379400274593406222360) (lf 7969849217236121141290) (lf 8633859947400709554314)) (node (lf 1843345) (lf 963869284760207412) (lf 1843345) (lf 1843345)) (node (lf 2007219) (lf 9150593984532266614870) (lf 2007219) (lf 2007219))) (node (node (lf 100615582834835) (lf 900818890849321012) (lf 7010555456314998652936) (lf 100615582834835)) (node (lf 16174686383) (lf 8486466127796380549144) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 131953610063956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 1130485978969063432) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 131948912001035) (lf 7969786150348663422988) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 8265042150715703230492) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 1035947767908483130) (lf 17248821409) (lf 17248821409)) (node (lf 3457325) (lf 1130493676490096662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 1130507971886301232) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 119855828156506) (lf 6272613645666841002010) (lf 15369281699)) (node (lf 14564270217) (lf 1035922480751755308) (lf 14564270217) (lf 14564270217)) (node (lf 16175177901) (lf 8855464086054305038408) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 864776894657298439) (lf 6124994647185017716744) (lf 10805715081)) (node (lf 103915460059301) (lf 819754098428903448) (lf 8191327250706466537534) (lf 103915460059301)) (node (lf 14698569875) (lf 8855473082258443518004) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 8855473103149164445786) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 98964502642699) (lf 972852292208869384) (lf 18143619751945)) (node (lf 12148170899) (lf 1026904286380720152) (lf 12148170899) (lf 12148170899)) (node (lf 6376087627) (lf 1053965470321688672) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 1130514566271811592) (lf 3195149) (lf 3195149))) (node (node (lf 103914386137229) (lf 1035933474257109003) (lf 8781325800401094754324) (lf 103914386137229)) (node (lf 12886466742) (lf 1008892086894460956) (lf 12886466742) (lf 12886466742)) (node (lf 15772442787) (lf 1117019159478976570) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 1130493676758532122) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1130511269347491872) (lf 1204357)) (node (lf 35736342732825) (lf 1080973871060746312) (lf 8191102047635353419796) (lf 35736342732825)) (node (lf 1597507) (lf 1080963977670688812) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 8043744292016778559552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 12214919179) (lf 1130522266879852612) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 1117018060974129252) (lf 7969786161343779700768) (lf 15503581351)) (node (lf 13624713357) (lf 1008905279020417076) (lf 13624713357) (lf 13624713357)) (node (lf 132507192058031) (lf 1080983764853276756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29138736029715) (lf 1116978478555529244) (lf 6125039683181291503624) (lf 29138736029715)) (node (lf 4228243499) (lf 1080947480969297944) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 12214845498) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056429) (lf 9150666047623862812768) (lf 2056429) (lf 2056429))) (node (node (lf 119307280490633) (lf 126456052146278) (lf 8191020978444014092300) (lf 119307280490633)) (node (lf 12282290327) (lf 8855247889082935050268) (lf 12282290327) (lf 12282290327)) (node (lf 69825498701911) (lf 963875879145439290) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 137998105100300) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 1103500666968145956) (lf 2483101701)) (node (lf 864779649611399312) (lf 128649974677515) (lf 8781623037976501747732) (lf 864779649611399312)) (node (lf 13490495621) (lf 9150449846254446313516) (lf 13490495621) (lf 13490495621)) (node (lf 8121000009) (lf 8855473088855513284672) (lf 8121000009) (lf 8121000009))) (node (node (lf 647185) (lf 83571944095768) (lf 1130534363252768862) (lf 647185)) (node (lf 58827831877675) (lf 1117021358502264843) (lf 8781415882289246978086) (lf 58827831877675)) (node (lf 14966972619) (lf 9150485879449511854132) (lf 14966972619) (lf 14966972619)) (node (lf 17248952497) (lf 126452293746772) (lf 17248952497) (lf 17248952497))) (node (node (lf 702645114753925252) (lf 1053936880133685292) (lf 7231871349203642138632) (lf 702645114753925252)) (node (lf 1450033) (lf 9150485864056349065240) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1026930678417883208) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018081) (lf 9150666050922397696102) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 117656804573242) (lf 7010483400919983849484) (lf 85232590831888008332066826)) (node (lf 1482905) (lf 981870486714007580) (lf 1482905) (lf 1482905)) (node (lf 1843297) (lf 119852807913530) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1103486372243030036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 1130534359494672422) (lf 13221666949)) (node (lf 15235080355) (lf 1117010364392734806) (lf 6494019608349008805910) (lf 15235080355)) (node (lf 40136939708425) (lf 8486484153190006341676) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 8265105225299742343240) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 927837190414745734) (lf 1116976279532273688) (lf 5682263782215928414216) (lf 927837190414745734)) (node (lf 1417261) (lf 8486204919017992585240) (lf 1071950177185087530) (lf 1417261)) (node (lf 16174882961) (lf 8412724202890844700724) (lf 16174882961) (lf 16174882961)) (node (lf 2023603) (lf 9150611998930776129622) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 963869282075574283) (lf 7969786148149640167432) (lf 819738705199775878)) (node (lf 106114751766673) (lf 8486484142194890063896) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709622509721) (lf 1080981570527821910) (lf 123709622509721) (lf 123709622509721)) (node (lf 3416479) (lf 1103472077786349576) (lf 3416479) (lf 3416479))) (node (node (lf 2214830093) (lf 8456192011) (lf 909804095509413900) (lf 2214830093)) (node (lf 12685058205) (lf 900805695837372444) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 1026943867054456890) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 1130500273559961622) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143287027277830) (lf 3424633) (lf 1130514568956166192) (lf 9740205143287027277830)) (node (lf 15369347237) (lf 1026943867054456843) (lf 7453205266386399789082) (lf 15369347237)) (node (lf 58829979639883) (lf 9150666019036560490540) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 8855473093253559795784) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 85767544340491) (lf 7231799291609604079624) (lf 1450129)) (node (lf 103915728511117) (lf 8855247886883911794712) (lf 999906875724578884) (lf 103915728511117)) (node (lf 5973385237) (lf 9150639001836842729524) (lf 5973385237) (lf 5973385237)) (node (lf 8523800663) (lf 9150639022727563657306) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573015638421454868) (lf 105565331218496) (lf 8191264170624869285896) (lf 10330573015638421454868)) (node (lf 1482805) (lf 8855491081263790243864) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 1035953270835429476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1130534357481406472) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 1080969473014235200) (lf 6272586620770541846548) (lf 846763051944411276)) (node (lf 1581121) (lf 9150620974244193681436) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 128651317035066) (lf 6778560549) (lf 6778560549)) (node (lf 3244351) (lf 1130507970409906202) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1130522264061280282) (lf 286725)) (node (lf 6375612447) (lf 105562176995392) (lf 7969687075554907602964) (lf 6375612447)) (node (lf 1441187619047604256) (lf 9150395803058917769260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260004) (lf 8265042170506912530496) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1138699) (lf 3187075) (lf 1130534360165761072) (lf 1138699)) (node (lf 125905692565637) (lf 1080987064931844192) (lf 8191210137324945391642) (lf 125905692565637)) (node (lf 14698537163) (lf 900819993112412212) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574799) (lf 1053952272424058952) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 1008892087766876188) (lf 8781325793804024987656) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 100065759363096) (lf 1071975465952673862) (lf 8707709976289488486564)) (node (lf 52232775721031) (lf 105565330604090) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 8486529217773582450784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 12214952020) (lf 5682263784414951669772) (lf 10268893333)) (node (lf 12148170917) (lf 1116976278928293912) (lf 12148170917) (lf 12148170917)) (node (lf 1126020317460381850) (lf 1053968768856572006) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 1130491476795719692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3260747) (lf 1130525562998865952) (lf 1335431)) (node (lf 53330676293657) (lf 117657073008724) (lf 792714902975676436) (lf 53330676293657)) (node (lf 14161584323) (lf 963864884029112364) (lf 14161584323) (lf 14161584323)) (node (lf 135255434215590) (lf 8634058116775067467840) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10537279629) (lf 774702701744422923) (lf 138003205521478) (lf 10537279629)) (node (lf 11208532105) (lf 1053968763756265483) (lf 7969903254934091546656) (lf 11208532105)) (node (lf 129755929673868) (lf 8412580087702768582708) (lf 129755929673868) (lf 129755929673868)) (node (lf 8855513644349823500462) (lf 1080987063388209236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 100067101990956) (lf 7453205256490795139080) (lf 46732801155093)) (node (lf 11879702699) (lf 8412580072309605793816) (lf 11879702699) (lf 11879702699)) (node (lf 9076798002144061571222) (lf 1008911881861857344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 9150621013826612281444) (lf 2007277) (lf 2007277))) (node (node (lf 14563877001) (lf 131953610285168) (lf 6493929530858903093260) (lf 14563877001)) (node (lf 12953510069) (lf 100066027798556) (lf 12953510069) (lf 12953510069)) (node (lf 105784551419033653416149022) (lf 1080969471201902650) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 1130485979774369812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1130496976098770982) (lf 2483200005)) (node (lf 1335331) (lf 136347495596043) (lf 6125039690877872898070) (lf 1335331)) (node (lf 56630151028807) (lf 963864884029325356) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 9150666030031676768320) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 1008889888475185176) (lf 6051162634893771505672) (lf 647215)) (node (lf 90068884478223274941366282) (lf 1117024657037197323) (lf 972868784883286054) (lf 90068884478223274941366282)) (node (lf 1974479) (lf 1053941275965423668) (lf 1974479) (lf 1974479)) (node (lf 811059) (lf 131949851967572) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 94566456066055) (lf 8781397851398063046664) (lf 1237015)) (node (lf 62126769446929) (lf 1053925882802634776) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769429) (lf 109963377623112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 1117021358905032810) (lf 3162371) (lf 3162371))) (node (node (lf 119857237680266) (lf 125351036928011) (lf 7969732107153134878732) (lf 119857237680266)) (node (lf 1116998272919437464) (lf 7379562406379015110684) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025179297) (lf 131948912214074) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162411) (lf 1130514567077117972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3309935) (lf 138000118366250) (lf 188423)) (node (lf 55528894275619) (lf 1035947770123173978) (lf 8191237156723686408214) (lf 55528894275619)) (node (lf 48933166948361) (lf 9150593961442522431532) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 9150566955237920948296) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 810733698323546123) (lf 666607516339306504) (lf 2214731785)) (node (lf 1351106279510458404) (lf 774702704428941336) (lf 882802288686039088) (lf 1351106279510458404)) (node (lf 6107619411) (lf 1008905281033994292) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 9150666042126304673878) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1035926879670681652) (lf 8191210127429340741640) (lf 1253401)) (node (lf 8855301943827497320592) (lf 8486511163792654336024) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867454570696) (lf 1035947773277290586) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178761) (lf 1130500272620437512) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 105562445086784) (lf 5903633724897170210836) (lf 103914654638235)) (node (lf 69823350956091) (lf 1116978477548601372) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772459235) (lf 1035953265466703930) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 137998776188950) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 1130493677161185312) (lf 548875)) (node (lf 4228112407) (lf 981894678989979720) (lf 7010483405318030360596) (lf 4228112407)) (node (lf 106115691323553) (lf 900819992575541292) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 963875879145603136) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3383707) (lf 1103500668712976446) (lf 614411)) (node (lf 1324083581831888902) (lf 123154363039840) (lf 8191327230915257237530) (lf 1324083581831888902)) (node (lf 15772377291) (lf 1008906384169500724) (lf 15772377291) (lf 15772377291)) (node (lf 69826438291503) (lf 981902372551442516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 1035913685262712860) (lf 6493947543058389352456) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 1026920780799967256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 119858981978170) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 1026943868799320160) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307817394327) (lf 123157516910599) (lf 6272559594774731063308) (lf 119307817394327)) (node (lf 12148056213) (lf 8043555121041219354652) (lf 12148056213) (lf 12148056213)) (node (lf 745501) (lf 1080992565644099690) (lf 745501) (lf 745501)) (node (lf 3162391) (lf 1103475376589717516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1130496975964553252) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 123154362794068) (lf 882786895523250196) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 1053936877918699564) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 8412724209487914467392) (lf 8121016421) (lf 8121016421))) (node (node (lf 11610988677) (lf 100065759813656) (lf 138004682096710) (lf 11610988677)) (node (lf 1450149) (lf 1080990363735162982) (lf 7969759141945038684196) (lf 1450149)) (node (lf 7449731147) (lf 900818887158333492) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 1053967664244621396) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 94563637493771) (lf 7231862342004387381256) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 900803493995544600) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1080969475899916352) (lf 1777753) (lf 1777753)) (node (lf 69826975096895) (lf 1053967665586847844) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50029859676187) (lf 12214919294) (lf 6272586616372495335436) (lf 50029859676187)) (node (lf 12953510041) (lf 1035927980323160092) (lf 12953510041) (lf 12953510041)) (node (lf 123710025195727) (lf 963880277192015930) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 1103472078591655956) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 134701315047462) (lf 10000343173)) (node (lf 3422871587) (lf 981902375571374166) (lf 7969714098252183502870) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1116987273641623596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 1008916274136907848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 7231754255613330292744) (lf 1433745)) (node (lf 129204361732267) (lf 136347898544139) (lf 7010555475006696325162) (lf 129204361732267)) (node (lf 1974473) (lf 8265105214304626065460) (lf 1974473) (lf 1974473)) (node (lf 2056437) (lf 981902374967394390) (lf 2056437) (lf 2056437))) (node (node (lf 10256777027746147745798) (lf 98965106671668) (lf 7969759126551875895304) (lf 10256777027746147745798)) (node (lf 11879702701) (lf 8043744270026546003992) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 125356540198996) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 1103463281693196296) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 128649974464519) (lf 7969759128750899150860) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 864776898818342940) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821465) (lf 1117010363385823290) (lf 17248821465) (lf 17248821465)) (node (lf 3375405) (lf 1130488178931875862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1130525563669954602) (lf 1237127)) (node (lf 10773348927598900822020) (lf 1080983766665396314) (lf 8191327228716233981974) (lf 10773348927598900822020)) (node (lf 14564270277) (lf 8634112148975479734316) (lf 14564270277) (lf 14564270277)) (node (lf 15906726061) (lf 1008916276150272072) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 100066028249116) (lf 5682272789415183171592) (lf 10805715085)) (node (lf 97318390292645) (lf 8855211858086892765208) (lf 7969876249829001691198) (lf 97318390292645)) (node (lf 14430134467) (lf 9150611980239078457396) (lf 14430134467) (lf 14430134467)) (node (lf 2007269) (lf 1008926171754922074) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 1116991671687872523) (lf 8191237149027105013768) (lf 18143619768329)) (node (lf 3959840787) (lf 8486529178191163850776) (lf 3959840787) (lf 3959840787)) (node (lf 9150593986187843141784) (lf 119858982273114) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293449) (lf 1130511267736879112) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 1008911878976176192) (lf 7453160227091591118868) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 9150566931048665137180) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 125352782102586) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 1130525562327777302) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1130500274231050272) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 1035937872303685643) (lf 8781370836397368541204) (lf 53328528793629)) (node (lf 17248559281) (lf 1008906383632629804) (lf 17248559281) (lf 17248559281)) (node (lf 7449927719) (lf 1035933474257272896) (lf 7449927719) (lf 7449927719))) (node (node (lf 1663115) (lf 3539327) (lf 134703328313412) (lf 1663115)) (node (lf 10847144907794593103878) (lf 1080989263955099748) (lf 7969741125347505913888) (lf 10847144907794593103878)) (node (lf 1663173) (lf 1080963978207559732) (lf 1663173) (lf 1663173)) (node (lf 132507192090855) (lf 1080981565829988436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 1080949681536499740) (lf 7969687068957837836296) (lf 14161240211)) (node (lf 4228259887) (lf 100065759707160) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 128655075131450) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056427) (lf 1035951068054077536) (lf 2056427) (lf 2056427))) (node (node (lf 88520954912905) (lf 125356540518500) (lf 666609715362562060) (lf 88520954912905)) (node (lf 12819292327) (lf 7379508363183486566428) (lf 12819292327) (lf 12819292327)) (node (lf 1826911) (lf 131953610178672) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 1130507969470382092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 134701180829732) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 126452897726548) (lf 1071938082557181972) (lf 123705863938193)) (node (lf 125907571876035) (lf 8265006130714777223212) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016393) (lf 8634103152771341254720) (lf 8121016393) (lf 8121016393))) (node (node (lf 139271) (lf 864774695634010123) (lf 1103503968992739416) (lf 139271)) (node (lf 96768164659336) (lf 126452897923174) (lf 972867685371658276) (lf 96768164659336)) (node (lf 1695947) (lf 8486403092794760036404) (lf 1695947) (lf 1695947)) (node (lf 141303419363505) (lf 1053968763756265556) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339658901) (lf 1026915282369413164) (lf 8191093033839028895752) (lf 99516339658901)) (node (lf 16040452263) (lf 8486403077401597247512) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 963880283634581576) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884563509310) (lf 8855491124144743727206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738740763) (lf 109960491499578) (lf 7969687071156861091852) (lf 50031738740763)) (node (lf 16711606425) (lf 864776894657544220) (lf 16711606425) (lf 16711606425)) (node (lf 123160269373646) (lf 1035937872303685690) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195173) (lf 1130496974890811412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 1130522264866586662) (lf 11074117765)) (node (lf 15235063971) (lf 1035945571099918422) (lf 747680006213517334) (lf 15235063971)) (node (lf 1646665) (lf 963864886713696300) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 1080973869248577608) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 1080947480969019403) (lf 8190984947447971807240) (lf 1433735)) (node (lf 1053937981860438154) (lf 702645110390882328) (lf 8781505956480817807402) (lf 1053937981860438154)) (node (lf 1974417) (lf 8265123228703135580212) (lf 1974417) (lf 1974417)) (node (lf 2056439) (lf 1008923972731666518) (lf 2056439) (lf 2056439))) (node (node (lf 118207768879251) (lf 98965106884660) (lf 7231916385199915925512) (lf 118207768879251)) (node (lf 12953460909) (lf 8855401009271242670104) (lf 12953460909) (lf 12953460909)) (node (lf 66526426767385) (lf 136351656640596) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 1130488177992351752) (lf 3293443) (lf 3293443))) (node (node (lf 1946378253) (lf 131950724382778) (lf 7453340366678639755276) (lf 1946378253)) (node (lf 12953559213) (lf 8486403079600620503068) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564909216) (lf 1053962166686400570) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522861) (lf 1103473178237517846) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 1130511270421233712) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 119856096591962) (lf 6493974574551758274586) (lf 125905692565667)) (node (lf 118760746287240) (lf 8855491092258906521644) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941733) (lf 9150611991234194735176) (lf 1941733) (lf 1941733))) (node (node (lf 1187977) (lf 864776894657298443) (lf 6272568599774962565128) (lf 1187977)) (node (lf 95119232770189) (lf 7379508360984463310872) (lf 8781650082664010203198) (lf 95119232770189)) (node (lf 981902380672499858) (lf 9150620987438333214772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 9150621008329054142554) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 12214919226) (lf 999873890375745544) (lf 48930482233365)) (node (lf 12282388643) (lf 8855473066865280729112) (lf 12282388643) (lf 12282388643)) (node (lf 6376087579) (lf 1080987068085960800) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 1103500665089097736) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 1053947873035026443) (lf 5903651739295679725588) (lf 720662262378037388)) (node (lf 12886466734) (lf 9150611967044938924060) (lf 12886466734) (lf 12886466734)) (node (lf 8634112179769926238370) (lf 126452293746746) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 1130494776270176282) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 137999447277600) (lf 1335429)) (node (lf 35736342732817) (lf 1117002667811340360) (lf 6494019607249497178132) (lf 35736342732817)) (node (lf 4765294659) (lf 1116992774689718316) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 8412679173491640680512) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887580933094851559428) (lf 9060384779) (lf 1130525565414785092) (lf 9887580933094851559428)) (node (lf 15503646887) (lf 1117018059967332363) (lf 882793492593016864) (lf 15503646887)) (node (lf 1941701) (lf 1026919677798334516) (lf 1941701) (lf 1941701)) (node (lf 131407411994831) (lf 1117012562409111636) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004497941) (lf 1116978477548142603) (lf 6493974564656153624584) (lf 29139004497941)) (node (lf 7449468971) (lf 1116976278525132824) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 900825490804768832) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056381) (lf 1080987064327864416) (lf 2056381) (lf 2056381))) (node (node (lf 14563877013) (lf 128655075369066) (lf 8781316788803793485836) (lf 14563877013)) (node (lf 16577388695) (lf 9150395794262824747036) (lf 16577388695) (lf 16577388695)) (node (lf 69825364451415) (lf 981890277923356730) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522841) (lf 1130514566540247052) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3293535) (lf 1130522264732368932) (lf 4630585349)) (node (lf 1008894837687255184) (lf 131948912214023) (lf 7010456384819777716246) (lf 1008894837687255184)) (node (lf 125907571875973) (lf 900814489111822380) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098313) (lf 9150620994035402981440) (lf 8121098313) (lf 8121098313))) (node (node (lf 253963) (lf 83568521052171) (lf 5460866824533992112136) (lf 253963)) (node (lf 32438747488291) (lf 1117021359777448042) (lf 7969849215037097885734) (lf 32438747488291)) (node (lf 16040714443) (lf 900818889976905780) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731837104) (lf 1080992560946430036) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 810733705035423890) (lf 1080958477897957420) (lf 747672309632122888) (lf 810733705035423890)) (node (lf 62125695688749) (lf 963853888913047576) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882121) (lf 1035937877672640584) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952545) (lf 1080990362862747750) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897477251082) (lf 119855827861562) (lf 720652910891106316) (lf 85232590957989897477251082)) (node (lf 2039989) (lf 1008892084880883740) (lf 2039989) (lf 2039989)) (node (lf 6510338081) (lf 123151745450042) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 1130507970007253012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 1103478677137915946) (lf 13221798021)) (node (lf 12013887651) (lf 1117010364661170262) (lf 7969759134248457289750) (lf 12013887651)) (node (lf 5973286983) (lf 8634058105779951190060) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234498250) (lf 8855401035659521736776) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187857) (lf 1116976279800709144) (lf 5903624711100845686792) (lf 1187857)) (node (lf 26941055131685) (lf 8855139800492854706200) (lf 8191327239711350259754) (lf 26941055131685)) (node (lf 1080987069697294480) (lf 8486511179185817124916) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2056419) (lf 1026938371241181270) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 1008905281637974068) (lf 7231979435594699227144) (lf 963853893275631750)) (node (lf 132504104607917) (lf 8855419023669752184856) (lf 132504104607917) (lf 132504104607917)) (node (lf 136903762043081) (lf 1117010367546851414) (lf 136903762043081) (lf 136903762043081)) (node (lf 3449251) (lf 1130493675550572552) (lf 3449251) (lf 3449251))) (node (node (lf 1946329101) (lf 900825487650652224) (lf 972854491232124940) (lf 1946329101)) (node (lf 12684992669) (lf 981870486714220572) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 1035951066443415610) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 1103486372377247766) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 1103500667773452336) (lf 13490004101)) (node (lf 12148056197) (lf 1026943869671735392) (lf 7969714100451206758426) (lf 12148056197)) (node (lf 58829979607107) (lf 1080958477025542188) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 9150620998433449492552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 85771235786780) (lf 675614715594063880) (lf 1204243)) (node (lf 130304007577741) (lf 9150395792063801491480) (lf 1071964470836248644) (lf 130304007577741)) (node (lf 48933972254741) (lf 1053941277307781172) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1053962168028708954) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573011789929414664) (lf 109963377696840) (lf 8191327221019652587528) (lf 10330573011789929414664)) (node (lf 169328347856932) (lf 9150638986443679940632) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 1053967669344944228) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 1103463281961631756) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413179532) (lf 1116998268757737479) (lf 6493947549655459119124) (lf 846764701413179532)) (node (lf 35738356162593) (lf 9150638988642703196188) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 1117024657037197370) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 1130511268944838682) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 1130525562596212762) (lf 548869)) (node (lf 2080595991) (lf 109960223162440) (lf 8781343814799604269076) (lf 2080595991)) (node (lf 175926222913568) (lf 810742499382820908) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 8486403099391829803072) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3219847) (lf 1130511271360757822) (lf 106507)) (node (lf 125906229436549) (lf 1080987065200279648) (lf 882790194058133530) (lf 125906229436549)) (node (lf 15772278987) (lf 100067638411316) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324327) (lf 9150666034429723279432) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 1026906486007955484) (lf 5903651732698609958920) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 963870386016665624) (lf 8191327257303536304202) (lf 8707655931444491223180)) (node (lf 52232775720983) (lf 109963377180730) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 8634103170363527299168) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507029) (lf 117659959091286) (lf 5903624713299868942348) (lf 119307280507029)) (node (lf 12148170901) (lf 819749700650762268) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 1080990366620844134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 1103472078054785036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3293515) (lf 1130534359092019232) (lf 1597575)) (node (lf 53330676293649) (lf 119855827861588) (lf 855765297758978068) (lf 53330676293649)) (node (lf 15235326147) (lf 981879282807029804) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018598) (lf 8855419045659984740416) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 11611021453) (lf 810731504870522904) (lf 134705073340486) (lf 11611021453)) (node (lf 1450151) (lf 1053968765970890854) (lf 8191327234213792120864) (lf 1450151)) (node (lf 1695823) (lf 8486367063997741006900) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 1117015860944044116) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46732801187861) (lf 94561892663303) (lf 7969714090555602108424) (lf 46732801187861)) (node (lf 11879702695) (lf 8486367048604578218008) (lf 11879702695) (lf 11879702695)) (node (lf 1108004270019068054) (lf 1026926280371372096) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007229) (lf 1035953267077333092) (lf 2007229) (lf 2007229))) (node (node (lf 7969714099905612644488) (lf 136351656763512) (lf 675616914617319436) (lf 7969714099905612644488)) (node (lf 1499317) (lf 963870386285101084) (lf 1499317) (lf 1499317)) (node (lf 105785658228184424664121374) (lf 1116998268757737530) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 1130488178797658132) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1130500274633703462) (lf 4630683653)) (node (lf 2617548835) (lf 136348770959444) (lf 6493974572352735019030) (lf 2617548835)) (node (lf 56630687899719) (lf 981879282807242796) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1080969472141819968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 1008889888743620632) (lf 6124949611188743929864) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 1117024658312331376) (lf 1071947978161831974) (lf 90068884532267570048622602)) (node (lf 15101190345) (lf 1080962874132299828) (lf 15101190345) (lf 15101190345)) (node (lf 679987) (lf 136347898544212) (lf 679987) (lf 679987))) (node (node (lf 47830433718291) (lf 94567329153068) (lf 7010528434717234380808) (lf 47830433718291)) (node (lf 11215908654132681342992) (lf 1080947480969510936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 117659958689876) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 1117024657439916144) (lf 3187075) (lf 3187075))) (node (node (lf 981870491076804746) (lf 125353654517818) (lf 6272640659568023879692) (lf 981870491076804746)) (node (lf 34638576115755) (lf 8043645193033766928412) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248821471) (lf 136347495596090) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 1103500665894404116) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3408241) (lf 1130514568553513002) (lf 319495)) (node (lf 55528894341157) (lf 1035947767908483083) (lf 972859988790263830) (lf 55528894341157)) (node (lf 4899512329) (lf 1008900882987483180) (lf 4899512329) (lf 4899512329)) (node (lf 16175177963) (lf 8486511190180933402696) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 7453151213295266594824) (lf 3288473609)) (node (lf 1351106279510458380) (lf 7895981166252251250712) (lf 972874282441424944) (lf 1351106279510458380)) (node (lf 5839151171) (lf 8486529193584326639668) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 1080981566769725526) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 1080962874132037643) (lf 882780298453483528) (lf 18143619768341)) (node (lf 1466419) (lf 8855446045267516456984) (lf 1466419) (lf 1466419)) (node (lf 1008925627905540248) (lf 1053962171786805338) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 1103486371437723656) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 963875882433953856) (lf 6272568606372032331796) (lf 86322065875085)) (node (lf 69823350956079) (lf 9150548916650155622428) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 1053967664244621370) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1103492969447112726) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 1103473178908606496) (lf 286739)) (node (lf 6375596055) (lf 981894679258415176) (lf 720657308937617428) (lf 6375596055)) (node (lf 12953559217) (lf 100067101540396) (lf 12953559217) (lf 12953559217)) (node (lf 7449927779) (lf 981890277923520576) (lf 7449927779) (lf 7449927779))) (node (node (lf 1155211) (lf 3408255) (lf 1130522266477199422) (lf 1155211)) (node (lf 10847144907794593103878) (lf 123154631475296) (lf 6494001599448057430048) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 1026920782679015476) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 1008923970718318676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1035913683047514123) (lf 7010456377123196321800) (lf 12013723795)) (node (lf 1433647) (lf 1053942378564239384) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 123157516910650) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130777) (lf 8634112177562782056544) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268893321) (lf 123157517230176) (lf 6493920523659648335884) (lf 10268893321)) (node (lf 9002857884217955877012) (lf 8486276978811053899804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794709) (lf 1117021362663129194) (lf 794709) (lf 794709)) (node (lf 3211543) (lf 1130496974353940492) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1103478676735262756) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 123154631229524) (lf 909808493555925012) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 1116987273641410604) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040457) (lf 8855446067257749012544) (lf 6913040457) (lf 6913040457))) (node (node (lf 11611119757) (lf 83571943882776) (lf 1130522267282505802) (lf 11611119757)) (node (lf 11879620745) (lf 1117019160485757030) (lf 7010555471708161441828) (lf 11879620745)) (node (lf 6375989319) (lf 7896107282434980642868) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 1080989262411497556) (lf 7584210993) (lf 7584210993))) (node (node (lf 86321931657363) (lf 981879282806915079) (lf 738665110377365512) (lf 86321931657363)) (node (lf 12819226795) (lf 7896107267041817853976) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 1116998272918945856) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826438225983) (lf 9150666049822886068324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437539397651) (lf 12214952062) (lf 7010456379322219577356) (lf 32437539397651)) (node (lf 16711688375) (lf 1080963976596946972) (lf 16711688375) (lf 16711688375)) (node (lf 122610245099727) (lf 981894675969933370) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244321) (lf 1130493676355878932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3457381) (lf 137999849930790) (lf 11074084997)) (node (lf 6644097059) (lf 1008923973335646294) (lf 6272631657866327261206) (lf 6644097059)) (node (lf 98531217821732469624815622) (lf 8043744281021662281772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630361895557480490) (lf 1026930672914825288) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 1053925884748972056) (lf 630578719320277000) (lf 1695889)) (node (lf 129204227498147) (lf 136348771008632) (lf 7969786166841337839658) (lf 129204227498147)) (node (lf 1646737) (lf 8855401024664405458996) (lf 1646737) (lf 1646737)) (node (lf 2007267) (lf 8412724221582542372950) (lf 2007267) (lf 2007267))) (node (node (lf 10256777031044749778950) (lf 98959939239947) (lf 8191120055436793167880) (lf 10256777031044749778950)) (node (lf 132503030849709) (lf 8265105198911463276568) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 126456051843156) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1130484879457419272) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 128649974464523) (lf 7010555458514021908492) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 900805693018800156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272225) (lf 1008926169741606970) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 1103469879702585366) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1103512761998884906) (lf 1368199)) (node (lf 11611185315) (lf 1117012562409111563) (lf 8781623039076013375510) (lf 11611185315)) (node (lf 13490495625) (lf 8855473077860397006892) (lf 13490495625) (lf 13490495625)) (node (lf 16175177957) (lf 8486529204579442917448) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 85765799510027) (lf 5903633718300100444168) (lf 11879456909)) (node (lf 103915728511147) (lf 9150359763266782461976) (lf 972881979022819390) (lf 103915728511147)) (node (lf 14430134419) (lf 1026919679543509044) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 9150612001129799385178) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233367) (lf 1116991672963498036) (lf 8781532959386884407304) (lf 48930482233367)) (node (lf 11289668610479358230546) (lf 8855464059666025971736) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1117015867454455960) (lf 1026943872557416544) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 134699301781512) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 1026926277485690944) (lf 7969669061156398088212) (lf 103914654638229)) (node (lf 106115691372719) (lf 8486511165991677591580) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 1053968763756265530) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 1130534358420930582) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1130507970812559392) (lf 1106053)) (node (lf 35736342749209) (lf 1035937874786959432) (lf 6272631656766815633428) (lf 35736342749209)) (node (lf 17248559265) (lf 1026920782142144556) (lf 17248559265) (lf 17248559265)) (node (lf 6912794663) (lf 1080969471202066496) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 83571943604235) (lf 138001863196740) (lf 1155085)) (node (lf 15503515811) (lf 1080989262411497483) (lf 8191102054232423186464) (lf 15503515811)) (node (lf 1941707) (lf 1116992775226589236) (lf 1941707) (lf 1941707)) (node (lf 132507192090799) (lf 1117010363385823316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 1080949679992307723) (lf 8191047997842755108872) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 1008889885857628184) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 131953610063930) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 8855491120846208843872) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 126456052113510) (lf 7453151215494289850380) (lf 10805780629)) (node (lf 12819292311) (lf 8486313007608072929308) (lf 12819292311) (lf 12819292311)) (node (lf 53332690034775) (lf 136351656689784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 1130511268005314572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3490135) (lf 137999715713060) (lf 872488965)) (node (lf 123708011454621) (lf 126450682986507) (lf 7969903248337021779988) (lf 123708011454621)) (node (lf 15369543875) (lf 8412580083304722071596) (lf 15369543875) (lf 15369543875)) (node (lf 8121098341) (lf 9150611986836148224064) (lf 8121098341) (lf 8121098341))) (node (node (lf 253969) (lf 900803497418096664) (lf 1103512765085892696) (lf 253969)) (node (lf 1400875) (lf 126452293746699) (lf 999889283538534436) (lf 1400875)) (node (lf 1827023) (lf 8633977045384704884788) (lf 1827023) (lf 1827023)) (node (lf 16175194289) (lf 1080990361923141716) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339626117) (lf 1035922479140667403) (lf 6272640657369000624136) (lf 99516339626117)) (node (lf 16040583343) (lf 8633977029991542095896) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 981894682144096328) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884026638398) (lf 9150639029324633423974) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50031738707987) (lf 9060384826) (lf 6125039685380314759180) (lf 50031738707987)) (node (lf 1581237) (lf 900805692213379100) (lf 1581237) (lf 1581237)) (node (lf 123160269340878) (lf 1080973869248479290) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227941) (lf 1103478675661520916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 1130525563401519142) (lf 13221601413)) (node (lf 11476983971) (lf 1035945568885194763) (lf 7969741119849947774998) (lf 11476983971)) (node (lf 48933166964805) (lf 8265123224305089069100) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 1117002666804412488) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 1080947482781679640) (lf 8781280757807751200776) (lf 1695879)) (node (lf 1053936882281627786) (lf 8043483061248158040088) (lf 882798990151155754) (lf 1053936882281627786)) (node (lf 16175079625) (lf 9150566944242804670516) (lf 16175079625) (lf 16175079625)) (node (lf 2023651) (lf 8486529212276024311894) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 98965375320116) (lf 792708305905909768) (lf 118209782161559)) (node (lf 11879686289) (lf 9150548914451132366872) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509769) (lf 12214845524) (lf 123709622509769) (lf 123709622509769)) (node (lf 3318163) (lf 1103469878763061256) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 136347495383051) (lf 7969849200743446724620) (lf 18143888187405)) (node (lf 12953559197) (lf 8855337961075482624028) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 1117012562409111610) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1130494776001740822) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 134701986136112) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 1026943867054456839) (lf 7010483408616565243930) (lf 12148121765)) (node (lf 1663051) (lf 9150638997438796218412) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1026930674659786824) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 900805696709787676) (lf 6493929528659879837704) (lf 11879587985)) (node (lf 103915460059277) (lf 8264952076524132401176) (lf 909834881834991684) (lf 103915460059277)) (node (lf 5704933397) (lf 1035926878798266420) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 1035947769519194202) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 12214288395) (lf 1071931485487415304) (lf 48929945329673)) (node (lf 12282388627) (lf 9150620972045170425880) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 1117015865104990304) (lf 6107521051) (lf 6107521051)) (node (lf 3260685) (lf 1130522262853320712) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413228692) (lf 1053947875249963072) (lf 6051225691885624573972) (lf 846764701413228692)) (node (lf 105565935550638) (lf 8634112140179386712092) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1080992560946430010) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1130496975293464602) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1130514567882424352) (lf 1597573)) (node (lf 53328528777233) (lf 1117002668079775816) (lf 7010528441314304147476) (lf 53328528777233)) (node (lf 5033730115) (lf 100067101884460) (lf 5033730115) (lf 5033730115)) (node (lf 135255904018658) (lf 9150548936441364922432) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 9887652990688889487364) (lf 126452897726475) (lf 1130534361507938372) (lf 9887652990688889487364)) (node (lf 8486322024707295297670) (lf 1117018061242564708) (lf 8191237162221244547104) (lf 8486322024707295297670)) (node (lf 1613965) (lf 1035926877187293236) (lf 1613965) (lf 1613965)) (node (lf 131407411994799) (lf 119855223881812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 1116978478823964700) (lf 7010483398720960593928) (lf 46731190542357)) (node (lf 4228243495) (lf 864774696976515096) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 105565330767936) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105589) (lf 1117015861346893920) (lf 2105589) (lf 2105589))) (node (node (lf 10805780617) (lf 128655075401834) (lf 5682272791614206427148) (lf 10805780617)) (node (lf 105015642742935) (lf 100066027585564) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 1008911876090232890) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 1130525561656688652) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1130525563267301412) (lf 1409392645)) (node (lf 1008911880453062808) (lf 131948912214027) (lf 693636810684973078) (lf 1008911880453062808)) (node (lf 15369543813) (lf 8043681230626878980140) (lf 15369543813) (lf 15369543813)) (node (lf 1621361844068073572) (lf 8855491103254022799424) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 253959) (lf 83572212531224) (lf 5534653800828964536328) (lf 253959)) (node (lf 58827831894059) (lf 128651317035019) (lf 8191210143922015158310) (lf 58827831894059)) (node (lf 16040845519) (lf 981883680853753908) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 1117021358502264916) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 1116987274648551468) (lf 7453232278088559411208) (lf 810731505810817156)) (node (lf 35737416605713) (lf 1008889885857841176) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106505241) (lf 1053952276182155336) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952513) (lf 1117019159881777254) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957989897410068490) (lf 119852807700491) (lf 7453205258689818394636) (lf 85232590957989897410068490)) (node (lf 1581209) (lf 1080949679992553500) (lf 1581209) (lf 1581209)) (node (lf 53332690018337) (lf 125351037141050) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 1103489670777962516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 1130500274902138922) (lf 7231862348606289805445)) (node (lf 15235113123) (lf 117656804900950) (lf 7969849206241004863510) (lf 15235113123)) (node (lf 48933166964745) (lf 9150566939844758159404) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498218) (lf 9150548940839411433544) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1140957193) (lf 83571944439832) (lf 6124985639985762959368) (lf 1140957193)) (node (lf 26941055131661) (lf 9150287705672744402968) (lf 855780690921766960) (lf 26941055131661)) (node (lf 1728595) (lf 8634085131775761973300) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 8855473100950141190230) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 1026919680415924276) (lf 855758700689211400) (lf 7896026202252887867526)) (node (lf 132503030833297) (lf 9150566928849641881624) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930377) (lf 117659959017558) (lf 136904298930377) (lf 136904298930377)) (node (lf 3482023) (lf 1130494775062216712) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 900825487919087680) (lf 1071933684510670860) (lf 10477894764999764770828)) (node (lf 864795044384964764) (lf 1008892084881096732) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913024067) (lf 1053965465221333050) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 1130507970141470742) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 1130522265537675312) (lf 13490069641)) (node (lf 15369412773) (lf 1035951068658057312) (lf 738675005982015514) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 1116987274044571692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574827) (lf 1035937873914544200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 7453160220494521352200) (lf 1543675923)) (node (lf 103915460010125) (lf 100065759150104) (lf 972888576092618822) (lf 103915460010125)) (node (lf 5704818709) (lf 9150666023434607001652) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 9150666044325327929434) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454856) (lf 109963377729608) (lf 8781623031379431981064) (lf 10330573015638421454856)) (node (lf 169328347856916) (lf 1053925884144992280) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331868874) (lf 1080989267109216356) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 1130484879725854732) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 7010456383720266088468) (lf 2214846491)) (node (lf 175926223028272) (lf 9150666010240467468316) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 131949851967546) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 134700509741082) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c405f82dd20860b7c7d08055011e0c444a38717204e4e241588f7b088a072c0588c3f038a0e5c1ca90091fde416c081824b18951116188808b07f20fd41cb839507f63fbc82d816d049611124a3c0bf273641c404580cd01a20c3c199832920b6421412582dd05be410c7d080550162072c4a383f307f6102c813931727170ac47bd5317888a05940b9816d1f963fbc988c10502b51116074938900ce08a43d587af0e8e1d3c3bd87b90ed2031c147807b088a42b24a3c0cd01a24e6c83880bf0652421416e904305be3e8402a80b10666416c125830f072e3fbc1588f7b18ba409c0f181ed128d3176033828d0f721d1c3b280e72712312c0b6800300e5312e033816d0292301e1468ae98f26218c3df4947a012040c10380671f960ac47bd81690072039c4a2c14900e624be3c684e5910a1d9215fc8870f1102fe15f83f3072e1c5c2728c61057e0fcc05f939b20e20f847f793af07660ec437d8c5f15d21ccc98892f4857f4ecc1fd939b20e21c5c2728c270e2a317415f8931125e02fc0458c0689cb02fc9cd907101161c549ce8945128e30c463c82bf09ca0fec9d98c07819a03641949085271621a6205902689cb0fcc1cb939b20e24e741f9871518f230c405f886918963fbc9d783b3074e0ec42728c7f180e2bc437b92f506d24c5c43b888d10d94e6e38a809327354e769cf83fb273a02fc38b808b276a42ec9db80cd01a2036418783330652416c842806727514ed6045939f07f64e7405f93b5276f0e5c1fc53b5a6fa0344187833306524e5c82d90852012019c9c9857901c64ec4859539fa73e4e729d8c4991f414e7605f87171fde4e7485d93b107ea036419785b920e2140c9d7d3af270703f40819382a7634e7485d8fef00ca02fc38b83fb2766033406880d9061e0ca4197908520e2022c9d4d38b2652409a9cecfef00ca02fc38b937d0b3a4ea40468579201202440e4939d01fa41c49d783fb27624ece1d583f8a763024438b81c5017e033406c830f065242149c59393204e038c0f18fa0a75f01941fa830f0666054482d93ad8f2a092c14693ab8eae1f029d4c7170e2a42cc04a857520124e9e0e48031274b12d424953a3911e21664448858a7431f0406387570f054e7e1cb83f2a72f1c5c9cb539d8e2a4e6e19782d4817f4e2481380bf2012081c7f79399872e4e5620583f2817f4e2481380bd016e1c5c04881c503c2072c0f18fcb1f4200fc04d87730e961f649c49027018202dc05f83f507f610341a39084a7131c5c0ff820120123fbc04893968357092c14640bf818202fc38b80d101b20ccc194832f2732416c84290712176092c2dc85b50a0606ac1f9828d0f7e1d4c3c993892012072407e810d020e3fbc7e58201029a409c0b585c521714e261038b8d872e3fba0d5c0c1017a02dc38b83fb27360d1c80487d703fe1d1c81387c5046e0b0c0da81ab171921a638b886907e60fec61f938901a20364187833306520cbc82d908520e2019c125808b272a02dc1a387d70e8e1f141619399217616d49cd9009036a07fc0d59027046e2e329cdc717038a072411b810d204e08047f753998e2e083c1058fef20124e5e08681c8a72b0fec38d87170dba1b349c59027265242ec9be939301c63e8424f8602a7270d1c9c8c0c7271f1f5c9c6c8850ef54e2e38b80e9068e1f5c3ee87470ea61dec3d880c726fa42ec2da85bb045a072c9c381c520114e2643483f8a70f072c0e681cf1f963e849c2c05301614df625790ac987f03341fc4869876630fa3afc75f10d130fe9be871b0e2e1b7436686050c064e1c9c2846d187e162c61e53858c6a18f438d871927123dec15793850d7a31ba9c4c46121594e1e36e86cd0e361814301843918864e14638871b0e3218cc63d86bd055e42b42308f7aa70b1b7436a829d0c414e0e9c09008a6fb0e5c9be53818e2e4dfe04881c8a6fb0e5482d90b90dbe1b7436a8fef0c42149c9be850921594df6628937b8c2e42b2625c71718b2162c6255379866e0fd2438c6bd09721aaa12dc8710fdd096612c825b0dd11d8e3b1888aa6ef1bcc39a537586d24dce386837f10f24dc644487e48ebb21ec3ae880507fd1d8e3b188770e194dbe1ed872aa6db1bf42238510a6d71bac39c8712a6d31bcc3865367844a10023f3c7e708021d744025365911621c644687e28f3721c436447618ec21e6a9b1c6eb0e2520ce4468832a6c321f43f3535f8dba1b3c98e535d865e0b429adc3450446101a9acc32d05a50bce12882f305a14d5e1a493558f724d4e44287d6a6a30f54395534f819e08f20cac06b01e60654041534d902a4d2e431879284ab034c06b803484a7094c12a86e8a6930e3409c534780d603e40d0934588e6020a9a1c0f3031208ea9a0c4bf01b54cfe08584f4a3e348e48f8850924654cf6079806b034211c4041533b8ae24ca499653398196090299bc5c9266b12dc26e53338e2a37ea294c5290db2148a998c5d30e554cbe2e3872aa65b3dcc2bc8f78a6571bbc13f860aa6531724993c4b70b694c9603580f508de020a991c5530e194c861ee872aa63f1b7c368931d87ae1caa98dc33105a94c6612b82d0909b222442653178bb61b2298ac4c709b2036a989c733262321dc987c88d11154bd637b85410e194bc638686c106f94afe97a92f10c324afa986c257065a0a7a985c34105c9) (ReplayFast.packedGroup 6 0x37c415d8348a817019c034904e9e4303ac0478b8d0daa1b7431480bf016603a4790940b0e361c6438b871526521af424c901f0d5e191c79a540b80da1c5c25b932901b60cbc8095409851e4e5e12282d89e43020403686df0daa11cc290839702c102d607480b50ea74e6481240b581d202d418b875318a24e648084c5184960a3a3a9c0e9017602d43e08757102e1d4c9cc901c8ea711542268451083a14142378473213502ce5c680bf208e31449cb80b30ea6500c790905ea7f310842264f2184964fcc7fc93f90f761f043a587571e42205c8409407896e4fec0338717093241eca02c5b90a0641e4a00c6190842114a9fcc32100ce4eea790d3fb104212649fc4753a72e037405b8c51017e2e34823832100ce3f6ca01905f04963c847b280e5202a4f447fc828d02061efc3a98793029205940b48fb908164ff60f6823a9e432e3405f8c512806411c82f871b0dba1b5436682b10c4240c430286151e414fde15d8df09e431c5424f849920ea41ec2fd86471e414efe210850d08a54e5e628808f171a411c05f94012806417c9cb93bf27f94e5e125832100ce4eec9f98ff927f60c8403387170f7a1d3c3bf80c7272e082c9fb5403865e4f22a00c7150112022c7fc905f27020cbc9ffc02f05b14ff69fd832100ce031c3bf874f0f7a019c38a828d0356091482f832f05b14efe0479397277e4e0e9e8901498a302fc9fd8b8d208e0c840338717277a3e4c9cd808720be31441f9938327fa031c1fc80d101b24e5c80a93ff1fb64efc1078c4b210208dc2da53ff8e2e4fcc7fc820b265242029cbc1ff04023fe49cb8fdaa7fb092c19080670efe1d3c3de93bb8c2a0a3a9c1cc5107e63e4c070840b202931465c680bf0dba1b543109047277a4e6c82f824b0642019c14687bf0ea61e4c3de874f0efe1eec3a588211f26021c9fd87170dbe1b549dd80c701ba038406f90151eca4ca49c190811fb60ec41d582b1048640c42e782e10c2a41fc292850718a14fee2589078a7074fcc7fc806d277a4e6c82f8f93010e1c5c36f86d5265203e484084b3018e037c7b2818927f64ff41f780db003200a49a39382a7fb062407c871726524fcc036871d0dbe1b549a1824303f6173c0829382a7f712cc25a93f9a0f641e432384210af2120a9ddc71727764fcc7fc820b03fe4fde84093f5a65240529f9c091272d4eee82380671fb64efc1d883ab0402083c9c08c4b07ea405484080fd020e4eec0668fb90a06090c0a685c502d641fa63ec71518de31d43438c7ca7e3031c3bd87470fae1abc1a453ef81fa040c9c08ff6a7db01cc0018148a7d7026c9f4c34727cf1dcc9f2c8870fb14f8e04a93e1896a036a9ebd3d7018d4f7e43a87909c8f1c547238e3f0d0e38ea9eec71b0e321af29edc79127b321d43bf53d78f024d2c0a447df8eae1f7a9eac20704163fb29e7c00708994f36044808b1fed4efe7fc82071fb54ebe7fb82071fb14e1604781ed27094e36442878ca717019401d80e502da4e2603980c7271a1d923d2c6af06950d6e43187a4835f1c549c440bf8e3a1c6c38a80bf277e023c0d7835b06664f1c182938984ae0b621adc1af2086416c1238067017e0b6c38e871b06b602dc0609389204e4ea48428305065e0fd41fd93cc86b702fc1ad908506520d541fa435b835e410c82d8247277e023c05f871d0e361c5419d8305065e0b640179381201202241ad931701d230fc81353838a4205721adc32f0e2a4efc04782d9004a0d6c25380daa62f0c4c03380c70efe31763a787bd051906be0d78b8d866621a61ca83f8835f21a40e58c4b20124efc05f82f520e20d6c38b81af204e30fc205939901b208ec7f781a3040e4ebc85c85030a0e4f3a0d7d3bf017e0be484282b11ef6039c17a907120b6092c03388690396312c804831101160b6c62e83f307f60d1c3eb8747093e12643a287c5213e42cc161803d083e06bc00a44e589ca1ee2434c86902ca4efc98b902727a240249c582b11ef6018c05f82f9210a0bd48388311171a1d1c3c687b90356416c1cf8fef27064f4e1038148971b21a40b293bf017e0be484282b11ef6039c0319317204e1d940398039032e3f2a434d38b277e02fc17c908505623dec0738063262e409c17a907106220d6c43483f504760ccc0f6905b1f9606ac01c87b90e8e1d940398169171921a698b8868a7a3078c625538ba62e4e548135317a62e4e2a9e7c5b921754c5e9df80bf05ea41c49e4833320b6092c06a82f9210a0c440458c5d07e60fec98b4c5da77e02fc17c908505ea41c4125831118ba2e329e6c34726aa0a329e5c8850f714f261fc83ab07e94f1e19493c588120fd29e1c8870f414efe05f93bd06520fd405f8409277b1c7438d871506120c34049832f277d0d6e05f871d0e361c5406480cd07ea0d6c9de830927830c349dfc25105b14ef605380bea7771c5c2dc85b301b208dc1fa53b9910a203a9dac7a12767221c3be53a9865210341fa539f8f4a218c412539d8f5608aa9c3c0c7271a1eaa625c717128f02440e24445a70e073c0478fa0817f4e6c83880bf0042008c03580cb01aa4e047bd83f5187e40242049027270e111484240bfa73641c44a38c3f204e02fc842840907e60e5c1ca8fef20b601941258319055a0acc14690431ef61ee401d80e502da1d1c3b28072987f102c1fa40bfa736)) (q (ReplayFast.packedGroup 6 0x3a480f53ef85b60b749cd9066a77b03e42e78242a75f039c07184991e953cd60598b8d017e1c6c38c86dd0daa1af4310942d0e2a1abc82786131e691d6e07480e71eb11d2e05f874b0c8e1d6c0598b8d28592e3e1df83b107e51d2ea19875b00ce02fc256808d01660c5c5c7939b277a1d2c8098201018e1dfc3a787bd262e3d84158902d0c2a091c147531780ce0804063877f0e9e1ef43bd87470eca05b4039800527751d2e05f80b3016a0234256875b28662e3c9de931727364fbc0338317171a1c6c38c86dd0daa30fc20580cd01b20fcc1d8823b03961d2c9e881e11f1e3ed4171902d05621af43108f610d5e18540b48b748e97023438b93af1fee031c3be877f0e961d3c3d08791037605442bc85030b7241b29ded39b01ba03a407380e320263d847c7840b00d6067c02580830996090a98bd39b277a08049d7931720254ef6033831727e14c5e9cd9381020e3ed462581cb00ce0c5c38a93d11f1e00fc04d87710ee61d1c3a587b90fb20a4c1a4867d0d0631e25c7d4330eb6019c05f84ad011a02d405983170e3a1c6c16d93bd171e0c141588f610d5e039c9c88201275e4f448094b8fa77a023ca19875b017e12b404680b3171a1c6c38c87150dba1b5419782d9187e00bc1229381286a4c5c0748ff10d7a18843578615171d50d610082071fe150ce3ad80bf095a023405a80b3171a1c54a198fd901260cbc16c8c3f005e09147e8938101d23f340ff9316a867191ca1654318f8e50be9f28348a85b1c6c38c87150dba1b5435e86210d5e185479a4b7b85ba3e220cac04d03291f9601c80728eb702fc5c680b3016a50b4822864707c22dec808840b07e60ecc1d3871b0e321c5436e86d50d9a1af431086af1e6a37dc7a08cf91c8e18b41b484011e52200c302875b04c61f941be4b7b817e2e3405980b5285a41143238fd700ca12b404683170e361c6438a80e90402031c3bd87470fae1af4357939106960b741fd902907e60ac41d88f5f02da2deaa16cfd700ca12b404683170e2a024c19782d505b20b6c01793811fea081c61f9011285303a49f8541ba0a2186485040b5816a506ca1453e7a7ce027aa15c8870ee54e469c88348a8532e3405f8613209d508607184991f15506e05f86150169506624c8f9aa81b18547fa484ba61e212a9fbc61920c94f66078939980aa02c29abc08b00ce092c6289311858a1eec636c8870f8d318e9ec87bc87df019c62840b5817e02cc5c6871b0e321b7436a862907de02d435786bd042b1c549fb8f34816b08541f7808b171a502c9f980bf01660c5c05a8ff5049631443dd874b0f8e0b143238499200530ae33f8ef6971f02bca0640b587de085405a8b8d28161b5436e862927e602fc059831701e212649ee8b8f0d5e50340c482c0971f1c5c38a86470aee3bc2160d0511ee631440739356842b0fbc0458b8d28161b5436e862927e602fc05983170e3a1c5c38a93bd273207e4a0c941b05be038c62d8c2b18da2e3c16081b326223fd47f88c63042a4c5aa0dc08b1f163e0c7c28c5101d207fc9d054198e2e129c25984b11f3642a416f85b526231344639c71518da31cc33f8c7c87df2e34a0586d50dba18a49f980bf01660c5c38b9421282a41147fb90651ec212c4073941b1f1e00dc790845f08b641ac831849520ce4c4407c932907de5064836857914d14c467c78ff7279a509c80943efa7e601b438e818d0b9e090c11e83ef262207eaa13c1ff039e5096063809d28471dec4428770a8375084a0a8f6120ca506c22d849f20c55086a0a80b5171a1b5436e862927e602fc059871b0e323fdc07a81890d5e1af4a06541f811e012c058541d8e2a37d433f8deea81b1c5c7798df103662fe20c4c06d0e3a4fe40418189030607da9fcc71d0eaf012c02681fa816b2e34a0586d50dba18a405f80b3062e11543ab93bd273602d47c7904520ca038c2588f211ec2020438d87190daa1b3423986bd0e2641ac3578eb716ea153479d4f21806e40f403b828f0eca004c3a3880f089902d63ab93bd08aa2e3436a86dd0c5202fc05983170e2a02d479084cd27f20b7c6368c730cfe31ba9fcd40b1f163e6c7a58c51096240f2790c081281902d638b80e901ce038c7c28f4b265202d23abc455171a1b5436e862927e602cc05f8f21282a4f34a0d8499062e1c5c38a87590eae03a40738f591eaa3dcc99d86471de11d6625684b121411d5ea0587170e2a1d5c82790012142314432387bd1bde3bc43a781b5282d1d5e3ac8c510f8240f43ab8f73102e4fe23acc7170e2a3fd48288647084237bc778844d036a206406387590f0940f63dc87c10e8e1d5c3b288172079506e5c69415281602fc0598317208a41947b084b101ce12648338421089a203c40b87470eae1d943e08077000a0a3aa0cd3f31fee4f3403680db096e0a4c83687bd04161d3ca0bc77f018d505619793b6a79f031c3bd877f0e8e1d3c3b28813207b4f3c03b4f21971a1b5436e8629017e02cc0408f21281a40f2a09c8751025504617a82d4a07b020405980bf0e361c6423784730d7a1abc36a87190d9a1c4c38d86dd0c06023c38a8b751e463adc79d854d20d6426c19782d50bf60bd481e540da8161b5436e8629062e1c6c38c86cd08e61af438986af16ea503475b8f3b0fae15343a390550f723142a07c7c1107e205aa06c7151e6a) (q (ReplayFast.packedGroup 6 0xf946954871a7e61b8436a82a707461c5c38a8d670b1635423c4c7150dba1b34156871b0c0a1e2415386d5187238d41ac8e3f0c56189471c478986aa0f041b08c7518d218dc63b436d8e2a30b41ac87151bee1b3436e86d50e360a9c15686051bce18ac3128dee85734f241b682b90d9a1b7438d87150f120ab47f986051bce099c65083a71a291e269f986e10daa1c5415383a31a290db615c86cd0dc21b7436a871b0e2a4f241b693f30f1234541d183a705463284818860504ce379a3c4c7150f12368c1d58d148f134fcc37086d50e321c6c38a83411bee34541d1829d053221c21b6cff905724f247fd871513a24ccc16d871d0e2e1c643c480cd01b20db47f982dd05c63fdc7c182d70662007480480b10e5e401c2da84d11bee0d046d1823708310db615c93c90e2a274416d82a31e5a3fd47fd8ff9062a1c544e789cd06da3fda3c4c3150e2a0ae44e789d1139a0b6c16a8ff705ba3fcc1518ff506db092c16487c910ea1ef40d5436b8df6166c39a42b9a7920dac1b687ef111a200415c9073055a40cc1ff945a85730dac7fd93f31fbe0b6c654906105720db43f7888d0fc60b7416f8f9503ce3ef407f87891e730da41be4ca981221c546544f2d84a20b5a654c2d7005e4e021b5c36d0fde22343f1836b1e5a0f946544f2d9e5a0f8416d871515823ce49f98ff72646091416b4ca98d9a1b7438d8715289a0eac1d38ca906fa098c3029458a89b1b3436e871b0e2a34aca26837d04c6515a1b5cf2d07c20daa1b6c36d07c23cb41e9836b86d60da499193f31e720f9438a944d0e2a32a41d38d2aa6470b6c38b87151fee024c16b82d50066094412b80d9061e0c9419884931fe63fd47fc900920060b8c033828d011a12b47c187c1107e209c240841f093e3ff2796c2b926463cb41f2945d28a60a8c1568f551fea3fe403180e703560b7c3e08f83107e1db424f8ffd08ce00f403b545d9fe6516e36686dd0e361c5430294591a5635f4133944ca8b30eac1d38ca904ce38d2796c6cd0dba1c6c38a8d9128b23fcc1d38f2ca8b31c5415683ab07623fe472182df06820ff47c18f431fe203b4a2ac4d104853b060928ec09e5b33f413386051e59513e31b8f2ca6474fcc04883c707c21c7438b86e10daa1c6438a8f3907ca513c13182a3055a0e8c695944d07820efc20c8d8f161e0df437981c50fda08dc4058d7311064c8aa27c715289e0e9c1db8d2aa89f4fcc79c86cd0dba1c6c38a944f192634ac1e083bf1b1e2c3c379945528af099c3028d7ca8ab1c541be87ed1016220c386854d1aa1513e36686e10dba1b5438d871507460eac1d9829d1c82181471c862d1c693ce636686e10dba1b5438d87151b220e8c1d982a3053a3d143028f390c5a3cb21b6c3cf07a20db41b482b90f131e249e4944ea8a70acc1588ff905ba3fcaa27c2db1ff63da49f98fdf289e3e54075941f03ce078c7de901702ce4fcc7ef80eb283e078c80b820103ce3ef403281490f1a1e4c44288630f0e1efca2981ab008a41241529032a89f0b8416f9033055e41ca3c4c717289e3fec04893f31fbe515480b81c927a2041c7ca8fbd01be05a43c45455a7e63f7c072816d0f13514403180730eca1d9c44288870f721e240d5904928a63e5417082df20660a84839545381221c5c0f38fbd0256072c0e241e781221c5c0f3545181221c5c01b80391f2a3ef40f3c10703ce071aa27d44b07ea1c54a26c3ab076e324a9e4d3c928970cdc19480b2a70b03b49c2544982da05a47d593d11efd222e446888b26ed511e7fb864720054cb69968f54a88b1c5c994544382060852a20c6dd0daa1c54a1fc6250d5550f625c80daa877502c82290650c2e0a4aa1cc4bf0b6950de257904ea86b03aca0f5433820e4e027d3d4331f4e3dfc0e68f829f4f075c0e78fa6a8673eac7f881d31f093ebe7d781671fa550b619b93c8a8430cec059531786d24c5a9d9d4351f9a07fc7e84b7b818e4ecc3e347e58fca2dec7c754038b86149a9fed41927ef00dc04e53ef8496186414a53af80ce06ac9fb8292a05b031c63181aa9e6b21d43de4c7d9fb23ed47b08c7382d205225c7c0e701c63d2a3f2c2e305be40b23b4c7af0e9f21d43b4474b80ce1f923a3c16d04510b06258904e842b019406393db02a102d638b874681672e3405f87170e2a1b7436a80b3062e02d43a582c120a23f5ca10809500ca18a482784b1280641140458215202230fc06c849300624e047fa82070206031c3bf874f0f2205443a3c5030a1a16e482b4215811612c403283170e361c6410086bd0d5e184c10a93908583019c79a874b016a02fc0598317171a1c6c38c86dd0daa2e3c3a382b10d7a18846398fe91ee61abc30a8b7502da407c61f832f20ce08541604c738562098c03383170e2e0f849d7861518fa31cc13b86af1e7a2aac7798df119e61a249c88369036a4c5e1be825b079d3c8644687ee98fb1854a0193af062e1abc5c780671e7a2aac5ba82150d123d848328fd9262e05a423090131f6a3c8461f840b1f1e03349fe47478e9602cc5c680bf0e3a1c6c38c86dd0daa1af4310874728061abc30a8305205a085463947478dba1b3438d86050e3a1d1ca0183050d5e31f416e82e320ca3e3c30c8f230bf6126c8314747848e019c18b871d0e36506c9f7828f18e61abc3dc83050e8e0cbc3eb8c3f0692) (ReplayFast.packedGroup 6 0x3b32a3dc4991f3d516e8488f950af2516aa3cd06d1f1e15e424c9066a8ef1adc82f5475a03a1d640e79418888b409c849844507920b6c0df800f05851e163c280c6a8e73fb42bc8fe890e34f3438b94731bb206fc0818870a8e737dc1e48fd920da1cbc28685a8a8e3031c3bd88850eca01daa37c169029551b6031816d029551ae0d79447201151a67ce8fa10af2519e3238482a6230c6c9885465807a116c03b54638926419a5dbc1cf176d518618d83c90022004c0df847d0591517e23093cf80c64f3a721c58d03711a162bb8dd48d031c5434086851c8527460b689d08eb31d6485684a9216551763bd80c6a8b712648454c2187fa0f246105459a6460c548305457818e4e443bd88850fae3f7c83082dd2065514e9e68ff704964e82a27c4af20014e3e06383fd271e0d2aa26c4af211151261ac82d4a85f50bc1908323209150be82d831f212550a638b906120ce1cbc2bc8ef6a7434e841475423896240729f8c67b016521be444886f0d914fb638b8d22a72f018c9cb53c987920fb29dac74f0fb54e66031807aa72f00ec039537d82da03941898944a6af18343555353a0e20bb4821533380c64e22991c31b062241ca0f3c03700723e2c0f38fb0a6230c8c8384fdf87fa0d2a7a1c46108993cb6230844a928b018c796883f0f820a34007800512893cb6031876d0f2a4fb2760c4b326f9318e63182929c7f1c5c6b683e51a1938e6081820701160f240dc8c6927be1e8a71ac78305861f2e41f87ca9bef37dc80442ed84a20bb26fbc3c920e1379e192904490331ffc40c4d91811e1c5417882d49b0b508c0634d7d8efa031a6b3c3c9018e4ed40dc4cfda0be0f248394ca1812621ea63cc93b080d0bb638a809305da0b5a63ac74f0ee931a6081814898730f241614c1981160b0a560c7ef018d2afe1f283fe93ef0c9416c487b8e2a21ea4fac88f0fe322243f849d180c603941008229029227369ef87ae838b1c740488717038a4e0408381fd012e4fcca248fa502e63f424cec7cb107e1de217cc08f01de0be49cc493b8f12201243dc257065a0b623aac83f0ea921c67f6872f1fdd20ae9c3822c8fdf218c3c047c58d6e1a9a3c4c87d10f50f8e3c180c686db3fec9f98fde85732224415428b86d20dfa0d7c2b906da4f2414593f3035e3f7c1f1901704020194839893b0e3a1c5c38a81c9038a008c018810703fa1e2483087c50fde424c43884a7095a124c84548718622022ca1447ef897203c406d47c5a0e64184188808b01d224ec38b871501b2124c84587c5066a41249ab824b0c1a0b1435087c70d5a50ba3e2d07320c20c4404580e9212612b49f84789815e32a21f1c93b035e4fcc7ef806520e61c5c38a81c9038a4f440178031020e072c7ca8fbd010e038c01f809b0ee61dc444388850efa1f141f182d901b20c3c19884932126422c25680c72652083c84843e39f2a021c839906106220b14125824920920a8c81942c7a0e61c7438b87190e2a0fec20c81c9038a4f44017810703963e547de808701c600fc04d8773110e1f641a3830f06220b6483041afa7e624ec38e87170dba1b5438c871b0e2a1e240d782c707c610641e081c927a200bc184830d05b20a8c13d83310c421c546c78d7d0c5a36120d7c93b0e3a1b8436a871b07460a640d782a307560c144e8478992761c7437086d50e360fec4e887ef07460a640d787888fdf0fec38a887085174f2438a8ffb0fde0a2c1fd887085170ae49e48ffb0fde0b1c1b68ff9062a1c7438d828b1fee4f344ce83051fea0ac41258f55058a039c3e29353068d0a2e38c871d06da4f247fd87ef07c610641458715066240246c8871713ed0f8e38a83e28fdf0a2c1b68ff927923fec18a82b90e2a0a647fa806707560e9c1d889cd056e0cc480487ef1fe2080c1fe80e913ea4e4c25890008fdf402438b8715157e1fbc4fb8e42957f402438b933313ef1cbc99490068fdf1c541f28cfd16fe0da41e987ef111a1f8c760837e93a31c546168c7907ca30e24e6c0671fee4f34125931103550a2e9e4836d057227341458ff4939b3fec49d8715035e26744e68c2d18f20f941d58c38939b1c7438d8788933b1c7438d8789058d0f8e4e68da2858f1c5460c428b85720db449d93c90e3a1c6414582c707f610641d583e292771c7438d87150126023c184893a87c70db47fc93c91ff60c5415c87170e2a26746c88ca10f7222143eb834701ba036c25c932920121cbc80342c79fea0db47fc93c91ff60c5415c871d0e361c5463a8ff107c630b44e889cf1a2a32843de83b110ea1f241638ff705b2094418680ed015e08ea1f1cc751fe24f24634806d1fea0db47fc8ffb057227341d883e301ba039c071823b04863d547c18189011e4c521f1c067062a1c544fb83e507c62b0465087c1107e1e0c6b38abf018d359e25380f901b532860338715194127de033871513ee0d1c3ed88750f7a32860d5828d272e3fda63ad3c91fea019c1b68ff91ff60c5415c871504060ff407489f51c860d1c9c987db094e21d43de829328821a2c8044c699ff61b8436a8715074621c64e68d148f130a8c182436d85720db420482b906da512c1fa436d86da1c544388ffb18d20d641aa89cd0f120f947a186cd0dba1c6c38a82ad07661814a278f4498d321c47fd836d0e2a31e41f28c39075630624e6c7151b22)))) (q (q (ReplayFast.packedGroup 6 0x4f848569079212e00f4a0c93e729494f86258909f2762519401e8c75013d4f5604a87170e2a12ec24984230b6a0f840d4871d0e32419483184b108b641c424c94632652132c7c781f90656404c20c81cf20be0ff45e2504b8e2e12ec2dc8503012a1c542498423083600cc1f0806327aa21eca4382d9285e0c94063877b0efe221443a87651026519482594a9209d412e031844b08a6116c30c904aa7ab1c5c25d80950e2a124c20d806320ca4f5440988750efe031c1879463262141560db93e10eb250441918209036e022403180c70efe21d440990551942419c8328ca1084212dc9eac0630e2e16e42da85030896117c9ea5055a82206dca4f9055295715dc85054a981261dfc43a87bd0ef622143eb832300c61c5483c94a5294f0b6c16b8245051952961918717068e0ff4a51d3292039415619180890412018c063877f10ea1ef482a905128360a4a82ac08900c6031c3bf887510261c5c21094a304d203642dc85b50a06112c22f87b38b864152134c0930efa221c3a4877b110a1ecc3b2808900c61c5416a82d905b60074017824504a240a401d801500e609a4080816506f604fc7d854a38842024c03180c70efe21d440987170e2a186422985030b72036416c94a1848a4e82a3dc06328f5527e19180890412018c063877f10ea204c833904520ca018c38b84210c32114c28184b70b7150460db93e121661d64838809310f60f84a1782090112018c063877b0efe221443a87651026504485654838a060852a08c7170842504422f90b928ef12dc2e185b4a823024c03187170e2a112c03b8503006e00ec2dc8fa120860364a0853538efe21d43de9071012621ec82d83e1285e018c9a9824705194f86104808900c61c5425f948319420cd43539065293a4f8440988750efe031c18a9476a9071e0ca4a9483293b526ca409064a93712a49cd5495862a0c7c8235483897e082404480630e2a031c3bf887510261ef49f0906529064d5e1989356a8b70cc4a2d548380c61c54827906501260cc4a0453e18e2e12fc2dc85030b6a018c38a939b0842114c225860d08be1aac19893d58b8641aa9cdd48120cd1e0e25f87538dba1b5438a832b287d06de0db8575292a42a43c193e1213a42449cd93d503fe1d4a9cdd0bb27360c74258808900c6092ca3dc619274142769f08089041242729f0c0df28f5427685d831d215212c403180c70ef622143b8909d21021264a3c8f9ea13b42ec85484b1063a018c063877f10ea1ef484e93cf864e424a84ed0bb063a42a403193ef20ad1e0e0db85752176525485484b1012a0224836887b20ae0c8430c93cf0f064244104909ca79f15d4836949501ce4f841929080a13b42749e790a8a13b42a422d849521394ea630c8dee9b230c946c8539b971a415a3c1c08900c61c54049887b065e4e6c82b82d907ea0b6c190824507f60a343e087b9107e22143c187d7018e0d1c0ff908127524092a3cc2df1bf5424e04a87170e2a12d407d948309252fde38a867f0d0650740d98bf6817f02fc849546580c642b4a32909ea7c3025438a80dd01be51e416c802527c137ee01b809e9beb140c0b046918f0620fc43290b3063a3b041e4872f214242cc6fa86ad0c261a426fac7151bf61b7436a8dff0cfa187c6fa549980c606aa0dbc08900c61c5c38a81b70aea525404a84bd290e124c854906d0846427401e845b09323e7c06f9463061e0cac19a908120ae0b7c12582c300ee1d3c3e45463812a12f438b87150926009ca3186a6a92f039c254945ea92b15d42bb90b0a6ab0d2c9aa81aaa91f039c06f8f92a91b039c257861728bd522e38b8715291924ae25c87150d4e1adca2d948b1256036c0379440925741ec38e871b1255516e38a809305b20094a2d492b811e3e7418482df1255522e83d906707c21c7438c871b01f203c480f841929133e74184947385be3082a31c0952921516e38e871b0e2a024c16a82d901b60944a44544d889601d415ec50302ca05720dbc1b3036e0af4a26945b01aa0cdca459090a8b73fb4a2d909107ea0fec4e88c3f2049516e38a83c9291641b4012802105b151360d981b50112018ca319473061e0cac19b833128b64184a26907301be00dc16f8d85013551ce25c87170e2a1a9ca39948d812a124c26a9483804e036aa39d4630af20af40db81b328e6422c1fa83fb13a230fc80f54638af21c5c38a83c929060094010802701aa035c16c9462857b01b415e948b291e4242a45c71d0e361c541e4906d01260cc416a82d904a212e4a4542bd80da520c15e948f21110af603694830af206dc0d981b50112018c38b8715095e523425c949328b6422c06f8037012a124c20d809d0eea1dcc43a88870e9a1df400a82bd018d524e25c86dd0daa1c5419b83f90d560e7c312549189aa036aa46d48d290e4184a47c337276d523683394152115520e2bc83c929064194a4390a0a9171a9c06d86b7291303c4186548781261c5419882d900661c5c25e8492a90b18349d05483879215e40d981b50112018c257948301f212e4a40906728f2025406f803701b602741878d84a90712bc04480630e2a12e4a40901328f2039401b9427061e0c54a3b86a6a90312e436e86d50e2a024c43d8331287d51fe38a86a70d6e41e2a3ed0bb0a1a3fba766c6df0daa14ac38b90611fb241b4838850d0e5e) (ReplayFast.packedGroup 6 0x1d4a0eac1d5096e082404480630ea650bc063877f10ea204c22287b30ef622143d587650e2e16d42dd93290b864074852817904564e5c0e581cf206e0be47cd44458e2e16e428185b500c642b42e19055171907560d687170d221d4c0ea905720b61cbc07d8dd914e629d406d83c91bcd0756104808900c61a443a9942f03aa031a1afd06d01f650420ead42f035a1c5c36e86d50e2a18a49fa81d50c3229947788dd31dee0f24397867f20da0d7c77941d58efa221c3e387a1041206b4044935301f60f2412581bd037e0b0c222810105b63f2c0ea93851f411a4625c942f27ce06b438b86dd0daa18a4348905720b6502639786131ded1a46104808900c6031c3bf88750f7a036406981ad0e2e1c5434886191ba63bdc1e4872f281241b2348c2090112018c063877d110e20843e387a1035a42ec9a984b50d225126a30847ea88b2044a1fc88710415046049832501b54fde07b80daa7eb1c5c36e86d50e2a42a485686290e5e3bdc6ec8efd14e619f41e48f0120ca0d7e192835ea7e3018c063877b110a1d9403b800527410d7e38a809305aa0d7c06d45a98e5e16a29f3c0d901a606b438b86dd0daa1c5485490ad0c521cbc6ec8efd1dee0f2433e906528923c029d9d0451b223e2a5c6c44b08a2106c210941d283642ca5c5c887104211fa0dbcf951b2241820d8c209035a02240088421037e0f249cd41ad836e06c40d680e501ce3cb49e38bf6835b2e2c0d693f1278e06b25c5c1b1035a50b405f41ad835a06c4844439f818e4f6c0a541ad836e1c5ca0885b90a0616d40d8808900c606b45c5839f017e2e34258907327663cb418b845f03fe05e4825c0c70ef61dfc44288750eca204c03a800708950e7e38b81b70b6a16e40d880890daa1c5436f83350d564fdc306944528c6170c1cf8527292641cc991949721152e2e0d69411036206dc0448063171602fc25887b32096204c43a877f018e07fc0598f2d8e2e390a5c5c717036e50442da81b10e2a4f3c79684a91716117ca4f93b3066e522c3534b8ba82206b49e78f2d095206dc38b85b5036206a438e871b28820cdc19890732116418424c93291f2a0c240fc90170996073c16f8b8aa79f1b7436a8715061e50fa796c1b70e2e50442da81b10dba1b5438a8f2d08be4ecc19b943ea767170c8474f2d836e1c5ca0885b90a0602240318f2d018e1dec3bf888510ea1d9440993e708953cb60d881b70e2e07fca2083371c874ca480b41ad8e2e06dca0885b50b7206c404480630daa1b7c0d693cf064e511472180bf0eb24fdc18e839f018e3cb49fa908a873f06a40ff93b3202e0e7c1fc4f2d8842140c031877f10ea204c79653f799421c5c2da85b90daa1b7c83093f58b860fe41cf85269c870c9c38a87c4835b50440d881b70112018c3a980bf09624fd43d9881310ea1dfc06381ff035a511480f90170652424a0d6c1b128221d4c05f84b101124fd403181b70f66204c43a877f018e06b40da81ff101e22143b884771c864fdc5e147b389621c5c2dc85030b6a018c3d9841b08425074a0d949f08a1507638b871527fb025424953f5861e4f14a1747b389621c5c2dc85030b6a018c225845308be18643d953b1a83a37c2825c3170642411a0d8c1b70e2e06c407294a3036e06c407280df2096023c0738bf717860f2406e9411213e1264721509f80de0c9c06d504b8e2e4ca47c24e438e2e1b7436a87150ea618a4994901f204e404432393a897ef1c5c9fa4bc38e2e4ca48098d911f092efe8388d911f4106c60db871d0e2e1c6c82582b70792390c25d85b50362427c5df93cf20f25064a5494ad012e0b7c8568689061230c25dfc717036e12ec2da82b703521c7438d8bbf0ea641e4a0c809705be4ca4184901d03f2073c5c44bbf8e2e06a438e86dd0daa42b43149419012e4ca4268947503f22efc5fb8bc2a13f06c40db8e4320960f24258909f176e308e19a9462976f025438b87150976124c21185b507920adc1f0871d0e321c6c3a984992652170c26884cb061210645db909b1b6e308c1a08d98a137117c22d909a976f1c740d481f920ea3e4c80a845b176d427e04a87170e2a06dc25d8493084616d40d4871d213e12649d8845b2652132c81381f9176d06c638b81b71c8612ec2da85b90a06025438a84930846106c825831b0412022403180c70ef61dfc44288750ee2204ca579097007a06c482793cf20f2506416f809e8363390c04a87170e2a06dc25d8493084616d420d85b90a06412c18d80890412018c063877b110a1dfc43a8813295e425c01e877d110e1d243b8824b002a06c49fe54af80c6112c22f845b0b86426a721d04b036e390ca5290a1036e412c72194a50e2e129c2da83c908f652bc3ac94a9866a52a2a57c4a7295a1d4c3ac54ad87c21c7438b87190e2a41e4994901d083252ae1fe8da2a9531c5426886a6a94b1c5c25385b50b760f24104806309521d64a4f93290b8624ac80f90af065605e483d83fd00f61da41174e439c8652aaa21c2090112510a721d04b063602241048063018e1dfc43a88130efa221c1e481b70e2e15dca0885b90b6a140ca4f8e430895527e22f85c3215d390e3d080890022390aa08c4b7036d4f9e0038076a7c3185c628505588be42e2825c209036e022438b871520aa025425d84930066108c82593d5290e0b6416b832505b6)) (q (ReplayFast.packedGroup 6 0x132c0fc8f952136073c5e84bb7830e12bc25481d5035a0f2471f8bb7294938fe15b871d0e2e1c6c858849906123e7c6fbc2df184d30ae0c384a703aa30ac19a947f28c612a483d4c2b83aa41cc3d98c2b20f1379e71f93ec9857061c0ea84a9095e41ec5db90808f67061c25381d5035a1ecc7608871164612c48524b238e3a1c5c38c80bf217616d499485c30832409c85c83fd02f24fb41d88b228d2312c43484871a7f642123d9c18703aa09a48309065095e526c9ea906c84d3129ca2d41b1a8b6417a0c3c1d5030e02cc5c68187830e07540d6808900c64e6c0d88ca128b2031c3be88870f421f1c134887118564224a2c939b01121c5c38a83c91baa27040df81bd001e04040e582c305b60b7c16e94191bee1eca615c87104d24e6c0448063030e07540d88ca128b2031c3be888710421dec4428771035a30ac05f8c6321161264a3c8f94985721c4134939b0112018c0c381d503623284a2c80c70efe21d4409877d110e20843e387a1035a1c5c38a83c91baa37644e081bf037a0044007810103960b0c16d82df05ba30ac3d990550d0e379c2298df58a0616e23d9cfcb1f42410c02c87b298571c5c0d683c91382376404480cf096e12d46f394690e5e02c47e58059208521c60d88ca110e24192495c72f0d7a1abc7804871925606c4650906104d241c49cd808900c6061c0ea9459018e1e04431883b0efa221c41087a100de06b40d4871d0e2e1c646158e3f27da106499488711bce062c6fa85a898573284044871707363b347ec85b90206520a495c1b119424e6c0448063030e0754a2c80c70efa221c41081ad096a3d0a134d39b0112018c0c381d503623284a2c80c70efa221c3e387a10e2a0cd4134892b09721aac306945f211124ae19a806f035a022438b8715079227040df800f05860b7c25c94630d56036c495860d01e2525c7cd4269866a328438a84b90d561834a2f9064836309a48448269209e09a49cd808900c606c4a1780c70ef622143eb818703aa06b438b87190e361c543e290ad18563bf433e86bd1e0130ae38b87150d0e1a0ca458dd484d34e6c0448063036250bc063877f10ea1ef43be88870f8e1e843bd88850eca061c1348c2b079241249f780be98571b5436e8629035a022438b87151baa37644e081bf037a374c007810103961a1c1618fcb28ca0b6c16f805b1f421ece07880b084d31b540d886dd0c5250bc9cd8187035a022403187170e2a09a48249061017e024c30c8ef127423bdc122867f05ae0b6c9c84269835a06c436a86dd0c524e6c0448063285e031c3bf887510261c5c615905b208a09a43d9940920ad09a606c84b504d210848284c2b83624e6c0448063285e031c3bf88750f7a061c38a9029012630ac35694a7272130ae36a86dd0c5206b438b8715205a18646158ef8a05b06b40448063018e1df444388210ef622143b29465092a316c8595029a75e41c20d8d39b03aa06c49e793232112022403180c70efa221c3e387a1030e06b438b83c9138206fc0de800f03960b0c16d82df05ba40a4031902ca79f4e6c0d884b903aa516c832539b841207fc7968a72836306c40ea9323030e06b404480630e2e031c3be88870f421f1c9cd9049079227040df81bd001e072c16182db05be0b74814cf8b27b240a29cdc77f10ea1ef403193e0836306b40448063097252049e790610412031ca08877d08b6221c83187a1104212540d8847f2735061e0ea81870166061c5c6c33709721c5435583f90dba1b541ca8624830f07540c39078857b188477b418783aa41cc104808900c6061c8428323018e1dfc43a88130efa221c41081ad0e2e2e34650905f057a4d4c22f8de728ee41fa5c6d08528ea12dc3d9418783aa41cc10484b9030e328419a947f20be118415e418783aa41cc104808900c65254063877d110e1e8483c81d520e608240d680892902417c67e82bd037e06f422f845b01fa040408181cb20fe41d47dc8fdb030e2e32a45c3e5069530ae6158ef0a8eb1b5436e86290e2e41cc82390852102519e39786191ded0af6044806303aa4c8c063877f10ea204c3be88870f421dec4428765056e06b438b8cfd137a06fc07e80110006040c2258075057a3f6aa08c08900c6031c3bf88750f7a1dec4428765208a01dc002828c971710845c54ef98e2e1c547808ef90d0e3bca9a9d07320aa4212852c6912151427638b907120c21cbc07d8a7501b5425e25b9065206e422485490558e2e0f243978dd8a06f12e48564f4398b6419a5c5c0c717161df26fbc6472141379e0d68089217641b484e8c63216127364e6822e98c71084a334c5b884211fa5c6c05b027529ce104820b2121075615393c703a91f1663180c685f30c640d541d5835a075407d82f9094e1f1217cc1d501f606b417c9091096e1f1217cc1d501f606b410582f90f8b111484480bf20921c5c36e86d50e2a18643148a6514d23bc46e98ef701b619fc1928ef320c20d3c15d8c5a888b1c5419587c485f30754824808900c612d425c908b211250bc05f84210c32031c3bf887510263d0a0eac1ad03aa129c17c8753088a1a4638b84a70b6a06b40d4871d0eb2126424a93290b86132c0fc909728ea42942328bd0888b1c5c25385b5035a06a42588759212612542e184cb064a426c6fb8dae85f3129c17c8ec1217612c49fa42f9894e) (q (ReplayFast.packedGroup 6 0x3f0a0d8c71d1ba501ee25c871d0e2e01ec0488c4b0392008c08381b1066a036c6e9c0f901e207f20d8c4b900f64fcc5e180ef101e1c5c04881c9020e5254a208331036236468288fe91f8a2fde0b489449787061c38b86d50dbe083410181ad1fa216e42da85c50a4d203e07280e72706523a0d8c4a9011a525438b80910392041c07e93f300c6031c3bd877f110a21d43b287910f7a06c4a4c80b59fae3ec405a946e83631c5c04881c9020e4fcc7da8fd90362411203dc4b901de061c38b87151ff2400c18a808d00f60cd4355860d292e124e10181ad26523fc203dc421095203bc0c38ff901ce1c5c24985b500f6170c802407b8e2e16e4281818700c6117c225880f110a1d94994807b02f23fc2249c1871fea023418a81ad291a401a176d32328b2417a0d8c1690e9503be0c381af0e2e1c5422280ef1ff602fc04881c9006206c43238295a74a422a0d8c0ef03620c9483040ef888a2fdc14a8ca1064e03bc6e9429597ee061c38b871505da0a5404a8493200200c40e4429585da1114a178bf7030e06bc03187170dc21b54766809127e6072407783a301fa041c19282950b72140c1a78bc30c8e41447f48fc5049605a40a6879310c61efc9dd4bc3a7e6419c7ec820d18550d3e0318fef20e2416c10693ad18f90a5619287170122072408380fd27e6061c0d78063035a2f0c6159065215241447f48fc504961cbc0b48d1b02920aec3c98c1f10c60d3c3df8d950cfa0a52615c7170122072408380fd27e6061c0d78063011a12b43238fb51fb205a40a4879310c61e0406380e501be404c9e88f8e9787061c0d687170122072408380fd27e6018c83890bb18fa022c760879310c61e0461580c685db1114a178bf7030e018c38b8715178616e428182ed012a124c019803108364e048048ff5281a12c42298817107e1f044fb818700c631447fb42ed97ee1c5c5e185b90a0616d4222942f0daa1b7c17693f328050bb63ac818700c640247fa90031e02186421082ed08a63fcc40b8247107e1f041474bc38daa111436e8629285e2fdc0c380630e2e1c540d68bc3012a124c018841b08464e047fe9009200e503422d84b10e5e113455b881310ea1dfc06380df09323e0a5e1c6d5088a1b74314942f17ee061c0d786e10dbe1d647a193f301de0e8c29583251786022c7f68647283642c47f4872f1b213fb638b8091039203f49f98187035a3fbca3e82151857039406f8c2a9e871b5436e8629030e40247fa90071e0203ec397861901260c9455a80da81df1c7438b80ee9e03061ca354bf7854e2fda778c08b0429374e0c381af2012424ca234bf7830e12dc06c80d3035e1c5c38a8bf7206e40040e4802f05b24194323909321412fde06c909317ed36462868ee297ef061c0d68445285e036406981af0e2e1b8436a87151b224fcc0e483a3005e03f408382d906be039406f8bc31856191c80f93d11f392f0e36a86dd0c5241b45fb8bc29b23129c06c80d3030e06bc38a90091fea400ca23808d1b220b647c1824501be51ea1afc4a7030e06bc031835f0116031c3bf88750f2231f43238fe918e63f1263ec0631ba50d7e25380d901a6018c038835f011a031c9ed8c7c9d9b061c8004e3f841a3fbc7f48dd98c8e3f626e9cfef18e63f2a615d02727a23e825fbd0710c3241125e1d0710e5e362a5dfc50d28dd299618f904481df024462581c90046041c07780da938300e44dec16900e503be07780f703f921ee22587b3a7721d92222c4b9088906c60c387170e2a3fec830809103610d7e0c387170e2a400c83381b1a7fe07220d6c20d04223fb49f99006830f061c07280e7035a06c480a80b3036f0cdc61f41b1a78e06b60c380e701ca06b40d881b706be2fdc9a9908086bf0a9c0db81ad030e037c0d8835f1f2a02fc24c908b0c8e132682480bf0e2e1b7436a87150c52422430c8ef086bf1c5c0d681b7079206c46ec87151baa1b7436a86291ba61a1c9bd905a836f06b40c380e70362039438b81b7291e2fdc839908520be023c840887b0e5e411c1af86151ded0d7e0c380e7036e06c4a47808f20be21ec36e86d50c4106de0d6818701be06c407286dd0daa2efc5e181b706be01bc650832720da424c84e90970c3e184ca14435f830e037c9d980e5178606c45df81ad09924fd438b86dd0daa18643148a651dee1cbc1af44c9835a06c436e86d50c524f9c30c84610e2e1c547788ef71cc219fc2648ef8836312e4222818701ce1c5c0d681b120e60f2468684b9088a061c07381b120e60f240d6871701ba523c04789bd01b60cd482380e5202a02dc05c808900c61b8436a83a303560eac0c58e3f0f8107563128dd2830f07540c380b3171a061a348c06326a9061e0c381d5035a1c7438b87190e2a1ecc4e08ec110e21a441e48dd51bb21a2485d93290832409c5dbc3fd1b391a460c389c11d8202fc348909093831ecc0c38bb700de0cd4a3189c1211212a484549c18e2a129c35381ad0e2e0f244e09490976f2edc8448bb718561ecc0ea81ad0e3a1c5c38c83c91d9a4ca420c8d9d07fa4072766cecd176e42a2766c1ad03aa1ecc6158bb707923b3415b871d0e2e1c6ca0c849905be0c246134ecd830e12ac8504e3f907e08ec3d381cb03792ede61587b3030e129c0d681a90e3a1c5c25484af176e424484585b51e5a4ca424c84950b86) (ReplayFast.packedGroup 6 0x106436687170dc21b7436a871b1bce36741d183fd031e4c9415886092036203c806482180961b3438b86e10dba1b5438d90810af2379c1d1818f264a0ac483a86092062203e2fd8dd08f1b5254104808920be404c83680e90956031c3bf88750f7a50ea3c1c71d0e360c240fc878307921e343c98579204a51cc7cf47938e2e367461383fd05be3e123c6c717202a3e4c84081cf0af22eea3c1c71720be3e3c809906d039e0ff42bc8bc68eb301ec38b8f611eca3d6499683c9176d1d4e31286a0899304040dc44938e3a1c6c18487171f263e7c2bc8c2705621f9220dc55b0aae020a1afc2610069079e070942681df019c71c40b3816603bc38a8093064a0b6401281e7069f03ec14ac4b701b5079e22282b30daa1b74314807b0e2e3d7c7bd8f71265a519c7bc41b59b0a027a077c6dd0daa1c5407781e728d60824845904920c202fc32386292112132430c81b51bdd079e0f38ffb0f0606b20f3c78314e503be0f380ef28d60acc03d86dd0daa1c547af8f691ee63dec1e486470c524ea47b840ef8ea601ec07784bf00f60d3c14a82b31ef10d3e03d82b31ee50a560f38187279a0a5444387bb0566502c03d81ab1ebd0a562bc84a710420a5462d9088852b129c14a42ed90421f1c3d0857900f651247b4429590421f1c3d085792891079e03d82b31ec1061e0c3831b063241220c3ca6520c103be1598f54816b0b0c007824b037e41442bc9056816701ec1598f6880f702d403d80b3171a01ea05ad3c700f7061c38b871500f63fec04881c900620a540c3807b06da3fec38b80910392041c7de816901de203ca28808d016a412465082ed038a4ccc10782011c8642420e2c4a9211102d6046818700f60db47fd8717012207240838fbd02d2312c0e580ef101e51443a58767110e1dcc05a8201202e4f4404e8f94816b03bc03d9073030e0db47fd8717012207240838fbd02d2203c3a58765110a1e343bd8313011a03f403180c70296129c25585030b72424203dc0ef030e1c5c03d80b500de32841768c23038a080c0d684bb0b6a2f0c9f985c91fe1071638a8717012a061c0e293a72001071638a8717012a07149d3818700c61c5c7fc8fcd279a402407384b1018e1dfc43a8813096a507420d84231ffa116c22585030a1a16e480341c5830e018c9f98ff9279a402407384b1018e1dec3bf888510ea1d9440984b5283a00c420d84231ffa00f422d944c816b1c5c03d818700c602d405b80c3035a12ec2dc941d1786140c20d842327e6146c7fe9001213600f443d8076816b03bca4a871700f602540c380b520f2400482780e727e607240838bf6816b03bc03d87150e2e02549d39495016a061c03190091ff23fd4a0684b101ce12d4a0e84231ffa116c9f8903d00160a3a05ac18700c612f4a43941d0062108c9c08ffd1ff240047fa8ff7007a116c07380770eca22143dc93e080f7061c0d7807b038a328478093f31c7e02d4850807b038a328478087170122072408380ef101e4fcc9888063011a079c3ac80c683cf061c0d78ca10f26018c3bd88850eca079c32389c11f69079e3bd88850eca018c4e08fca838b02d40c387171d9a4fcc0e2820d040606b49948fd0838b03bc03d80b5285e3b3438b80910392041c40793f31b2201eca1780ef016a3b3404893f3101e1c5c0e4802f01fa041c1af8187035e07140f38871095612b423d8b2283cf32a404687170122072408380fd101e4fcc03180c70ef61dfc44288750eca1e4463e834f0926079c7eb89bd1f61124e0468063018e1dfc43a87bd0ef622143eb82db030e06bc1a4867d05250d3e0318fdb18e63ee20e2c7170122072408380fd27e630ac1a740b580f603bc0c381af016a328478093f3101e38fc78087170122072408393f326221d640318493038a419c7f48fc5011600e40b480c70ef622143b28075293e4c9a0e2c7170122072407e93f32622061c0d780630daa1b7c0468793018e1dfc43a8791096e16e42da85030a4e17140e2814a89273c0438b80910392041c07e93f30eb2061c0d7806309260234063877f10ea1e443c98a570c8e51f4a378fca94af018c7da8bbf20d91e4e6ec8fee8927018c8338fe91f8a42c404581690a1a0e7a0d8d07b20be191c84240b580f603bc0c3942f03624fcc05a81ad096e2f0a05ac0ef00f650bc0d887170122072408380fd005e1b549f9880f0dbe0d7c05a85b9280616d205ac07b285e03bc0d8809127e6203c38b81c9005e03f4083835f0eb2018c3c980c70efe21d43c880b500f603bca1781b127e61e4c407875909251e4e36f86d50a561b74314808d21663fa4858941b0a1a295a249c0631fda18643e2435f8e2a036416c835e83631d640c387172012400c7fa84930c3202340c38ff901ce517a03dc1870e2e12e403d879300de0cd480080911896072406d810703611e4e03d84b91d9a4fcc5e180ef097201ec766809127e6312c40787170392008c0838dd3066203f4a4a80631f8616e42818f43208a3f5c7d89051011605a40a5879310c61e0406386e10daa0e8c0778187035e1c7438b871908f6379c99484189f8703bc25c807b1d9a02449f98c4b101e1c5c0e48023020e374c198949500c63d0c82281e71fae3ec482b808b02d250dc9c44f4381de01ec766809127e6203c38b81c9020e52545fb4dd38362036a5fbcfe517ee))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc2dc850328023dc23c6c06701d20ff4104808900f61c5c7bd84b70b6a1e0c3d888630f02031c25490ac8f0716ec075804b00d608bc0b28b8c8993525410480890e3a1c5c0fc82c301b216d42dc85bb0a061324808902728463e1403380e30ea7031c3bf88751026500480e44c9841202241fe80e90ea63e2c0e788f309911d4e104808900ce13240e78fa1095a031c3bf8f9b10ea108430c881308a5132638b871510f5087638c871d0166106405a871709921e0c1fe875320b60b0482b857913d208723c1c7190e2e1c6c81390250af224aa3a9c7190e3a106438b871507fa1d4c2bb8e251c5619fc9ee8e268ea703a403394950412022485d8ec1018e1dfc43a87bd05620a341239042899301ec38b8f7b1eb24cb47bc83fd0e5e38aa122c7190e3a1064a4a807b1eca411c80a8871210a019c10e90810992091483c8619280e503c2cf424581261c54122824705ae0bd4818459f80ce0a3a264c0670412022438b8f9301c2031c3bf887510260b0c06c94048587024c38e871b0e2a4f0416a421da92a082404487170dc21b542bc872f1bce38ac1d1818f16c2089411185a7018e1fbc41d41b18e321c740598419016a0ce40d8821d04d201ac161808f01d60a52161c0b3016a1c6438e8419036207e416183c90e360c242bb87928587525438b904520263e3c03383fd039e26f42c48bc684d301ec38a8f7b1ec23d6432383c92955087605980b50e321c7420c81b1043a1d643c183c90f1a0b0a0d8c7170e2a06c467e8684816b02cc38e871b0e2a02d4049833105aa0b640128251061a09a4076943c84d302cc05a871b0e3a1c54049833105aa0b64128830d004a0b6c1349495041202242cf84c900f63d7c7ac875b00ce0ff49c9459f80f63d94264c0eb2879124e38e871b061201ec7b08a571ec90b0e82b8579101d08763c69044816b02cca4a820901121c5c10e905120ce019c12583c909260b0c994807b1ee6012c1e49495041202d444387f9124e067c20dc4b901e601ac041841b048502d603d8f7301e602243d087c7016a0b6ca0f9385039613247e242c3a0ce41ec38e87170e360c247ce82df01c6309c1618c310f8e221c3be80c70b3e4ca48584493a0ce0f24828806700f63dcc035907b292a082438e87170e32106480f83fd01d20bb4075804b067e12fc2da85bb083636640418165045e1ebc3d8887510c61ef43ee8c510c663f7a20dc6dd0daa1c5426b875286bf01ac20d433f8e2e36746d4807b1ee601ac38c90b10b3a16646cd8d9f08361752176d06720f61c7438d9488843b02cc38b86dd0daa1c5425c821d265203e419f87c909260bb4035804b033e0d7a176c717265202cca4a8209011201ec7af8f7900ce12ac17688870f7606aa493c20907f64f22249c3c90166525410480890e3a1c5c38d8715061226c424982df01c6309c4938c2d0af211ec82b80c7049638d24d8c07b0e2e4cb46fb8f4a8f930f2438b932900f61c7438d8f65210215e40cf82b1060a40c461382e11f26012c9c29325268e3ee483a907f09fa36ea19fc0f90e2e4ca425c9495041201ec36e86d50e2a3d8482f904520da01ac03384ab0af2067c19f804b06bf020c31284cd0d410cfe03d8f61033e1c5c994906d01f202247c780e3018e1dec3be8781110a221c43187710f4220ec19f823d0b76173c2d2906b0a0a419219fc0e30112072c0dd82b100061f9404d421d897202cca4a8209011201ec38e87170e321c5420c821d1ebe4114823901100d603d41e483fd01d226c46d18d9d08f615e406390570ef616d444285bb09961eac116822f039a073c0b28fb11f16014c041421d8e321c7405984190972525410480890e2e019c3c685b50b7216ec2e18503138203c453283c904960874560835f1646408c5c48a7316f60cfc1618c5d0f912dee24f84cb16f6406a5c4c4a9203929ce12583c900ce082404480c728861df43bf8fd1110e21d43d087c7102629cc80e4b2380ce12e438a83fd01d2368c23d84d1290a1a82560c5c300f63d647bb83fd093e132c7b68d9908ae3dc210ec0b300ce1e34a4a87190e3a106425c87170b7216d42dd89c114ca0f2407885030b8601ec7b2901520fe01ac0258b2315822e24111821d1c723f6c0c78b8d8996020a5c4c49f099641d45bdc4631b312c8e2549078958301ec7b2824b0792019c1048089018e510c3be877f1fb6221c43a87a10f8e204c83c8a73a8c20b0c22582db08aa0624a0f4a658e2e12e42da85c30b7616e438c871d0832525403d8f6120be404c83583fd01d20d7c532849f0996419483184571b310d7e025806b011e1b8436e86d50dbe379c1d1815902ae4c9421582b106bd29961048089036608b43d888630f02527406349c18a06019c10480890e3a1c6c38a830903f226f41e4824b13821e4c5328f8505be038c61682c308f62dea532ca5707921e4c38e81f90e361c541fe80e91842368c5da82df0fca11ec7d3804f288612947c081832649295e03d8f5928e63d2a4e0c3c900f63d9480a8f93039e2e2417082b1206126f610480890e2e1c5482f8f8f2026073c07183fd10f708b45e48bc70f6211ec56048218f02031a3c6c0670e321c740598419292a082404487150eb21e0c3c683c91042203c2bc902507fa03a46d1847b018e1df444387a10f8e02d416e82b1207d203e02587190e3a) (ReplayFast.packedGroup 6 0xaf407483fd018e4e4c3bd82db110a32a43d5822902ce3ebc16e8fb4857b02d48238fb92062091c60381ac845b4fcc7e88fdb1fa6080c07483fd27260b6c16e8ca91fb1087603d8f691eca08b418a821c845b023462581e103964f449f9807b0e2e3d947a98b8f1e963d3c18a8065041a00fc116809b0ee6221c3be80c709564ca47bc422d80f60b6c16f8ca91ec108769f9807b1eca1d6c7a98f59041a0ff4a198f4f01fe059c03d93f31ea6019404687171896072c11487af0f6221d443187910f02052c0638503094e12ac2dc8f78835b03fc0b38148831302441a740bf8166024438b81c9005e06240d481af056602fa0c4c71513ed02fe03d8f731ec2191c2228f7a816b01940338fd6816701ec05980b505563d5205ac0b300f602fc05982ab035a0f240c480b50166328411682a300f63d9438e87170e363d74182821c84d301bc1cd815a845b01ec99d41ad8166328403d82ab1ec1062615380b2816b02d4059807b017f0aac7b440b58e321c7405a84190166328403d871b0e2a02fc7b9907b203e419c17683fd0792012c0758da91b460cfc0c490b30cfe1af46d2418980963284037871d0e361c5419a84bf0d4e062415283048337149c2dc418981ea133404180f50e3a1c5c36a86df283e07dc0c484d1033608b205fc0b3016a1c6438e84190556328403d87151ec23d947ac875909260f2413483fd066a12fc3538f71099a127c6cc84591ed902d6059807b017e02cc03d80b5088a02cc15481ac845b149c2d941ad994201ec38b87151ef63d8432383c90d0902fe1548f68816b0aa47b940b38e2e08b4994822d016a400c04680b31ff6401c05f90090e5e40247fc807b1eaa1b3436e87190e36067c15881b11fe61af43028ffd0d5e17ec79840bf9ff60b047fa8ff90972401ca2781ad00f63d54a4a86cd0dba1c6c0cf82b103623fcc3028ffd0bf602fc15e80e31f06012c20d42bd848e019c38a93a12722183416e82bd0d5502fe7fc84b90e3a1c6c38a86ad017e1a9c1a2834306620c1461b42c19fea3fe4803944f1ff606b403d8f5500ce525436686dd0daa1c6c36f83fb033e0ac40d88ff31ffa18241618f8300964d1c80285fb2002148431286170a0a3b5a15ec3311fed08b605a8ff500ce400c04680b31ff652547fc81af0e2a3fc410183fd01d208b4a359009012612b4063877b110a1f5c9c98fdf05b619f4a5082d6845b3fec7fa822d09524002116c0e90406023411686ad017d08b6074820300ce4e3a0e2c093263502fe033871509721a9c35083310c1a514a05ac0b30e2e02d484580bf265207141098f2d212215e403d8f690d9a1b7438d819f056206c48438609290240cc839871d0e2e1c6c830830505ba17ec62c41b180a24c9205fc0b50166422c0d88577017d07168488579017f02fc83986dd0daa1c6438d86bd0c421abc77c41b1a0e6405c82482bd038a01ec7b482b12066091c25f80e903fe0c4c03380890e2a4e849ab906101d207fc18980670112031c0d880e90626019c03d822d1ed106c63bf88750f7a12fc0d842bda02e07fc0449091095612e4a2d807b1ed212e483980e900ce0c4c063877f10ea1ef483081b1045b0ac4a2b41b18626019c38a86ad0d42183462840b58e2e06c499480b5016608b485990b10e5e42cc83d90510dba1b5438c871b06bd08b615e81b1016a02cc264822d0582415c36e86d50e321c6c35e86210d5e185472393b107ca3cf2160c6dd0daa1c6438d82c089935254104808900f61b8436a8f7b20b642ec03580f300ce3b042bc8de7033e0ac41d190432686091c12181cb051a16ec3e0883f0f4e20f40dd85a501fa140c0ae42bd816a02cc36e86d50e321c6c15e905120f642cc858872f06bf1af431086af0c2a3cf215ec719016602d436e86d50e360af41af905705831af431082c086bf0af411686dd0daa1c6438d83ab0d7a188435786151b0d0b0e17180e327250b0638b87150af21cbc77c8efd0cfa3bda15ec07b0d9a1c5c36e86d50e321c6c7bd90bb056215e41d586bd0c421814122cd651ad218ac6b1422da10a42042bc872f210a411c38b86dd0daa185415e421d85ba309a0d8c7190e3a02cc20c80b5292a0824044807b0e2e06c47b9905120f642cc80f806707fa03a410e822d2162091416085b50f061ec443187810fba031c3408fde8583129c3d04245a0f6407c07480890e3a1c5c38a8f9d03f20b0c0e780d9179a2f242da86890b7620aa116c07b1ee601ac80f90b30412022438e87171d821cbc0638e2b1b521dec0d98885179a1eac9fc81f9045a08a407585bf02ca4d14857421da0f6407c1fe807b1ee601ac38c871d08320ce483382ed0792023c02580eb052a0cfa0d8c7190e3a02cc20c80b5292a1c5c0d88245043a13241609011204e1e3425b85b50b72140c3a9834500f63d64075804b06be01ac81390110d9a1b7436a871b0dbe18a480e85270c32063c04193250562135c301901b201a17ec791478da04e404438b86dd0daa18a480e86190aee388a3a9c06728460824044875285835254104808900f61c5c1fe80e90f1a416c7af82c1096e16d43c187b110c61e04a0580c68f1b03a41fe820901121c5c033878d095a031c3bd88850f561e4c3d087830b691e8603380930e2a036416a82db27251e4e104808901d2019c25680c70efe21d4409807b0e2e)) (q (ReplayFast.packedGroup 6 0x9241624bc38eca01da5dfc40d04852eee2e18bb7896e16da5dac0af03f12e3e35b8b8d8d5221d4353436d8be60db25c4cb8902d205dc9354b89a3da05c491b42fd85fa19c41b24b7b81160c6c6b34b6189ca167a116c22d15d20a32591c4b708e61372560c105030604ea43dc87b052129ce2e4824294cb103c3954a57831608ea35ac6710d6a1caa4fbc66b0cc527a62f28602907700dc41d49c18d761ae439549bd81be00dc03949b18b920902495c3c9041206e2493c6710e5523ce35486a7111b17ac3314889883a112a222c06d08891eb6115809d28561eb2443c4270881221619b934090fb1794331487ba81e11423c5c78b0ee921d62f5862490e7199c33147698ed208aa427c74f0f164f7c4278074907720ec039487186d20f32436cae90b3d21ae06683f486030c0417f872a8f0f052c9c6878690cb14340a848638fca4e721fbc3bf07ed217637786eb07890c1e336830486070c1c3948302858b0c44a1882c490af19ac39547c7887219d49af86028d931f1c364477da71a1df242ac3fb07e1214e3a78072909f04b4298814a908f1f642004427884e1094374484184161f9241fc33707ed207e071804105c6207a41ec38d00b3016409f483b8ece50ac04e48378eea0272417c16d0ef920ae1498829a81e113240fc08727d506d604381b4903b019c9d047c580ce1f12409c08d292d203e189948c8d230c4c348480d80d240f2405c201271520260458c388fff023463145a9896616a23fec06927dd1fee25593be835b08040d647f9840251b23fbc20126f91fbe0438dfa8fdb01ec996407780c601da039c06300e501e6031807880eb018c03a41b9811206e2146c0670519027e043809e8143021c05042c581160b120ddc089037506fe04481be889f01a4227444d80d2113204dc087013512060468480889701a4225445380d2114a228c06908a106f604481bc8523019c148429380ce0a4a0a8c06502a1052e032814a829b01940a6414f80ca053a0a4c065029111fe046847e813b021c04e42c981160b22241c08d09051e6e43e879a8f3321f43cc47cf91121f3a3a6c8750e991e2e43a878a8fcb2214a2e4745910a1d123f0c885103d1f6640588088fab202c3fb47d390161fb23e4c80b0fa91ea640587a88f3b202c3ce47c7908e20da3e0c847105d1ef6435885c8f7321ac40e47b790d6213a3a8c88d0ea11ed644688568f631ffc42a47a18ffe21023cfc83f10c91e4e41f88528f23218c41d478d90c61ec21b7c88706dd1d2644387488f07221c4064781910e1ed2364c8730d911d4643686c886df1f841b740158ea200523a6c74d00291d263a480148e8b1d1400a477f8792082418d83ec85f3019c17c477d820601949e9477b871a01640cb81388ef3024c9ac477381264d72179c09305e51d6607c93368c0b1bb4302438f8dde0e3a32fc7150cbd0a7e037829e85b3024c16c42d181260b42169c09305a50b5604982d48eab024c98c42d781260b5a2c0c7170b01198e38a86628b071c5c2c145858e2e16122bfc7170afd0586036816082c701b40b1408380d6020a058c08f0161057e036815e82bb01b40ae46038dda180a305c6ed0c15181e37686068c131bb430446618e2a1982332c7150cc9197638a865c838702440e141c78122071a2c3c7170b0d02fe23b80be8ea71bfc9b5474b80a24cf2396c06f26191c6603d8f788e2701ec7bb46cd80f63dca344c07b1ee11a1603d8f648d0301ec7af44c980f63d62249c07b1ea511f603d8f5488f701ec7b4447989421caa222c3372879106e33a872a82b701b40c5815a86db17c401a435f820a0d16036815a86871fa419fc86b0fa50bb6073874a858f105c3958675076e0a22161c3d90cf20c12160c2c1039e07348cb42c1a37e074c90842bd862a03a41fe8346851f4f943e3422d8412019c63442298b8a08f210ec5c5047d0786396870c839316d42db84eb0b0906be41f87fc83570c7c0338209279206ac3de88750ff5061e2cd8c4e818f1ffc41440bfa78e02ca05ac8850f3d02ce05f80b327e601ec05a8f73211641ec7f482ab0562525403290512072091c14687c1107e1de406393d118963e740e5808701c60b8c020809a818f02cc05f80b500f63dcc1559051056240e4123908b292a4fcc7f48065051a1ee444287d70dc21b541d1907b035206bc38e87190832407c07483fd1a0a0d1c15d82db1952419a05ac1a9035e4fcc048871d0d9a1c5c37086d50e36023410e806b05560ac41d180b5018e4f44079819f1896072418681cb03c2006c654838f0106061c114822d0fca0a3c1fd82c7011a1c5c10682bd272611ec60942bd8dba1b3438d860501c63e240d88c170bf63e5a147c6cd0daa1c6412183c50abe1c4a116c187016a02348238fb91f2640c482f804505c2091c14687c1107e1de40504229816a3f5c7ed8fd31f023e943f2824701c600fc04d87750ee621d444387b70f7a1f64135828f0c560d22063d3f3016a06a4063836d2092405c8399033040203a49c08247062602340d481af01fa041c7de8045045a4e841478479045108b630b9088818f1c6438e841927e61b8436a83a3011a06a40d78de708f611f49f980b5292a08b40488717039203f408380c7202240347d58247008a0a34114c0150eaa1f02063c717012207240838c4b03960834a4a93f3016a) (q (ReplayFast.packedGroup 6 0x6a423b85829faf1ed43f14fd3914222ec09388a691c73f4c471812511f13f4e08f811d12a920b6036815d0052036a3dbc7090dd11b0e3a09350870310bc1c085010d861b1c2fe8f9f06fd0e0641688310f6e1f4c1c04fd189d614aa7e6c64927461cc2179c5e510fa0bcc32e4fcb891a12927e2c5e30c053f0e3848520887b0f7433c80af061110d621a843d0069366604a8093111921466cc88509f7b023c049867705060c2a7dcc27706052d865b080768ccb034c068809501261b5c37f86649f6b2a2c2c78a4694c329442c78a24945729842c78a2a951f0254048858294eb2a3c530859b14e92a3e2cb859d151d3ec62c7859312093e8604a809310fa023c01680190cd63e827d7c66f0e553eae31b890a8ccb198c33286670d513e9e33d87329f4b09fc3024f65a6e20a2a163c2c71eca24927d0c4a5099611027cfc7b70fd13e0e13d830286bb0f54047809306ba3e0a7c4c08f012207ea163c2c712f126461eb808f01223e224a5c7050a4d22a6069809501223de42db8582858f0b1c1eb8f69046e26442c78984858f0edc1df8f8b0052006409c88a90826102c47682c71296239c7cf494b8052006409c808f0792239c8c882df24450b1e20884130052006409c82db011e024c015894b115a04747d9918d243a0b8c163921691a34d8479c48a991da00a41df8019076e04e416d8185012a023c049802b01223dec15d8fa51f3e3e848cf91a902ce2344454887d0512232c13391aa9f4b0efc1db8029003204e47bd80d1011e0f241fc8f609f430b7c17081d724ea0ab49384f9f811e02448c282df05c247f415691f69f370b8416e91ce9f2f21e49b88f389f2b470c16f92ae9f270aec7bdc0931ef63e4c0e781d324153e4e7bd808f012646340e691b89f17034404a83f901653e2611b81f891cf239c7c488a9024e22fa7c4c11f023a255a473c8a311ce049447e4f85a3c6460c0e791e49ecb19e41ea808f01263d927c1c67306113e063de87f49ef7023c0498091235a49cc0eb91fa989f12a46274f6586aa0c224c5cf611ec9061601481631ef206144c54f619ec248340e991ba9ecb3d9493b4185830a16342c588fc9ef302540488f7789d616120c2c029030a0d127b9ca2b0a8a29827b8c6ef26dd3db60478091046607e20c2c08f0122062c0c281f49ed3023c04881f89ecb47fc0eb91ae9ec307340e791909ebf074c8e04f5d925e05227acc25d04be1ba27aac4a90842114ca2284829ea717142db474580ce091c3a24f4f895a108430c84529e9718642284f43811a12ac3f24f2d81c603a48614f018df21cca77ec25105a12ade95092ef25ce2adc209840b25bd3be6401880526e21e249784ef7809e020a77ac63b0c6e39ea739c6310c6a18b47394ecd9dea162c75c488b911621da760c06d0a51391e2ed85fc9c8701744434a938e022a4a71fcc2708952e265c48e3f02d205dc937864724b938fe71f817123ce191c8f94e3fa442191c91d4e39a33205c48c1499d85be267260cc3110626471a4cec09b133a30626e9c207020606e2549c559152532a633a86029363037c01b89b103960272639c093065e036a634c66b0cbd2ade19483f09563102c1f8439f80ca0e7a555c05d00692a9612482e118312a4e39d936294cf033c06686a6851f0c441a3828f183127ce258861308992726086816293330cbc1f84963a6c2201249bc2bb0cfe4b52487c0af03f9050e2758580827b050c00d813c877319fc39942e7921e299c4cc8ab10dd61c5c4e482e718d21caa173caa51556021c04583b9152619dc55b893710be1f24173899915620d041e089f2877319e449b8c73154a2aac4cc8ab1010e022c42f87c905d2374c13389f30772258a552c9c90e2e266455889278dd61ce449349c981120234043808b0e520f741ed893712c627241b483d30fea0cfc3de82e904c6099c5498ca90c0a2a942eb864e85e70cc41794c698e7631a271ac7390e550e061c08e2b8d8a17f2713d3630dae18126ccc7d306f928562468bc69333285443c87f11331243e6cc890e9c4b0f941e84dd3810e022c67e4ab7956e0234045866f0cd2374c5554dfb8cf61cc26fbc15715031c242954a378e7e0d8435e4a15942a2a0455b86f30e1a151451b4d9f8e7a1caa50acd9f099628542a48a36933326644e44def891a16126ecc7f326c20a2a6e9caa51ba319fc3264da98bca19724cccab70112022c1e983d106d226641f28963074a27ca6d2c48d0afd368e2f480349b3f4da455b441b8dda106a6cec73f0e55366e2f485e7006931a66348a809b33164c51b4d918dee1c346c2c93b0801359e11a80da99fb0d041734a6794ce162c51b4ca98bca181263ec36907a531ce3358675154a2a4c62ec08d01163172634c58f146d318e3c4870c98bb176c3274c5b80ce205ca0993ab282e002c2cf4c59811a12b43f24c5198b2081c6284c5998b248f4107928498b308341048211248126c607c89b098a3082c1049260989f108423087b3889a1ecc03b4c3981f20a5261bc0650a1a1fec9a681509863075c04d4c2d807a039c2338076985717ac32e43ed862a0ff41f181af07d9309e3d980748b5f16bc611c4eb0afd308608681c2982f19e42524c078bd61a9a5fbc11303852f361d88162979308340a44bc789d616ac2bf487d8cd221f24a3c1c3128e04542bf42c585ba) (ReplayFast.packedGroup 6 0x27fc8b6508594f2429205fc0d700d6009ca0e80bf0d9940ce819872aa03f06748524769908a156c3b4845b00f601b42e185cf0b9a49a495190a7033a05b481988bb0e5610bc80f47698ab6211411385c30ed1407e33a88c894f3009c00b867508811da603d8455004e005c3b485cd14f206744ffc9ff088129e62e7929e93ff19d4852476993fe01b4011801701ca1184934819d040204fc09d838d03964adc3b4939693ff01ec22a80270046005c0b289ff088204fc09d86ed0cea17349b749ff80da170c2e7926502da4a7a422c9ff044e41445448455108a15924ffca79044e4144544806b145a152480f89ff207b11648b549ff844e41445448a2d0a9201ac80f917d14f201ac24a917900de01ac8a089ff0c2e29fa80fc46114f1211631a884494f3089c8288a890ab61154516854920da4144544903d0c6a29fa41fc531117515b6900920f03ea15b48ca455b844e156c03590e52466035c23492310b86414454486350c7629fc53c90790b6d156e230855a9077073c41d456d839e22822adc56d0ab62a4c828455b8ada01ac03790df21d6089c41f855b1512185c422c63b14fe41e453c455b80da01ac2e4855b034d20fe22e806b21d2170c03590b321d115b603590eb08aa20fc4229051208a15b4874484580d601b486c85c921ba21142e190e8849f093c1268750908b05bc28488c0907f01ac875806d21b2089c41f90dd034643a428485c9149d20fe03590eb00da084c0d385c32109089e22a806b0b7620fc8288845044e43a42b2806b21d201bc86f90eb21ca115401380170a32116430b90e308823fe480f50b9902a504c9a594170012052a859c4550add421e44f8aae844f21142dd9051107e1154035822720da45ca839c22513e121162dd9086844f414483982268f3319ec03786130c4623341128a3713e1089e41f82270f321154828856f1089417e22c916e908b01ac011883d22651e6641f806f00d606748be914108b2185c8b5849522f227fc80f4227907e1154828806b044e41cc2e088450f121e640c0905f2166185c46d88cd0c761c3446486f11ff142ce0ce8197224d42c60cb8d9c844f098c41f845501ae032c037806b09ba089c35b82b4a15b178c302505f80de01ac8369140844f115481380d70196137485686bb08aa417c828906d044d227e31a863b1521089e03582270e5611747ba422780de188c036806b081e0e2c1ac90b10a9e18d48bf91012282227c4f884b1064208041238227103942c6131806d155e24fc223860514b642be37186d70a4d42b60378263215301ac15a50a58046005c09f8f710275428662c8764a13b50fc3dd5097811a202a849c31f128920fe41f909308aa4144234846120da40f606b93030b6e1c1481e5093907e115482f80d7019611842349097213a428c95084dd204e424a84ed05120d9425e22a905120da0394233846920a201b493392f902da127c8ee803700e61d9ca15809d0396425c46d909b8c6a233284bc023002e0eec0a04d9da0ce40b46ce5093832e42468168d9d048520fe230883ea1174dc41c149ff884212a406b860d0b6e16d4281857120ca114a41fc45520a2035c0658027002e48cc26e902708d2119c918922d092a127c9179195006e037c31392350d6e489441f901f0b6e41e4220483f88aa18d42b781a3077e0ec490789ff107e0ff49134627811a01b48f5806f2432018433d83210c2a12b43118a3720ce27c4907822104025092311c6270dae188a833c0cb20cd42260d1902ca10f4144839508588aa41442b241f383e602c23c5c1d70f154206840927903a646f2840c1d7039a46c283fc06d249641ee0b4920ea0f31c147fc5075891a1972839c54f0a86290a838c2471fdd41b60ce856ea0d711542b250678346090a5c5c08d17154196a22847ea0c70f949bb506180464dfa82fc0d700d61c5c2da8718927f24fc4b582671535416e82d90c303a6441a82dc1d7039a43023c5c09d0f1604b282bc7e70515414682890558b1e0ecc4c050518766263a3d9c013000a1eca827c66f0c05408e30b90229417413c29785431415413e5088531149d4126035917f0c3245ca81ec0d700da16dc81e85b4a08f01bc036806b2282495c0b69294a08b41148238a4f0aa2282a823c53b0a7e2842822c8c5116e14dc4605043876622aa81fc06d00d645f4881850922e9301e3128c070c4d40f62758526a073167c5748150a06f25849b7890ca067008c00b838b027d40c6813872aa05b032c814c24307ae08f2813c0d7019619c426e5025877a04fa811ca7f203f163c51a501d949e163c511501b87fe405e3ec8894921f0f744875015a6e20dfa809ca11116e08944ee50118b1e2312806cff908813f4e4668ff91191238e4718fd2a00f233445b844711814016462858f11753ff64c78ffb8b1e26027fcc06f1fe7178c31246c98dfa1b249b6465b8cb2196c30f4ff18626316a7f7c31310392036406859e9fdb044c08481f6933b091c3d3c3210b3d012e02580eb01051e7e34e85eb0c3d1dde06780cd0d551a3e08081d3037515ee2bd937e83731204347879f104d026e1e482df013606e4001800f1339026e3d3835b0f961ddc404800501353fa62bc81be933b0c444ce4fe5840e040c0a84fdf841a05422d7c4850b5d3f6e27586c10d7e16042bf81a908ee0f3c7c086489fb3)))) (q (q (ReplayFast.packedGroup 6 0x45c48a484ab063206d416f908585c2455c156912e8c0f15b403d806b0c0e11648714607a04a15b404f80410b2a11540118017033a04fc1c68617077a15ac2df8607210e293603787050c491fb62ca80d700da01ac01380230dbe1b5438b8493283a4e04295850d0fda293283cc06b0046005c3778f4d033a04fa836c06d00d6410e22c90faa04b01ec2b6806f00d644f422c913a80f7119c03d4ff18b9e409a03dc56d08c2027c916819d00da498c84a807b08aa035c0658ff109ba409c812816d1b3a4a72812c19d1832410c46d4ff18ada118404f922d033a01b49318023002e173c94e816d1832409446d4c198c6a18f431d88cd11a62324313c66f1f8915b604f80410b2a11540138023002e15b453c819d088204fc1c686270c092996036806b040a083c87747ad85721402313c19d0dba16fc84287110ad515b6020856d08c2189a20ac41514c9189e03584af00de01b403090d921be125487384210c2e1fec408943f08fe15c42bc906121b516fe03686e30dae14aa2b6c06b0d12027c02084550ada17342df819d210916fe2e7920f00d6439403691eb02da039410785bb0b2a125424f9195006e16fc900894703961eb22dfc16d0b7d15b622a806b0d12027c020859500da125460c91eb245e083c255806b0d123064872849f232a021c24a922f00da47ac24e90bb004e005c2208ff10e56189c38783c30ace40b47e8920f20c205b42b6462780d6439406f8037010e01b48f5806f2432035c06584dd00c215bc2b281650a0641e442292250d6e48d430a862714fd3fc603691eb00de486403590e501ae032c26e80610e221aec2b78565244a05942818844983306748368711210920c641887d3070527fe2c18579149920ee37b870c8b7f039441d409f8b7e11842df806f013e11a4962409f8b7e01b404f81ef88d2499a04fc09f0b7e07bc3b4c46925cd07be020809f0b7e1da403d8595183205c40b6923121464a840f789ff2661306618985bf01ce0104107894493ff12742e3484581ce0c4c3f2839f0eca000c039476988c211a422a80d701961374356806f00da0184011801724624b9c93392c50b8e039c1078313092a127c97f91dd011a12ac7a1803727221dc43b2809d05c601cc0e592b502ca4d222dfc9ff013e01042ca8ec108aa1da44229045032e1174036806b0b7d2116037806d00d601848ad917322024504257820f08b2185c8b58495093e45e486987fb01c63fc23b4c04100d61da48b9806d2202143403791411eea1c4c2ca89ff03de3b0422c861722d6295424e86230e561acc39d88448ed301042ca89ff03de3b0460c849d08ba115460c90bb00da01ac34490fd0e56141c39d873d0ed1425e06b80d5004e507461f80b283df1c8c0f785d493ff01ac4ff42278e821cac20885d4813f01ac04f822713ff439422e90e8844f027c23084692461027e020809f044e1c8c2ca845501ae032c15681ef0baa137435b846100de01b42e3849508d24ad49509267258a4c1497f84b30642425a113c7230b2a3b0422a80d7019601b403581ef0baa137435b822722e616fe87e91230a0e16fc527422780de188c2ca8ec100da01ac22e9101228241242868a54813f010411384150e3e02fc22a80d701aa032c4e084dd055a0d9439d85d305b6027c230884580821654760806d00d61174880850d0ed1027e2ca8ec100da01ac04f917321fa141c3b4ca590c7a296a04fc06d0b8e127c23492b52542499c8ee80e502da00ec9cb8c75013d171e233846925f1089e22a85c72176089c23090a308ca42522e3c0bf0b2a115439585c70baa409a2e3c0bf0e560354065841313820bbe33c83648083010423082ee8ab7008c00b83d907ba04e2207c24b10390bbe2ad88450ed201044ff85c700f601bc03685c9229a499c96292a1214603940b6846725f2127439582ef0fee4b9a177c40f055a4ad401d806f258a035406580730eca1d9c9e5878105de0d9435b93050c2a2672177c24705b60bbc13592d90c5e45be18c83eea29b11a402049ff8b8e01ec98190a708ca4bec2ea81ef13fd171e23085c708d24c0a895c20d128907be0cb8023002e0e2c0f78138a233070c88850b38ce61caa020c76900d6010485990c5a07a45ca0f9c0cb002e07ca859c041183301ac22e846322cd115e1f8915e844f01ac7ba8f6f08ae3daa0cdcf7508ba3dba020c8450ab61da485985c90b8e066c11384550046005c24a849f093a42ec997838b008242940a080d5004a0f740f482d100d60354037806d02ca0ec41f890c508ba44048a0912721a644548a68c1922c54316037806d00d643f489e9123219e44448a4915f1833073c07740418b92066c60c90c50081066e06b806d0dbe1b5438b819aa18b0e340118017265e0f5c1df8138983301ac44c932f081e455c22e915a913301ac05f868480830fec19d804107aa0c32020d0c500d63cb406a806d00c200941688899183244ac020912f21e244cc88c9131040245bc2549386808301049f4809ea2df05bc100822ea25701bc0358313062244da60cc06b1e5a01bc0368061219e430c86890bf183208042549392a18b0354035802505b60b4489590c505ba4322895c2df05c644aa85dc027002e1bb422050b380d645f422e917493ff12743954769908a156c22a806b004e005c3b485c30b9a1c648ba819d08b2) (q (ReplayFast.packedGroup 6 0x72c04f908083d70834849416b88ce127c94e409f8046070a03dc02303d6070a021c04304020054020806d02e6039401c846724c601cc24f8767234e50ac0954043802a01040b980e50072115406b80cb00f6409c26e8043013e05ac0f9822a85ff00e4429422b82e6039401c806b0d12018439589c10d66119c03987650ece50ac09591d123be4764189849518b2476a0f9c11908aa01b437690bb1fc642547cc81fd01fe075c3c5842f120d05ae06b80cb08aa1374813849f093205ac0f0c467212905ae0b980e5007201ac34480610e561acc0f9832108ce4bdc8508072813f115400a804100de027c8e4849f08ce4b0204fc06d00de495407f904d204e05cc072803900d61a240eb812b0eea4f7c42787f9258a140c2b287110e55010e0218015008205cc072803900da018403987650ece4e34a15812b035a469a021c0d70196115403d84dd204e0054020817301ca00e406a806f00da018400b8025093e126402180730eca1d9c9c680b527960afc04f82ff01620f6c0f582d10512171c30182ad0a5a175c233926325824a1c97292f725ae03fc3fc83131ba60f2c7a183ef025a1384364409f81ca0354030802502d60d6435b82d1013e07840f98c5908ce4bda0f9c46725f90786190831925b505ae03790a8813f01bc036925525864ae495492c7011a0c74256880a80f70054020817301ca00e403d88530f5d01ee2dd8015008205cc07280230456072c03d81c3210101ee0e681cb02e601ac344811900da008c24f84990942010c03d81c7178e027c84a9263265e07cc97d81a725f2141c460409f893201ac3448465013e1b4485185c30afd027e065801709421264058811900da01ac99781f30afe069c37388e311760e3c2178283119101ee03586891ffe4a1c0f984652515010e06581cb002e02c40e6817301ca00e4037806d00c2008c17b82ff03864a2493f9283250e4a0491f841f272e03fc24b8766802b01ac344804101aa032c7b78043013e45cc0b59123002a01ec07080e9219e455c0f984a1082a0bec268836480f716ec035806d21fa059c03d401580d601b487e8041008605ac891820101fe059c0a587950fbe4d2c3c7845500d6448c06b80cb204e1374356801503c200fc02390cf093e459a0f0d42b00d601b487e80ff00de44f4030812b219e127c8b3849903c245c48a4841f092d0786065801701620b6c037806b227a0bc48ab831301d20d22095c1d703c1005615f942b00d601b487e912302ce03fc037913d023203540308017004a072c487846b219e127c24c916722e2011c20f812b092e023400a837b2292091c169912f13d20a2224bc08b04961d22235c03f03c3038404e416b80d6027c8b98f6f0d1211540d1816b20ce40b420b903082d701ac04f85cf22e5028638483a2813f01ac03690fd08aa14b40b581e10a8613f42a4916708d6027c035806d21fa05ac29681190046069c28788c1118a444429485ab038d027e53c806b1ede1a2404f872b082e4ce42e5873b1d82296a04fc06b0046104404f911900d601b487e80ff02961e3c15f942b0142127c86740a181fe00fc0e980a102560b6c1bd83de88d711540f0806b09fa459c53c85490a8601b487e816b01fe046406a80250396127c867803f092e11ac88881fb040e0f740a582d10f1e4524a15809d0142038c842449780d6433c89180e100f511ae296806b1ede1a240f2872b082e11ac2ca8ec1118208cc505446b819601ac8ba85cb04860f0c54441e180d601b487e816b0a5a0464011846b03c2433c24b9111038e078c255449788d6125c47c8a27036626da287c06b00da43f40b5852d0232448c0d381cd1141125e035806d21fa05ac07f820702961e3c15f93c303c2433c2968119039604b40dd804722ce126c8b8857922ea125c255c1a71175125e251806b1ede1a2406b81f10e56172c2da41e180d601b487e80ff20c24444103878703c111ae296806d144614a42d59051145a153c52141e1807e074c096409f80d601b487e8023040e44440f281c280f701ac03690fd0402018403d822b0f5e4f7c0d6407b80d6008c0e581cd2231010e021806b00da43f4020811900f6448c0b3809f0b8645d428781e10ac61344235863d07622682235c3b1134d078603585c322ea14b40f088db0e1e134446986330c723f4a0f0c06f183218d421688cd08d6188c40d87b90cf6237c987887f03c21cca04fc07b00d601b48b981a7107d01ee035806d21fa17242e791750a0e45ca021c043078601ac03d91730a0641aa03dc5370a7a4144544404388aa140c03590450ace45ca020c45501ae032c0358041013e15b403d804309ba409c83c849721ca01ac34490b122460674037913d0956181c35991770c2a156a303c06b0d12407a2adc06f0c461af453f88cd0e7e41ca255c06b033a1a2435d90a4892f41e422a902701ae032c26e806f00da01ac25787ed08b2438c89d90fb033a42c4107850d0c2e448424b91550d6e188c82f879914fd125e30b831301d2316c229800d00263fba021c07b0ada027c0358043092e173c891449780d611e622c85cf2241010e812807b0ada027c020806b20f2181c8b3804321c907ce2e684788087067403586890b9a010c86784a10e5606d62ad81f2808701ac2e6819d0d1208140708043206603540358061004a19e4335849705a6) (ReplayFast.packedGroup 6 0x7be035809f00da01bc87980150c2e12bc7a8849301aa032c0f790f1048e41c440e90f7064210541b286b7220907be035809f00da01bc87980150c2e12bc15682fb21ed07ae24e906c825b0354036806b004a022c04390f5217e0bdc168409f802a11840f5809f025a010400a806b03de059c23c822684831b44365852a844f115411341ef813e04b422a81ef044f41442b741ef83d6027c096801500d607bc46d85591182170c286845922d907be04f8c1903d7115404f812d002a01040f581ef02d2090485d8027002e110453c82ef044e178c7fc8a4d0e1e15aa177c7110b9a15ba120c06b212e1322113c06f00d6089c30b822b2235089e51a8125023e40da0f7c12d03de1c3c22a809f002a009c00b844111763fe48038559202107be04f8455004e005c46d844103de3fe484d41ef813e236c22a812d0ad61c1484d41eb813e04b422a81eb0b7615bc82a81eb8082059c04f812d002a11540138017118a07ac3878559201a401a0f5c04102ce027c22a8201025a03fc00a8027002e236c220856b1176140c0a587970f4207bc0f584af0b1616920f7c6f10dea3fe446641eb813e04b4020816711b614b400a806f0e1a21dc98788df0e6219ec3118613119905ae3b18730817f105c833409f802a0104096809f03de089c17a84552176068c0b2806f03d602fc35b84d10c46408c037803f01fe01ac0b541eb807e03fc037806b03d605ae0b5911a83d700fc04b845500d607ac88e91251e5a0c4c25484210482083c1039129220e170c82885650a06104440882ee8823008ca15809d07df072c0e1424180c200fc04b808701fe01ac0118241285602740e581c320b50bd60d1816501fe035c037806b00c2127c86890c3218e0234254842104020bd486580e906260f2c12085030a1a50fc86a847f05ff170c2b885b085eb1084254845500d601bc24f90c72176035401280bf0d5a1adc30b90d7064206e4322864705b24322177c61708a5089e24a81ef813e04b40d18165008203fc00a806f00d6018411382ef05ea07bc100849908b244ec8aa90cd062603a40eb846b2856090217ac015025a027c17782270346059402080ff01aa01bc0358061004a0bfc892913f22d24564100841d008e03a4189824128561d2424b8247229644c416882db05ea30c486843cb840203a41cf42ff802a04b404f82ef044e068c254806f00d6116489d912122aa185c10080e905f70c4c3e242ef85de0234035849908b245a2177c08700d6116486642ed8b9a1caa15fc089010e022c06a806b0046009415f90c121920b441ee81c2857f0224046806b00f6126488942418f1e35f4221814a844f027c0968015008201ac12080bf0d6e01bc31186b907860d6415683bb0c1601ac22c889f127e44b205fc4550346035c06584dd044e17342b18679017d090622c8f6a844f035406583bf06c902fe05f80d5019601ac01184150e560d941ee82fb0386416c48d863d122907be03584592241071e27a86e8825b027c096414d83ae07348da412d825a117400a412d808203fc00a806b03de04b48938201029a110c254814b22f21e3c24a942b22d6011c095849921a505360f7806b00820464036812d034e449c00a8897040201ac07f8061115605349eb80e1044e434a0a6c06f00d64504189832122b645fc35b88d3076618f446d412d83de01ac7ba8713002a010422a80d70196071c26e812d0e7e1044818412d88aa035c0658041002a07bc0e384dd00de01ac8a080ff0482072c17690d3007e04b4281814d0f1e1e54a1593ab013a038c8ad86b722fe4124156899d226504b60358015019601040f781c70482035c17690d3039604b42db917c825b010401f80ff002a14340218a4f0f1e0afc2c7812c85db01ac113c49f2079071e07f806b004616ec2e48ec122fa083c257850d008623043cb82330f4223fc2d28571038e44540e9857921a612648bc41ef80d63dd4389801500821154065816502ce449c0f7916b044e090c11d85d30b923b048be850d14460494217895914a619d49b74227882e1044177903083e31b6437383a283df115400a806b008205940b3912700d63dd438980cb092a12748bc81ef0b924cc4760917d044e143411d81e513fe44520f7c49d01ae032c84884dc83d700fc07f816b840204ac3ba93df0291027e23080148087083c286814a802b010c00a816b05fe1da417f809f0086010400a81f103de0fbc24a846902d2039c0378061258a07ac97f831305da102c3b28767285626c41e5930287df11a48ee43cb841e3d0a0f7c06d03dd0bfe22a809f2176010c03586890455027e021801500d61a2422a809f0456171a17ec341080d0bbe11c8237076e238a115c0d70196068c7f885cf1b3a13720f5c0e700de01b493392c525de0c4c895416b83d6027c0b541eb88260354065867105dd05ae209816b0676084c035868908aa032c11582ff05fa07ac11d42fd87ba0bf217fc0d701964cc44e084dc85fb104c0b5833b042601ac34480d501960d944e084d1205a07ae0b283b108d201bc036926723ba2adc96280df03d508ae20981f38b9e419a0b5c41300d61a240f9809f02d607c20f9c0d501960bf20f8c49f0b8d05ae06581a320ce08ec2e881f10e55027e22a90bb03c1010e00a8041008605ac01c91bd01be027c41b91bd01be046483f82fe813f))) (q (ReplayFast.packedGroup 6 0x40362a3854b1cd54026754854f1cb138466bb85431a8533068048e108e231c4465d8ce30a863322388ccc10e22153c6564cc19962152466050098a9e380a803cd4b0a9234e2710c58f0b163882801cb691676150c5a450019cd63c7c78c8ed31e26111c34393049cb712ec2db4cbf8192034c26e480ba00239ec2c48cbe8f73005445b47698f72255229bce5b0ed2202c29b4fff8b123a6a72dd0031cb63ffa801ce8f1d4e14f47264e5b8a66152472d50019cf633027ffce6b0a623b4a29bce970a6e395a7fcc6f30dea362a7fbcb5f0b162d22532ca650b1e1dd266cc5dd0cfa192a669c6250c3e0a6c3534ccb999633642cb8cd29997166c2cc8cca9feb16d42df4ff199f218f465b4fef8aa614e42a78b2e9ed303241218f689fd33fa42a085551cb53fa6598853d169d03b60fb81fb01da090a513ca2709493f4e37993729c37166c70d4fc5a0361cca445c67511153ca641f87d08807084c2014e719e5218dc31e8e709e533ca431d8e809f7b0d142954f9f8b3a16647694f9b8bd209cc3024f958e0a1ba26f2cde51c8d3d7e14b85ef04c13d2e1338c66913319bc44c4f438d0e2efc9d18f009e5b35242c48d4a97bf311c2c48c4897bb2f742c4858d17bd2f7674c859117b924fe49f8e0e9deb3a742c48ea69ddb164c5fa4be98b262fa2760c12510112fa62c5858f17d13a3634386f90e6139f62c7858b1dd539ee2c5858f19a939ce2c5858f1dd939be36586cf0c3d38fe2a583808f271e4c40b4e358b361cc25d5c58f175538ae2c88ea69b47182c302843f1b4537967cf83829b5318ec7264d9d8bc632863838ac098c7163c7184c598b1e3c625f8c12515a521362c78bf089ff21349b8838306fa13fc7154c3f8b1e38b261bc70d10f221349b88e4709fe0e0a618c58f19b5306629985451d9d2efe2ee86870c912dee15386bc95830a743124429885217d255bd207242a073c8ce4a798e0a187a423c8471129299600a8a1094a712d426e46298dfe18a2404c8090e1928b631b863b1971289e25a93fc941718dc31c8e82940f1bcc63149ff802a28724eec01513b926c6017803105b203649fe401f8062007c09f493f8b123842497c4cf01b52456375873b0e5524362768034920f31e438648ff86b20c32450c119035207ea44fc7050a41096e12d8870913310a42118602912f097c128860491271b8c36b8520911710e47e2487f81f21372429c5e3109f1bfc30f483fa6c20e0a41bc67f0d0e39ea40dc67f0d0e3ada406c5990b363a32405c5390a9e392a404d08b10f11ffe27786e88ffb14ac29081550add1fee4b184068fdf166495f47ed8dd638d23f0c6cb0e551ee62c7895c8f6731f412d8f388f4f222c38646518bba1a1c32847a187ca37aa17bc2f71d011e663de88930e650a1621f82850c111e3e3418f008f170f9498b478784f6182a3bcc27b0c091dd600a8a068ee3095c19682d88ed3150c2a2852f1cbd1d8e1e185668eb714e459e475586ae0c3238cc9f50e651c462a18545197506e625681b881370c5404d470f84122dea366cf9b1f291b261078c36845b0c7c116469181ce1a4220fc6f7083d1aee07b8bbe8b8f11842e342f38e520bca35cc20b1fd11a8e2588f4a8d4318b477a4681863620222e8c4a90ffd16a610885a8863b0c743fe455b80d21fea05fc5d1017d06b603281ac8927037c3f7447d81120234801900101163fdc6508ff5290e402436e86d50ab5009e012871501aa0b640119381279a01b4035849308fa040c34480270e2e035c9fe86cd09522264037868106261fb438c85b90a06081c0598c3f0eb60852347c6691b51181e1ec8fbc8ba70cb43aa405580aa0a222e6c18d269d172e30c84648af702240458c7c8adb12fc19880da8ab7186431482e68a77099c1744515a09600040068e3e8a1f006c018844089fb1b9431244f58bca19a430244c981ce1192255c92f00e9125e20e844e88f30b7415e446b897a0cc432c86a488cb1ecc40644438c6e18c46f2441f8a66138428a414d829a3d7c93e44178dfa1bdc37d8f3e882318e4319863d1e490bee17b8e7f0cfa3a1217bc6830cfe39e217acb3b0c622cd2177c62b0c7218dc73e42bf9cea39cc737422b822a15ea113c31f051907be0268ac083d717bc01a41e784ae1de2096c4bb0afa16d2095c66b0be2122c32e40b587ba1cf4859409f8d420364351407b8a6a14ec2a08ea6808301045168539144501062a28533149d00fe30c87a6802b005404f803f08c201b4035845d220100fe036806b013e124c00a8455007e11847a8822b21dd00fe00a84610082027c036806b016a42fc0eb8213007e01ec00a811908aa035c06581fd204e1374035806d00de43cc7a884930e561acc3118617121902d604f801500d601b424f9042807f005422c807b211201b4035809f002a010406a806f00c2009423090f321de04b487d849f092a42fc87f803f0952108409587710fc211fc24085710c8a418487681e706320b6487a407b802a11842e185cf00da01ac04f8493002a01047a890ef220629940f582ed00f60afc05a90be80f712bc036806b093e01ec87d849921da107487f8101039a15e423f939f037502d6036806b013e124c7a8801503d60bb42e785c3220629948778041004600fc070845921f607bc16d83dd1862070c3b890ed016a1254347857921fd) (q (ReplayFast.packedGroup 6 0x1674590514d8db21b6c08b46b3a20219bc7cd84370c0a438c0db86ed229a0ec401a82d707e602cc395812f055a0a8c24f81fd098a1acc19c8230a29b438c44c51018cde10fc80f50e38cde1794301873f8c0a125487141b78cde1bb41eb873f146e4d7c3958603093e125488081b7016544ee89d8e188137478496e92e9251a4bcc071809aa2832b3c4b7894313b2280c6658abc9fdf05ac7f790da99a31bcc668461d8c3a1ba289fc3d7046e07f281bc3e515fd373600a897c9983373466045e98bd209d4302405983fa07e408380589f3f016c09f4eeb898a5242590cf9f16423baa729c709206d105e20b8e52880b24ec202513b9c1614c470f50c987b607f40fc8131219144ce15d8e24a25b0aec172512b8b56050a7ebcfd70c95447634a865ea1cf0b7443847ff8e0a1ffa864c0910069174e2e986229e33163c6324ce39bc6338c6658f189d4f1c8c0fe41338266017a619ccab2192369c8738ea6984b4da444187d910ee4c3c61990f1223a30949bb46cd8d9a4b348e582e3255543ce04a90f28ffb1b8c36b85e91b5e14ac0c287fca24b1c8c35e4899913213149fe4c358e2e30d2890d121259e474c17092b0a243448416e82e3239944868e282df255944761f28c08a2330f941e74c3586ea1eda619cc330b1e30d288acf77176e160a7e1c6d90c493b8e0e08ee28f6f13ac3db4daf9b5e3f0a883c2bb07993b0612882d681df4bcc93692cb251a03bc96e4e99821a0d1266acb1d16fa2bf457782bb0f6522de86688b696b3335474c8ec116b144060fc943303f943ce2118034a01340246d885491b7940262a29008a1d30cdc1fc50cda152484c874816d23dd42a6854910102e64932854c16702d2449a803cd6d0b16355a800d41d0165396e66b8c5f1bae332c77d4dcda00e153c86c47e78fce0df2668c4172151201672d85848f13200c40293710f124da46e690011e72166c6684c29866e1aaa612cc290b3630927fad0cd18991ff636b86e30ffa3fd2878c3e50801439e9b28f38a1c71794337868f0cc609446334691a2fa4b7497486912595437e95392f307fa4ba286dcd230b3234927fac2551fea00d286ccd331a7215146a150cd9c32371c75f8cc919970aec863459d82d64da46658f970b3940f68658d2ea01b0f946834c6398c638627f7c6f30e1a05ac43b8595261e308c6fb4dcd9bc6166c6e641b98c8e06e2765cecb07ca16727f4cfef1fd140262a78daa9d3f4b8495982dd25a5383e2cc858f1b760f947074e739d3e39ca28cc5170a32094a726c7090ffd319e331869705a1318630286e50bce17a41c78c55826200d21b8c37106e600d21bac3751c992f7e5ef8c6495c72b8c2a8459798ce31842cb8c549c9b0ddc01a4b3196622cb42a98e4c966315342a28b30a0071bcc81e4ccb999632c2765ce1b1c093a9e39887370df237cc1f28e3c82d71bcc0b5484580ce2112590c59b1d95203640690cc8aa3403480185511d4d2c7e58f8b209c631c2427783770dd137de3998df70e61384686d90d9201137de1f28d0f0b3234326d7c56f1bee15926d6c3e50e320f422cecdaf0b3a36b2660ce111aa9150e6608e0b1c32150c7184cc1998215242a28e04a1b73a2c76385431e3d43662a485451cd9435e8658732a1a70f941e650cd9d1e167474c4b4d969a2d642ce8b4e8a2b01a428a50cb87ca34624fac3e5079a27d439b50c99c52166471841098212042c374508b8de6422a118c23101b5431e79c83e504b5430e12181f48ef317943368778a12b270c2cd89ba9dcb0f943c74ee389e61602729c6f51dc52d16664858f19c52c865a28e18963f2c7c2998b1f0a9a2c82706c541168d2c7e7068541163d14fe29f90c30a9614d472f4c3d9d862e0429a8ee4968b387c29a8b2a95c72d142a4854d15c52d1661e855515c92cde5a285490a9a2cda5a2ce530aaa2d1259ec5490aaa2cf2622c02921292b9e62285330a9a2b9a622cc450a822b9229fce97169214fc72b50c3967614c45ab50bb989a314c29a8aeea1670d142934ee78de61bdc77350b18c5a18dc67950a98df23b82852cc7104ce33d2850ccff0c7232ea324c5db0c91426e3178f3aa12f0ac40d344f98dee13e284ac019027e3e22848cc7b04ce33fa845c6fb1ab9405e80b8732a1131bfc843c73b0abe4d8a842c0cf0b71130e26984c301b541fe2a98b40a0f3126c0fd502d8e0a1ba40f5c5ed03d5391e2f7902c8f4f1bcc3d34a0786d6281c448485190a2391a839c27104fa00d2838c707053a41b62f686249bcb1f3c4014c379e16163c75844f9986e13e427d8de4a0d715342998b4e9d5320843c885a49c7f049471f4e739ce63aa262bcc570b163122830c0ab03f93ab62c78eaca0bf163c759505b835207da623c5890b1e311a0c3c599030d322637d8c88969b16642cd8b4c9c37166470d47998f3241562ed864a9e53099c79482e897bf163c5ef4fff8b1e3ffa825c96306fd41262c78cc4925f1304497504583ee07e4029813ea087033c2db503da6261c322a8c5511cad40de27686e8850f04dc143838e80af015c0fd5033886a180a74fc5890b1e3a7a818c6d90b0940b614b8624a04f1c1c31250258cde42b2811c66f0c1502860ab80a0a03f0a04305500da01a400a77ac5450a9215345984d618b16163c6b04e7d9cfa3bd280dc4390c0540462ee86870c95) (ReplayFast.packedGroup 6 0x25763fd89578b1e290a462c7fb0e123fea44cc58f0ff7414454487fb118a29fa3fdc899149e4144544806d149a16fc85785950a5a1fea47fc5e50cd2406a45bc3690ea1226682888b70a0622642b448c5802a284431884cd15091d1601d8745178522de44c88b7074e263a45bc06d00d6414454488c50a8222dc85486f712ba4dcc1b489c2916f032c12183ab131d22661d8898e905301ac286816d21c92036037806d0e0e409c37283a28ffb01bc31147fb80de188c33d816b15191f9e2818041148614bc54447899eb20b623bbc66722391cfe0578c168d672fa45ee42858cf20a12348c66b1f9517a633b85e88b8f01949eb43ed84060fb22d9c0652171167630c8829007d165e3fd828a8aeb013404145438c063e6c21a433987b21caa143c0f9287906de82590f0830f178c7d2409b8dda19bc04d83db04fe18141db83bb0dba1b946cf82871ed22994630409b8cde026c1ee80af04f623fa04dc4d1013504561f28fc481df023c04a84a4813703bc0db91010ade026c011806b00da032c09f82430eea27fc00a8ef5116d026e07781b7220219bc7cd809b0c061b8c2f38115030e078c01a8bb71dc5078e04880950b09061e2b78f79215e1cfc01a41158cde026c31386030bce3e6c2f282d70dae1b9430580ef036e44043568a27014a04540f184c50ade012c29b81e5078a16cc29b804b04c615bc15682a3030e0e5c41682430d220ce433d859c83cb171c8624187854616cc29b82630ade0e641f08c29030e39cc29b856f169a203459087890de6162c5ac93671c35078e33786030bca226208acf9b0c06179c2f28a27011e00d42b781b90789026e077856f036e44043378f9b086e078c08a86e30bca17fc1e2809b1dc607042c284850b6e06e60ac90ae81370f1416b86d70dca1b8c0f1856f03ca150c04d8105093e1354861409b813621ac1ca8574830f4b7496583190371026e2d985370ade072c1d18c51054e127c890809b0b2e061c62b45438dae1b94014810d0a860e8c435857587ea020c1a982b48a870a6477541e5878a0564293411581de04543378f9b220206dc21b81e309e607042c284851dc600a437683c5186a16da08ac66f0c0a098c07781b70aea150c0db80ef0ffa19bc7cd8115220206dc077843703c61bb40f28111020a043c1e280ed0e3a0e7437441e5886e1acc3378f9b0aea04543029101036e03bc0f18029078a0dd40f286d9267e0e6415683f5066e4494076439985460e8a0f2c66f0c0a00a42b786ed03ca21ac77b87130731079633786050dda226405986e90de239cc2b7866f1f360b5c2d982ad05620a8c13186ad03ca1ddc1218691101a2c842c5858f16b11a4686f86908d6719bc7cd9101036e03bc21b81e30ade1acc39fc15907891ace27786b28e230dd4726459d8b3a39ca08ac66f0c0a098c07781b70aea04542a1c7110a8638442a88ae3166e332c80441158cde3e6c2ba9101036e03bc21b81e3020e0454089810d00521cfc2b78e730fce1ff665083c48fcf19bc7cd82d70352181437683c50fce07941fa944b07330e6437441e5855a07923f3c2630cf61ddc77b8243219a2d340b58cd483cb0794775473f822a04342b786b38a4e1c241e245758cde1cfa0f1c0351f3e024404780c9218503be53291010cde3e6c07786030dc61b7437285e703c615d401a8255012202540e48a8e83c719bc07786030bce1b943718f9b21c606dc8808a27011e029401a812f0fce078c08b815302aa159473985b307e619bc30185e7144e023c30586271f360b5c3598ff926d221dc98784c501b60d4c0f2867b02d637dc86d41e585460ce20f1c12f0cde180c2f38a270c16440408681e303ca159484b41e58bce13142da87fc81df44043378f9b086e079437186e501de15d48798035012216122bac12f1dc6070408b858502aa12142db40ef83ca178c21b866f1f36438c0b281b72202072c2ba80d101a60fd42da87fd0aca14dc1d880d30b6a034404882d7030a0a7c0778a7514c115d60f285ff086e19bc6d185750fcf1b5c371852d0a6e055429345758cde07942ff84371b4604bc2f18f9b21c60b5c0db9101093e131426a80db0b6a0d4c3fe856522420ec460f857517be309433d82131d4e1af22bac5b30aca0fcc3598ff926d205ac8018877101a3b2c31a930f0b1637dc71141e58cde3e6c87182d7036e18140f28091012a445413191410fce04644ab87110a8638448048f7307060f943c587e3261e15d49bb495792ae20243798e7292af39ec4ab47e7811e024413181f504261f9c1d880d30b6a023c04881cb030a30cc29482ad01a20fd404880d30b6a0614628808f013629d44c44c33834607d23f3c7110a863844804836907ca1f9a359cb2118c6432c97941b9a5ba4c0c98492cb260e185c21081b883cb44043378f9b086e00d430290e305ae06dc37686b303ca13cc0e084950b0907963918c330aca07942d985370aca04bc131816503960ec415682a307e61af424f84c509aa19ec0fa80db03161a6c0779007101a2c842ce90030c6a162c7078ee883cb04bc08681e5212d30ce24a82631866127c0978155229a13bc0fa81a30a4d30ce277871d0e46044c72686e9098a135438280db06a6330435e90070cf63fbc7fa8f191866338c2c48e5a8d6744043378f9b086e00d409786b309e6070483c85848b3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fa7b9c093012a21f273dc3d904ee0c1263ac3e5202e43c2249cc750925396e5798b05024e2b42673d0b119ce18c46754e4f8dde26044558125129138462be85b09c1f091c126837c8523091c1484b77a81e114a290c49f08e913ee37686eb0dde33b40938bf48143383c5bb8e4f1cb639ec26a852d1c9e13ec7b985211f4a1bac2968e110da61c7c39280db06a61af419a8337014243627d2c6ed0d9e1c940498019005a023c04a8f790cc611045134f738dda152431d854f1d41396e7078b7709f6396c5988e7b96ee13447274e5b8dda152472d44fb9c9e1bac27d845d08d239ec26885509cf73dbc29686cb0da2063c29344fb8dd613ec72b4e4f9c9e13ec70dc6ed0dd6386a727c6ed09f6393c31d863d1d5d396e2aa863b1681393e3768e239c9e18dc72a4e1b9d623b0c31c8e5696ef14b470786ed0dd61bbc7118e1b1c9a133472d8e7b16ed396e37686eb1d4d39363768e4d0a9a3dcc26b8e5b16da3e7e3188b6e9ee715342a28eeb0c5a2d8a726c6ed1c9a135c7b4862d20fe3a827b4cea30aa62d0a73dce7b19da18ac67f4ef795fa099c5b84eeb8a8a15345b24ee197ca04945ce4e5b9c9a18dc3168e5a9d9715142a68b669d4f3ac4761862b1d7139ee37686eb16ee04945c0862b16e1396e2a68b749c37384436786cb0da2187c3128527053a0cd470d4e238d9e1b2c7118e5b0536189272dc6eb1cb639ec27d8eb89cf7133427d8e4c9cb7383c1d886eb1cb613ec6aa4e5b8a5a1bb436586d10c5a18c472d85450a4e055c73d84d71afd39ee3768d6e9cb713347264e239c46383a726c6ed1c9a18c431b8eaa9c9b1bb4757862d1d6d388e2968e110d961b4429381571c37061449745218d961b4425b85209c231b2c368806d0a4d383e3758e0f09f63a5a707c4fb0dda3a4431b863b1d2a13347254df78a9a2d425bbc6eb0dde2ddc0928cf48a0f142428390a69b3f1c1c1d143d386d20aec1e94ce38cda17ac32f42838cee0a0c8564cd584f619dc30247118e2200d240fc3fd062a207a633c72903f10d1e1a3939698cb1c5c3954423a002108c0594bdb897e2f6a3bbc5eb0eed318633a860a9893024c1988286986b3b845bb85351d7130ce18f82929057185c18f882a98531c14723906d0069172e25885ca984b037c03b4c1786620b625f4c0f90ba92f7e5ef92c30c264b225efc6170c2a4c025eecbdd2329286e50d918a839f466490281cf24252f7690781cf2401286e8fc81cf2411167612584b10b3925be54f894304ce25ba50bca1b142e18c450f4bdb866e1a9a5e9c3d703f12f467ac82d0978745d42bc9170868f4ed41a34b59a1c21184913428f84920b7414749cd840227340a44b4d86220d2a48ac3dd0cda245259bcbdb17a616645e84b21821a0572575c04d027d2b9e079824295cb18544ce87c30f621902571cc5b089a2a360068013103928de3378a36918b19a4462469389661a4a544c1252029281e29c8a0694ff29fc575854515c92a166268c650a8e2bba53fc5530a9a312253acae721752996301849518cd296e14e8707149f17ac3104491892215fa524c05d21e5132618984c89423163c7094a0580c651c24f8c093065a036a4f0c4a90842112a16ac10103fe06ea12fc2d505a2097c32e4865841e2192462c5e50cbd1da63b488028de30a2415a44ab81ce01da0d6c6f726e9010680e88c5008214b406b85b70ff612ac3788165033a068c1d8898f035a26b2378c0410a17142c46244ab8a5a1fec41d88830fb2035c2db84ab07560ec483386f111be2ad4502822508021f9e1f0880c8de3005437b806f00d6166c0b5867b0ffa27c454288cc8957263c4d6899702d619ec3fe41ad949e0054037806d00d6166c0b584ab24b24a5c8a181ad243512ae036861914ca4a8c9349233035b03940d680390955142e385856880831bc406b85b70ff601bc03689c3118a1bcc020936910ee4c3c80e859b06d640fc98192cb24da47c418f850b0c2e03fc10681690292093c436404180822312378c9c301ae16dc3fd806f00da008c00b813f02ca40742cd903f20a21f9c965926d032e4a9c07282012126166c3d38956875b41441d686f100821fec1d686f10a8a1c244c046f1875a1f9c37843ad875a2316828895c8de3296c38489a6875b0eb437888b393c21fea378c7fb116616f43fd86f10e1a220c3ec84010b1e28444c08709118a29fa508c8b30ff6166c52448b391660ec47fe49e18b1e27824f3c3e512e923161f289ba91671fec1d686f101ae032c037806b04862844459801514ea231438489e70b6e2a1253ac3ad0e160f1428180d70b6e1c1c53a4a858f4e05ac1918225252e4a8c89489070962185c26448b394220eb445987a707ca22ba508c70b075a28441e28a7f8e12297a508c3ad0196090c3fd80d700de140c4628707156a28142db88df044a4a5c30b92a2918b0eb438583c4875b2844462804107591da63f88a60875b035c46285b70ed21fec5088ffb0e0e0eb453ac70b00de01b40358023002e04fc2b492cb24da45f4981923902d2185c4664a6580d645d430c918094c30da41e747698ed21fec2cd89c38ff6163c5244769918a28443b4898714be1fec37880410e1a21e49b883ad138642541458125144514462708510949f19ec0b54a11878225724e1c8df0b3623024c7c9870b3626b24c4c7f10799) (ReplayFast.packedGroup 6 0xd841aa8abd156627643528ac712860aec33e915125b60aa430b92ba83c7078c034809907660724344835912862acc7b98abd01260a84157847f0c0b0aec4ec41e380d202641d981c90d1219bc30281b38dc6078c0d9468987662acc06880c906ca2b1c33b827b0c66182c21c8a1e839302646ce8068813301a40e48099058e178c66a80d101920d94156902488ff452430b9136813301a40e482b31ee6034c06886ab08fe02647d24577a1022f720e4c577135601a40e48689133611fe06880691ee6034c355802b053e11fc7f746899ee6034c06888530d4e19bc340409980d23dcc04c8aa708ff185c23f46818bc61bfc31282a32159190e33a90ac839307244d5435d811e024c36641c98c8625e40e4867506b907267c58f7301a6034404a808f012600ac04887210e461cec39c830903921a9c2c18853053e26bc1f286810d1224cc49c87ef12611a06049822d155a1a0455c468987ca024c1a0893725c62a0c2cc8a6a8c870b1c4bd45f5855618921aec0c900320f0c15880831c4e11c430540e1811e024c7c1406980d20d7407089aa8aef03441fc44fd8db613f2070c3c3077a00a41e080e115d600640648083011e02440fa84cb15cd03861e082ab01c20064064808308aa1ab411d88e7003200a409c88ed011e02447bd8a1b17ba185c8b786430f621f0a2add1890bf6464a0e3c095012240c2070c0e1019200641e182c7077a020c26580910cca1bfc04f808f00522b9c57581f511ce266c0e38aa30c562b2a0e3c9a5011e02440fa862b0d062adc48540e181c2032400c81a508e6020a070c0d10dd63e2c0698095005a00a4049802b01224d8c1de82ab030a1c8439d80e1171a072433085830a520de42fa81c686bb0ecc54f835d158e18ac5598707053a03821aec069153e2b3c04a80930ab6199c3bb8661156619ec31786f9143e020446e83a706ba280c2688a8b044a31d44ec435d810223740478019012600ac1b0835d0996250c1448a8b08e644842a38a468ab701a45678abd037a156c4ec83e5074e15da340c68725a915de4ec82b1011e024c2bb8359060515de049894312de0aec955455b87f603441fa41bd8756280a0d9ca710b16291a034c1b300d206f41d98ab2837b06cc0de862f0c560ecc5e141bd87662a7a0d9c069036606f423fc0d100560a7c0498091226e44241fc9139079225e2081c58b14110266068802b053e034c04986450d56026408181bd8c2e266a081d1370c8e451204cc0d100560a7c04a8bdf133501a6068806901321c1c1fc40e181a603446034099837a038404c814500d206cc06881030dc614ac1fc83b3012a02445388a5d0a1a45ec2bb91168207189403480d1020506f603480d1012a02442c286d90dc61894081c29d07f1026603480d3012a024404c80e11ef216dc2c286d90dc6187c2688fa117b5038606985b502062a7c2688ac70c72132c50f4099813201a406893b6813318340d98095005a006404890ed220643fc2bc84af084211fc4119413089a115422c844121f501a60d98069012a023c042809301221a241d98185124a247c62880e121da42fc87a910321fe15e4257842108fe0c6c2bc83c9104e209406387cb06b61e1435c81bd0132003c340410381a616d454985b881c30ecc0c28925041a18340348095011e021401480930122040c8bd90d5222e453c25483c90636156c408941318da4f0ca0b8aa51ba6038489a81cb03a644a43bd90ea8ab702548bd8421095200b400c844d08aa1164220916c8207083437f860d012a00b400c8093012212bc28681032226452c1e4831b0ab6114c228841d08aa11048b4455b812a024c8a5808f21a212bc03480851022504c6369417154a038c89882ad22b1040e306808f0122156c40893c3132a20b486083c902061ae24cac55b102a4d2c286809301223f94885482d8c1a156ca0984af041a01a406980d1010a024418d882d282e038c88682a7171e188a492c60d012a02448b0910f123e43e44169164923f1bfc48f873b0b864d8a48fc09501a600b48008091039120b621084a90af241942ad46898c1a06cc06980d1019202540498acf13561c1c4ec829d08ae0ec48138a030dca0f941d19161228e44e441684a9084245bc2818b7688af0eac163422d927a2ae415d89d4836708b422b891f03c629c404891110126452434489d903660f248af491f81a21b64371862510d224920d9c0d113b20fd40d98991123d24960489111012645248af83c913b1115e1e083bd0766249430680912222024c8a480d1003200ac89e824b22de1eec6368995225e0a2416d8456932b024c8a4824b0122444404790cf01a20b8422bc68108ad24961d980932292023c15382a322ae0c0c89782dd124908b606880c9005200ac7e58ff5132a0f041e183bd07660d1414f90fd227a08b47fc945522453fe6014801902ce04fc872422d812645241258029068a43f40489111045a0fcc8af49959ff20ecc4ca4ff98c560ecc4d24ff5953e18bc3158bc3943e13345634689959e1a24069809501222a2c0e48091222202548ba8bc30b3629c452e84eb0b0d3fbe8bb861522793f2e55983b313353e967b98093229202548b891770c8e2af44298aa69b4719d46d14bbd806600c41bc47ed8ce61fb25dccfa5177a163c5dc4fa58b22164c6de484d909a2f922d6c4850b5a)) (q (ReplayFast.packedGroup 6 0x1ce407793630b860f0c2b383bd07820ecc0d981410206165433387150dd61af415a867b0d2e0fe428c871503c606a402a83dd060207240f4898b175507a61f28bb880ab0f7c0fa849f13d201520f1c1c90b1e073c39b888f0fe2078c5308c8c83c72c5c6d88c9b024a2d620e7c3e51a1d07262c78d24837b16d445480da83671ce4077866716f61ce49b185c30e2a1a5c34a81b30a2e1d8a0d9c6eb04b20ecc14f41418b8603e40d19028827303d42ba41038e7203bc9b1819d071604f40f485c30ace145c25b8def0b6903be2688701176d02661f28d1281230054010c3b312f9006600c80210b1616243554069979a069a010c0210032162c3784021804215dc00c4021803201a431e858b0132132c504401980420edc00c4021804206cc0e44021803201a4047802d004208f45368f730cea18f45138439141d0086034802101221ca433a86f10b26163c0778f6d1f562462077c1e300d1024604880950b061c5c37780690e1603bc395932f0e8503be04a80930122161437189f707b608b404c8fb10de1006603480d301a2032404a808f00520064049802b0122040c0de814118ce04e40fc8bd31eee16141ee86e30cc606cc1b280ef045a073c04c84dd05120b1c2369120845b024404a85850dc61b64034870b01a6034426586a70c3e285c31a863d1559040e08181bd837a04e20e7c1cf0a66151452841cf944a14e451741bd80d206cc0e781bd01de132c21c86f10b1e078e543863714f906f60d9802101a2032400c802b0cea19e416382890cca22a411c81bd06ca0c6c1fa83e506b9073e04880950eb2160a09cc13903931344515413980d208f4536863d0c62283c4458a688207023c04881f50c0a023c04881f500d2040c37881390c6e0fc209cc08f012204e2081c08f012207d408189190b262902081cf73011e02440fa806901a6034431881030d4a24445538a3912ca3dec1608647024e2ada081c0690c6218f4047809103ea1a242c981e2804300840e786cd00d2275431e8631136a222c4e5402180421b340e48456804300840e781030c0e01a43668f73045a18c415481878cea061a154c08f012207d44888aa71f2624e2010c1030041073e36687210cca040c034808f012200840fa86f1055206f439186371216073c4654723811e024401081f511ae073c48c47218d9a072403489690c6e257a116c08f012207d448c822d1ef51bc60348a410c6e28ca366c1030d99073e10d83fb00423dec01080d1011e024408f91f507920fd44c5414d829a073a1d7c27f20490726081808f00520064048837b03920ebc30246cd811e024401081f50c0b18142c985910d571344517460591fa163c26889048583025404780910582181493d81d72365181604a808f01220b0490141c986f6040c03481c90c7a18c430286ab011e00a400c8091075d1aae34485930b2228242658a2e8d1323dc44589108c0b01a40e4863706f6040c04780290032024409f8a3303ea0fc62c9890a83c7222c50441c982060dec04780290032024409f8a41027307d42c989188207078c09c86050272078c03486370c7a040c1f8823c820707240818a0e839319d40e4445780d225a431b863d0c62257c4a9888b12c908f60348a6d0c6e298a09cc4570192134412181390479115e06482a9048613440f180690d12115a0dec1bd00d11a2606482a904760f6c12186ef01a60344016867507ea4004998466580d2271c31b89d488af115c31b860594da15de2c58a4088af298c1f8c58b14650c6e0348acb0c6e2a8a163c069127a18dc49a42a9874a0b1a0f1ca8f0b9222a20dec9ef0c6e27ea0d9c4d111510086010808f005a00a400c802b0276432409f40e18cf24c82034c069077a01a41d389aa81bf1b6c372861e80d3078c03480df037a0384268806901be3ed2070c3fb03c601a406f807101a603440648093158e03844a18365068206cc559862b153e3dcc55e86a50cfa181496841b3803200ac383829d1fe61bc2070c06901be2b1c1fd81e301c22a7c3158ab3053a06cc81340e18cee09ec07090ad0d11078e03480df1355071e479866082730f5c62240df80520ecc1e183450552115c06880c900320fc40e381390476239c04a808f010a02440f19185240647fc90091f501be00dc18d820308c212a450241c780520f0c04780190122071a154c3c3011e00a400c80910552071e0e383af827e07d20e3c457019200a41218a930e7605741d993bd26c61bfc33281c7075d11fe24e9330836f0da40db43af803200a409f83af1186162c45f43af81a2034c355809501262e244cf42a988ae032411d88e7003200a409c82a9075e11fc1d988ec88ff023c0148091039e05c47c283b306890ebe1d988ac855300640148139012a023c04882a90aee0b0423083af1172157c45f858f118d0ebe1e08461075e277c2af89e50b1e27b21d7c0d1011e00ac10d918701be00dc1d98c4f0c1a185c14f9208855300640148139078223c4068802907660d141f881e307920aa20f1c0931ef6482c0f191e68553023c7b0920d23d2078e0b688a2813319d40f1406981320ecc03441e3997e072621c80ee80d301a40f180e103923dcc06980d1157a2acc4a182a913b20aec35589d9140603440498acf07ea1a1c1f292d485530eac04c41e3839202640348f7301a6034404981e3075e) (q (ReplayFast.packedGroup 6 0x465c8cd84210af21184226856710224634a1f86f109050c3e011802901b61d1c014802301b603747be8f7f0222043c017829f0a0e4674258860d021a461404480c128be00a401180db04d707fc0d5c0f9230d03060178f7f1efa0c3c22881ab233a186c14f80c12306043c088850681830c3c13581ab233a00bc228861b053e1a748ca80c101fa18fc0a4c865029205448cd85030a1216dc8cc85c5068e461a31fc029061e008c13581ab233a00bc228861b053e1a7406d919501724d2c3b5862981f203d48c390bd02da187623093988c371144153918f062a18fa0d5c1ab08a10d8e3358c2a84d71144135919d03570c5c0d5426b897211441878023005200bc06d82d9231a0c448c7836304d61c821b1c3630d49141e30d861c88a3462c108c313231e0c7c8c8830f27890646108815b072e464201fc3210a1a18643b14011a316091c8ca803f0f7e1f0c9a58819002206448cd85050a1a18a20c8c1650aa10046258861902ca114c2288011032215448cd419182ca010c8c181910a0d1b36195943c80eb03940bc80748c8319ec31145b3831a4ef22a8c605232a1b348ce8613096201ac25b80f50032036c18785512332170c00791870c820cec074882308b2464c2db84950a06146c8cb9183084216cc22946cd80d612dc07a801901b615448cc85c3001e461c3209195066a0cc48c5918d0b6e185c8b785030a361b348c1455181ea12dc8ca800f230e01ac00c845d01b60acc8c780e91046154419a83312322462c8c6820307fa185c8b787bf1e6a1e343ed822f169a16ec35684dc904746548ce8613231e01ac07a801901b60c3c41189f1054a0a6c8c6830323120b746204823a32a467430984b1001e461c8c780e92316188c5718b350402063c8c147efa75645ba3d8c61723151e9630b84610a1a20ac009887a8f43465c3c9c65905b11d2e07480e7230e003c85e4665862e1e9231fc3952321125e24b91928aef1e4440a455b8a1a11421a3c16d050f0aac85e41ab854e463a0d0d0bd23220ff418a80e50546462401d834705b60b748c682570e5a0b4c8ca860d0cb2313c8cb404fa32610742bb400f855646548c58617034246643a5919308b21074332919b095e113440b93ab22de4634007804e8343013c8c5801901e601ac0d0919308c612e48ca841d035646346398331232230e48cd84af105506ae8c591950c2e013c0d0919308c60064079806b050e0cdc8c8819f0ab645bc8c187c31032125c28185051642466c8c28a7307f606aa2adc2f90f8620642848496809f013c0d0c19f0361013e8c5919d23261e84027919908c60ac43c9404fa33a1e848c586150342013c8c4855b0f26267422a87c30f62173c31f87cb8e1615ba027c04f268d1e8635786048f2746242ad8ae4801f01ac624400b841a01940059417042a3cd4007400b8012002c81c477b861e0c9c8c5824b0ec7167c5748fe484d709ac3a3c0f5217909ae1248263232a183406e803b08c201dc6278767232e03ec3c0918f05ba09ac24a855a89cb139403b472386220b7442a83468e430a8c8c446f18c8a0b62366c7bf2696053a355c2b12311052e008801310da052a1facf4f07ea1a8e28c91968d2f205440b934b2756052c007c00f0b3d01a60c9818b00d11a26272829282af12e42e185b680d3055c0a9868901ea01a2344c06d02ca46640c790bd0736462c8ca80bb018a129c22f84a90962465c8ce809501b60cc48c6824b051a13949cc46678736462a213c427155519967bf80f3034217141148ae707ae11cc99a89270add190610081ff230646140c8851b164118a68c181912331181e007828c8c0b0acc8c745c18c2e167a2cec2dd069115de30991930ab611644f987930c81159e30984210c8e17447aa88230a1a1414a099183233227cc22c8461232642f40c881b08aab019c3c2881d018e004c241440f8116103a2a8c06b01ea00644424519892a464a28bc00100162d82283c45d23310fde0c78193217a117c8cc415b87ee461c0ad810d230a08249ca919087ef07fc101918523223a64283918b06660fda283c9c9282a46348ca8e99031e42f40c9919908be140c0b2850721d24672283c59d0d46001c6134457807e46521fac619083a12c422943f19bb229821c0c3dd0ee5028e1ee80a303f90d762a8831b96623bd42aa854f167d0c062a685531d410b1e33983591cf50b063d08e368133026469440ef81de2c52154d03d1b2d0a260728746847b08f417082dd234908f68d082df24a108e653f8a84845b13ac6d241e982da053a0f1cfe321463f0428380a08393072430a86172155072682c8613209906f634a8a4e83672b6c5f08125172d03be81b8b0080ab1bac39c87150cce1cac2ca86670e7203bc9b1852d0b8606cc1d983c1078606f40f180550392352c1168b411c2608940f4422d845a38543178e02845b07a41128b0483d317044218849261e1f642038d4f06761be46fd86bc8393396475d862f1d6501560f1873901de4d8c2e183c3077a14b402a81c883c71ce433384f50bca3e6c13d82ad14ca1af20e4c1030b1e164c6728e6d03922fcc1c083dd1e9507265b5812519c9040e2c78f0c80ab1ce407793630b860f0c0a081030cce01540d8804b0d22129409681f50d6506f634a85eb0c51015639c80ef26c6170c25b809100aa03ec1a981bc80ab) (ReplayFast.packedGroup 6 0x82e25d8e1082b7043c8cd8157007e46148ca8031230601940608023005230e425b918701b6080407a90bd02da056c28185092332170c2d885710afa2e2c8cb415ba32a00c48c180c101fa0e7c28a808d08b61a8a0abc0230052037414a410fa32a03f4018918310ca1e5c40c810f2316083c28680c1054e055c8c7844b0e96003410a41578556118485e410f82b6463c8ca8219233a1864087820b02ad043e8ca8031230603f4192918d021e219210cc15b231e00c48c1820f232a143406080fd0656141c10a8207805e022c04687a1231906fe30c806682b71d2c0abc0312306083c8ca850d0182052630b806798b62a34229403f80ce00fc8ce802300520cac0a480fb01b5052601f84b92339019e8c780670292462c0189183004600a40ad918f0e9600fc8ce80312306081c0449195018203f410a85030a1a14248cd81572331056e25380db01ea03e485e87f7230d019e3a5803f233a05248c58031035245348c18207232a030407e80d9066e0cc48c8918d0792019c10c81bf095e15c48cd85b9287213bca01403f807e463c3a5815a807f087406c91950292462c30c80312306081c07e8325065246348c8824b0ef60f2401f85030a120c748cd91990f764f0c17f81be82b7465425880312306081c06080890292056c8c5421da32a12c40a4918b0c3200c48c18207011203043e2820ba32a00c48c180fd004600a406e80db096e12d48cd86c9232d05268ca8031230603f40118029029203743a5918f064e427c366834f096a46748cd91970c261b220a4c1a9041608740189183040e02248ca80c10292467415590bd0c26517a0a4c0890062460c10380c100ca06a4105821d10424d2c8ca80fd10ca466c25f8148843b46540188023005200bc25384b1095e46748cd8335053e036c1bb811709e613bc8424219a32a00c48c18089040e03f406082150a124664286919b0b8e059403283e3035e35f49e1892b07921dfc0e583ed07f608748c3420b835246540189183004600a410583350a0e086425380db01f218a407a91870eca42f49c6882e843300c40d4820b066a141c30680312306081c044919501820aaca2f90bc8417453406f861f0dc6045a0ffcc2d2325055628b87c4821f2ba48b7410d854e462a033c7a31e6a092c1464031a32a043c0ff919d066a462c198918d049603042e0810f03fe467419a918b00ce04348c2833723220cc48c683c904960cac8c7874b02aa036404480c101fa00c43dd8f3518da4f0ca0b82c9037e12a4322820a83ff08643dd810f03fe463c193918b064a46341258456843304348c2810f03fe463c1949191064a46341e483272316092c0aa80d9018203f40188c6d27860b240df86450c8e082e2b893fd232d07fe8ca81ff2316082c85e8063021a4614087833323220cb48c6874b02aa033404480c101fa12c41f1870f0fbe072c10c83fb07fa295c8c342198e961992105c10d230a043c0ff918b06664644196918d07924644007918707fa1d2c14782a5231107fe1a3874b02aa04348c28089018246540adc6190f89055608780cd021a46140608023005202dc10581ff0412466c8c39191110a003c199919d217a462c8ca84610b95043e8ca810f233a00a4011815501b60374187918b021a461404480c10c3212c407c918703fe1f12087c0290046055406d85671efa3dfc08781110696464410f815b232e183410c919482b719540ad86e8843f00a4011815501b6135435342198052008c0aa80db01ba0c3c8c5810d230a0304254826b01121f120adc3a107f105560aa815b231a129c067834b23220c3c8c5810d230a03040148445096e46548ce919b0c32082c207415586964644187918b021a46140888507233a12dc25a91952336161c8cb86190af2086485e80e701ca463c8c3840d0b664664282845f0c823b247308155098e1aea10cd185096a465c25b919b0af2467400781f50c46003c8c380e9231e462c8ca861917d6087c10c82af1dd22d6c8c484c70021056e1a5919108a20e5c0ad4451896a04348c2830f231600bc16c9197094e022406080670f0a031c3229195084212021a5c30f2316019c08691850112030407e802f04121144283834b06b6147c25384bf097a1e148ca919b232e031c2bc86b908420f242bb84828a3f0d2c1ad84510a0e04348c28209061e462c0448111021e03040178f7f1efa169c30691950b52463416c851f0c8a19648cd9197095e15e42aa45a98412030407e803104960f24207916f037e12a43dd8571232e31b49fe86450591147e16c86570cb21ba42c2851f0b71169e22880290046036c2b3c4d50d510d2e228810d230a082404480c1061e462c0338507104200a401184a701b6159c8cd87dd0f7e00bc07c834f230e463c1fe834b0d5a465425491970d5218348b787932319159e25791948a0f008c01480dd28791146086918504120c3c8c580c101fa008c014802f233a114406e80db096e12d48ca919b232e186439785790a0e14148cc856710c2209434985d10aef191416c918c8acf12dc8cd84b5232e15e405d835b0f2206ec2d381cb0b76087c2e691868a0f3d3c2bb85a888a346741a39195061e462c30c810d230a022406082090f890d1e2589194861f0e6c8ca8f7d1efe0444087802f053e141c8ce860d021a461418782ab217a12c401784b5096e)))) (q (q (ReplayFast.packedGroup 6 0x117c03a80772732462401e803f04a6109c8c940698626001c2578069040a06aa034c00701ba0522033c00b04d246540b2800701ba003c85e80670eca1872033c04f02ca463c281800701ba003c85e93b907ee064c15189e1233246248cb939700e201e2006c4af2772001c06e800f217a018c229800d01f202dc3f2404f8016058c33391950c2e010c8c78313001e42f48ca800b02c60574034800701ba0fdc232404381f6001e0039194807f002c0b283930689001e005803f0186013c003850302ba01a40b1403f8086462c30b800f217a00fc189874b0171001e027806d00ce12a4003919680cf00fc021918b06261d2c0a44007801e42f49f1800708b61462003c03f0086462c189800f217a1d2c2e5919d0662185c8c6916f0f864f2c40c8765089e001c255404f807e010c8c58313001e42f43a59183009e1834033919d0972006423080b9102612bc8cb919b0052172406080c72322221420585b720ce42bc52640c798661efc9e5934b0eca3f7c00184aa818317242818509041646640a081a303f608a2033c00f217a00fc021918b23060c4c3a585cb096206fc22f85030a1a46645dd919a809f00fc021918b06261d2c027919d0c3212c417387c4809f460c01f804323160c4c00790bd0c2e118417384c91026203c8cb919b0052013c8c6916f27961d94033404f989211ac2668a128087010c196918d066a467401f874b001e42f435782a323120b1402786470fb6465c3a78067892a07fa021c06f27c6465c8ca806f0086466c25b801901b5010e037803f0e96003c85e801901b612e48ce8613062e010c409404f86221672021c191041e460a01fd18f021a00fc30b9194807f003c85e803f232a1184037918b00da010c1569189052200ec272403f821a013c8ce8019001e42f4190806701b600fc8ca84b10171019e190800f217a03642538067232a02e6230846480cf003c85e8067102e4eac149404f803200c2008c317282d003e30280f50032003c8c3806b232a02e4008919d0972036c19a8331066e462c8c6919122de3cd43ed84790d5500468ca86af0562462402781b108de0aac00840b981ea006403586170c26462c8ce8335287902de102918680f30a8c8c4876d0fbe01e48c880b923060e6c05b40b98eca01e48c8938d041a053c2849194816f1cb48c680f908f2461a03cc0cd0546462406e83950e5a1c8c8c640758076037403b40718c1a125424b4043a32a03948c391830182010c28481a32331010e03a918300321d2c8c78071007e465423080bb016e02e4021919b069e01bc8c5861702961a5c226404380ea460c038803f232a118405d804300ce156c03787b08087118440a881926961dbc021800300f1030603a9183003201c401f919508c203948c380dd018229cc12193bd233614a428688c1262a2cba060c74b231e0394209918680eb03948c3874b231e059471c8413277900fe85e874b231e0cac1938325233a462c8c6861522de1f0c40c9195007e108420e86a280cf037400c874b231e1b348ce80db232a12d401f8421232d0196336830c807f11844f9403181f61b32014d187217a05b405d80c3018a00a40378945231500a600c802906560d3a014d187217a463c0b680bb01861fdc8c5803123220ff403280290b76170c4e6822f2332000c3d7874f232a118403a4029a30e0ff485e80290186129c7bf8f7d0b6e16d401f85030e1213ac8c281e904b21e540d7877f231a0b6432b83910f6d019685e802902da068201fc12d232e12a48ca4031a30e42f43fb918b10d200a619a87f72315002e01480230062460c8ca803f230a002c25884af095246748cd91970afa4ca409691870b86130c2659199066a0cac0b7918b231e15443fb90bc801700fc8c280312306030407e80230052043c8cd80650016019c8ce8207097e036c07c818901ea461c8c790bd02da0f2a033d195018e462c30c810f2336002c0ab80650062460c06080230052019c1008c39230d002e03280c7231646540189183018205440ad919d0c32002c8c8832f231a45bc3e1881907e9054603280c723164654018918301fa02dc3a5918f06560c940a8919d231a1e5430c87ee82b701940189183018203f419b8331232246341068ef080cb031c8c5810f2336465401891830a0614248cc80650e96055c8c780d90b860cac19285b1233a463430c916f213a0862032d1950062460c28491990a06043c8cd8023005201941009187187203647a94065a32a140c063918b00ca056c8ce82070c2e030406387c52315056e03280c72316465406086190f8a043c8cd803f230a008c014808d232e12ec2be908501b50196087919b007e461406c8065011a465c2be85b880cb031c8c580312306019406094171e6a056c8ce833105f246320add1950182186414940c7821e466c0ad832d231a0cd48ce808b01820c9c8c7874b0062460c0328333232208343c280c70432505c9ef80d901fa08548c38df50ff20a1a10cc03f230a46542b8857d0ba2465a10ac15b065a463404580c1064e463c3a58031230601941999191041a1e140638335233a0364087919b007e46148ca82150a0614248cc85c5041616c48cb85710ba1085600790bd02b60c9c8c7874b0062460c1999191041a0cb48c6808b019a043c8cd803f230a030407e839f02ca38e411481c12651) (ReplayFast.packedGroup 6 0x1062ae855f0081111606b80d500de1bfc60344358ce600fa210c4cb0ff5105e06386e31b49104645984cb13b9103e2a0936880af016c02b440d8cba198c1988bd081cf088c48380e70301102e131812a87ef37f431c8db887eb39c47958a0b1e8101ce3848527215e1b7c3738e530e2101c6039807087df1c5c37483ed89e613c401a418b8e7613ac38085ab03161492194c5e5062b0ca40e142bd8b263b0a117c2bd062a08bc3ed43e38cda17cc167865e879314cc706411789e6045a1d0c0930ad90e7e0448840872b01e456e812715f50e4e1c98395162614cc58343958a6a15346ae4393960a351c2a08d54840b31c463d862b18d5080610282008723211c3c7434f8db61b94310434b87ba0d2c268801086970f745ff834f17b20d2c31c8bf486970f741a78bd917fe18cc1a5434f87ba132c008434b801e2fea1a3c48d06c50d160d4876908010d0e2c48ad683ef09ec1ac90230d7a17a427a849f03ed0ce6870817123d10cde5a483338b262b7a197c58b17d90c967b28802831717540c5832486531a7c61542c5858a2e7a193c26f04f200d2162c2c517410c965f4823b0ba90c765fa863917fd0c662c68e9c86230c44770811f023a3322188cb4915be049c57e430f87ca320217fc11d05490be66f086311bb90bbe6e286311b810b562c88bc0859328b485042c587ca2eca15fc59316850abe2c78f1c854b086c0db429f8dca0ddc8194207840e4da20a1c5ab02850a5615583a285270054809414389d6050c61085228523098c3c541cd839a43c2147c3e50f4d0a261f28a60850f1b9436d86e10dce3d643b88c170c4108a6112822884d71bec71a42158dc63f0a07dc6790429013e33c804e81471c14051400781f6001a134c715122900de01b8c2484b31c148364257839a0b52125c70b0495094e33489e884971bcc20b41bf837e14fa11ec54520d504e60cc8138845f4f7c79a8607179108a6878893b0321087e3768fae841b094460b420b87ba1fb2034c0692092337a034c20d041601a467c421d897e1a9a10cc11920b5085621c878680d33fc40348637111633a2108c33b120d082e105820d99f60ecc649420b89ae32dc385820b013618ec674420b9732164c6624207927643c2102c2051e761a1c7a042058cfe1a0c79b42019e7e3d1c33e8f4483ff251c2c141f7982e0c0a0f4c56909ae15aa0e1c6630cba0cc435441bf837e14f459e41bf837e15042a68e4a837f2cb42998b2e8367016c220410d821a08f48d141af87620e9c09e41ab8bc63e5207bc0f70485068e2938105216506862eb86bf1f4e197a0c9c0130dc637ba0b1c3e526d21e9c44185bd02c506462a9936882c71f64878415b9f2e4da20abc8d110b505461f2836a829f0db4439414b8c7218dc74541499b8e163c6f141419d86163c78d412d9e3a163c762412b88723182087c05b003e1102086c097047a493c171925a806700bc0198da30881042e09b813103d503f60d980fd023e049c57c40fd9686047466140f98cfe4152029c1f900a607da06ec2bb19b10326085890c8187192c7c083cc800b001420880c30c7618d479140c38822030c79740c78cd641d2061c5f70822426a060c03305a20b5c198812a817b150c7cd8d9b086a407a05cc3dd03ed02de14e8622814717b430f407b8cf200fa03cc079023e04945cd407997c60474663407380f601cc2a685531d1d01d67758f6880e701ec769807b0a8e3a5a038c07116d22d242978b5680e301c48358b3e80e315143ad406999e218c467c40678632103a031c1a90792161423b8f42809f1c5c01f404386860df201fc6ef067100a64028580802712344fb4011909a164c715400f8cee09ec856400d81d20042005c1d7103d00261eb8418800f0cac35b8364800b0afc35082ef1d0d000e2438362800300148c5800d2306003c85e8003230e05b4000800701ba002c021918f06220c548c69191232a095c230939900121d943be91848013070c0518772800b0844000c001232a00348c18007001e12c425780f9233a00a48cd4001800a462c009800d2306001c066800f217a00040b69187072a2ac2000c03f0001000e07c8006800300040069183000e037400790bd00c64e2400185c6800300348c1800701ba003c85e80bd000200247ae8072800b004c00790bd001a460c002816d230e102c0274005802600348c1800701ba003c85e806707f600143b5840b0f1a461c10082890b2208ba002c00701ba003c85e8073007e000400240678026013e4358006807f001c0069183040206aa002c03f231e00348c1800701ba003c85e80630fca505c9c488450eca3cd400293990b3e111c8ca403f801a460c00380dd001e42f407b918704022512009d191000e004c07d918e8027004c0449185001200348c18007001e42f400580f9230e0ff41f789d0802700348c1820d000e037400790bd00c61f94a0b87ab27be00348c1820d000e003c85e800b01f203ec8c3918f105e0ff48c283ef0511003600380fb232a463c033918b0626013c281803f0eca4ee49e5800d0c2e167c009844e801b00fc3b2918f00ce462c189804f0a06003c85e845f2332185c28d800d233500fe00790bd000e0374005803f068a05941fb9398807f003c85e918f00ce462c0278503000e037406580c900163dfc7be870900d2466c28e851b2332)) (q (ReplayFast.packedGroup 6 0x4ee9e587650955032e386883b0dea295205dc03700ce104401081350196008c3fd8243044a02ec41e804100420a4c296841100de01ac2c78a350dea07a205dc0bb0b1e185c51a40bb80d641ec891403780ce04d420880cb00de01ac05d87fb0486089488d8169241204d4065824300de01ac88d9293008202440108293002a11b4948803d083a00dc3b38783099a1c2c218862d08ae2aa201bc1350196090c0378091052611b4948806b2236403c06b8015004e035401b8c2d236e4a3c0da89c109321cfc1b240bb80ce01040488021052604d40378557277a170c26b813b02da4a4c05d9296827701bc035913d2286143452a863114b103161d3898081770a4c03380bb0122155c2dd8041004214b400a820f0a1a295451186f50e1a21e415c80c5024a2564073c3a7130d03162c585a51072504c444844b09c6140205dc13500de4ef42e180bb02da4a4c2579296817701bc0359143095e44f2033c41100ce04ec0484067852601bc0368067026a4ef49224077874e265a033c4110082024401082930a5a039c0aa8067044a1fec2ab8a55146a20ec37b84e110ee20cc20f84af0a25019e0aa80bb018a019c07382930a5a00540bf88810ec205ec01c868900ed05fe010804101220a4c2968135019601b40118017107629544cb8557074e28d4121813f12c204948f2415580ce039c02082930a5a04d400a80cb00da05540bf82432496132492382ad2486091c0f9883b10f507ce63c841082ff039c0338155004210440208091052614b400a855714aa28d441d86f710ee20cc20f84c9120d0556208804101220084149852d002a089411182170ff605542ab831f062629543ae883a80cf039c208804101220084149852d00da01ac87e817f044a1fec2ab8a55146a20ec37b84e1110621dc3ce883302fa144c08c84af00cd05fe020809100420a4c2968135019601b4035817f21de1e7412188830aae20ec52a406780da01ac7a890fd01ce035c00a8411004e035406580250426088c10b8ae300ce0c7c189832121ea43e487b910507021ad417881fc81cf01b403580e70c2e43f2073c41101ce088c09a806d004605cc0f9803b0c2e47ac41e925283e7005403b87670f02010409a806d0046005c316861723d604fc1bd883d24a6091c13640e7852604d40368617277a492a020c1350526008404881f30082236c0738a43024a11144b540418122010414941f380822aba073c09105260104048841101ce04d446d813b844a1082073c29303e6024414980e70ff6157c09a806f0046005c4d383a7027e482430b920e81cf024414985bb01ce15744ab40e7826a142c14940d781220a4c06b85570ff61644048829301ae155c3fd858f11f1035e048829301ae039c020891a81cf04d4149870b0ad2132c04840d7826a035c2c988ba81af024414980cb026a08ec1d687fb0abe1044010806f00da086c2c98a351486288c06b92450c2e492a06bc41125ea22043b08021146a1bd444e81350046005c09d80cb04760a4c296801500de01ac0a38981074e2554471880901ce4374904920f08921d12048c01501220e9c4be4091802a0a4c0488135078a01b43ba856f0ad6162c3848a0d0b563f42010c0d704220082020c3bd008111161d389a68423108410883ad852604d42dd850a8423035c149855d0aae257206bc0d7052614b400a806f0c4619ec1088a4d0b7e16540b58a210aae270a108c06f0c4619ec52f900307c220344c341e984220ad206bc41101ae0f8440689e71359035e03786230cf60a4c296870b200626b409a806f0c46140c06b80d50e0e07a45c6429385260eb4037862301ae03545c684450e0e269c09a844501aa01bc31180d7171a1c1c1e287050d4e113456488d314b2150422d444d8e0a04d422f8465089a2302232c1350a8214cc45d445f8e0a1c1c22d8637154209fc27a445b80de188c33d816b08d6263c21043ad8526117c1d6845f0766265a1d6c06b002a284c23a8aa90872115c548429388be04d400a806b075a0a4c5108ab511be11d426b87fd0d6e1254232429388be04d400a829309ae27fc3dc8a1308b611ae03786230cf6005480187e712f90a4e22f8135002a032c037806d00d61fec12184cd13fe1ee41498a130aa6188c823924d224e4a8433d816b200612bc3d24465826a032c12187fb08be0054208822508ca154c2a38a4288cb01ac823912725424a9494d84a909910eb600a87531426135c1d6445f88ca117c39c93630e0600541d684d712f9117e232845f08d60ecc4c9446b88ca0ecc31589a088cb117c2328a9b002a28742358ac309ae11e2235c60d08ad117e035845f08d511e609a80cb04861fec208806f11b6290c112854709010eb69b583bd075911ae2328021802a00844ff44658c5a11ac318846488d704d423587b909ae4012235c1350822032c235877509ae1fec1218553044a11e48234481a52a11e630b92a088d7134444c4465802a01ac50c8a9508bf10e423a445b8a9a1dd209ac3b1026a373222bc6370c562aba229c33b08a30f740578679061904d609a81a791d2164c4c041359ffa158403684d7134204d44c390af0786269c5268631132d04d62288ffd0ac201ac0368233034e260409a894902321bdc299937512e911461e189a6889f14cc6c842f185e20d9221ac73d086911362a685411445) (q (ReplayFast.packedGroup 6 0x18c41d88b6d1c6618c47938443083a153475540498e1618f41d8804902962ccc37983a71966388c01b8db2809301241e2807d8aae01763848019053a41c465080b71c8e17ac0dc8893006a087403e832b08ea017415a43678a8214cc5a041ad8dc6409a0becf3912c62afa024c049049606b41d88b6f02fa0e9c67541ad8c623b5c79383ab0c6238cc1d88b6d0a821074221404980923b641d88b6f074e33ac37b817d9d5e051601b8de880930eac0248e1300920ec45a081451d2236fc2a0841c828b3acc024c413075615341d38049194a387409281ad1b4101261d3829d0e0e10542a6841d26d2220c3ec88810ec221dc419887905721bcc31e89c5193a37240928a8909c20fe49ad88090a020d9c1f083e707d201241d181450a2605f42d08a04883b0f941fc44158a9a33bc76e8125035a37b2209c3ab08260ec4592441387622dcc5a8853307f20f9458c43c5878a3a841d38cdb1e1a1bcc1d8841196c600dc6ed41178382045a204c3e1140d0f161e2858f1d5d0f161d383ab078a18c4203c58f1d5510162c78b4087db3be41ff43c587620fb482f86f3078a36846528b25006e384a1e2c3c507ca0f1e2c78dbe878b0f1c11283c487f34da444187d920060fbe35783fe87db151483f43c7a0064da43578404878b2dcc80183ad8cf602da0c4c18903d50e862cd853902d50e0673483758b1e39520c0c4ed03010dc619d83e100110dbe131845286db39ac2c78e5686c301846a14327844e2f62190cba30b2634ca127cd330b1e34e2030c0611a0e35141df86f3049e0edc642431f891a3dda178c58b1d510b5e1ee8bb4806f153401b406180c235146838d1d09a20b5a127cd33049e00dc58142d7a1b2058c69c429f85761e6207cc2bb01f100263a0823700110a4e2f58012851b164c5d1426d8cf60d1a127cd330a9a2c0a030c0611a75052e73b814b1d11091e69982318b1634da113c5931cad084634e869f017d083e68e900d1a89080e7ac82d683ff0d341ab80be83e706d4033c3dd00cd07b60488bf0802b00541d04073802a01ca0f5c01507dd07a600a83ec836b005419341a7802a0a7a0a7c015029d00ce00a8032819300540644189802a07aa0c0c0152059042e00a810a82ff0054213417b802a2922018c015006105ce00a8d9a82db00546144169802a312205ec0150179055600a8230828f00541b84135802a130a091c01506e9039e00a892e81cb005483940db802a368a06bc01527ed035600a8d668197005444240c5802a062205fc01501b502ee00a9314806b005401a4091824e047c57a40778436047482b406f8b1e3812036c3ff056e0cec21e406b86aa1142033c679015e0c2a030cd410c6e350a020c0af03f500f624681fe807700541f684910069009e00a836c804719b4395402183da04f200bc015026e315200ac0150782005c00a8135004600841db813e804301040108067002a00f41eb803b004e07f4251841480830054209803a804300ec00a841300760054204803b002a019c01e83d703fa126c3768361026a01ac1d5806100da008446d804111a501b67278fa880cf005401d83ab055a3184033406180de01b403580611fce3f3c7d18fe31ea23f7404684a901ca00e40b9820327120c7c7ea4067807600541b089a7132618dc4d040418c6e232201ec0150756069a01dc0150756260400a80d50b1e164c3fd88e90e8208dc1fc8008806f04949ba402182da059c7a64015826a005401088ae804b098c27a4021826a005401b88a7004a230445d84e100820a4c2968021119a1bd4386887926e23ce41b4826310de17742ec88cf09ea232201bc015026a0e9c4554025826a005404882930aae401200ac091052602ec2ab8021004a14b402080cb10f24dc400a806702ce039c0aa8958804b019c00a8167052601042968037004a06b44db403780ce00ec0108091052602ec2ab80770a5a00540b384e10082032c43c82b90a0210b4316803680770a4c05d8067002a059c0b6813500d6008c00b813f1052170c8754037874e264c33a932a804b26041d38954802b0a4c29680210082024405d8557019622043b0887926e200944c083a712aa0054090818100760e0a00ac03708220a4c29680210082024405d85570196220c3ec802500ce05ec4c083a712aa100443c93711c1e089c9e587650f76101c44e8a35028e04d400a806b00c212ac3a48449277a448a012c06702f6051c02086f7018a0a4c29680210822024405d85570196220c3ec88810ec221e415c887701ae00dc00a802700d60184270803d02d20494091817f0dde0f6c03b81e9049e089c3dd81f3041e1d242249123017e1cac0da80d500d600941b383c7071e452416c866d1df9083e1d3889a83e7089c3dd836f0c2221ba0f4c02101220a4c05d8557082214b40208d85019506d62ef886e82ff104400a82930a5a010401b8021012202ec2ab80cb10ee21e415c88810ec2220c3ec817b007a049402082930a5a10444a6820712e100f637b803d030105ee149852d0042010404880bb0aae032c43c93711446039c4ac812502ab0a2c4dd40c58526024405d8557026a008c00b813f01ce01040108091052602ec2ab8017026a008c09f80770dea04642968411019622043b0818111061f6443c82b910ee00dc00a80c5007b113c270831f049e14041468407007a) (ReplayFast.packedGroup 6 0x444058863d00ea0ec4385812189960bd2058c075001a0ec403981110032056431a80b1024215340a5c4cb1ca904865a38b390b16164c5ae8add0cea16ac77180bc816301cc00681110762056437a80b104f6098c090870d101221e409293711e720bba090cb8302422bb40818b1a816301d400680b1076201cc08881590c6a058c0a5854d025639520a5c6f50e1a21e443b8859261e069c7628ebd177e3a3423b85730295069e3868879057204949b986c702f714042168c6082c704ac59c41599d6e3cf45ba81250de615349ba8df082972f1c74d412187562ca203ac00d00e604440d6827f00ea0f14318814a80eb00340d6827304c6048405883b102221c2400c817b0c6201d40b186f30cea069c05e815907320f840d788092006049433f8eb4835f2d0c2c78b6482f701cc00683b102f606b4139827f04c6048408880190cea069c05e815907d21bd40d788090232049403c8ea5022e3ffa0d7cb670b1e2d1a0d6c121025600320bdcecb1d4a154c5a340b18e121bb400c87150bca19a427a8253016233547cd819102f61094206412180e6003408881ad0c6218f40908e66835b0fa431a838082231c240884191850209cc01a414da15a3e6c140803480e7134403941118bc62b02039c4cd00e502c637687150bca38c2039c11b0e16003404d866f0dda0ec40d680731fd23e6c88083ab047e06f41bb81af040e085c38990cd164204441cb839b073a1ba411182b504f617fc0f284d5098a02c42db814d03222f1459b90de844700641a9816a842f19bc15882ab056601bc3054207840e18d415f8ada840f2b4c2c98b2c837b00640de4073835a003433780191f3644040398159037b00d40b98437209d01ce880866f1f361bb400c807283730064305843701b506b61d887ca832330842c0416b89aa131405f411b9b3a0032081d36911061f6443c87f107ca056c8738abe816f0d9c6fb8e90809301247498541168501262a6853316a5003602484d1001901260248103016e3a8408d86f508220e9c66d411b820602dc750811b1d9e138460c8f0d075638b402486f51bb60f941d48cdb10760da480188770c1e1d4208dc10302360c041d88b630a8a2d0208dc5030092040c1d580b71bb63c3453b8a7b1c5a3a841f283b116c6081c1479003042e088c346868b05e102de08183b120be02dc2028229078d02de1d58a108093040c02480b68207046c08141639e2a163c75d414b99ba163c6614103809218b431d8e7f009218ec3168e67020636d2090c58f1ca1040e31d862d00920eac70381630a8a394205bc4071e0901f612f866080bb162c2c78dce80930034268804900ba0ec418d4049801a134414e80490c4501be0d882b48093012402e829d0e1619ec037816b035a16546d7406f80ba040c2c7806e80bb003405b869b053a017400c84db017d012600684d10091017634c862280930ec4024811b00fa0174748863b1c9501767f4804900ba36a40248ea080bb4da443b930f00b9040e786863b1cd901f608d804900df396431d8eb280bb0eb413540498756012408d8c3f0c7601ba024c11b07620034383829d037a01241d38069186218ec03e8cbd195e102465840498762017437980490b1e104202ec05d0205046e266800c80fb0a7430685db0e1615a411e807d0de64da443c888310b21f6462e858f15ee333464d84e107ca0a3c1038abf10de4af480184b30b46088c189824d103901f62c78ce480bb08f42c78b6b02363b52024c58f047a01245a78ed50de606e2024c6f70236048458b400d8092003431686371d6e18dc31683b116ea3cf42a686f303720992006c70b001a012431d805d076218dc03e814b16723954379870b0a9a06e41d382c880bb0eac02486370c76017473483750091017600683a7009218dc02e852d078a012431b800d076232842f582af168e3a9470b8ebd1ffe104c0c88ec4882702dc33d829d09fa21e444188590fb219249b3847707c2308c6cf851b00b90abe024863708261bcc15744138c6e06e41fcc58f16cd09961d390b082431384299883b024221e2006c3ab009218dc00683b116aa09942a68e9484cb18dc5aa83a7199e3b9c74a81b9824a1c34404937310f217ec36387ac801b0ec40dc800d00920e9c38584cb05910036024863707920032090d37106d23ce42fc886e801b18dc0068b291c2e046e27081250dee20ec43c82b90825003631b8415001a37141038ec4801b18dc20a8a3f147a2d1c7628dc5042e20ec44187d910ee4c3c43c93710dee4dd479c906307ca2afc1fc8121023609942d08733001a139c3a64415907621e415c937110ee1bdc31b84e107f2104c0928b1a8827105440443f99e7217e445b43e987d23c420dcc0490c5a18dc0dc8f110c6e18b41f4c58f1d6d0dd631b863b06e906e61d583f907620e9c14e80490c6e06e41e2c3e7198d06e60248637028a012431b83e926d221e415c8707082619ec31085eb078a3b447528b6709c204940dc84158bf614021e2c3c5168e08a46e2441387d2400c0b583e51bc2166c6e543f98762012431b83a71dce34045c18dff006e3b121f4c3e91da215045b343e98aa614e45aa43c5878a0f9e2c78ce0878b163c7688de116ce1bdc01b41b98b1e3b4427c8f16828b385c2c78e2e809301241d38ceb1d5e0ec45b78f310de60512024c3ab0092))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc74442c38586164c19742c386322f9215fcf170b1e3af215ccbfd0b263afa157c2f71d090a8624481c10069073614481cd05150a3e6ab859317650a36607858f18290a1e710893e85031c5c21a42739a4a163c68f426b9b86163c6ef4079872a01e45a341ed8db6058a048c09103da2e520ecc1d905f9062e2ac818a80671b4c143402b805600ca06dc03701b500ce00e80328093012461a40a78cf2029c3aa42659f8610aa12fc30d06160d3416c424f982e188a126c771054e0b0a125c5910589091e12385930b162ea2123cd490b1a2e9211fc341157d08f66dd85891b7908ce6b08f2c843f164c5c34217853605ee10e8fbc80c30184265821f0c6200340ad821700c2132c0bd41b99ade163c6a6417b801a087c31b817b1ade163c0dc42078aae081a10fc17b001a087c114cd750b1e354a111c27f0255087e2658060842f222c030420789d616ac44f41f787923a542a68b54835f06bc2a28553160907960068d7f0c5a361a0dec6d90dc6334a0dcc00d1aa618dc6a640998132362a0d7cb0b0a9a352a0d6c267218d069e6b9858f1aa105ee266806082c71b9c1b990b282b335e42c78d56825f04bc0ac414b8b26394203ac67303ed01860a5806100ea05ea030c163029601820bdc00d1a7a18c46a0416382c6052e0a586350c7a18ec03a800d0e1635ec04d8d8680c30034385809b00c1058e006832082b7353c2c78d70829701d431a800d1a9e164c5d641039a4e35bc6c18b0d0452344205ec989111d01d605e800f00ea040c0068d3280eb040c03a863d001a354a081c103017a09fc0ad4103820614cc05e817b001a178c0a582471a6a2f1c24a8ca8820705ec0068c85017a058c0bd8103001a303468e83410cea42b4131820f07d9040e03a8163020505ee0b1817b001a01d431e8c9482f7152431e8075020700346ca8c1b1a5a040c68b416b893e44fa0b1c15b017a178c0b1816b0dda003465486010b1634dc38b8111049d05ae006828c82c701d431e800d017a058c376858b1ad21c5c2c78d750cea04420b1c0750c7a00340a9415b8c8602f20a9c593175d01d605e800f00ea0034268814b8e16330203ac0bd204a09fc03a814b001a054a0accd4b0b222e920a9cc871a3e342460781031aad052e05e83af017a052c39e870b01360034097414b8e1602f404d807507be00341f990250c4e19bc0a986990295054e35e82a10c45052e211821e80eb02f451b869b00e904be2c98baa82470d84090c63b024502f605e800d1a76353431e8d7f001a0482091c63d1afd04862c784d11add046e757858f1e1102f6006870b016318ec1b040378bce00da03ac01902d501ce6238c56806f10dc654400d806e0034039863100ea0e9c6ce8cc280eb0e9c01b80730c62046c67b80750a9a02c4653841d193d02c60398631006e046c03a854d0b1e33740068593172e06f43a087c680e70e9c0068073006e367467986351972132c1e2407580e6046c03a80b10c620ec45a140b187622d1a03ac11b006e01d431883b1074e2be203ac11b001a01cc01b81590c6a01d457d827f02c501d61d4803700e6046c0ac8635034e132c1f34037817a0594058863d0c6201d4039800d0236012401b8ebb05de18c420e83ab1c29045e15d83d31fb2193201bc1650092092c09280371012098c0958db4817b02f4058863d0c62003408b82531b3a10e47284117817a02c4318811b0c7a394475d8eb50cfe01d400684390c622d0c31e8e5101023a4c1d08ea30ac211d205ec0b10236045c26580750162046c08b8631001a006433a80bd0b1e13042c585930b6e3ba47718bee822f18c431e800d00322cd42c585931cc22f5433a81211f3610fc21b8123022e00d2090c00d0032318465482810dca162c2c981731cc22f5408bc153025e045a058c07500e6003477380b109ea098c090814b1d8a3a542a0815b1b89052e092854d1011048600680b104a601cc08d81211d6e18d421c8e54824301d403981210a660ec45aa4121816200341298073024218d40a584391d11052e00682530872003427a826300e6056c6db4121823601cc1d88b7481630484039811b016201d47628ebd10363a542a090030756385c1f28dc48243046c058807500e63b9c00681250a9a04840a5817b081620220bdc63500e606b4744414b8a9a04947738f3d1dbe103c270880902f621e2090c0b10b1e01cc08d80751dce00dc17c40b180e6046c03a80b102423adc31a814a824301cc09083b11705048603981210c6a06bc29984cb1cb906be09084cb035b18d40398e8100e620dc00686ed0cea162c2c98e6317ae1c5c0888e0920060f946db412180e62dd476f8533001a19d403986ed0b16164c7798bf90e2e08cc0888e3b024209ec487812f0371048663781031be104463a0931c8163046c039807502223a947628ebd103602c2088c07307620fe2058c3a11d2901d6058800d022201d40d786310c7a06b2058c70b001a04441d88075016206bc31e81210a9a132c0dec63d0c6239fc65a83a51c0e10746da41af801a01cc03a80b10222056431a84cb034f0e9c65c4159874e33ca058c00d022202c4318863d00ea05640d3854d0359069e0ac80b10c7a18c403a800d0222069c0d6c4cb1ca1069e0068111034e132c73f41a7824a1bcc9b48fd3101221e4363817b84c60ae40bd4159801a) (ReplayFast.packedGroup 6 0x16bc24681c2800f0ef40308d93000e0ef4072862b074900b60858bb080570334067807c800f00ac26583bd076e04ec01683bb00c20aa41f980070dde1d0c2b48071211e038200bc771049d001e01683d904ee001c3828e4700720e3c0198019002d00e638283bb0dce0dcc27e821701bd00ce0158007005a09dc1ec80330aae09341de83b70e861c141dd86250c461b8c1af852b009e50e2019c7051c8e0eec02f81ed030a0e3c0f7805a805b0edc003806100560ef41dd802d07e60aa40518123076e0ef41dd84550c1a0e3415882ad05463b0405b80330071028e09d83b7077a001c03082a9005a0ac41f9847b07be028c1c28389054609f4138838d04c6039401583bb0dde05b40c0862309de175c33d8a670182155c3a1824307ce3dc2085c5931aa900ce53a8b1f00660d040a092228183227c23a8595085a1cdc42585fc805b0edc1de800700560eec051813b0182042c14b829b016e0f6c1dd8705002e0e3c373837302f6037a00bc3bb0dde0e1c09b8131005a005a085c3b7077a001c1ef80c102760f6c03082a90146039401584fd071e0cac09b813102160ad40b684712116188c33d81c50e660984086801708ee0992086c88f10b219246c740c182760f6c1db83bd000e018415480a307e600ac1dd8121052e0a9c15581e701820e3c1b981ed02be048c0868a75163e00cc19c8341028305dc8a940c188f60f6c377813100b6057c091810d08ea01c423f80c082430edc1dd83bd02760f6c00380610552028c1f980e509fa0e3c09b813102da0cac15a8393024104ee1de802b09960d0a091c405053e422c5c2405b8e0a068c23a805b019104860d883ae821b3a7c60e40e580c23602060c0c102f205bc87c40c1a23e05c4924405f929614a48578a79097e06f2003c6ef000e0f6c1db802b077a0432003c0070cda0f6438a83bd07761bbc02f80c105da15a2060c05f000e00ac1ec83b7077a1bbc2ab838080bf001c13b802b00be0a9c155852100c9017e003827702460f6409040078056001c1de83bb0246017c05bc4cb0ad1017e2f587051c8e189416882a3055602dc21d849900bd02de3358d990dde051c17d400782721a7c1db83f3024617ac38a860d005611541dd83bd0cd603046cc80e50282001c15882ad1dfa0eb400980b700734af491492e122c64b4c01c813b22dd05062f5829705560b4424a8474800f00ac1db84cb000e50d423782d881cb0eec377870502c61ffc723862501ca00d4155843b0a42017a09cc5eb0ba631a205bc0b70585048e1de83b7071600ac377810d8e2a132c1cb403383ee30f2015c3bd000a05041dd802b05620aac01983db021a0be4090c4fd071d04361ed804b027207f41c78f89046a08441a7403380560aac15882b30776012c1de83b702420c9c08683d900663ee2086c3b7077a0eec01582b305620aac0908061064e0aa41f98d43009604341c7834f14ce2fdc11d898b063904361db83bd077600ac15982b10556048408680510245043601582b1064e0edc1de83bb02820acc155812100c20aa41f98d4300961bbc08680610592103c2b583c9078d043603082a907e6350c16482590e0a1c743948a27225608540a18c210406173c1fa831906360aec086921f02ce4a62193c3b7077a0eec01582b305620aac09082f9809a048e0418a670c450486025812100cb0f64032412180960be41b083f308120eb40df92e123ae4acc09082e3063500ae015832702460f6c0a083bd076e1bbc03082a907e611ec203402b864e048c1dd83bd076e1bbc1c68387026e04c40d9802b005a15ac0df806107e60d841548412880f127c24e933103f90f9e25081fc864f0edc03083bd07e60d8415483e6806700cc1c74123824605041dd83bd076e104419382c9081612541d683f30826101c2b54413a2c611849774411876e0fcc1de8123064e0eb41f3440f8a963ac431c8ec28817152c6aa4123877a048a003c2b5000e188a204c2f90ad5101e5e382c2880b2df45c0867f17090fe65c88593189905061de836100c205021f6c53117c90f9e1f3915d08c24baa1f3c46708b2457a013c5f3004d0f7e0308d968147018406880d301450f2622c92ee878f15ac0df92ec86cf37ac15d8c6a85b31a44359425594a61292013c02704aa024c16c429f96fa2c745b88b85053e2bba195c62314ce0caa05bc1f70c6e02da051c6a706cd00b601680a286cf024c1f98abd128627645678ac7055224da0a0c1410c7230da1b2c5f1018303041b340cf819a033c3544255813e009c32b865301a20952132c5ed04c90cae1958364875f4acc2fd92ec875b0b142c983a99aae347c1f28d08874b01846c442d18cd627dc168865c874318ac5c043818e860e72164c381059101ee39d807a873b1c5442b43818c7a18ec5b74147828e03041c043998eee1a542e943978e86215a1caceed1d610e063728367028d0dde2f8836686eb163c5a442558be20b6412a86a886cf122c4fb43539dde162c75840a3819205b438282fb042e028a1a1c06100210cbe181830d0cda1e2218dcc6b0c7231ea18cc3f71bd50c4e004868521d2508217dc7150bd6060217cc70510e906063ff818100690bde1a18ad885eb35ac2c58d5485e33554177c58f1aed0b265c0863916e10abe16482ae85a30cc416842d98cbe198404a80268573018415c42c985f6)) (q (ReplayFast.packedGroup 6 0x44019807300f200ee13c826f007501e633683dd061a0c1c054816280e722a41ab80730dc6105c25c814080e715fc24781fe806719b400883dd015e1234348805f096e1b8c01980ad10fe17c40a8405d80e639cc143805d07ca036c0368010806300c4228820d087901d637580110e7201d403c820b0e2e026402ec05d04790266008820b0e2e026406dc00710150266008820b0e2e39cc143809187ca01b203cc0730ce2319203ac01107ba0ecc1464011802204ba01bc0370322036a008c00d07660042007c22303a219dc3768007001e01d413d80fb09ea31849a88225049604f411a83b3013e0fcc048820300f20eb4913846103624382048c3f3000e04f404880fd013218cc10740fda456489c35782af08c2488c15990e0812303f431980911c0632b46d5820f165a01dc5e7424b844a01d41e180fb001e08d60308127069608d431982bc8487121c25c868e846b089c1a542258dda19dc39582238dba33520fdc48503fd0316062857e83a31de405783dd0cee09ec2f4825e824f049c6f9406d83a2046414587e326e23c84401806d10e1074605783dd121e07ec1098344824f3cfc11182351c7a0dec0e8833b0486431c15b82251e26049c21e8c710682134479d424383a20dec11a8e3d044a3c4c121824b18e242941a08f251e76132c04d424b86de0742121c37b024d07461bd82351c7a0f941ff817d10061fc44388a6103520adc131812700ce31c415d8242824f08d471e83e519ea2fec093828b036e1f8c79081d114c1090e79b81931d9908ee1f280af0476200c9b887f105162284530423ba1e22afc109833b176a11440d48290846b0eac6c442258b1e3ae2111c00719e908860308310842336641084219800e01a20b9c17319d9085e0308d9282f305e4602420384063a1c0068d40842b096c1454203876635020fbc2bb1fae0a2a0f7cd35001a0ecc72f41cd8fb21f4c3ea81cc83cb3a2c70583e51b71045e646858f190d041e0fe81f9020e2baa085c2f501bf355417780df09a2364a06fc10b17620bc406f8116839f1b1409881a081bf0fec1548d971a32001c64b81cf0b2a037c17841cf839e001c64b8369039627d439b82b7111e22543f887d9051206a40c981e5183a02bc1a5843d03f20cec20141e59b1e0bc46aa867f05b6164c2c58bb11ad6001c64b81e501bf037c08bc1171a5d043643e810d1df902ce1f980b283cb30746cb81e5111e1c5c68c88590fe20da415d90d320aa34bc6c083d703db1d0420d41e58b2a16ac8458730822f1c5c1eb874109a2132c6c98d43083618e46c040df9a32073c1fd80df111e079486b8d8f142a422a06fc3691dc626ac3f888590512434c0d482b70b02160c0c986d10db21b8c37384771b1e192408b8d81183a0a14033827501bd07966978d19207a435c39b908b0b2a3f6a0e7c67b0cfe1a0c6c783471b11071657782bb163906f6166830a836712e435441af9dee2bba0d1c4952229061e25c81c2817b02f439941858cde3e6c88080370069060624484f1176e15fa093ceb9024e2fea0bdcc591d7d05e66268127172105de21e80af08a21cfc12881fb04f20a820b6cf1f0b1e3b1a019c66b006605dc0b640ab887602ac34840338cd600cc0bbcdef0382009a0b9ccff0c5633d20b8c8350b2a14420b6cda5018e004c821801482c70b3c01d415f899e1102047c093011e0c22011c7150045054622081b320c104ee9b887f10275036618a813480bf017c32e403b9dc600ea03ec66b01b2121c25c807c806719ac0194147803a097a0a1c6d50fc10506335848d018e08440e1413b8516086453040ad815a10ec348413786d2345a099c5eb194104c615b90d2824718dc0f2405b801a016a086c6690219048638a840c80772a3c01d410d81b20ca2081c0a90265039624989bc81bf05cc0f540cf8d5e44b2064c2c11e6503061b38f2a81633ac42a38f0a814700d406481050a4901961088c6880bf12fc0e1405b9afe18c46bd404f856e064a003c3a7000d00e66f0858f1b89001e00384d1076e0ef401c827f00c20aa463083f30776088c1ae836d0ade4bbc23081b122c500e601c84d1000d00b6030802c80730ef40308d97077a01846bb83bd000e00e413b83d906b219cc18680af00bd00e602d804f076e0ef401c8061055201941128401100620043f88859261e0dac6c78d81183a35742ed82bb2266193c0d4858908ee3ddc6b54065877a0eec030837480bf01842c88bb080b70ef4030858f1b8d013e1db83bd00c2318a01cc3b7000e00e413b835900ca016c02780af0495016e1de805b1aee016c6bc83b70776001c01c82c7056e016c69282db0d5a06bc3d3900326d212cc43c88830fe21f6420083ff01d20c5c1a487d71a1e0f444c6839e80b70ef402d800700720b1c15b835904ee01941db83bb1a5e365c05782d516260894200880310021fc498783d102a216246b58d5d03520c7a02dc039000e0d6413b8065077a0edc1dd80af00b6153c266836080b7016c02f85911765017e3d3900326d2165433d8883082e1f64200822504420bda02dcd310f4e400c2ca85990cf6105c691404f9af2073c6924039800e133400383bd00720e641b08d810c5e362201cc007099a00e41de80b080730edc1dd8102800f0ef40308d93000e09fc09583bd00c200e41d286331a8500e60c380068067) (q (ReplayFast.packedGroup 6 0xec9bc91d48283050404cc099002104fe043808b02a10266375873b013209a4070808d010e022c38b847d015e3e3c0a78f9c8133051400383c302b202644a88923129e04fc2688966827f0224043808b19fa1f347908e2512e5026604680870116056c092858b027e26fc49489b302aa276c26889d319fa1f343da80991ba2273a0adc087011622d445288b10af61fd419f8cfd09a223520acc3b313050556043808b024a3ca409f89c482a333f46f282fc829f26c49c0414d8b2623820a4cc4b08f905161e08144828f164c48e4145875626a20a0c58b1489034e2bd80d2827f37642bd41319f023742097c5931495034e003896c81a3024c04a80d101a6071a091c01b1975018e72d8063174a04945c9405b800e040a020c12300b500d601a8007008204940308ea6806b00d45ba8b6d025b18dc093411f80c23072011c3dd0045046e08b83b315fd045e58e800d15fd044e31c810d821a0ecc581410d80c22cea085c66d0379040e0308cfe80071a7400140b1860202c207dc3e5039d006e00d80fb01ed03f67058341188503ee1d98011001a026c1138bd91cae080c6dc83691d161bb433a81d11886162c73287170222382c0f2834100ea2afc74188030bca004c3f881308037006c04d8202803703dc4bf80fb064200dc0e88d33003630346a28d3f1a0e0da403a83c1041d03ee0308d428037006c11840f79a7603dc1d98d3a81ef003473a40ed81da099c1a082eb01ee07741c140f7a6e2200c0ed82fc81db099c3e8833f26c2201c0ec8382808f099c2ed836905763ce43d988510fd21f8c023833f0f7a3c8429d912d0c96193c43880e303a60c8c25682092849036e0d483f081af3d1c1f28e44818f2bbc60281251899031641885008187098c133812b1ddd0156030805515f902b62c98e9c8157001c65d40a98df23f12053cc2f18fe0f9461d40a58dda06aa04dc4d1002101e60038c9480e7037c6b54063823e0474643405d8096041a02ac3b315e5013e50a80108083339c0b9403989960042013c105009a060c0134035806a3e7c5b840358c5a0e82013c007027d005e43e889705a100460138079002e013c013801104520d0416d8233008205641f2817d00ba099c04c81b8802300d40138007022e056402780170082004466581a6806b009c0038117007200d400b826304ce40940dc40398072013e013805304e500e60138007022e08cc0ac8041006600440d34035804e056a008c027000e045c11988a902b2004400b8041003606140dc806104ce0bc486382b700a9009e029801705b6013c00380351152018c0a28039025a0f1403983e90066009c15f4073800e0f1400b803900a6051403982bf1996098c1338643023501ce00383c50022005c16d803900a605143358365003617ac0a6801302360adc0d64063806a22a4008801705b6018c3358365091a006c03985eb029a0b4400e809b014a057c348409b868e19ac1084073806a018c00b82db004f02641d98011003619ac039802701560012039c48d0cd6061c063406380c60ecc006816c80c7014c03183b3001a318a031c05d07ca01841d9814880bb005c1a0800707fe201c400875f261e1e3c031805d00d20aec1dc86c100e5018e135867f0d6101761ff88030fe2005c0be887104c6099c15d80630c86017204cc09909e9013e01a83b3009d015600d848d0026053c37180ab00aa3692027c01700a600340b6814918c6029c003809b168a30dc13393171996013a04dc011099a026a027d0c70352013c0bd40a780a605241f28c62806b0ecc01a4099891a043203cc007022d01d615d807280a7018402940738cfe0f3406187d50d7e22541dc40639d5a3c1a029c3c100a50176787858f1d69015e89688d10fa1014e1d5810a808334242c78d0e806b003473e4017806a0eac00b403b815e1a4400d848d0e2e19e406383e30cc21b8c37286cf0dae0b346f780c502fe0cba01ac03500c20bc201ac3c1002f005c01a806118c6001c00883dd168a052411d816c806b005c01a800d051900d678c8c4c80670da41f286f90d0e177478080c3111e1fc4437828909be018a014c6fb0de6314a00bc3b3002e0a3200dc1c109e637ba00bc05d00ea005c00d8033002222a426080e703fe10f422882cb0052068c21981c1036900a6228827903d207441ee87170dd61cfc0bb8489085206d40e081090e0200a2019c011015e19e4454801b07ba1bac0198bb71dc600d412a8181036a029a01ac0af0cf207441ee8717092a15fc36c86e71c86051c4434033802222a400d87170dd613ac2d7870103fe10f43c480cd09b9005e37f801b00661dc431285ef002d00ce454801b0766001c00880331dc600d45de81f2806b00441d9801b00663b8c45486ff0dd600ec01a8279031100d60338010806700cc01a803b84de3d7a01ac8a90dfe1bac01d85ed0082070401a81b501520c0c1a6821d054e188a020c6e30b0a07ec21e403b87ba1c5c37481eb045602a413c80570eae014c181810301ed00ce37f800707ba1c5c37586e500660de40e08109008100ce37f8e4680370ecc00886eb0ef222a401986ff0bd61e7c01d80130cda001c1ee8717059a0b3c03981eb04f2006a039c37902263fb4084815501d9006e1ee801b01520de418686e901ae08ac0fc403b806617ac4548011007601e41ab81408067) (ReplayFast.packedGroup 6 0x1bb437580050536006409a856e810f006404f80fd0e4e1c940a3808709720cd405b80bf061902de0a38087016e0cd425c846d0d961c9405d81e70cb6129400c80bf81e202fa05dc147010e02dc19a84b9013e1c9447980bb093201aa05dc0bb001a1bac08f40bb8dd60a7460e406b81fa01ac7c88f8705ba3e3205bc3350365021e04381470032027c07e86cf0d961c9c37587250da2187c09880b7060a1cb41d8839b150202ec2b440b7813e051c36586cf0c3e1bac04387250da2053432f872d07620e6c54080b6829b03f437686eb00c2079c1028201029904c637586ed01fa1c9c392832d05320c14030820502620536841904105ba41ba0a3c09f028d052e37585cf029606342b7414b8dd61d642e782410ac90526375856f0ad6170c1204021832e00820a3c0fd056904fe1338caa813f1b3c36586eb0e4a04fc24a82a30c4a018409381c90972070c15186eb0d961b3c3128061024e027c0e4413f807204fa0a2c0cb0baa00420a0c617024d04fe091801a82631b3c37587250e5a197c1004123824607847b7412388b211847b541179f3211847a4410d9c0237f433f8df881fb03f436786cb054e189207ec09b0dda1bac01c800481ef0eac6c040958c5e006e00380fd0246006c04a86ff027e004439d813107ca2a4c9b181ef0ac604341d9809b040634cc09f86fb022e0da407b812509c22a241458215111e1f8c15b83b90ea2068469f413b8b26033a00dc13f0036381c09d83e51b6904ee00d8e071ca2045c04a8d3d076a0434092813b17aa36d41f8821503520adc00d8db50b163984036819318820aec73c413b8036052a097c3dd0275006e097809b040618ac00d411586820452097c007022f045c64240f7800e045c64280f7025e04fe08b8d44825f03f40978131822e3472097c71b012a1ca40978927040504be33c812f022e3032097c267068205f4091cd07022f0ecc04a40f78cea03da07ec3c1012902ae025857503f9025603080ab1b723a2c1138bd906f6026c04a8e0b04060f940368c4301fa05f41338122812b0eac6a14093812602544fb40d99bd6099c65140d381a60ecc6ac40d3824e00346ac40cf9a3e033c1d98e18819f003468f403b8076218a056c03b0795026601d8820811b00ec6be408b80761d32043c5c30021010e021930a810b02b45f6407b892a090c0e1407780ee3c0c0068d6c80ef0ecc6b6406b80d60b84171905c80d740ac16f902e80b31c7c393841910b900fe008803b007e0164595808516fa001c02a88d9066e01ac577808716e201ec03b408780b22cac19b83d70e821bb433a8c651fed01de003805500b22cac042803f066e01ac5778b7d035e0e0c08d81c50fd21f8c1b4833f1e4244b41b883cc807f01645958077000e2d2419983d5046e00fa03bc07709a22e0203bc00700aa2bbc03b808516fa2dc42ed8263010e0e0c3f4833f022e022606781f6810f001c03b8aef16e202145be805511b2021a023c03b008d021e01d807b808e046a03bc263010e01ec3f487e3067e3c8408b800700ee001c02a8369010a2df402c8b2b15de071489683d3220e0ba419d83e103a6002456f407b84c6001c03d8054810f098c0038055107e0164595808707aa088c0f64087822e001c02a8aef0fe61f440428b7d04c601645958369225a441c19d83e100120cda042c33700b22cac335809b11ba2d24008858b0e822d7c98f935f091a16b406c407b9e72046a03bc1d1062101665c2811700b201dc04d8b8080ef2bbc1f2800700aa0da403a834116fa05f413184f5035d01661f2800700aa01b419b403f815e016201dc06100ee01ec01f803b029a24b203dc01100f60214046807b010a086c09f84d10766268a03dc03b11d60ecc042403f807e00ec03d89030b1623ea03dc58d0b2628a203bc03b028a01da01fc03f00762484097803f8076051401f807791ea164c4f1403f807600fc4778593137100fe03d8087007e0044044808b1c4a1f5444a8ee505ce17ac042803b028a062c03b89010df636b433d884e80ef0f940428077011b164c45e83b5130500fe044808b1c4a1f5444a8ee505ce01ec3368085007605240a280110e76062c01f895b0df609b46d640878076026c48b8593147d01ee03d808701a601ec0438145011a02640a0859102610506044808b13a638944fc41318112022c0988e2513d60a044a84131929e0a040084099811a01ec2bd809b13a5023603d8087011a022c3fa87bd18ba194417381410262164c04c89b882830a0c54b8591050229ea098c09b12cd02662c98a310112022c33b90ad04c61eca043c03b0112023404588ef1226245c04386730fea1ef462e865112120b9c856828304c61ecc472407b80760234045807b0b22244c098808680f701ec0a0408780760514044808b11de389447a407b811a022c6e8885f0faa00ec044807b1c4a021c477407b810a00ec0a48145136627ac2bd807b12a1021e046808b1ba2217c3ea87a9010a00ec0a48089010e3894008897700f60ed44a7811b043602620a0c03b1226034e2c98a3a813304740ef4085948a051c01dc03b0f9a3c840a28099140202240458acd1c4a275a01dc0990076250400881451402021c0458cfd09a22b1201dc09903960d2c0a28a01010a023404389d701a61fd43de814114de2b341f280af03a22a7462e8abb091a)))) (q (q (ReplayFast.packedGroup 6 0x1c5c024402380c2387a000c00100450166000839c80a30004088404d800202d2025c0010241012600080e0808f0004084404180021b0a01fc5db05161fa419f82670111006602381f6801b01040068d2307820062006c007001a0104645401f8cfe01a2006c00d0786006200ec6330035003600c8011003a01040069089003600fc025801e801b01040068077003e359437c8683022a343200ec0190022014400e83b30099007600c800d04ce0124844801b1c7e0072028c049001a099c0288e3f09ae006a028c01d003101362fb8244807f01046b1400d802200340208c12801b010400080190e76003401183dd00ee0dec1fd867901c208ec0a186dd1bce02cc1f9803f08ee11ec7a182ab03a9012e00c86750d0218cc6b24049961201061d98018807f00341ee8dd5047601a200cc061003100c6a15808c8033006404d8efe8033006477780310872006c0028d9d1ad500c600080311df6003400c8eef03a2317c33a803f0dba179c2f18a27024e025c6eb80dd0576217c3e4801119fa0444714403f803232a4777403180323bbc27a800100323bbc33a8715001a01dc0e88c5f1bae00440888263000e00fc66b40278c72006a00cc077001618e4003801b19ae006462f80c31bae00c40138efa807f38a401ac34102f900c60ab80f8804f17ac6508d6a8033001c66b8077001a0f74057867900320c24033833b06aa098c714817d1bad00660058a71001a006401887710c4500663568003059a00646b58707053a2e3200cca5b1ad500360068018804310bc00d400d801a091a00fc09b1ad1006600c8084803b0ecc6a440198766091a004c7e326e24c3c40183ef0e650016319863d024d000636886eb0d96001400080090a5a00740408e6f0032007400280011cde020400486eb00920aac0e440198a06149c05080271f923f04726801e8013000407e871f0e4a1af40048001000a1bb436786cb0dd6006408f8081004e3f1c15580b6803300040434009800203f438f87250d7a002400090b70dda1bac8518e6f004100260048001000a03f438f87250d7a0062010c041003f184c093401981ea170c5914009800a002400c84730291006636586d11fd6149485a8001216e428c73780188013000407e800502ca06940cf8199001242dc83e8feb216a408407f8317096602b428681e2803b000407e87250e3e1af404340198a1a184c0694001800a0ac400c800508e6018400280010556007a000c0050d9e1b2c2fa80010032001404080a10a061bb4375807100690006030800500020aac00e801fa0a61b3c36586eb214618940a0401d800a11cc00c4009800a069408b4001800a03f439386eb0e4a1bbc00e8021061a000409e8107001229d40b4806a8013006400287270dde01fc1558aeb020a00bc09e8c45003e013439280fd061a14b436586d30dd6028c0658015074601ac42e80090471000639280fd0e4e0084186801d00321bac00084cb047100863758061003a00fc00c86ed009601440108fad0bf6132c0584021800a1bbc010802700b1014600286ef1f7e0084013901902de3f82025c1b1000900760788019800a006c02581a5033200647e3845d1f81006602583b100c21bac6aa804b000a014439280fd0e4e006418682ab01d6023c16d818f034a059400e801b0e3e0394810907d1fd6414c1178145211901461588004803300140258199034a006c03086ed0dd6014400c8c6b189a10bc02e80e5093e426202ec49f1f7d006600e8005009606641df83b100c203f402e8fad1f6e3ea400c82dd07fa3ecc4cc8fba80bb0074002804b03320efc1d881a500360184037801901060174008408381fa41f409182dd133241a2037c01b2076039c02ec0a109a214c470d4051800a012c0cc818f034a007400d80610e4e1bac0fe805100d6000402e900b1f0e40ec0eb83ed0141017639380050096066400e81fd00c2027c0d2818f00a2006c37586ef04ce0ec41df8cc9195626640728122800303f47d68fb705c60002028c01b0d961bac37786d1189a05e47e385310a4e314a025c01d00c2001407e87270dd61bbc158804b00ba0c4408782ab00de04b200ec061000a03f439386eb0e4a1bbc079819f05620654041804b003a0144186812d018e01ac19882d30cb21292096c72501fa1c9c18686ed0dd63eb47db8fbf000217ec1718c6a824703f4846907d07fa408208fc4730009016600280fd0d961b4ca16829500b1045e0cc8fc6821f00143778199027903c6040800481cf40ec0738fac800b026c00240e78dd614dc28180a081cb14c405040718dd601c426b81be817f1b1454440bb8756085a05bc6210069027e37686eb09f63ac200cc6ed0dd61bbc09f8e36801718ac0964005813e00140a3800b0032039a005c6cf0d960cd430f8130800b002c04f801b000a059405d80b7093e045c05f819a8177118c2338f74816f3dac2349098800b027c07e86eb0dda0ad4002829d10ba006c164800b0d961bbc36880870972048c287810f216602ec0df8161044242a40b5887e810f1bb43758e6f0009002e043801b0246027c07e86eb0dda021c15a8005053a052c00d849f016e01640b2819d01fa045c05d80bf1ec63d9c7ad800b1ead02fe07e846101ca41dc1719034816f1bb4043809f01fa1bac15a8005053a02dc1df83f281773f042308f4c816f) (q (ReplayFast.packedGroup 6 0x17ac14e801f0b16020c4fb82d100960adc017807710e20f840f883b102b9007e0018005001a0284067823f0171000e00c809b0cd6034438a8007000a0034015804103a2000401d8743003e098c79c862b0fc6040479087070bd6000c03280d505ae243c0d4804718fa0adc026401f815e0f7408581348033003400c81d1007600442658026803301840038005001a026c02882bb003e0da402d8019015a02340214019805600642ed8108803300ac002800d0cfe00cc07a80190211016e030810101ba18ac42d803b26c23ce4131812b003901460308007000a003405c80b1016a02141b480510202177437c8ee5111e4dc443784f7051501460068005017202c400380850b160da4053802b00a2005400840519b3a021c01d84e10df6176c0614015814e001c042800500560ec403b8081018e036c0354005800e024c078809b001a00ac072805101320d0400a8107000a367401d80d909fe219c358401580b6367400a803a80b719ac080862b0076179412181c30b16020a028c1d10076026c00ac011099603da006c09b0146026c02d809b01d601c404b80d7012e017c03083690cd600548699119056e06a42c58083111a003200ac09700da017c030866b06d20dec3f993611e72162c13180fd002a014401d405f86d20dec03680b71996441c15d826301fa1fd401d87bd0cea404404f402b80e6030200ac0a306f6023c3358083005600340d48015262e03f401d400d810619ac00680890dc6017a039c58b00e5023e33580830bd60d8c331867b056e02f2009c2b70bd6004a027c5e50e2a020c027887d05a2017c12e808e8153020c34785e50cc60cc477e8608814b020c0e1408f80ee0292046c26304ce190c01d408b877e0232028c6f9013d00562f281a9010627dc34782b70cf600541088dad009e334201ec0d30206021401e80e70682023c1f2801f0b16022c07080a90266040201ec085003e19ac01e802d00a2004204fd0ad02010236046809f07560f5c11b83c10e82134405d84d3099602ac189841b004e00ea04fc351078204d44c8802c811b0f04016403d810a1c5400fc01f0079022e04781030cf6007c341810101060d8a006c0830019006e223801a801b160c00640898b0a0032041c48d001902062d5800c80ff13cc006407789d60032022c717001901060208103008a1c5c03b4045808a00b2020c0110082132c00d4041808218e401d407781060032020c1d1005900f60728061011e038408180330756039a019c11507ca1b0403a402d8136027c016803b001603e40198061011202cc008808b0e2e0104046808106d20d1c149867b056e27d42ca803c806700b404580890136027c33f801101f21c5c0598041010200ec04683e5006601dc0e6885f112a192439984770df62f1c0794033802203e438b80b3008202340408089006604041f2803b0bb60da404d809f0b2618e400d820700fe138437d80c38f3622441dc408b8126164c04540b3802202cc268809e81670204016803b020a099c04480f90166164c04580df075600d404640b3820a00b401d808101f201dc06f83ab01da0232040c00701660202016c01109a2027c00285e3194200b2059c59301a5023609d808c811302842c98088813f01c42c980e8800b004426580050035020e2c580d280df070400640618572030c03080b300de03340418011013e0f9408684d101910436041806f019a0d041ff8801261e1e3c080800700d205f413381099b3a00ea030c219010601bc0668091013d00ee030803a820f0184086407380c201ca06cc06101b1035e03080d6818f0184063410580c20fe2053c061014d0406030812681bf018406f40ff80c244ea07ec061212103e603082c281ef01841fb40f580c227f2079c0611d2d03c60308da681d7018472240e980c22ffa073c061195503960308ca281c3018464b40d380c23322066c0611c8103260308f40818701846c740c180c2355205cc061189902de0308c7a816b018461d40b380c231da058c06118fd02b60308e48814701847a340a180c23b1a04fc0611bf102660308c2e812f01846fe409380c2371a047c0611a0502360308bca811701845e0408980c23002043c06118a502160308c04810701847a2408180c22e7203fc06117cd01de0308be480e30184761406f80c20eac6c7401f80c2340c00f810280d7160400640679dc60032032c5eb012603341668064809f08b4006404d86ee06d2022c04d002100ee1a98395000e33b407b8e371e6637ac064806d18d603dc71b800719da0f941b4803b1e5601d4035403b809e3ccc76d8c371bd61bec07b8e37000e33b41f2836900761cd444788950fe21f641e784010426019a01dc00719da0da407b8e3707ca1bec0e58571153216542d1803b26e21fc41bf837d21a60f3c0808045049206a40dd85810b061e8c26f808b10de17842468f2a8077168c2d080f71c6e0f942dd86fb000e33b40e58a991006223c20083ff0e6603a418b803b013205941ad807100de0fc2038c2130b2a3b8c2d1800719da0da407b8e3707ca1bec0e58571035206ec12b84e9042a0dfc82282b70fc61ca41ee875103420302009c013001901be0928eb080cf37ac9b8828b023206a405c81f5012e019c035c09b1e5d019e63587cf19fa0adc0c980c0808319e4020402380460ecc690405d801a) (ReplayFast.packedGroup 5 0x8406240378df625e433f80951a2200dc03f806700de02242ca84770e623f3405f888e812b18ac01380731a25002602980490126003400a8c110df630241f2800880a701b400d80790126003402980151a160a945d340538092006c00680150df6164c5cf80530013002414540498036024c00680151ab601240a9807d80da01e62c5805c80931bec2708c1b1a2e04dc1f2828b151208543f1888f05763c8445b8d8d0cd603ea00dc093001a005400d4031864a08fa00dcd531a8e1bec0428d09042a0a2c15b87e326e24c3c401873307721e3c11f867b1aa2353c6718c0e801b024c00680151aad003603c8031002201b400a800d051e162c0228049183e0d042cb8d1a801b00c4008807d0a6a005410d8bb3135e132c0138d830cea00dc001800d0b16362c54480670dfa006c0b8407d802a357a03cc0151b2900c600a803080330bcc27a4001812a133400a868300f21a1c6c6802d1622000400a86831aa6005434186871b1a0254306801100ee162c36b807d0031025600a86830136025c04a8d7e812f025c00a8683013601e43438d8d0cf6231427a82b704c6431c68b40018002004204bc683002a026c01d4093804a0042047c6750005000601d806d0002345c17f8bae811b353c0928c90811701b42ea402980523262001c6810005014e02982c4810f014c077408580a60ea2040c269000501de843800280e7422400140718abe000a036c73b000501ae381800280cb014c5d0406180a634aa011c0530045017e02980ce80b7014c592405180a6329a027c053164d01360298d288097014c605404780a62c02020c053190500f60298d268077014c696403180a634c2017c0531a0900b61e18002802f005c5d2402b802e2b52014c053061e320a012ca930005007e00183b3190d006633580a4802f00546ab80030786005400b8b0500a60054067821b023a06dc6844017800e321a00ac3b3000500361b48d1a80172dcc3158b82800b2b841338b0c80070044045802d013600140038003007a000c00c866b000a026c1b4800b002a003405c80b5014e162c041804f10fa1a3c04382b70cf61bec38c90d2801b00540058003003219ac002809b001a072c00b8f390fd21f8c9b8833f261e3c84401801f047e162c07a8083009e23fc054887d0d1e008c07f842d056e19ec27086fb018a0ba417288710e6204a4071809d067a0fac2d08030802f0064012800a802b006400585e5000619ac050858b0106005a005c03b0056099c0028369001a002c00180b90b16004405380b10032001400a8029011d00ae001803b000a0064335800d00563ce431587e326e2040479088030e0e))) (q (ReplayFast.packedGroup 4 0xcc447812f181d000e00b805f1aa20204607834102fa099c001400180120034092805f00320004008802508022004987801b004e000e6a880031a99006e1dc86fb1a8d00060088019001a0024092802500e601c426c805f02ca2614046800107220584109816702ea022c92f80cb24dd00660068009024a0212006c00d002a00a2006c0110012009400680151806325464c804119120d047e2867b000219fc046813900d1003600f800902ca01b403c801500c50026004800d002a001c008806d190e164c2c5805d17250036004800d000e006c00c8009003a004403b806b191d0076315801100ee01cc0358c908037006400380150012009c6474019800e00e400a80091932002400c801500360044012800300d219fc6448c03022a3202001c2530cd21794001807a8037002400c801d011e014200cc009001b001c00a8c94801300540068009002200ec01280230df6017c29a84e10032162c022801b0e5200bc14587e30fd622dc3e085d70a0210b4301803d0c560084039804c8037012c03680590836018401e803f005d006602f859300fa0192004c01100a6012400d800d0012005410f859300622e7a004c015001a012400480310036024c6858535001a024c024801b0b1600240368d0b09c200dc68a80590996020c00c8d1104ce) (q (ReplayFast.packedGroup 3 0x15400580150006098c570834102fa046a001c007002a000400180090016015427a811b010e0da45708075161d002e001801100da003a002c001002a011a001c0110012000c000800700aa005c0028b4b16e6003408d8af106d20d04005826700ae2de40218b7f0b16004a00bc05b0c56013c0398026801b01b41ee86790226050c03b40058006001c0008055000a024408d40058002001c02a800902360054002803515c1002600080151621000e00080030b2600aa001c001002a2b42000c007002a002400681251aae003400481251aa600640068009024a00440008213004a017c00b8d470df6342400183b90cfe) (ReplayFast.packedGroup 0 0x4d802d0002000c00a8b14800700240028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37330 : (runProg 6 (evenMask 217) (s37330,get4 s37330 0) p37330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h52 h64 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s37330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z6268 u99 99),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4463,(R Z7061 u99 99),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5056 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R (R Z5586 u93 93) u127 127),Z2605,Z2605⟩⟩,⟨⟨(R u84 Z187 84),Z3863,Z6524,(R u84 Z187 84)⟩,⟨(R u84 Z906 84),Z4655,(R Z7325 u99 99),(R u84 Z906 84)⟩,⟨(R Z1894 u38 38),(R (R Z5313 u27 27) u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2828,Z5702,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z392 1),Z4087,Z6760,(R u1 Z392 1)⟩,⟨Z1121,(R Z4800 u27 27),(R Z7822 u99 99),Z1121⟩,⟨(R Z2160 u58 58),(R Z5416 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),(R Z5836 u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4330 u27 27) u106 106),Z6882,(R Z572 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4901,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u110 110),(R Z5497 u27 27),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,Z6036,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3663,Z6334,(R u65 Z24 65)⟩,⟨Z774,(R Z4510 u127 127),Z7114,Z774⟩,⟨(R u1 Z1672 1),(R Z5222 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z5625,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3974,(R Z6632 u99 99),(R Z272 u38 38)⟩,⟨(R u84 Z997 84),(R Z4690 u127 127),(R Z7470 u99 99),(R u84 Z997 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5336 u93 93),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2872 u127 127),(R Z5768 u106 106),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z454,(R Z4119 u127 127),Z6785,Z454⟩,⟨(R u7 Z1148 7),Z4829,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u99 99),(R Z5434 u27 27),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3201 126),Z5853,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z590,(R Z4358 u27 27),Z6903,Z590⟩,⟨Z1386,(R Z4953 u27 27),Z1386,Z1386⟩,⟨Z2418,(R Z5515 u93 93),Z2418,Z2418⟩,⟨Z3443,Z6100,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z6398,(R u1 Z41 1)⟩,⟨(R Z808 u79 79),(R Z4580 u106 106),Z7185,(R Z808 u79 79)⟩,⟨(R Z1762 u106 106),Z5253,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5648,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4014,Z6715,(R u7 Z314 7)⟩,⟨Z1041,(R Z4720 u127 127),(R Z7605 u99 99),Z1041⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5375 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u57 Z2941 57),(R (R Z5785 u106 106) u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u106 106),Z4247,Z6814,(R Z491 u106 106)⟩,⟨Z1197,(R Z4862 u106 106),Z1197,Z1197⟩,⟨Z2252,(R Z5451 u27 27),Z2252,Z2252⟩,⟨(R u126 Z3306 126),Z5869,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4392 u93 93),Z6942,Z632⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4977 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z5546 u93 93) u106 106),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3505,(R Z6142 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3822,Z6460,Z88⟩,⟨Z859,Z4624,Z7262,Z859⟩,⟨(R u52 Z1828 52),(R Z5291 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2769,Z5682,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z336 7),Z4055,Z6739,(R u7 Z336 7)⟩,⟨Z1082,(R Z4769 u27 27),Z7701,Z1082⟩,⟨(R u57 Z2086 57),Z5400,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2960 121),Z5809,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4294,Z6850,(R Z544 u79 79)⟩,⟨(R u84 Z1226 84),(R Z4882 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2286,(R Z5481 u27 27),Z2286,Z2286⟩,⟨Z3337,Z5984,Z3337,Z3337⟩⟩,⟨⟨Z679,(R Z4430 u106 106),Z7031,Z679⟩,⟨Z1553,(R Z5016 u106 106),Z1553,Z1553⟩,⟨(R u57 Z2524 57),(R Z5569 u93 93),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3555,Z6202,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z6292,(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z4476 u106 106),Z7069,(R u7 Z719 7)⟩,⟨(R u92 Z1637 92),(R (R Z5208 u27 27) u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2611,Z5595,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z6576 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z4666,(R Z7377 u99 99),Z915⟩,⟨(R u102 Z1902 102),(R Z5318 u27 27),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2839,(R Z5706 u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z421 65),Z4099,Z6766,(R u65 Z421 65)⟩,⟨Z1126,(R Z4805 u27 27),Z7850,Z1126⟩,⟨Z2198,(R (R (R Z5421 u27 27) u93 93) u106 106),Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z5840,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z577,(R Z4336 u27 27),Z6887,Z577⟩,⟨(R u92 Z1325 92),(R Z4923 u93 93),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5501 u27 27),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3413,Z6048,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z6352,(R u65 Z28 65)⟩,⟨Z779,(R Z4559 u106 106),Z7141,Z779⟩,⟨(R u65 Z1704 65),(R Z5228 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),Z5630,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z290,Z3988,(R Z6644 u99 99),Z290⟩,⟨(R u84 Z1002 84),Z4698,(R Z7494 u99 99),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z5348,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R (R Z5773 u106 106) u127 127),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z460,(R Z4199 u93 93),Z6790,Z460⟩,⟨(R u71 Z1163 71),Z4835,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2240 u99 99),(R Z5438 u27 27),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3208 126),Z5857,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,(R Z4363 u27 27),Z6917,Z599⟩,⟨(R u92 Z1423 92),(R Z4958 u27 27),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2427,(R (R Z5520 u93 93) u127 127),Z2427,Z2427⟩,⟨Z3458,Z6110,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z6416,(R u1 Z45 1)⟩,⟨(R u1 Z817 1),(R (R Z4586 u106 106) u127 127),Z7193,(R u1 Z817 1)⟩,⟨Z1779,(R Z5270 u106 106),Z1779,Z1779⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5652 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4026,Z6719,(R u71 Z318 71)⟩,⟨Z1049,(R Z4726 u127 127),Z7622,Z1049⟩,⟨(R u104 Z2062 104),(R Z5380 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5791,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4254 u27 27),(R Z6822 u99 99),(R Z514 u27 27)⟩,⟨(R Z1205 u20 20),(R Z4866 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2256,(R (R Z5465 u27 27) u106 106),Z2256,Z2256⟩,⟨Z3319,Z5954,Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4403 u93 93),(R Z6964 u99 99),(R (R Z651 u79 79) u93 93)⟩,⟨Z1461,Z4987,Z1461,Z1461⟩,⟨(R u104 Z2489 104),(R Z5553 u93 93),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3521,Z6166,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,Z6478,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z4632,(R Z7275 u99 99),(R Z885 u20 20)⟩,⟨(R u52 Z1838 52),Z5299,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2803 126),Z5690,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4062 u27 27),Z6744,(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4776,Z7727,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z5404,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),Z5818,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z548,Z4304,Z6857,Z548⟩,⟨(R u57 Z1242 57),Z4887,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2291 u106 106),(R Z5485 u27 27),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3353,Z5996,Z3353,Z3353⟩⟩,⟨⟨Z684,Z4437,Z7044,Z684⟩,⟨Z1563,Z5029,Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z5574 u93 93),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6212,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z6300,(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z4486,Z7076,(R u7 Z725 7)⟩,⟨(R u92 Z1644 92),(R Z5213 u27 27),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u52 Z2617 52),(R Z5610 u106 106),(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,Z6592,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z4674,Z7415,(R (R Z941 u20 20) u27 27)⟩,⟨Z1914,(R Z5322 u27 27),Z1914,Z1914⟩,⟨Z2850,(R Z5755 u106 106),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),Z4104,(R Z6772 u99 99),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z4810 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R Z5425 u27 27) u93 93),Z2210,Z2210⟩,⟨(R u92 Z3116 92),Z5844,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z581,(R Z4344 u27 27),Z6892,Z581⟩,⟨(R u92 Z1369 92),Z4935,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5505 u27 27) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,Z6058,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z6360,(R u65 Z32 65)⟩,⟨Z795,(R Z4567 u106 106),(R Z7154 u99 99),Z795⟩,⟨(R Z1735 u38 38),(R (R Z5234 u93 93) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2671 52),Z5636,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z294,(R Z3995 u93 93),Z6664,Z294⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4703,Z7518,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1996 7),Z5356,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z5777 u106 106),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4224,Z6800,Z472⟩,⟨(R u71 Z1171 71),Z4842,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R (R Z5442 u27 27) u127 127),Z2244,Z2244⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5861 u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4369 u93 93),(R Z6925 u99 99),Z606⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z4964 u27 27),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2449 u79 79),(R Z5525 u93 93),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3472,Z6120,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,Z6428,(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z4596,Z7204,(R u65 Z843 65)⟩,⟨Z1790,Z5280,Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R Z5667 u106 106),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4036,Z6725,(R u71 Z325 71)⟩,⟨(R Z1070 u93 93),(R Z4736 u27 27),Z7642,(R Z1070 u93 93)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5388,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z2952 121),Z5799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4263,Z6828,(R Z519 u27 27)⟩,⟨(R u84 Z1213 84),Z4870,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2260,(R (R Z5469 u27 27) u106 106),Z2260,Z2260⟩,⟨Z3323,Z5962,Z3323,Z3323⟩⟩,⟨⟨(R u46 Z656 46),(R Z4408 u93 93),(R Z6985 u99 99),(R u46 Z656 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4994,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2499,(R Z5560 u93 93),Z2499,Z2499⟩,⟨Z3530,Z6176,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3837,Z6492,Z141⟩,⟨(R u84 Z892 84),Z4644,Z7293,(R u84 Z892 84)⟩,⟨Z1859,Z5305,Z1859,Z1859⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5694,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4068 u93 93),Z6750,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1105,(R Z4783 u127 127),(R Z7779 u99 99),Z1105⟩,⟨(R u121 Z2126 121),Z5408,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z5828,Z3018,Z3018⟩⟩,⟨⟨Z555,(R Z4310 u127 127),(R Z6863 u99 99),Z555⟩,⟨(R u121 Z1270 121),Z4892,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z5489 u27 27),Z2295,Z2295⟩,⟨Z3372,(R Z6004 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z692,Z4450,Z7050,Z692⟩,⟨(R (R Z1600 u79 79) u93 93),Z5040,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2550 121),(R Z5578 u93 93),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z6236,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z6318,(R u65 Z20 65)⟩,⟨Z769,Z4502,(R Z7100 u99 99),Z769⟩,⟨Z1656,(R Z5218 u27 27),Z1656,Z1656⟩,⟨Z2632,(R Z5615 u106 106),Z2632,Z2632⟩⟩,⟨⟨Z261,Z3907,Z6614,Z261⟩,⟨(R u84 Z948 84),Z4685,Z7425,(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5326 u27 27) u127 127),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2857,(R Z5761 u106 106),Z2857,Z2857⟩⟩,⟨⟨Z440,Z4112,Z6779,Z440⟩,⟨(R u7 Z1141 7),(R Z4820 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2221,(R (R Z5429 u27 27) u93 93),Z2221,Z2221⟩,⟨(R u126 Z3195 126),Z5848,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4351 u27 27),Z6897,(R u92 Z586 92)⟩,⟨(R u92 Z1374 92),Z4948,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2404,(R Z5509 u93 93),Z2404,Z2404⟩,⟨Z3434,(R Z6074 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,Z6380,(R u1 Z37 1)⟩,⟨Z803,(R Z4572 u106 106),Z7167,Z803⟩,⟨(R u102 Z1750 102),Z5243,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2678 52),Z5643,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4004,Z6700,(R u7 Z305 7)⟩,⟨Z1025,Z4712,(R Z7571 u99 99),Z1025⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5360,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2920 104),(R Z5781 u106 106),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z487,Z4236,Z6809,Z487⟩,⟨Z1177,Z4846,Z1177,Z1177⟩,⟨Z2248,(R Z5447 u27 27),Z2248,Z2248⟩,⟨(R u126 Z3301 126),(R Z5865 u127 127),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z620,(R (R Z4383 u93 93) u106 106),Z6934,Z620⟩,⟨(R u92 Z1433 92),(R (R Z4969 u93 93) u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5530 u93 93),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3498,Z6128,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z6446,(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z4610,Z7224,(R u65 Z851 65)⟩,⟨(R u52 Z1821 52),Z5286,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2761,(R (R Z5671 u106 106) u127 127),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4041,Z6731,(R u71 Z332 71)⟩,⟨(R Z1075 u93 93),Z4744,(R Z7669 u99 99),(R Z1075 u93 93)⟩,⟨(R u104 Z2074 104),(R Z5396 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2956 121),Z5804,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4278,Z6833,Z535⟩,⟨(R u84 Z1221 84),Z4876,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2274,(R Z5476 u27 27),Z2274,Z2274⟩,⟨Z3328,Z5972,Z3328,Z3328⟩⟩,⟨⟨(R u46 Z665 46),(R Z4416 u93 93),(R Z7009 u99 99),(R u46 Z665 46)⟩,⟨(R u126 Z1544 126),Z5000,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),(R (R Z5565 u93 93) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6188,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3859,(R Z6508 u99 99),(R Z165 u20 20)⟩,⟨(R u84 Z902 84),Z4650,(R Z7300 u99 99),(R u84 Z902 84)⟩,⟨Z1883,(R Z5309 u127 127),Z1883,Z1883⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5698,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4082 u106 106),Z6755,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1114,Z4794,(R Z7799 u99 99),Z1114⟩,⟨(R u46 Z2147 46),Z5412,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3029 57),Z5832,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,(R (R Z4316 u27 27) u93 93),Z6870,Z564⟩,⟨(R Z1282 u93 93),(R Z4897 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,(R (R Z5493 u27 27) u127 127),Z2310,Z2310⟩,⟨Z3378,Z6020,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u110 110),Z4459,Z7055,(R Z702 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5048,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2564 52),(R Z5582 u93 93),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3608,Z6252,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z6272,(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z4464,Z7062,(R u7 Z713 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5193 u27 27),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2607 u116 116),(R Z5588 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z189,Z3864,Z6530,Z189⟩,⟨Z908,Z4660,(R Z7336 u99 99),Z908⟩,⟨Z1897,(R Z5314 u27 27),Z1897,Z1897⟩,⟨Z2830,Z5703,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4091,Z6761,(R u1 Z398 1)⟩,⟨Z1123,(R Z4801 u27 27),(R Z7827 u99 99),Z1123⟩,⟨Z2189,(R Z5417 u127 127),Z2189,Z2189⟩,⟨(R u121 Z3048 121),(R Z5837 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,(R (R Z4331 u27 27) u106 106),Z6884,Z574⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4902 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R (R Z5498 u27 27) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,Z6040,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,Z6336,(R u65 Z25 65)⟩,⟨Z775,(R Z4554 u106 106),Z7119,Z775⟩,⟨(R u65 Z1692 65),(R Z5223 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5627,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z287,Z3976,(R Z6638 u99 99),Z287⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4692 u127 127),(R Z7471 u99 99),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1969 102),(R Z5338 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2873 u127 127),(R Z5769 u106 106),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z455,Z4191,(R Z6786 u99 99),Z455⟩,⟨(R u7 Z1149 7),Z4830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2237 u99 99),(R Z5435 u27 27),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3203 126),Z5854,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4359 u27 27),Z6905,(R u92 Z591 92)⟩,⟨Z1393,(R Z4954 u27 27),Z1393,Z1393⟩,⟨Z2420,(R Z5517 u93 93),Z2420,Z2420⟩,⟨Z3445,Z6102,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6400,(R u1 Z42 1)⟩,⟨(R Z809 u79 79),(R Z4582 u106 106),Z7188,(R Z809 u79 79)⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5649 u127 127),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4020,Z6716,(R u7 Z315 7)⟩,⟨Z1044,Z4722,(R Z7612 u99 99),Z1044⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5377 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u57 Z2945 57),(R Z5786 u106 106),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z492 u106 106),Z4248,Z6815,(R Z492 u106 106)⟩,⟨Z1198,(R Z4863 u106 106),Z1198,Z1198⟩,⟨Z2253,(R Z5452 u27 27),Z2253,Z2253⟩,⟨(R Z3315 u127 127),(R Z5870 u127 127),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4394 u93 93),Z6950,(R (R Z646 u79 79) u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z4978 u93 93) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u104 Z2485 104),(R (R Z5547 u93 93) u106 106),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3506,(R Z6144 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,Z6464,(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4628,(R Z7265 u99 99),Z864⟩,⟨(R u52 Z1832 52),Z5293,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2770,Z5684,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),Z4058,Z6740,(R u7 Z337 7)⟩,⟨Z1088,Z4772,Z7702,Z1088⟩,⟨(R u57 Z2091 57),Z5401,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2961 121),(R Z5810 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4295,Z6852,(R Z545 u79 79)⟩,⟨(R u84 Z1227 84),Z4883,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2287,(R Z5482 u27 27),Z2287,Z2287⟩,⟨Z3341,Z5986,Z3341,Z3341⟩⟩,⟨⟨Z680,(R Z4431 u106 106),Z7037,Z680⟩,⟨Z1556,(R Z5018 u106 106),Z1556,Z1556⟩,⟨(R u121 Z2535 121),(R Z5570 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6206 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z6294,(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z4478,Z7070,(R u7 Z720 7)⟩,⟨(R u92 Z1638 92),(R Z5209 u27 27),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2612 u116 116),Z5596,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,Z6580,(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z4668,(R Z7379 u99 99),Z917⟩,⟨(R u102 Z1903 102),(R Z5319 u27 27),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2842,(R Z5707 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),Z4100,Z6767,(R u65 Z422 65)⟩,⟨Z1127,(R Z4806 u27 27),Z1127,Z1127⟩,⟨Z2204,(R (R Z5422 u27 27) u93 93),Z2204,Z2204⟩,⟨Z3071,Z5841,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z578 92),(R Z4340 u27 27),Z6888,(R u92 Z578 92)⟩,⟨(R u92 Z1326 92),Z4925,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5502 u27 27) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3415,Z6052,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,Z6354,(R u65 Z29 65)⟩,⟨Z780,(R Z4560 u106 106),Z7144,Z780⟩,⟨(R Z1706 u99 99),(R Z5230 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2667 52),(R Z5631 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3990 u27 27),(R Z6650 u99 99),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4699,Z7503,(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1992 7),Z5350,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),(R Z5774 u106 106),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z461,(R Z4200 u93 93),Z6794,Z461⟩,⟨(R u71 Z1165 71),Z4836,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),(R Z5439 u27 27),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z5858,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z602,(R Z4364 u27 27),Z6918,Z602⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4959 u27 27),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2428,(R (R Z5522 u93 93) u106 106),Z2428,Z2428⟩,⟨Z3469,Z6112,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3775,Z6420,(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z4587 u106 106) u127 127),(R Z7195 u99 99),(R u1 Z823 1)⟩,⟨Z1787,(R Z5271 u106 106),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5663 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4028,Z6720,(R u71 Z319 71)⟩,⟨Z1050,(R Z4728 u127 127),Z7627,Z1050⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5382,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z2949 121),Z5794,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,(R Z4256 u27 27),Z6823,Z515⟩,⟨(R Z1207 u20 20),(R (R Z4867 u106 106) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,(R (R Z5466 u27 27) u106 106),Z2257,Z2257⟩,⟨Z3320,Z5956,Z3320,Z3320⟩⟩,⟨⟨Z652,(R Z4404 u93 93),Z6973,Z652⟩,⟨Z1464,Z4989,Z1464,Z1464⟩,⟨Z2490,(R Z5556 u93 93),Z2490,Z2490⟩,⟨Z3524,Z6168,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,Z6480,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),Z4636,Z7279,(R Z887 u20 20)⟩,⟨(R Z1840 u40 40),Z5301,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z5691,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4063 u27 27),Z6745,(R u71 Z361 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4777,(R Z7769 u99 99),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z5405,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5821,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z550,Z4306,Z6859,Z550⟩,⟨(R u57 Z1253 57),(R Z4888 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2292 u106 106),(R Z5486 u27 27),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3355,Z5998,Z3355,Z3355⟩⟩,⟨⟨Z686,Z4443,(R Z7046 u99 99),Z686⟩,⟨Z1569,Z5031,Z1569,Z1569⟩,⟨(R u121 Z2544 121),(R Z5575 u93 93),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z6218,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z6304,(R u1 Z17 1)⟩,⟨Z758,Z4494,Z7078,Z758⟩,⟨(R u92 Z1649 92),(R Z5214 u27 27),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u52 Z2619 52),(R Z5611 u106 106),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,Z6600,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z4675,(R Z7416 u99 99),(R (R Z942 u20 20) u27 27)⟩,⟨Z1923,(R Z5323 u27 27),Z1923,Z1923⟩,⟨Z2851,(R Z5756 u106 106),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z430 65),Z4107,Z6773,(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z4811 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R Z5426 u27 27) u93 93),Z2212,Z2212⟩,⟨(R Z3118 u116 116),Z5845,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4346 u27 27),Z6893,(R u92 Z582 92)⟩,⟨(R u92 Z1370 92),(R Z4937 u27 27),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5506 u27 27),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3427,Z6060,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z6368,(R u65 Z33 65)⟩,⟨Z797,(R Z4568 u106 106),(R Z7155 u99 99),Z797⟩,⟨(R u102 Z1739 102),(R Z5237 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2672 52),Z5638,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3998,Z6672,(R u7 Z302 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4704,Z7535,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1997 7),Z5357,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2912 104),(R (R Z5778 u106 106) u127 127),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z477,Z4228,Z6802,Z477⟩,⟨(R u71 Z1172 71),Z4843,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R (R Z5444 u27 27) u106 106),Z2245,Z2245⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5862 u127 127),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R Z4371 u93 93),Z6926,Z609⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z4965 u27 27) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5526 u93 93),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3488,Z6122,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z6434,(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4598,(R Z7208 u99 99),(R u65 Z845 65)⟩,⟨Z1791,Z5283,Z1791,Z1791⟩,⟨Z2746,(R Z5668 u106 106),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z326 71),Z4038,Z6727,(R u71 Z326 71)⟩,⟨Z1072,Z4739,Z7656,Z1072⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5389 u127 127),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z2953 121),Z5800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z522,Z4268,Z6830,Z522⟩,⟨(R u84 Z1215 84),Z4871,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,(R (R Z5470 u27 27) u106 106),Z2261,Z2261⟩,⟨Z3324,Z5964,Z3324,Z3324⟩⟩,⟨⟨Z657,(R Z4411 u93 93),Z6988,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z4995,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),(R Z5561 u93 93),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3531,Z6180,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3840,Z6500,(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R Z4646 u127 127),Z7295,(R u84 Z894 84)⟩,⟨(R u104 Z1862 104),(R Z5306 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2813 126),Z5695,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4069,Z6751,(R u71 Z365 71)⟩,⟨Z1107,(R Z4784 u27 27),Z7791,Z1107⟩,⟨(R u121 Z2128 121),Z5409,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z5829,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,(R Z4311 u127 127),(R Z6865 u99 99),Z557⟩,⟨(R u121 Z1271 121),(R Z4893 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2297 46),(R Z5490 u27 27),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,Z6008,Z3373,Z3373⟩⟩,⟨⟨Z695,Z4451,Z7052,Z695⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5041 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2551 121),(R Z5579 u93 93),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z6240,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z6320,(R u65 Z21 65)⟩,⟨Z770,Z4504,Z7104,Z770⟩,⟨Z1659,(R Z5219 u27 27),Z1659,Z1659⟩,⟨Z2652,Z5617,Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z3915 u27 27),Z6616,Z268⟩,⟨(R u84 Z950 84),Z4686,Z7440,(R u84 Z950 84)⟩,⟨(R u102 Z1957 102),(R Z5333 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2858,(R Z5765 u106 106),Z2858,Z2858⟩⟩,⟨⟨Z443,Z4114,Z6780,Z443⟩,⟨(R u7 Z1143 7),(R Z4823 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,(R (R (R Z5430 u27 27) u93 93) u127 127),Z2222,Z2222⟩,⟨(R u126 Z3197 126),Z5850,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z587,(R Z4352 u27 27),Z6898,Z587⟩,⟨(R u92 Z1375 92),Z4949,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2407,(R Z5512 u93 93),Z2407,Z2407⟩,⟨Z3437,(R Z6076 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,Z6386,(R u1 Z38 1)⟩,⟨(R Z805 u79 79),(R Z4575 u106 106),Z7169,(R Z805 u79 79)⟩,⟨(R u102 Z1751 102),Z5245,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2680 52),Z5644,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4010 u106 106),Z6708,(R u7 Z306 7)⟩,⟨Z1032,Z4715,Z7577,Z1032⟩,⟨(R u71 Z2018 71),Z5361,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2924 104),(R (R Z5782 u106 106) u127 127),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z488 u106 106),Z4240,Z6810,(R Z488 u106 106)⟩,⟨Z1182,Z4847,Z1182,Z1182⟩,⟨Z2249,(R Z5448 u27 27),Z2249,Z2249⟩,⟨(R u126 Z3302 126),Z5866,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R Z4386 u93 93),Z6937,Z621⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z4971 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2454,(R (R Z5543 u93 93) u106 106),Z2454,Z2454⟩,⟨Z3500,Z6134,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z6448,(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z4614,Z7227,(R u65 Z853 65)⟩,⟨Z1822,Z5287,Z1822,Z1822⟩,⟨Z2764,Z5673,Z2764,Z2764⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4042,Z6732,(R (R u71 Z333 71) u79 79)⟩,⟨Z1076,Z4746,(R Z7672 u99 99),Z1076⟩,⟨(R u104 Z2075 104),Z5397,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2957 121),Z5805,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4279,Z6835,(R Z540 u79 79)⟩,⟨Z1222,Z4878,Z1222,Z1222⟩,⟨Z2275,(R Z5478 u27 27),Z2275,Z2275⟩,⟨Z3331,Z5974,Z3331,Z3331⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4419 u93 93) u127 127),(R Z7016 u99 99),(R u46 Z667 46)⟩,⟨(R u126 Z1545 126),(R Z5001 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2512 57),(R Z5566 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z6192,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3860,Z6512,(R Z166 u20 20)⟩,⟨(R u84 Z903 84),Z4651,Z7301,(R u84 Z903 84)⟩,⟨Z1885,Z5310,Z1885,Z1885⟩,⟨Z2825,Z5699,Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4083 u106 106),Z6756,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1116,Z4796,(R Z7800 u99 99),Z1116⟩,⟨(R u46 Z2149 46),Z5413,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3030 57),Z5833,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4320 u27 27),Z6871,(R Z569 u28 28)⟩,⟨Z1288,Z4898,Z1288,Z1288⟩,⟨Z2334,(R Z5494 u27 27),Z2334,Z2334⟩,⟨Z3382,Z6028,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u110 110),Z4460,Z7056,(R Z703 u110 110)⟩,⟨Z1606,Z5049,Z1606,Z1606⟩,⟨(R u52 Z2576 52),(R (R Z5583 u93 93) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3609,Z6260,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z6280,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4466 u127 127),Z7064,(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5206,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2608 u116 116),Z5591,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z194,Z3866,Z6532,Z194⟩,⟨Z909,Z4662,Z7367,Z909⟩,⟨(R u102 Z1899 102),(R Z5315 u27 27),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2833,(R Z5704 u127 127),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z415 65),Z4096,Z6763,(R u65 Z415 65)⟩,⟨Z1124,(R (R Z4803 u27 27) u106 106),(R Z7829 u99 99),Z1124⟩,⟨Z2194,(R (R Z5418 u27 27) u93 93),Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z5838,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4332 u27 27) u106 106),Z6885,(R u92 Z575 92)⟩,⟨(R u92 Z1316 92),(R Z4903 u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2346 u110 110),(R Z5499 u27 27),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z6044,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3666,Z6340,(R u65 Z26 65)⟩,⟨Z777,(R Z4556 u106 106),(R Z7121 u99 99),Z777⟩,⟨(R u65 Z1694 65),(R Z5226 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5628,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3983,(R Z6640 u99 99),(R u102 Z288 102)⟩,⟨(R u84 Z999 84),Z4695,Z7475,(R u84 Z999 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5346,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2874,(R Z5771 u106 106),Z2874,Z2874⟩⟩,⟨⟨Z456,(R Z4196 u27 27),Z6787,Z456⟩,⟨(R u71 Z1158 71),Z4832,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2238,(R Z5436 u27 27),Z2238,Z2238⟩,⟨(R u126 Z3204 126),Z5855,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4360 u27 27),Z6906,(R u92 Z592 92)⟩,⟨(R u92 Z1421 92),(R (R Z4956 u27 27) u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2423,(R Z5518 u93 93),Z2423,Z2423⟩,⟨Z3446,Z6104,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z6404,(R u1 Z43 1)⟩,⟨Z811,(R Z4583 u106 106),Z7189,Z811⟩,⟨Z1771,(R Z5268 u106 106),Z1771,Z1771⟩,⟨Z2719,Z5650,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z4022,Z6717,(R u7 Z316 7)⟩,⟨Z1046,Z4723,(R Z7614 u99 99),Z1046⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5378 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u57 Z2946 57),(R (R Z5787 u106 106) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R Z4249 u127 127),Z6817,Z493⟩,⟨Z1202,(R Z4864 u106 106),Z1202,Z1202⟩,⟨Z2254,(R (R Z5453 u27 27) u127 127),Z2254,Z2254⟩,⟨Z3317,(R Z5871 u127 127),Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4399 u93 93),Z6955,(R (R Z649 u79 79) u93 93)⟩,⟨(R u92 Z1443 92),Z4979,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2487,(R (R Z5548 u93 93) u106 106),Z2487,Z2487⟩,⟨Z3517,Z6148,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R Z6468 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4630,Z7269,Z873⟩,⟨Z1833,Z5296,Z1833,Z1833⟩,⟨Z2771,Z5685,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),Z4059,(R Z6741 u99 99),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4774 u106 106),(R Z7705 u99 99),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5402 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z5814,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,Z4296,Z6853,Z546⟩,⟨Z1232,Z4884,Z1232,Z1232⟩,⟨(R Z2289 u106 106),(R Z5483 u27 27),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3351,Z5988,Z3351,Z3351⟩⟩,⟨⟨Z681,(R Z4432 u106 106),Z7038,Z681⟩,⟨Z1557,(R Z5019 u106 106),Z1557,Z1557⟩,⟨(R u121 Z2538 121),(R Z5572 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z6208 u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z6296,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z4482,Z7073,(R u7 Z722 7)⟩,⟨Z1640,(R Z5210 u27 27),Z1640,Z1640⟩,⟨Z2613,(R Z5608 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z6586,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4670 u127 127),Z7392,(R (R Z938 u20 20) u27 27)⟩,⟨(R u102 Z1905 102),(R Z5320 u27 27),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2843,(R Z5753 u106 106),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z424 65),Z4102,Z6768,(R u65 Z424 65)⟩,⟨Z1128,(R Z4807 u27 27),Z1128,Z1128⟩,⟨Z2207,(R (R Z5423 u27 27) u93 93),Z2207,Z2207⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5842 u127 127),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R Z4341 u27 27),Z6889,Z579⟩,⟨(R u92 Z1328 92),Z4929,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5503 u27 27),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3422,Z6054,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z6356,(R u65 Z30 65)⟩,⟨Z782,(R Z4562 u106 106),(R Z7145 u99 99),Z782⟩,⟨Z1712,(R Z5231 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z5632,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3992 u27 27),(R Z6652 u99 99),(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4700,Z7508,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1993 7),(R Z5353 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z5775 u106 106),Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4215 u106 106),Z6798,Z462⟩,⟨(R u71 Z1167 71),(R Z4839 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z5440 u27 27),Z2242,Z2242⟩,⟨Z3230,(R Z5859 u127 127),Z3230,Z3230⟩⟩,⟨⟨Z603,(R (R Z4366 u27 27) u127 127),Z6920,Z603⟩,⟨(R u92 Z1426 92),(R Z4961 u27 27),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2429,(R Z5523 u93 93),Z2429,Z2429⟩,⟨Z3470,Z6114,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R Z6422 u99 99),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),Z4590,Z7198,(R u1 Z825 1)⟩,⟨Z1788,(R Z5275 u106 106),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5665 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4030,Z6723,(R u71 Z321 71)⟩,⟨Z1053,(R Z4731 u127 127),Z7634,Z1053⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5383,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z2950 121),(R Z5795 u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4258 u93 93),Z6825,(R Z517 u27 27)⟩,⟨(R u84 Z1209 84),Z4868,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,(R (R Z5467 u27 27) u106 106),Z2258,Z2258⟩,⟨Z3321,Z5958,Z3321,Z3321⟩⟩,⟨⟨Z653,(R Z4405 u93 93),Z6978,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4990 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u104 Z2497 104),(R Z5557 u93 93),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3527,Z6172,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z6484,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z888 u20 20),Z4640,Z7287,(R Z888 u20 20)⟩,⟨(R u104 Z1855 104),Z5303,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2807 126),(R Z5692 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4064 u27 27),Z6748,(R u71 Z362 71)⟩,⟨Z1103,Z4781,Z7772,Z1103⟩,⟨(R u121 Z2123 121),Z5406,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5822 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,Z4307,Z6860,Z551⟩,⟨(R u57 Z1254 57),Z4889,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2293,(R (R Z5487 u27 27) u127 127),Z2293,Z2293⟩,⟨Z3357,Z6000,Z3357,Z3357⟩⟩,⟨⟨Z689,Z4444,Z7047,Z689⟩,⟨(R Z1574 u27 27),Z5034,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6224,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z6308,(R u1 Z18 1)⟩,⟨Z762,Z4495,Z7081,Z762⟩,⟨(R u92 Z1650 92),(R Z5215 u27 27),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u52 Z2620 52),(R Z5612 u106 106),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R Z6602 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z943 u27 27),Z4682,Z7419,(R Z943 u27 27)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5324 u27 27),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2852,(R Z5758 u106 106),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),Z4110,Z6775,(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R (R Z4812 u27 27) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R (R Z5427 u27 27) u93 93),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z5846 u127 127),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z583,(R Z4348 u27 27),(R Z6894 u99 99),Z583⟩,⟨(R u92 Z1372 92),Z4940,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2401,(R (R Z5507 u27 27) u127 127),Z2401,Z2401⟩,⟨Z3428,Z6068,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z6374 u99 99),(R u65 Z34 65)⟩,⟨Z799,(R Z4570 u106 106),(R Z7157 u99 99),Z799⟩,⟨Z1741,Z5240,Z1741,Z1741⟩,⟨(R u52 Z2674 52),Z5639,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3999,Z6690,(R u7 Z303 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4706 u127 127),(R Z7548 u99 99),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5358,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2913,(R Z5779 u106 106),Z2913,Z2913⟩⟩,⟨⟨Z478,Z4232,Z6803,Z478⟩,⟨(R u71 Z1174 71),Z4844,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R Z5445 u27 27),Z2246,Z2246⟩,⟨(R (R Z3234 u61 61) u64 64),Z5863,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z615,(R Z4376 u93 93),Z6928,Z615⟩,⟨(R u92 Z1430 92),(R Z4966 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5527 u93 93),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3489,Z6124,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z6436,(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4602,(R Z7220 u99 99),(R u65 Z847 65)⟩,⟨Z1818,(R Z5284 u127 127),Z1818,Z1818⟩,⟨Z2757,(R Z5669 u106 106),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4039,Z6728,(R u71 Z328 71)⟩,⟨(R Z1073 u93 93),(R Z4741 u106 106),Z7659,(R Z1073 u93 93)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5390,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u121 Z2954 121),(R Z5801 u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z523,(R Z4274 u106 106),Z6831,Z523⟩,⟨(R u84 Z1219 84),Z4873,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2262,(R (R Z5471 u27 27) u106 106),Z2262,Z2262⟩,⟨Z3325,Z5968,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z661 46),(R Z4412 u93 93),Z7003,(R u46 Z661 46)⟩,⟨(R u126 Z1541 126),Z4997,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2503 u110 110),(R Z5562 u93 93),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3534,Z6182,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z6504,Z163⟩,⟨Z897,(R Z4648 u127 127),Z7296,Z897⟩,⟨(R (R Z1868 u99 99) u116 116),Z5307,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5696,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4071,Z6752,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1108,Z4787,Z7795,Z1108⟩,⟨(R Z2131 u106 106),Z5410,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3020 57),Z5830,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,(R (R Z4314 u27 27) u93 93),(R Z6866 u99 99),Z559⟩,⟨(R u121 Z1276 121),Z4895,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2299 46),(R Z5491 u27 27),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,Z6014,Z3375,Z3375⟩⟩,⟨⟨(R Z700 u110 110),Z4455,Z7053,(R Z700 u110 110)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5045,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2556,(R (R Z5580 u93 93) u127 127),Z2556,Z2556⟩,⟨Z3594,Z6244,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z6324 u99 99),(R u65 Z22 65)⟩,⟨Z772,Z4506,Z7107,Z772⟩,⟨(R u1 Z1663 1),(R Z5220 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z5619,Z2657,Z2657⟩⟩,⟨⟨(R Z269 u38 38),(R Z3935 u106 106),Z6620,(R Z269 u38 38)⟩,⟨(R u84 Z952 84),Z4687,(R Z7461 u99 99),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5334 u93 93),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2863,(R Z5766 u106 106),Z2863,Z2863⟩⟩,⟨⟨Z452,Z4115,Z6782,Z452⟩,⟨(R u7 Z1145 7),(R Z4824 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,(R Z5431 u27 27),Z2228,Z2228⟩,⟨(R u126 Z3199 126),(R Z5851 u127 127),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4354 u27 27),Z6900,(R u92 Z588 92)⟩,⟨(R u92 Z1377 92),Z4950,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2413,(R Z5513 u93 93),Z2413,Z2413⟩,⟨Z3439,Z6080,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,Z6388,(R u1 Z39 1)⟩,⟨(R Z806 u79 79),(R Z4577 u106 106),Z7179,(R Z806 u79 79)⟩,⟨Z1754,(R Z5248 u106 106),Z1754,Z1754⟩,⟨(R u52 Z2683 52),Z5645,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4011 u106 106),Z6713,(R u7 Z308 7)⟩,⟨Z1034,Z4716,Z7601,Z1034⟩,⟨(R u71 Z2019 71),(R Z5362 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2926 u116 116),(R Z5783 u106 106),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z489 u106 106),Z4244,(R Z6811 u99 99),(R Z489 u106 106)⟩,⟨Z1186,(R Z4859 u106 106),Z1186,Z1186⟩,⟨Z2250,(R Z5449 u27 27),Z2250,Z2250⟩,⟨(R u126 Z3304 126),(R Z5867 u127 127),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z623,(R Z4390 u93 93),(R Z6939 u99 99),Z623⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4972 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u46 Z2458 46),(R (R Z5544 u93 93) u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3501,Z6136,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z6450,(R u65 Z71 65)⟩,⟨(R u65 Z854 65),Z4616,Z7234,(R u65 Z854 65)⟩,⟨(R u52 Z1826 52),Z5288,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2766,Z5677,Z2766,Z2766⟩⟩,⟨⟨Z334,Z4044,Z6733,Z334⟩,⟨Z1077,Z4748,Z7682,Z1077⟩,⟨(R u104 Z2081 104),Z5398,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2958 121),(R Z5806 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4286,Z6848,(R Z541 u79 79)⟩,⟨Z1223,Z4880,Z1223,Z1223⟩,⟨Z2276,(R Z5479 u27 27),Z2276,Z2276⟩,⟨Z3333,Z5976,Z3333,Z3333⟩⟩,⟨⟨(R u46 Z670 46),Z4422,(R Z7018 u99 99),(R u46 Z670 46)⟩,⟨(R u126 Z1546 126),(R Z5013 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z5567 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z6198,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3861,Z6518,(R u84 Z183 84)⟩,⟨(R u84 Z904 84),Z4652,Z7303,(R u84 Z904 84)⟩,⟨Z1888,(R Z5311 u127 127),Z1888,Z1888⟩,⟨Z2826,Z5700,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4084 u106 106),(R Z6757 u99 99),Z387⟩,⟨Z1118,Z4797,(R Z7802 u99 99),Z1118⟩,⟨Z2151,(R Z5414 u127 127),Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R Z5834 u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4322 u27 27),Z6878,(R Z570 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4899,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z5495 u27 27),Z2336,Z2336⟩,⟨Z3384,Z6030,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u110 110),Z4461,Z7057,(R Z704 u110 110)⟩,⟨Z1614,Z5052,Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5584 u93 93),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z6264,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z6284,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z4474 u106 106),Z7067,(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5207 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z5593,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,Z6572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z4664,(R Z7370 u99 99),Z910⟩,⟨(R u102 Z1900 102),(R (R Z5317 u27 27) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2836,Z5705,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),Z4098,Z6764,(R u65 Z418 65)⟩,⟨Z1125,(R Z4804 u27 27),Z7837,Z1125⟩,⟨Z2196,(R (R Z5419 u27 27) u93 93),Z2196,Z2196⟩,⟨(R u121 Z3059 121),Z5839,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z576,(R Z4334 u27 27),Z6886,Z576⟩,⟨(R u92 Z1317 92),(R Z4922 u27 27),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2347,(R Z5500 u27 27),Z2347,Z2347⟩,⟨Z3412,Z6046,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,Z6348,(R u65 Z27 65)⟩,⟨Z778,(R Z4558 u106 106),(R Z7138 u99 99),Z778⟩,⟨(R u65 Z1695 65),(R Z5227 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5629,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3986,(R Z6642 u99 99),(R u102 Z289 102)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4696,Z7483,(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1977,Z5347,Z1977,Z1977⟩,⟨(R Z2875 u127 127),(R Z5772 u106 106),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z459,(R Z4197 u93 93),Z6789,Z459⟩,⟨(R u71 Z1161 71),Z4833,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2239 u99 99),(R Z5437 u27 27),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3206 126),(R Z5856 u127 127),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z594,(R Z4362 u27 27),(R Z6910 u99 99),Z594⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4957 u27 27),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2425,(R Z5519 u93 93),Z2425,Z2425⟩,⟨Z3447,Z6108,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z6408,(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R Z4584 u106 106),Z7191,(R u1 Z814 1)⟩,⟨Z1773,(R Z5269 u106 106),Z1773,Z1773⟩,⟨Z2735,(R Z5651 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4024,Z6718,(R u7 Z317 7)⟩,⟨Z1047,Z4724,(R Z7617 u99 99),Z1047⟩,⟨(R u104 Z2061 104),(R Z5379 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2947 57),(R (R Z5788 u106 106) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z497,(R Z4252 u127 127),Z6820,Z497⟩,⟨(R Z1203 u20 20),(R Z4865 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2255,(R (R Z5464 u27 27) u106 106),Z2255,Z2255⟩,⟨Z3318,(R Z5872 u127 127),Z3318,Z3318⟩⟩,⟨⟨(R Z650 u93 93),(R Z4400 u93 93),Z6959,(R Z650 u93 93)⟩,⟨Z1458,Z4983,Z1458,Z1458⟩,⟨(R u104 Z2488 104),(R (R Z5549 u93 93) u106 106),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3519,Z6154,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z6472,(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4631,(R Z7274 u99 99),Z882⟩,⟨(R u52 Z1834 52),(R Z5297 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2800 126),Z5688,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4060,Z6742,(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4775,(R Z7714 u99 99),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z5403,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z5815 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,Z4303,(R Z6856 u99 99),Z547⟩,⟨Z1235,Z4886,Z1235,Z1235⟩,⟨(R Z2290 u106 106),(R Z5484 u27 27),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3352,Z5994,Z3352,Z3352⟩⟩,⟨⟨Z683,Z4434,Z7041,Z683⟩,⟨Z1562,Z5027,Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z5573 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6210,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,Z6298,(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z4484,(R Z7075 u99 99),(R u7 Z723 7)⟩,⟨(R u92 Z1643 92),(R (R Z5212 u27 27) u106 106),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u52 Z2614 52),(R Z5609 u106 106),(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,Z6588,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),(R Z4672 u127 127),Z7412,(R Z940 u20 20)⟩,⟨Z1911,(R Z5321 u27 27),Z1911,Z1911⟩,⟨Z2848,(R Z5754 u106 106),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),Z4103,Z6770,(R u65 Z427 65)⟩,⟨Z1129,(R Z4809 u27 27),Z1129,Z1129⟩,⟨Z2208,(R (R Z5424 u27 27) u93 93),Z2208,Z2208⟩,⟨(R u92 Z3107 92),Z5843,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4342 u27 27),Z6890,(R u92 Z580 92)⟩,⟨Z1339,Z4932,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5504 u27 27),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3424,Z6056,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z6358,(R u65 Z31 65)⟩,⟨Z783,(R Z4564 u106 106),(R Z7152 u99 99),Z783⟩,⟨Z1726,(R Z5233 u93 93),Z1726,Z1726⟩,⟨(R u52 Z2669 52),Z5635,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3994 u93 93),Z6660,(R u102 Z293 102)⟩,⟨(R u84 Z1008 84),Z4702,Z7513,(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z5354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2885 52),(R Z5776 u106 106),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z467,Z4221,(R Z6799 u99 99),Z467⟩,⟨(R u71 Z1169 71),Z4840,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R Z5441 u27 27),Z2243,Z2243⟩,⟨Z3231,Z5860,Z3231,Z3231⟩⟩,⟨⟨Z605,(R (R Z4368 u27 27) u127 127),Z6923,Z605⟩,⟨(R u92 Z1427 92),(R Z4963 u27 27),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2438,(R Z5524 u93 93),Z2438,Z2438⟩,⟨Z3471,Z6116,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R Z6424 u99 99),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),Z4594,Z7203,(R u1 Z827 1)⟩,⟨Z1789,Z5277,Z1789,Z1789⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5666 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4034,(R Z6724 u99 99),(R u71 Z322 71)⟩,⟨Z1056,(R Z4732 u127 127),Z7639,Z1056⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5387,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u121 Z2951 121),Z5796,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4259 u93 93),Z6826,(R Z518 u27 27)⟩,⟨Z1212,Z4869,Z1212,Z1212⟩,⟨Z2259,(R (R Z5468 u27 27) u106 106),Z2259,Z2259⟩,⟨Z3322,Z5960,Z3322,Z3322⟩⟩,⟨⟨Z654,(R Z4407 u93 93),Z6983,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4992 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u104 Z2498 104),(R Z5559 u93 93),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3528,Z6174,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,Z6490,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),Z4643,Z7289,(R u84 Z891 84)⟩,⟨(R u104 Z1857 104),Z5304,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2809 126),Z5693,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4067 u93 93),Z6749,(R u71 Z363 71)⟩,⟨Z1104,Z4782,(R Z7778 u99 99),Z1104⟩,⟨(R u121 Z2125 121),(R Z5407 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5826,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z553,Z4308,Z6862,Z553⟩,⟨(R Z1256 u27 27),Z4891,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2294 u106 106),(R Z5488 u27 27),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,(R Z6002 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z690,Z4448,Z7049,Z690⟩,⟨Z1584,Z5037,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z5577 u93 93),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z6232,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z6316,(R u65 Z19 65)⟩,⟨Z764,Z4496,Z7083,Z764⟩,⟨(R u92 Z1651 92),(R Z5216 u27 27),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u52 Z2623 52),(R Z5614 u106 106),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z247,Z3895,(R Z6604 u99 99),Z247⟩,⟨(R u84 Z947 84),Z4683,Z7420,(R u84 Z947 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5325 u27 27),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2855,(R Z5759 u106 106),Z2855,Z2855⟩⟩,⟨⟨Z436,Z4111,Z6776,Z436⟩,⟨(R u7 Z1139 7),(R Z4819 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,(R (R Z5428 u27 27) u93 93),Z2216,Z2216⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5847,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4350 u27 27),Z6895,(R u92 Z584 92)⟩,⟨(R u92 Z1373 92),Z4947,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2402,(R (R Z5508 u27 27) u127 127),Z2402,Z2402⟩,⟨Z3430,Z6072,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z6376 u99 99),(R u1 Z36 1)⟩,⟨Z800,(R Z4571 u106 106),Z7159,Z800⟩,⟨(R u102 Z1744 102),Z5241,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2677 52),Z5641,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4002,Z6698,(R u7 Z304 7)⟩,⟨Z1023,(R Z4707 u127 127),(R Z7549 u99 99),Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5359,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2914 104),(R Z5780 u106 106),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z483,Z4235,Z6806,Z483⟩,⟨(R u71 Z1175 71),Z4845,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z5446 u27 27),Z2247,Z2247⟩,⟨(R (R Z3235 u61 61) u64 64),Z5864,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4382 u93 93) u106 106),Z6933,Z618⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z4967 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5529 u93 93),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3491,Z6126,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z6440,(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4603,Z7223,(R u65 Z849 65)⟩,⟨Z1820,Z5285,Z1820,Z1820⟩,⟨Z2758,(R Z5670 u106 106),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4040,Z6730,(R u71 Z329 71)⟩,⟨(R Z1074 u93 93),Z4743,(R Z7660 u99 99),(R Z1074 u93 93)⟩,⟨(R u104 Z2073 104),Z5395,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2955 121),Z5802,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z529,(R Z4276 u106 106),(R Z6832 u99 99),Z529⟩,⟨(R u84 Z1220 84),Z4874,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2273,(R (R (R Z5472 u27 27) u106 106) u127 127),Z2273,Z2273⟩,⟨Z3326,Z5970,Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4415 u93 93),Z7005,Z663⟩,⟨(R u126 Z1542 126),Z4999,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z5564 u93 93),Z2507,Z2507⟩,⟨Z3545,Z6184,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R Z6506 u99 99),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),Z4649,Z7298,(R u84 Z901 84)⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R Z5697 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4076,Z6753,(R u71 Z368 71)⟩,⟨Z1110,Z4792,(R Z7797 u99 99),Z1110⟩,⟨(R u46 Z2143 46),(R Z5411 u127 127),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3021 57),(R Z5831 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z561,(R (R Z4315 u27 27) u93 93),(R Z6868 u99 99),Z561⟩,⟨(R u121 Z1277 121),Z4896,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),(R Z5492 u27 27),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3376,Z6016,Z3376,Z3376⟩⟩,⟨⟨(R Z701 u110 110),Z4456,Z7054,(R Z701 u110 110)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5047,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2560,(R Z5581 u93 93),Z2560,Z2560⟩,⟨Z3596,Z6248,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z6328,(R u65 Z23 65)⟩,⟨Z773,Z4508,Z7109,Z773⟩,⟨(R u1 Z1666 1),(R (R Z5221 u27 27) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5623,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3955,Z6628,(R Z270 u38 38)⟩,⟨Z969,Z4688,Z7465,Z969⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5335 u93 93),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2864,(R (R Z5767 u106 106) u127 127),Z2864,Z2864⟩⟩,⟨⟨Z453,Z4116,Z6784,Z453⟩,⟨(R u7 Z1146 7),(R Z4828 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,(R (R Z5433 u27 27) u106 106),Z2234,Z2234⟩,⟨(R u126 Z3200 126),(R Z5852 u127 127),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4356 u27 27),Z6901,(R u92 Z589 92)⟩,⟨Z1384,(R (R Z4952 u27 27) u93 93),Z1384,Z1384⟩,⟨Z2415,(R Z5514 u93 93),Z2415,Z2415⟩,⟨Z3441,Z6092,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z6392,(R u1 Z40 1)⟩,⟨(R Z807 u79 79),(R Z4579 u106 106),(R Z7181 u99 99),(R Z807 u79 79)⟩,⟨(R u102 Z1757 102),Z5250,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z5647,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4012 u106 106),Z6714,(R u7 Z311 7)⟩,⟨Z1038,(R Z4719 u127 127),Z7602,Z1038⟩,⟨(R u71 Z2023 71),(R Z5374 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z5784 u106 106),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4246,Z6812,(R Z490 u106 106)⟩,⟨Z1196,(R Z4861 u106 106),Z1196,Z1196⟩,⟨Z2251,(R Z5450 u27 27),Z2251,Z2251⟩,⟨(R u126 Z3305 126),(R Z5868 u127 127),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z625,(R Z4391 u93 93),Z6940,Z625⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z4976 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2461,(R (R Z5545 u93 93) u106 106),Z2461,Z2461⟩,⟨Z3503,Z6138,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3809,Z6452,Z87⟩,⟨(R u65 Z856 65),(R Z4618 u127 127),Z7261,(R u65 Z856 65)⟩,⟨Z1827,Z5290,Z1827,Z1827⟩,⟨Z2767,Z5678,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z335 7),(R Z4046 u127 127),Z6735,(R u7 Z335 7)⟩,⟨Z1079,Z4749,(R Z7698 u99 99),Z1079⟩,⟨Z2083,Z5399,Z2083,Z2083⟩,⟨(R u121 Z2959 121),Z5808,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z543,Z4292,(R Z6849 u99 99),Z543⟩,⟨Z1224,Z4881,Z1224,Z1224⟩,⟨Z2285,(R (R Z5480 u27 27) u127 127),Z2285,Z2285⟩,⟨Z3335,Z5980,Z3335,Z3335⟩⟩,⟨⟨(R Z673 u30 30),Z4424,(R Z7021 u99 99),(R Z673 u30 30)⟩,⟨(R Z1547 u93 93),(R Z5014 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2521 57),(R Z5568 u93 93),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z6200,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3862,Z6520,(R u84 Z186 84)⟩,⟨(R u84 Z905 84),Z4654,(R Z7313 u99 99),(R u84 Z905 84)⟩,⟨(R Z1893 u38 38),(R Z5312 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2827,(R Z5701 u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4086,Z6758,(R u1 Z389 1)⟩,⟨Z1119,(R (R Z4799 u27 27) u93 93),(R Z7819 u99 99),Z1119⟩,⟨(R u46 Z2154 46),Z5415,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3046 121),Z5835,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4324 u27 27),Z6880,(R Z571 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4900 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R Z5496 u27 27),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,Z6032,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4462,Z7059,(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5054,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R (R Z5585 u93 93) u127 127),Z2596,Z2596⟩,⟨Z3613,(R Z6266 u99 99),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37330 ok37330)
