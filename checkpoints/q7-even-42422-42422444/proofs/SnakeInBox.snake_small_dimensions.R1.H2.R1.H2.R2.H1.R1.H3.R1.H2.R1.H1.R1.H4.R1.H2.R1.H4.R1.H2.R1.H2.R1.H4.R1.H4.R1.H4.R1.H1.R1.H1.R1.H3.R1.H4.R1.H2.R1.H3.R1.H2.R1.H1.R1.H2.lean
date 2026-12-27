import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27437 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573242) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 1008905279289163828) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 747678904554274836) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1663115) (lf 8053899275) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 105560632983610) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621101266) (lf 16443228192) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326241) (lf 104464745021472) (lf 3326241) (lf 3326241))) (node (node (lf 945853788618653843) (lf 963853891194765336) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12416639157) (lf 1053947873035337792) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1130514568956166192) (lf 53332690018337) (lf 53332690018337)) (lf 3244369)) (node (node (lf 2214846491) (lf 963864885774172204) (lf 2214846491) (lf 2214846491)) (node (lf 1613957) (lf 1053962167626055770) (lf 1613957) (lf 1613957)) (node (lf 7449927759) (lf 999873890375434248) (lf 7449927759) (lf 7449927759)) (lf 810731504870522904))) (node (node (node (lf 1335431) (lf 963875879145439243) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 100062269489206) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1513262256791076880) (lf 138001461182484) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3318163) (lf 101165404733462) (lf 3318163) (lf 3318163))) (node (node (lf 385031) (lf 774702705636900888) (lf 385031) (lf 385031)) (node (lf 106114751783085) (lf 1008926169741606970) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691792317210438565912) (lf 1103478676735262756) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3375405) (lf 130854635290656) (lf 3375405) (lf 3375405))) (node (node (lf 810731505810817156) (lf 1053925883742339096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581245) (lf 1053962166686400596) (lf 1581245) (lf 1581245)) (node (lf 1859683) (lf 134705074077790) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 10625756967207516225552) (lf 94565517017132) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564335815) (lf 128650914381924) (lf 14564335815) (lf 14564335815)) (node (lf 811059) (lf 891813890416492552) (lf 811059) (lf 811059)) (lf 83571944390680))) (node (node (node (lf 4630814725) (lf 9060679764) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 1053942375477051446) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839151171) (lf 138001997414422) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 891802890870751254) (lf 3195149) (lf 3195149))) (node (node (lf 1433759) (lf 819738701776470040) (lf 1433759) (lf 1433759)) (node (lf 12148170915) (lf 128650377510970) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331868826) (lf 1130500274633703462) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522869) (lf 891813892429758502) (lf 3522869) (lf 3522869))) (node (node (lf 48930482233365) (lf 8264961094718503436332) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 128650914381908) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 1130517869235929162) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 15235080355) (lf 98961684119604) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 1103473177297993736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763)) (lf 819754097288069172))) (node (node (node (lf 1122313) (lf 119856096542810) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 100062404050998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544182333624451366932) (lf 138001461231642) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211543) (lf 111063023042582) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 8633941001194523066392) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 963875881427320896) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 1130534359494672422) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178821) (lf 118760007991384) (lf 3178821) (lf 3178821))) (node (node (lf 10404224882845061103626) (lf 864785692092792876) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5570601027) (lf 117655798071382) (lf 5570601027) (lf 5570601027)) (node (lf 9224435015574619766954) (lf 8781316786604770230280) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473785)) (node (node (lf 810742502000967812) (lf 98962758074420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15906463885) (lf 1103496267042521096) (lf 15906463885) (lf 15906463885)) (node (lf 16577642678) (lf 1071933684510277644) (lf 16577642678) (lf 16577642678)) (lf 98965375615028)))) (node (node (node (node (lf 286727) (lf 9060532282) (lf 286727) (lf 286727)) (node (lf 1515687) (lf 1008905280631341108) (lf 1515687) (lf 1515687)) (node (lf 7449862223) (lf 138001461116940) (lf 7449862223) (lf 7449862223)) (node (lf 25636487262) (lf 972858889278242836) (lf 25636487262) (lf 25636487262))) (node (node (lf 9887652990688889487364) (lf 128650914381835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 123151745450042) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 134703730999328) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 972868784883023904) (lf 3309861) (lf 3309861))) (node (node (lf 46732801122323) (lf 1008889886126374936) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639129) (lf 1053947873974894656) (lf 12416639129) (lf 12416639129)) (node (lf 6510223393) (lf 1130525564072607792) (lf 6510223393) (lf 6510223393)) (lf 3277139)) (node (node (lf 6375596059) (lf 8634058105779951190060) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 123152819322976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040935598) (lf 855774098280972296) (lf 16040935598) (lf 16040935598)) (lf 963853892201398296))) (node (node (node (lf 1597587) (lf 105562176946240) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 864791189650931766) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271053890756624) (lf 16844587030) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 3449251) (lf 91262015504406) (lf 3449251) (lf 3449251))) (node (node (lf 81605370723245044590002182) (lf 7084360455804573614104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 119854821228602) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272217) (lf 138001461313572) (lf 15101272217) (lf 15101272217)) (node (lf 3522861) (lf 936859778536783904) (lf 3522861) (lf 3522861))) (node (node (lf 47832447000599) (lf 810742496564248620) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 123152148201556) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806307) (lf 138001864179780) (lf 6778806307) (lf 6778806307)) (lf 3424613)) (node (node (lf 2617548835) (lf 94566053969964) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 8053981286) (lf 14564253833) (lf 14564253833)) (node (lf 2056437) (lf 1071957875511640072) (lf 2056437) (lf 2056437)) (lf 94561892663307))) (node (node (node (lf 11074183301) (lf 1008923970718318603) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 963870382527004726) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 138003205521430) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3326221) (lf 891803990382395414) (lf 3326221) (lf 3326221))) (node (node (lf 1187857) (lf 83568521330712) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 981890277923520576) (lf 1482805) (lf 1482805)) (node (lf 745557) (lf 138001461329958) (lf 745557) (lf 745557)) (node (lf 3359035) (lf 999900283486847014) (lf 3359035) (lf 3359035))) (node (node (lf 10330573011789929414664) (lf 819749697698054188) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197744817) (lf 8634058128869695373398) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 1130534362313244752) (lf 61030076604459) (lf 61030076604459)) (lf 3457393)) (node (node (lf 1351717) (lf 98962892079156) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 1103478674856214536) (lf 13893198019) (lf 13893198019)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543)) (lf 98961684070411))) (node (node (node (lf 1188963496839159814) (lf 123154362990688) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1433647) (lf 1053942375477198902) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 936857579513495574) (lf 3408153) (lf 3408153))) (node (node (lf 14027202705) (lf 1008889885857841176) (lf 14027202705) (lf 14027202705)) (node (lf 1396180759362289702) (lf 8634058116775067467840) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610245099679) (lf 138001461362730) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211591) (lf 972888582535184458) (lf 3211591) (lf 3211591))) (node (node (lf 14698111123) (lf 864785694508711980) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 1008926170144309338) (lf 13624713411) (lf 13624713411)) (node (lf 1941677) (lf 792708304429301768) (lf 1941677) (lf 1941677)) (lf 3219847)) (node (node (lf 10846928735012479320070) (lf 98964100251700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906414733) (lf 1103503963624030216) (lf 15906414733) (lf 15906414733)) (node (lf 25233924184) (lf 765688905285763084) (lf 25233924184) (lf 25233924184)) (lf 981884783385329718)))) (node (node (node (node (lf 286739) (lf 7516667911) (lf 286739) (lf 286739)) (node (lf 1450149) (lf 1053941275965571124) (lf 1450149) (lf 1450149)) (node (lf 16040730831) (lf 1130525561656688652) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 101165002129428) (lf 3187075) (lf 3187075))) (node (node (lf 11611021453) (lf 6715389545532692463640) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446959) (lf 7516880954) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 138003205521440) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 12752191520) (lf 3260711) (lf 3260711))) (node (node (lf 46732801122309) (lf 83569729634328) (lf 46732801122309) (lf 46732801122309)) (node (lf 864792845495992472) (lf 117654455763028) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490649) (lf 134703329247300) (lf 141302345490649) (lf 141302345490649)) (lf 3359063)) (node (node (lf 14966841503) (lf 1008900881376870444) (lf 14966841503) (lf 14966841503)) (node (lf 13893165251) (lf 123153356210272) (lf 13893165251) (lf 13893165251)) (node (lf 131407344681134) (lf 7969741112153366380552) (lf 131407344681134) (lf 131407344681134)) (lf 83571944226840))) (node (node (node (lf 1409359877) (lf 123154362794068) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 8633941017687197483062) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843409) (lf 137999849668630) (lf 1843409) (lf 1843409)) (node (lf 3383707) (lf 107756703186966) (lf 3383707) (lf 3383707))) (node (node (lf 1433745) (lf 810731502655930392) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 123153356161082) (lf 3691421747) (lf 3691421747)) (node (lf 6376087579) (lf 1103496268921569316) (lf 6376087579) (lf 6376087579)) (node (lf 3260721) (lf 936849888569327652) (lf 3260721) (lf 3260721))) (node (node (lf 84023517546408279781031942) (lf 810742497772208172) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 6845923412) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772442819) (lf 138003206357080) (lf 15772442819) (lf 15772442819)) (lf 3408231)) (node (node (lf 3422871587) (lf 8043600170231632674868) (lf 3422871587) (lf 3422871587)) (node (lf 14564237449) (lf 1103463281693196296) (lf 14564237449) (lf 14564237449)) (node (lf 2056439) (lf 7969885227341442498568) (lf 2056439) (lf 2056439)) (lf 94567060504620))) (node (node (node (lf 1105927) (lf 117657073139798) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 963870383869182006) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 138004682096662) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 101166478606358) (lf 3260687) (lf 3260687))) (node (node (lf 5435957261) (lf 1053925882802421784) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 1053947873035190336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510338139) (lf 1103492970520854566) (lf 6510338139) (lf 6510338139)) (node (lf 3522875) (lf 8191327237512327004198) (lf 3522875) (lf 3522875))) (node (node (lf 101165338624136) (lf 963864884029112364) (lf 101165338624136) (lf 101165338624136)) (node (lf 9445602264933595545776) (lf 8634085150467459645526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1630361895557480490) (lf 6272523563778688778248) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859)) (node (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246211) (lf 134702926200840) (lf 15772246211) (lf 15772246211)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447)) (lf 98965107015732))) (node (node (node (lf 1138699) (lf 9329049700) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1053942376416755766) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 134701314785312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 999883785980084250) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 83570400591896) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1008911876493148224) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 1130525563669954602) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 1071975470918910040) (lf 3342663) (lf 3342663))) (node (node (lf 12684845197) (lf 94564845781036) (lf 12684845197) (lf 12684845197)) (node (lf 14161633475) (lf 119853613351002) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 972852292208476168) (lf 7584211047) (lf 7584211047)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 963869283149594676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129755929673868) (lf 1103463281961631756) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056429) (lf 1071933684510359564) (lf 2056429) (lf 2056429)) (lf 100063074762759)))) (node (node (node (node (lf 1106053) (lf 8053538827) (lf 1106053) (lf 1106053)) (node (lf 12416589961) (lf 1053941276905127988) (lf 12416589961) (lf 12416589961)) (node (lf 14966972615) (lf 137998641659924) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 855775198597922836) (lf 3252619) (lf 3252619))) (node (node (lf 139271) (lf 7895981166252251250712) (lf 139271) (lf 139271)) (node (lf 11215908654132681342992) (lf 117654455763002) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 138004682096672) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 114361557975072) (lf 3195179) (lf 3195179))) (node (node (lf 12147925139) (lf 1053925882802782232) (lf 12147925139) (lf 12147925139)) (node (lf 172627285327898) (lf 117655797940308) (lf 172627285327898) (lf 172627285327898)) (node (lf 123709958062288) (lf 138002266783818) (lf 123709958062288) (lf 123709958062288)) (lf 3211609)) (node (node (lf 35736342700049) (lf 1053936877919043628) (lf 35736342700049) (lf 35736342700049)) (node (lf 14027382981) (lf 128649974825060) (lf 14027382981) (lf 14027382981)) (node (lf 1657386792661942320) (lf 8781415865796572561416) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053925882802143239))) (node (node (node (lf 2483134469) (lf 9060532308) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 981884780365381686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 16443179030) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 118753161642006) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 819738700702728216) (lf 1695883) (lf 1695883)) (node (lf 3691405347) (lf 8053882938) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 828755801064947750) (lf 3391797) (lf 3391797))) (node (node (lf 18143619768329) (lf 819749694074175532) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 128649974825044) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 1130514570432561222) (lf 195719848542244) (lf 195719848542244)) (lf 3441003)) (node (node (lf 12013838499) (lf 8633895980591412068404) (lf 12013838499) (lf 12013838499)) (node (lf 1712265) (lf 134699301470216) (lf 1712265) (lf 1712265)) (node (lf 2056419) (lf 666609712812425228) (lf 2056419) (lf 2056419)) (lf 1053936880133685292))) (node (node (node (lf 581639) (lf 1053962168632688730) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1008906378800791606) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973385285) (lf 1130494776270176282) (lf 5973385285) (lf 5973385285)) (node (lf 3195157) (lf 1071953475719790614) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 7896071238244798824472) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 963875880085143616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054863) (lf 1103500667102363686) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 7969885249331675054128) (lf 3440961) (lf 3440961))) (node (node (lf 118759605084296) (lf 94564845568044) (lf 118759605084296) (lf 118759605084296)) (node (lf 1153027620096901296) (lf 1053959967663226966) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407411765419) (lf 855765302187819016) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 12148121765) (lf 864790092555223092) (lf 12148121765) (lf 12148121765)) (node (lf 14027415749) (lf 1103490769484300296) (lf 14027415749) (lf 14027415749)) (node (lf 7986798679) (lf 747674506507763724) (lf 7986798679) (lf 7986798679)) (lf 98965107114036))) (node (node (node (lf 614411) (lf 128651921014886) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1008911876090232890) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 134701985955872) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178785) (lf 747687700647411744) (lf 3178785) (lf 3178785))) (node (node (lf 5570224147) (lf 963853889852588056) (lf 5570224147) (lf 5570224147)) (node (lf 1107986675685277862) (lf 105559962189888) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510338137) (lf 138001461411888) (lf 6510338137) (lf 6510338137)) (node (lf 3260747) (lf 8781650096957661364312) (lf 3260747) (lf 3260747))) (node (node (lf 12617728140) (lf 8043744281021662281772) (lf 12617728140) (lf 12617728140)) (node (lf 55531042021443) (lf 1053962166686498906) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076833871) (lf 747672307484590088) (lf 61030076833871) (lf 61030076833871)) (lf 3539327)) (node (node (lf 11879637157) (lf 981883681524891700) (lf 11879637157) (lf 11879637157)) (node (lf 5436465223) (lf 137998104789004) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 972878683977744396) (lf 2105533) (lf 2105533)) (lf 100063611633675))))) (node (node (node (node (node (lf 155653) (lf 119852807700491) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 1008905279423381556) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652382) (lf 792714901499068436) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1155085) (lf 9329115238) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 105561169854522) (lf 16040452267) (lf 16040452267)) (node (lf 1108004270019068102) (lf 16845881376) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178789) (lf 882796790993436704) (lf 3178789) (lf 3178789))) (node (node (lf 1220629) (lf 8265123213309972791320) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 105560633294912) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332689952801) (lf 1103496269726875696) (lf 53332689952801) (lf 53332689952801)) (lf 3260753)) (node (node (lf 2214846487) (lf 963864886311043116) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 119854821408858) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 6272631650169745866760) (lf 7449927727) (lf 7449927727)) (lf 819738704125280280))) (node (node (node (lf 1597575) (lf 105562176798784) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1053942375476838454) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 1130517865612050452) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3326211) (lf 104463939616790) (lf 3326211) (lf 3326211))) (node (node (lf 647175) (lf 8633850929201975492632) (lf 647175) (lf 647175)) (node (lf 12953460911) (lf 119853479051322) (lf 12953460911) (lf 12953460911)) (node (lf 15101272279) (lf 1130500274499485732) (lf 15101272279) (lf 15101272279)) (node (lf 3391789) (lf 972885277557686304) (lf 3391789) (lf 3391789))) (node (node (lf 30238247673875) (lf 83570937692184) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685058221) (lf 119854284357716) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 87046201075363972919787536) (lf 94566053888044) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1712327) (lf 8053981284) (lf 1712327) (lf 1712327)) (node (lf 679987) (lf 909828288926007304) (lf 679987) (lf 679987)) (lf 810742499986800684))) (node (node (node (lf 10000343173) (lf 8053751819) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 100063075008566) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 138002265882646) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 936838887815544854) (lf 3244301) (lf 3244301))) (node (node (lf 1695903) (lf 8633895965198249279512) (lf 1695903) (lf 1695903)) (node (lf 12148170899) (lf 128650914381882) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331803290) (lf 134702523793446) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031))) (node (node (lf 48929945329673) (lf 819749696892747820) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926222913568) (lf 8053981268) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 1130525565817438282) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 12013887651) (lf 963869282075623476) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1130494775062216712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1728691) (lf 828743704692031500) (lf 1728691) (lf 1728691)) (lf 98959939239947))) (node (node (node (lf 9739988966106397196292) (lf 123154362843232) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486540) (lf 1053942375477182518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 1130512368456482842) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 114361557975062) (lf 3227927) (lf 3227927))) (node (node (lf 14026940557) (lf 864774698855563288) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 8265123235300205346880) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025162959) (lf 1130500274902138922) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195205) (lf 130854635896942) (lf 3195205) (lf 3195205))) (node (node (lf 10404368998033136959498) (lf 8043645201829859950636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 1053959968065929302) (lf 5033746499) (lf 5033746499)) (node (lf 9224444022773874507946) (lf 74768938352648) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506553)) (node (node (lf 1368103) (lf 98962892292148) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 1130517864806744072) (lf 15906513093) (lf 15906513093)) (node (lf 206716307161176) (lf 693631310576697356) (lf 206716307161176) (lf 206716307161176)) (lf 100064618299446)))) (node (node (node (node (lf 155659) (lf 6845579275) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 98962892423220) (lf 1368201) (lf 1368201)) (node (lf 14027448523) (lf 1130512367516958732) (lf 14027448523) (lf 14027448523)) (node (lf 17248821441) (lf 999880487445118996) (lf 17248821441) (lf 17248821441))) (node (node (lf 1206988890464952330) (lf 9060679792) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8781505959783715651750) (lf 6711574586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 138002265882656) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 999890383049900064) (lf 3162407) (lf 3162407))) (node (node (lf 29138736029701) (lf 1008889886260592664) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953526453) (lf 105561170247744) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 1130534360165761072) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 6375596055) (lf 981879284283686956) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 123153356193888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407344681134) (lf 828753600028393480) (lf 131407344681134) (lf 131407344681134)) (lf 981868290710913048))) (node (node (node (lf 1597603) (lf 105561169854475) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 7896071254737473241142) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712335) (lf 134701180551190) (lf 1712335) (lf 1712335)) (node (lf 3482023) (lf 96760244731926) (lf 3482023) (lf 3482023))) (node (node (lf 1187979) (lf 810731501447970840) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 123152013983802) (lf 12953460881) (lf 12953460881)) (node (lf 123159866687640) (lf 1103489671851704356) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178801) (lf 1071971067906097184) (lf 3178801) (lf 3178801))) (node (node (lf 84022336846697872777953286) (lf 7896017206044386557996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372703) (lf 1053965465221333076) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 138001998397510) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 2885984291) (lf 7084369478396991160372) (lf 2885984291) (lf 2885984291)) (node (lf 1630345) (lf 128650914431082) (lf 1630345) (lf 1630345)) (node (lf 2007267) (lf 891817188951375880) (lf 2007267) (lf 2007267)) (lf 94567060373548))) (node (node (node (lf 13221666949) (lf 117656804687958) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 963870382661222454) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 134705073340438) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 936839987327189014) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 1008889885857628184) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 1008911876090396736) (lf 29140480991253) (lf 29140480991253)) (node (lf 794709) (lf 1103489671985922086) (lf 794709) (lf 794709)) (node (lf 3391803) (lf 1071957877524906022) (lf 3391803) (lf 3391803))) (node (node (lf 10330573015638421454856) (lf 819749698234925100) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115557171377) (lf 981902374027870294) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 1130534363252768862) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023)) (node (node (lf 55528894275619) (lf 98963563167796) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 1130500272620437512) (lf 14698537163) (lf 14698537163)) (node (lf 991351) (lf 7453151215494289850380) (lf 991351) (lf 991351)) (lf 963869285364187188))) (node (node (node (lf 1122437) (lf 9060532324) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 100063075156022) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 1130534358689366042) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 972886377069330454) (lf 3490073) (lf 3490073))) (node (node (lf 936845489248239752) (lf 83569595285528) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396180759362289686) (lf 981890279399964736) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1008928926708973774) (lf 1130512369530224682) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227975) (lf 972891881070067792) (lf 3227975) (lf 3227975))) (node (node (lf 981871590588432522) (lf 963864884029325356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 8634085152666482901082) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 101164196741128) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 8043744285419708792884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129756332376260) (lf 1130525561388253192) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056427) (lf 104463000141836) (lf 2056427) (lf 2056427)) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 9060614202) (lf 548883) (lf 548883)) (node (lf 12416491657) (lf 98963563528244) (lf 12416491657) (lf 12416491657)) (node (lf 13893198023) (lf 1130534357749841932) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 972858889278324756) (lf 3195139) (lf 3195139))) (node (node (lf 1155205) (lf 774702702684110872) (lf 1155205) (lf 1155205)) (node (lf 35737416605713) (lf 8053751866) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348761) (lf 134705073340448) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309863) (lf 107764488110112) (lf 3309863) (lf 3309863))) (node (node (lf 10182836929063844724740) (lf 1053925882802765848) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439015923739) (lf 117654589980756) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490641) (lf 134703463465030) (lf 141302345490641) (lf 141302345490641)) (lf 3408215)) (node (node (lf 122058542669978) (lf 8634085127377715462188) (lf 122058542669978) (lf 122058542669978)) (node (lf 14430036163) (lf 1053965465624068192) (lf 14430036163) (lf 14430036163)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849)) (lf 83572212662296))) (node (node (node (lf 2483101701) (lf 9060515924) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 864791191529979958) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712273) (lf 138000118136854) (lf 1712273) (lf 1712273)) (node (lf 3178761) (lf 108856349032470) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 8633886957998994522136) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 6845923386) (lf 3959857203) (lf 3959857203)) (node (lf 6107586635) (lf 1130517866685792292) (lf 6107586635) (lf 6107586635)) (node (lf 3309873) (lf 972878685588357156) (lf 3309873) (lf 3309873))) (node (node (lf 1253401) (lf 8633886968994110799916) (lf 1253401) (lf 1253401)) (node (lf 105565935485086) (lf 128649974808660) (lf 105565935485086) (lf 105565935485086)) (node (lf 15772442787) (lf 138003609010270) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 6644097059) (lf 8264961099116549947444) (lf 6644097059) (lf 6644097059)) (node (lf 1613961) (lf 134699301388296) (lf 1613961) (lf 1613961)) (node (lf 2023651) (lf 8191327221019652587528) (lf 2023651) (lf 2023651)) (lf 94567060521004))) (node (node (node (lf 73735) (lf 117656804786262) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 8265123229802647207990) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 981902380672499858) (lf 137999044313114) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293455) (lf 891806189405683734) (lf 3293455) (lf 3293455))) (node (node (lf 2214731785) (lf 83570400378904) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 105560633147456) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338135) (lf 1130514568285077542) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 8191327239711350259754) (lf 3350935) (lf 3350935))) (node (node (lf 118757524668552) (lf 981879282807029804) (lf 118757524668552) (lf 118757524668552)) (node (lf 1153027620231151800) (lf 1008923971792142422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407546245347) (lf 6493884492663606050824) (lf 131407546245347) (lf 131407546245347)) (lf 3424627)) (node (node (lf 11611185315) (lf 8265006135112823734324) (lf 11611185315) (lf 11611185315)) (node (lf 15772377291) (lf 138001461084168) (lf 15772377291) (lf 15772377291)) (node (lf 974951) (lf 8781316788803793485836) (lf 974951) (lf 974951)) (lf 98962757812235))) (node (node (node (lf 106507) (lf 8053882887) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 100063612108854) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 137999849668640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 5570207763) (lf 83570937462808) (lf 5570207763) (lf 5570207763)) (node (lf 855785096552530086) (lf 8634085138372831739968) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1008928926440472734) (lf 1130534359763107882) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162443) (lf 7969930297422576746566) (lf 3162443) (lf 3162443))) (node (node (lf 12684796045) (lf 1053936877918912556) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 1053962166686482522) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897071) (lf 999873890375352328) (lf 62129856897071) (lf 62129856897071)) (lf 3441023)) (node (node (lf 12282290339) (lf 8634040095779488186420) (lf 12282290339) (lf 12282290339)) (node (lf 129756332327052) (lf 1130484879725854732) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056381) (lf 828753600296828940) (lf 2056381) (lf 2056381)) (lf 100064618741814)))) (node (node (node (node (lf 1138821) (lf 105562176651328) (lf 1138821) (lf 1138821)) (node (lf 1515697) (lf 98964100481076) (lf 1515697) (lf 1515697)) (node (lf 16040714439) (lf 1103473178103300116) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 891813891221798932) (lf 3260675) (lf 3260675))) (node (node (lf 647185) (lf 8043555118842196099096) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 117654589980730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 1103473179177041956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 118759604551712) (lf 3244331) (lf 3244331))) (node (node (lf 10268876933) (lf 83570400739352) (lf 10268876933) (lf 10268876933)) (node (lf 1414162721943142426) (lf 1008926169741606996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589668568) (lf 134704134553680) (lf 140752589668568) (lf 140752589668568)) (lf 3211615)) (node (node (lf 53330676293657) (lf 94565517000748) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564253893) (lf 7517028452) (lf 14564253893) (lf 14564253893)) (node (lf 202317723467824) (lf 7969786148149640167432) (lf 202317723467824) (lf 202317723467824)) (lf 1053925884748972056))) (node (node (node (lf 4630618117) (lf 9328967764) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1008906378532257846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 16845832214) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 122052099178518) (lf 3293449) (lf 3293449))) (node (node (lf 1302663) (lf 7896026202248525037592) (lf 1302663) (lf 1302663)) (node (lf 3691405331) (lf 128649974825018) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 1130534359360454692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 828759099599880230) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233367) (lf 819749695819005996) (lf 48930482233367) (lf 48930482233367)) (node (lf 21475369008) (lf 7517028436) (lf 21475369008) (lf 21475369008)) (node (lf 1603336999258325028) (lf 1130517868967493702) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 15235063971) (lf 819754095744565300) (lf 15235063971) (lf 15235063971)) (node (lf 1777801) (lf 137997836353544) (lf 1777801) (lf 1777801)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403)) (lf 94567060602924))) (node (node (node (lf 1122439) (lf 1053962168901124186) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1008906378935009334) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385237) (lf 1130496975293464602) (lf 5973385237) (lf 5973385237)) (node (lf 3227925) (lf 12752191510) (lf 3227925) (lf 3227925))) (node (node (lf 5436088337) (lf 8265006119719660945432) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 963875880219361344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054815) (lf 1103503965637296166) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 8781541988576371720240) (lf 3473729) (lf 3473729))) (node (node (lf 972878684850651272) (lf 1053936877918699564) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1597507) (lf 117655261184086) (lf 1597507) (lf 1597507)) (node (lf 9224444023324234498250) (lf 7305577260705321746440) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408249)) (node (node (lf 11611185285) (lf 963869282075836468) (lf 11611185285) (lf 11611185285)) (node (lf 15906513099) (lf 1130512367248523272) (lf 15906513099) (lf 15906513099)) (node (lf 7986798647) (lf 104463000059916) (lf 7986798647) (lf 7986798647)) (lf 98963563118603))) (node (node (node (lf 1155211) (lf 128649974824971) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 105559827677242) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 138000520839200) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 101166075904032) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 963853889986805784) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287311014) (lf 1053947873035321408) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510338129) (lf 1103489672657010736) (lf 6510338129) (lf 6510338129)) (lf 3342667)) (node (node (lf 103364428988556) (lf 8265105209906579554348) (lf 103364428988556) (lf 103364428988556)) (node (lf 55531042021381) (lf 119854284456026) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076833839) (lf 101164196823048) (lf 61030076833839) (lf 61030076833839)) (lf 83571943604235)) (node (node (lf 12416508069) (lf 8634058110177997701172) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 909831587729326092) (lf 2007277) (lf 2007277)) (lf 105562176487482))))) (node (node (node (node (node (lf 286725) (lf 123154362794042) (lf 286725) (lf 286725)) (node (lf 1450151) (lf 8634085131775761973300) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 25636552814) (lf 101165002047508) (lf 25636552814) (lf 25636552814))) (node (node (lf 9887652990688889487364) (lf 128651921064042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 117653516222522) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568621101254) (lf 134703328296992) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3195173) (lf 891803990382395424) (lf 3195173) (lf 3195173))) (node (node (lf 29138736029715) (lf 8634058094784834912280) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526455) (lf 105561170165824) (lf 12953526455) (lf 12953526455)) (node (lf 6510288977) (lf 1130517867491098672) (lf 6510288977) (lf 6510288977)) (lf 3293521)) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 123152148234336) (lf 56630687883331) (lf 56630687883331)) (node (lf 110620845065368920025317422) (lf 6493992579054663139336) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83571943882776))) (node (node (node (lf 1204363) (lf 1053947874981527616) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 100063074795574) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 137999044263958) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3350935) (lf 891797393312530454) (lf 3350935) (lf 3350935))) (node (node (lf 647199) (lf 774702706844860440) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 1053962166686400570) (lf 12953460909) (lf 12953460909)) (node (lf 123709622509721) (lf 134702523777060) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440941) (lf 936857579513495584) (lf 3440941) (lf 3440941))) (node (node (lf 47830433718291) (lf 6715425585324827770924) (lf 47830433718291) (lf 47830433718291)) (node (lf 1548469) (lf 119854821228628) (lf 1548469) (lf 1548469)) (node (lf 7181475939) (lf 134706147819630) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 10625756967207516176400) (lf 1053936878321745964) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14027382921) (lf 128650377511014) (lf 14027382921) (lf 14027382921)) (node (lf 1666396739890462770) (lf 936849886690279432) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 810742494416699403))) (node (node (node (lf 10000375941) (lf 981902375571374166) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 100063611879478) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 134704133701654) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 792724797103849494) (lf 3260685) (lf 3260685))) (node (node (lf 1695919) (lf 819738702581776408) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8053981242) (lf 12282388643) (lf 12282388643)) (node (lf 1126020317460381850) (lf 138001058676774) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408183) (lf 936849888703545382) (lf 3408183) (lf 3408183))) (node (node (lf 48930482233353) (lf 819749697026965548) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421873) (lf 8265123247394833252438) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 1130534361910591562) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 15235113123) (lf 981883680853540916) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 1103475376321282056) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224480056518695862450) (lf 855765302456254476) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864790088797028363))) (node (node (node (lf 9739988966106397196292) (lf 123154631278688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709974640019669132) (lf 100063075139638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 1130514567479771162) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 118759604551702) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 864774699392434200) (lf 11879456905) (lf 11879456905)) (node (lf 65424633159703) (lf 981890278594658368) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025162911) (lf 134702523826218) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227973) (lf 972885284000301124) (lf 3227973) (lf 3227973))) (node (node (lf 10671579283) (lf 8633941012189639344172) (lf 10671579283) (lf 10671579283)) (node (lf 6644359235) (lf 117655798153302) (lf 6644359235) (lf 6644359235)) (node (lf 1941739) (lf 747672307484508168) (lf 1941739) (lf 1941739)) (lf 3539321)) (node (node (lf 56628540137507) (lf 1053941275965423668) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027366541) (lf 1103500665089097736) (lf 14027366541) (lf 14027366541)) (node (lf 25233924214) (lf 7453178237092054122508) (lf 25233924214) (lf 25233924214)) (lf 100064618512438)))) (node (node (node (node (lf 286731) (lf 128649974464519) (lf 286731) (lf 286731)) (node (lf 12416589989) (lf 98963563511860) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 1130517865075179532) (lf 14027448519) (lf 14027448519)) (node (lf 17248813248) (lf 747678904554356756) (lf 17248813248) (lf 17248813248))) (node (node (lf 11611021453) (lf 8053981195) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 6845792314) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 134704133701664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 936842186350477344) (lf 3211559) (lf 3211559))) (node (node (lf 46730922074117) (lf 1008889886931681304) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416622745) (lf 981902372551442516) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738332016672) (lf 16443228344) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391829)) (node (node (lf 12819095707) (lf 981879284820557868) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504854511622) (lf 1053965465221382240) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407344681134) (lf 7305658325498614562824) (lf 131407344681134) (lf 131407344681134)) (lf 1008889888475185176))) (node (node (node (lf 7158066364012550996100) (lf 117656804573268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 864791190724673590) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 137999715434518) (lf 15101206735) (lf 15101206735)) (node (lf 3514795) (lf 12348293142) (lf 3514795) (lf 3514795))) (node (node (lf 1187975) (lf 8043591147639215128600) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 1053965465221333050) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1130512369127571492) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 84023517438318590189256710) (lf 8043591158634331406380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144030826654) (lf 123152819290196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 138002266832970) (lf 6913024035) (lf 6913024035)) (lf 3539301)) (node (node (lf 3422855203) (lf 819754093865517108) (lf 3422855203) (lf 3422855203)) (node (lf 1712325) (lf 1103458883646619656) (lf 1712325) (lf 1712325)) (node (lf 2007251) (lf 936853185225162760) (lf 2007251) (lf 2007251)) (lf 981879282806915079))) (node (node (node (lf 13221798021) (lf 117657073123414) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 8634040096878999814198) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 138003608223766) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 972868784883023894) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 83569595072536) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856932) (lf 105559827841088) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 1071961176059789350) (lf 3440955) (lf 3440955))) (node (node (lf 119307280490633) (lf 864785690750566444) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197695665) (lf 981902374564741206) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545429098538) (lf 5460866824533992112136) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539313)) (node (node (lf 55528894341157) (lf 98964100038708) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772278987) (lf 134702523547656) (lf 15772278987) (lf 15772278987)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495)) (lf 981883680853491723))) (node (node (node (lf 1187977) (lf 9060614244) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 100063612026934) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 134701180551200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522841) (lf 104463939665946) (lf 3522841) (lf 3522841))) (node (node (lf 1204243) (lf 83569729503256) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 981890279936835648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8265145767599913156766) (lf 1130514568553513002) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260743) (lf 1071971072872398928) (lf 3260743) (lf 3260743))) (node (node (lf 10403094669) (lf 981879282807242796) (lf 10403094669) (lf 10403094669)) (node (lf 15235326147) (lf 1008926170815397978) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 104462731624456) (lf 62129856929895) (lf 62129856929895)) (lf 3359103)) (node (node (lf 10847144912192639614982) (lf 8265105214304626065460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362766885004) (lf 1103512759717183496) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056411) (lf 891789696731185164) (lf 2056411) (lf 2056411)) (lf 100064618643510)))) (node (node (node (node (lf 548899) (lf 7516667915) (lf 548899) (lf 548899)) (node (lf 1515685) (lf 98964100399156) (lf 1515685) (lf 1515685)) (node (lf 14966972619) (lf 137998641578004) (lf 14966972619) (lf 14966972619)) (node (lf 3219847) (lf 999880487445200916) (lf 3219847) (lf 3219847))) (node (node (lf 11610988677) (lf 7084324427007554584600) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446957) (lf 981902372551442490) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 138003608223776) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326247) (lf 108863999754272) (lf 3326247) (lf 3326247))) (node (node (lf 10182981044251920580612) (lf 83570400722968) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 172627285393450) (lf 1053959967663112276) (lf 172627285393450) (lf 172627285393450)) (node (lf 141302345441489) (lf 138001998348358) (lf 141302345441489) (lf 141302345441489)) (lf 3490135)) (node (node (lf 35736342749209) (lf 1008900882047959084) (lf 35736342749209) (lf 35736342749209)) (node (lf 14430101703) (lf 1053965466160939104) (lf 14430101703) (lf 14430101703)) (node (lf 202317723713616) (lf 6494019600652427411464) (lf 202317723713616) (lf 202317723713616)) (lf 83571944243224))) (node (node (node (lf 4630585349) (lf 9328951380) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 864791192066850870) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206673) (lf 134701985955862) (lf 15101206673) (lf 15101206673)) (node (lf 3211529) (lf 111055640723478) (lf 3211529) (lf 3211529))) (node (node (lf 1302667) (lf 810731503327019032) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 128649974808634) (lf 3557187619) (lf 3557187619)) (node (lf 6107586587) (lf 1103503965503078436) (lf 6107586587) (lf 6107586587)) (node (lf 3326257) (lf 1071961175925571620) (lf 3326257) (lf 3326257))) (node (node (lf 18143619768341) (lf 810742498443296812) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144030826654) (lf 7517012052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128658095751330) (lf 138004682752110) (lf 128658095751330) (lf 128658095751330)) (lf 3359083)) (node (node (lf 3422904355) (lf 819754094939258932) (lf 3422904355) (lf 3422904355)) (node (lf 1777873) (lf 137997836271624) (lf 1777873) (lf 1777873)) (node (lf 2023635) (lf 666609712141336588) (lf 2023635) (lf 2023635)) (lf 1053936879865249836))) (node (node (node (lf 188423) (lf 117656804851798) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 981884781036519478) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933445) (lf 1130493676758532122) (lf 5704933445) (lf 5704933445)) (node (lf 3326223) (lf 891809487940616214) (lf 3326223) (lf 3326223))) (node (node (lf 3288473609) (lf 83570937249816) (lf 3288473609) (lf 3288473609)) (node (lf 99517816152213) (lf 105561170018368) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087639) (lf 1103496269055787046) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 972878686393663536) (lf 3375425) (lf 3375425))) (node (node (lf 118759605084308) (lf 1008900880973905964) (lf 118759605084308) (lf 118759605084308)) (node (lf 1153027620231151792) (lf 1008923972329013334) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407411962059) (lf 6124985639985762959368) (lf 131407411962059) (lf 131407411962059)) (lf 3539315)) (node (node (lf 12148056227) (lf 864790091347263540) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 1103489669972656136) (lf 129207314800843) (lf 129207314800843)) (node (lf 974935) (lf 76967961608204) (lf 974935) (lf 974935)) (lf 98965107032116))) (node (node (node (lf 221195) (lf 9060679780) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 105558753935418) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 134701583253536) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277083) (lf 828755800259641370) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 8043744270026546003992) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1008911877164236864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1004422578034032798) (lf 134702523875376) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195211) (lf 8191327255104513048646) (lf 3195211) (lf 3195211))) (node (node (lf 10335977612) (lf 94565516869676) (lf 10335977612) (lf 10335977612)) (node (lf 8338874188302428700867) (lf 119854284439642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584210991) (lf 1071931485487022088) (lf 7584210991) (lf 7584210991)) (lf 3473791)) (node (node (lf 12282355879) (lf 963869283820683316) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 137998104707084) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 828755799320117260) (lf 2105589) (lf 2105589)) (lf 100063074762763)))) (node (node (node (node (lf 1335429) (lf 963875879145439239) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 864791188308705334) (lf 1450121) (lf 1450121)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 972878684514615316) (lf 3285391) (lf 3285391))) (node (node (lf 253963) (lf 8264916047727113371672) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 1053959967663112250) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769369) (lf 1130494776941264932) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 130854232637472) (lf 3309867) (lf 3309867))) (node (node (lf 12147957909) (lf 83570937610264) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 119853479051348) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 138002669437008) (lf 140752589668560) (lf 140752589668560)) (lf 3244383)) (node (node (lf 10625612834976808763408) (lf 94566053871660) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1630405) (lf 8053899364) (lf 1630405) (lf 1630405)) (node (lf 974947) (lf 104465953783816) (lf 974947) (lf 974947)) (lf 1053925882802143243))) (node (node (node (lf 2483200005) (lf 7516880907) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981860438154) (lf 100062269702198) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5704933443) (lf 16443228182) (lf 5704933443) (lf 5704933443)) (node (lf 3326217) (lf 747687700647411734) (lf 3326217) (lf 3326217))) (node (node (lf 1433735) (lf 8043600154838469885976) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 7517028410) (lf 3959840787) (lf 3959840787)) (node (lf 122610245001371) (lf 1130496976098770982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 104465954029606) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 7896026213243641315372) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475368992) (lf 8053899348) (lf 21475368992) (lf 21475368992)) (node (lf 195719848296484) (lf 1130525565549002822) (lf 195719848296484) (lf 195719848296484)) (lf 3539307)) (node (node (lf 11476983971) (lf 819754096281436212) (lf 11476983971) (lf 11476983971)) (node (lf 972891882010476680) (lf 1103472077786349576) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2056371) (lf 6124985642184786214924) (lf 2056371) (lf 2056371)) (lf 94567060668460))) (node (node (node (lf 1368199) (lf 119855828107354) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 8634085132875273601078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 1130500273828397082) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277077) (lf 107764488110102) (lf 3277077) (lf 3277077))) (node (node (lf 5436219409) (lf 864774698050256920) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 8634040102376557953088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105784551419033653416149022) (lf 1130525563401519142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522881) (lf 8191327243009885143088) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 94565516656684) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 117655798054998) (lf 4765294659) (lf 4765294659)) (node (lf 9224444023324234498218) (lf 7969660047360073564168) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424633)) (node (node (lf 12148056197) (lf 981883680853753908) (lf 12148056197) (lf 12148056197)) (node (lf 14027415693) (lf 1103492968507588616) (lf 14027415693) (lf 14027415693)) (node (lf 7986667575) (lf 891789696731103244) (lf 7986667575) (lf 7986667575)) (lf 98965107179572))) (node (node (node (lf 1269899) (lf 9060614246) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 105559961894970) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571270) (lf 16443179040) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 972867685371379744) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 8634040080386325397528) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 105560633278528) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338081) (lf 1103490772168654896) (lf 6510338081) (lf 6510338081)) (lf 3178833)) (node (node (lf 12617678988) (lf 963864884968865836) (lf 12617678988) (lf 12617678988)) (node (lf 1459212463387459588) (lf 119854821326938) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960527) (lf 104462731706376) (lf 7449960527) (lf 7449960527)) (lf 9060679691)) (node (node (lf 11208532105) (lf 981883682330198068) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 1103473177566429196) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 8191327223218675843084) (lf 2007229) (lf 2007229)) (lf 105557411708939))))) (node (node (node (node (node (lf 548869) (lf 6711361547) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 1008905280094470196) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 134702523580428) (lf 7449731143) (lf 7449731143)) (node (lf 25636552798) (lf 891794094777614356) (lf 25636552798) (lf 25636552798))) (node (node (lf 1206973497100812292) (lf 128650377510923) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452263) (lf 119852807913530) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 138001997414432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227941) (lf 936839987327189024) (lf 3227941) (lf 3227941))) (node (node (lf 46730922074131) (lf 981868289704280088) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719513) (lf 1053947873438023744) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288929) (lf 1103500667773452336) (lf 6510288929) (lf 6510288929)) (lf 3342673)) (node (node (lf 2080595991) (lf 981879283478380588) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 1053965465221365856) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040935630) (lf 828752500516749320) (lf 16040935630) (lf 16040935630)) (lf 83571944095768))) (node (node (node (lf 1335443) (lf 105562176880704) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 100063611666486) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396716473473078771728) (lf 16441933846) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3416479) (lf 90162369658902) (lf 3416479) (lf 3416479))) (node (node (lf 647215) (lf 6715425574329711493144) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 119854284357690) (lf 11879686289) (lf 11879686289)) (node (lf 14564384921) (lf 138001058660388) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 972886377069330464) (lf 3457325) (lf 3457325))) (node (node (lf 47830836387863) (lf 7084360466799689891884) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548461) (lf 123152013983828) (lf 1548461) (lf 1548461)) (node (lf 6778806339) (lf 138004682702958) (lf 6778806339) (lf 6778806339)) (lf 3391845)) (node (node (lf 1335331) (lf 1053936878858616876) (lf 1335331) (lf 1335331)) (node (lf 1777863) (lf 128650914381926) (lf 1777863) (lf 1777863)) (node (lf 2023669) (lf 972878683709308936) (lf 2023669) (lf 2023669)) (lf 819749699241558060))) (node (node (node (lf 11074117765) (lf 1008923973335646294) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8265105215404137693238) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 138002668584982) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 101166210138134) (lf 3293453) (lf 3293453))) (node (node (lf 7600842271574581133446) (lf 819738703118647320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 963875879145603136) (lf 12282388627) (lf 12282388627)) (node (lf 794715) (lf 134702926446630) (lf 794715) (lf 794715)) (node (lf 3522871) (lf 972878685722574886) (lf 3522871) (lf 3522871))) (node (node (lf 10330573015638421454868) (lf 8633895976193365557292) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 981902373222563926) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 1130525566220091472) (lf 1925227) (lf 1925227)) (lf 3441009)) (node (node (lf 8338730055520019054755) (lf 1008905279020417076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221)) (lf 98965106884660))) (node (node (node (lf 1188959098322862084) (lf 123154362925152) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488437388) (lf 100063612010550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 1130517866014703642) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 130854232637462) (lf 3293463) (lf 3293463))) (node (node (lf 14026940553) (lf 963853888913047576) (lf 14026940553) (lf 14026940553)) (node (lf 1396146124410372118) (lf 981890278728876096) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245099727) (lf 138001058709546) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162439) (lf 972886383511928902) (lf 3162439) (lf 3162439))) (node (node (lf 14698143899) (lf 864785693971841068) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 1008926170010091610) (lf 13356277955) (lf 13356277955)) (node (lf 15906726061) (lf 765686706262425608) (lf 15906726061) (lf 15906726061)) (lf 3187075)) (node (node (lf 56628540203047) (lf 98963563380788) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906513037) (lf 1130522262853320712) (lf 15906513037) (lf 15906513037)) (node (lf 206716307161176) (lf 747674506507845644) (lf 206716307161176) (lf 206716307161176)) (lf 963870384875814966)))) (node (node (node (node (lf 548875) (lf 128649974464523) (lf 548875) (lf 548875)) (node (lf 11879620745) (lf 98964100382772) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 1103500665357533196) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 792714901499150356) (lf 3162371) (lf 3162371))) (node (node (lf 1187981) (lf 6641602569237720039448) (lf 1187981) (lf 1187981)) (node (lf 35737416622125) (lf 128649974677562) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603545) (lf 138002668584992) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227943) (lf 936845484885409824) (lf 3227943) (lf 3227943))) (node (node (lf 46732801155093) (lf 1008889887468552216) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 1008923970718318676) (lf 12953526425) (lf 12953526425)) (node (lf 123710025179345) (lf 16845881528) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 14966579355) (lf 1008900881242652716) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 123152819339360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040706222) (lf 7674593206973476683784) (lf 16040706222) (lf 16040706222)) (lf 83569594793991))) (node (node (node (lf 872488965) (lf 119855827861588) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 864791190858891318) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 134701314785302) (lf 15101206735) (lf 15101206735)) (node (lf 3547567) (lf 12750946326) (lf 3547567) (lf 3547567))) (node (node (lf 1302673) (lf 8264952076524132401176) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 123152819290170) (lf 1466419) (lf 1466419)) (node (lf 6376087627) (lf 1130514568150859812) (lf 6376087627) (lf 6376087627)) (node (lf 3244337) (lf 104465954013220) (lf 3244337) (lf 3244337))) (node (node (lf 84023517546408279848181766) (lf 8264952087519248678956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935550638) (lf 123153356161108) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181459523) (lf 138002669486160) (lf 7181459523) (lf 7181459523)) (lf 3359079)) (node (node (lf 2886000675) (lf 7896026217641687826484) (lf 2886000675) (lf 2886000675)) (node (lf 1777861) (lf 1130480481410842632) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 1071961174046523400) (lf 2007219) (lf 2007219)) (lf 981879285827190828))) (node (node (node (lf 7231862348606289805445) (lf 117656804704342) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 963870383332311094) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 134706147213334) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 999890383049900054) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 83569729290264) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856916) (lf 105559962058816) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 7969885243834116915238) (lf 3473723) (lf 3473723))) (node (node (lf 119309428007061) (lf 94563637608492) (lf 119309428007061) (lf 119309428007061)) (node (lf 869299194305118384) (lf 1008923970986836054) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1630363545428901930) (lf 6051162634893771505672) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359091)) (node (node (lf 10773132750418740527108) (lf 864790090139303988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 138001058430984) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479)) (lf 1008905281637974068))) (node (node (node (lf 1253513) (lf 7517011979) (lf 1253513) (lf 1253513)) (node (lf 7449485359) (lf 1053942375879884854) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 137999715434528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162395) (lf 909811792090497050) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 1053925882802634776) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362191382) (lf 1008911876358930496) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1008928926708973726) (lf 1130517867088445482) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511))) (node (node (lf 12684845205) (lf 1008900880974118956) (lf 12684845205) (lf 12684845205)) (node (lf 13624729795) (lf 1008926171352268890) (lf 13624729795) (lf 13624729795)) (node (lf 7584211051) (lf 891787497707847688) (lf 7584211051) (lf 7584211051)) (lf 3383707)) (node (node (lf 10847144912193109417990) (lf 963869283015376948) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129756332376204) (lf 1130534357481406472) (lf 129756332376204) (lf 129756332376204)) (node (lf 2105595) (lf 936825693675978764) (lf 2105595) (lf 2105595)) (lf 100064618659894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351817) (lf 1053941276368257076) (lf 1351817) (lf 1351817)) (node (lf 16040714443) (lf 134700106776596) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907))) (node (node (lf 1417357) (lf 774702704428941336) (lf 1417357) (lf 1417357)) (node (lf 62126769446929) (lf 1008923970718318650) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769429) (lf 134706147213344) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 111063023042592) (lf 3162411) (lf 3162411))) (node (node (lf 10268876947) (lf 83570937593880) (lf 10268876947) (lf 10268876947)) (node (lf 172627285393434) (lf 117655261069396) (lf 172627285393434) (lf 172627285393434)) (node (lf 1153045214564909264) (lf 134703731900490) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178841)) (node (node (lf 53330676293663) (lf 1008900882584829996) (lf 53330676293663) (lf 53330676293663)) (node (lf 963883583311200390) (lf 123153356292192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 202317723713584) (lf 855777396815904776) (lf 202317723713584) (lf 202317723713584)) (lf 83572212678680))) (node (node (node (lf 1409392645) (lf 6845792263) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715875) (lf 963870381587464246) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728595) (lf 138000520839190) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 114354578259990) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 810731503863889944) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7517012026) (lf 3959873587) (lf 3959873587)) (node (lf 6107521051) (lf 1130525563267301412) (lf 6107521051) (lf 6107521051)) (node (lf 3375413) (lf 7969885242734605287460) (lf 3375413) (lf 3375413))) (node (node (lf 13745439023113) (lf 810742498980167724) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 8053882964) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 1130534361507938372) (lf 195719848542276) (lf 195719848542276)) (lf 3391851)) (node (node (lf 11476967587) (lf 819754095073476660) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 1130488177992351752) (lf 14564335753) (lf 14564335753)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603)) (lf 1053936877918584843))) (node (node (node (lf 319495) (lf 1008926172627337306) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 981884782378696758) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933397) (lf 1103473178505953306) (lf 5704933397) (lf 5704933397)) (node (lf 3178773) (lf 972874282441244694) (lf 3178773) (lf 3178773))) (node (node (lf 5435957257) (lf 864774696976515096) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 8265105220901695832128) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087631) (lf 1130517866820010022) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 1071961176730878000) (lf 3408193) (lf 3408193))) (node (node (lf 972878684850651272) (lf 94564711350316) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231119024) (lf 117654590095446) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)) (node (node (lf 99517413499043) (lf 8633941016587685855284) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478159274122) (lf 1130511267736879112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974903) (lf 738667307118805004) (lf 974903) (lf 974903)) (lf 98963563118599))) (node (node (node (lf 352267) (lf 8053882891) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 981890277923356730) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 138000118136864) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293467) (lf 972878684917268506) (lf 3293467) (lf 3293467))) (node (node (lf 3422740499) (lf 8265105198911463276568) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974287311026) (lf 1008911877701107776) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 138001058758704) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8191327257303536304202) (lf 3244363) (lf 3244363))) (node (node (lf 12617728148) (lf 94566053740588) (lf 12617728148) (lf 12617728148)) (node (lf 1613893) (lf 119854821310554) (lf 1613893) (lf 1613893)) (node (lf 7449960551) (lf 855768600722751496) (lf 7449960551) (lf 7449960551)) (lf 3506559)) (node (node (lf 819750800901554310) (lf 8265123228703135580212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 134699569905676) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 909828289194442764) (lf 2105581) (lf 2105581)) (lf 100064618807350)))) (node (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 963870381587251254) (lf 1515657) (lf 1515657)) (node (lf 1712209) (lf 1103478675661520916) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 891817189756682260) (lf 3293443) (lf 3293443))) (node (node (lf 385035) (lf 774702705502683160) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 117655261069370) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987498068) (lf 1130496975964553252) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326251) (lf 108864402407456) (lf 3326251) (lf 3326251))) (node (node (lf 12147925125) (lf 1053925883205468184) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 119853613269076) (lf 12953559213) (lf 12953559213)) (node (lf 140752589619408) (lf 134704671424600) (lf 140752589619408) (lf 140752589619408)) (lf 3318163)) (node (node (lf 10625756950164884619280) (lf 1053936877919060012) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277897) (lf 128650377511012) (lf 13356277897) (lf 13356277897)) (node (lf 974899) (lf 882806691161735176) (lf 974899) (lf 974899)) (lf 83571944325144))) (node (node (node (lf 4630683653) (lf 8053751815) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 100062403919926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 16845881366) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 101166075904022) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 8264961083723387158552) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 8053899322) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868874) (lf 1103478676869480486) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506485) (lf 882806693175001126) (lf 3506485) (lf 3506485))) (node (node (lf 18143619751945) (lf 8043600165833586163756) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 128650377510996) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 1130534361642156102) (lf 56631493189671) (lf 56631493189671)) (lf 3244399)) (node (node (lf 12013854883) (lf 864790088797077556) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795)) (lf 94566053412875))) (node (node (node (lf 1630343) (lf 119854821228555) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1008906380142968886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704818709) (lf 138001058578458) (lf 5704818709) (lf 5704818709)) (node (lf 3162391) (lf 108863999754262) (lf 3162391) (lf 3162391))) (node (node (lf 9731940489) (lf 864774698184474648) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 963875880890449984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025195735) (lf 1103512761730449446) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 8781623053369664536624) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 94566053527596) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1053959967663243350) (lf 5033730115) (lf 5033730115)) (node (lf 9224444023324234301610) (lf 8191020976244990836744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 99517413499013) (lf 1008905279020630068) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713357) (lf 1130514566271811592) (lf 13624713357) (lf 13624713357)) (node (lf 16577650871) (lf 936825693675896844) (lf 16577650871) (lf 16577650871)) (lf 98964099989515))) (node (node (node (lf 1400971) (lf 9060679782) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1053947873035026490) (lf 11745452199) (lf 11745452199)) (node (lf 999917878962176198) (lf 16845832224) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277089) (lf 101166210138144) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 963853890657894424) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 105561170149440) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 1130512369932877872) (lf 53332690018385) (lf 53332690018385)) (lf 3211601)) (node (node (lf 1302559) (lf 8634040091381441675308) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1053962167089184858) (lf 1614019) (lf 1614019)) (node (lf 7449960495) (lf 972852292208558088) (lf 7449960495) (lf 7449960495)) (lf 774702707851493400)) (node (node (lf 1368229) (lf 981883682867068980) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 81366008119316) (lf 1941693) (lf 1941693)) (lf 5637619723))))))
set_option maxRecDepth 524288 in
private def p27437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a212ccc130342090c12c825b19e6342c03b826b1f2e05fc0c88d4b18a232647ba805501b202a432786190d1e0cc46708d371f373ddc19c82e1065d0cc67cb817f1826068412c8cf300ee096c685826b0322352c7ba8c5100aa326406c80a90c961844355824305320ce4198832e92f325e43454f9799323e5c7d98bee9f2f304c0d08f9b050a338412d8d0b1f2e0cbc19c8f9c9f2f304c0d0825b1a16096467981af04d60b847cb8c509f67084c6934faf8ece1a2a7cdcc130342096c7c4c5f30bde3de619b8f890665304e60980b51f65304e60981a11f5a326406680730be617c47d78cf304ca3ecc0c8818d1a9631446358f7902723ed27bcc0551eea3de47cd80a904e207e46704fb383423eb413d8fb29f6b083c5f74fb39f220cca7d8c7690ce13ebe60981a11f5a32640668f7904f601cc12185ed0bd609541208cbb004e00ac01c8f9f18d6021431f86110cde3ebc19980c303220f5c6a58c511a8a03d425c81629f5f06847c88fad8be617c42f58fa984c6099c03f82811f5502ae0d085f30be217ac05580af01620ccc1548fa904c6099c7d5c1b704813ea604881a09f4f1d9c3734fa58ed219320d0c1a11a4d3e8633c819e9f3703d402a8fa09f330ccc063833907ea0674054861d0cf13dc62de85b100ba0be47b841a19f0e33cc64c81a11a160d1c19782e105e231446708055035e09c4106821903d232ec5f7868b0066034c09c86110c66018a0d0cf8719e606841228cbb1f3232641098bef00a603647bc826b00ee3e6c0c8818d1a9631446358f7502723e8e07a80a91f43192c326864f0c22185430c86790ce2198c0cf8163099e04b27cdc33706660bc419c8c5119c204e47cd4f9f831a3daa7ccc1a11f0e33cc142827b19c2342c1228cbb1f320cbc19c8c991f3a084c5f74f9d9f3604e46284f9b81b23de402b819d0cfa186431b80689f333e1c67981a104f6342c1228cbb050a33840d7826905c231441098bef19323e5e02b81e90d16184431980d51ef23e5c09c800300c53e5e02b8139025607a43328f938e821a427c7c12b00c63db632f89798ece18ca44dc67b0df31da432c41a18bda068437c8f8f06660a141978f7b1f0e33cc2de85b118a20be47b683090baa263444d86051e163c1a37cc5ed0f5a3dec7c38cf30bd616ec2d88191031a352c6288c6b01ea1be46a28f3312f13e3e19c8f8719e617b40d089530bd6262411587ad1ef601dc7c78f9292f334fc243846d12f13e3e0628f8e9f2b1dbc3a74f91868e349a7c6c3371f130c141ac4f878bd63df603f8f7c9eff01ec03e817883433e1c7bd85ed18a23dfc6a581a10666031414084f519e6118c7b6cf8d01da03d47b641a198a201547c38f7b06723e24062826904f60a046858cf300ee06827c4cf871f253c9e0408f269eff314402a8f871ef617b426a8f8900f212e4635807d02d63dfc0768cf31f1a0ce47c88f93866e0c146934f919ef603141348f8f84f606846854f8d80aa0cbc19982e104d20a140988ce10cce06bc0f48f8b8c421a4a7c4c4d109aa13347c385ef0bda17ac2dd85b11a8a0204799848712f612c4635816b00520f5c205851c9f0f17cc2f785ed0bd616ec2d88191031a352c63584d509a212e46a28f33090e25ec0bc83dd0a393e163b887378ed61cda7c1c0db03393e0634980a90c42194a7bfc5eb1efb0a0411e4f7b99323de60c18c509eef06bc0f441a18342326269bc2990d6302a4355861d8ece192a0d0c5ed01b20a6435586b10c221874325867f01523dd46a584f109ee068237ccc6b19323dd403a85f30bda17ac25c898912a608ac0b181790ce219d430a861d0c9a1be41e080a906be036c69b83e51a913dd62f685eb080a10047b9cd3f1e6635127b8c0bb017a0cda3a4c7750b2e18ae31587489edf172c31886049edb31ac7b5c5ed1e8f01f40b54f0d8b963c32198c2f11a4d0cbe19880c1065d1b1e2f582890b22030c199462f8c5e1b1a0e0cf470d9106fe0df81c10b8918b631687629ed33d3c318c6310ed93d9e04783f29ecb0ddc1f94f638b9a178a7b0c5cb0c0d3d067a086c89ebf0acc7aec5e71eb70b3c7acc75b1eaf1dac35c4f558b8e3d52314c75d0c521b6419d46318c621d642f34f55857e0b6a7a9c5cb0bcd3d4631886d49e9f175c3034f4d83360cf27a5c33d05d61b54361c76f0d853d263b68f478ede1ada7a2c2b1059d3d0e09482ea8ea71d4c2d2466b8c5a19aa7a0c76f0eb11c463b787108d771d7c35d4f3f838a0a0c11d45b98b7216ac7894f3d850208e279dc29703320d0a223c43b088e1b861be80170dc21d9c3074f398aca0f4c1f54f378eda1dbc3a14f358bae0ba2799c08108260dbc1eb4f318b8e0c2c18e82d89e5f1d9c3554f2d863e1802795c6ed1e531d0433241bb817202fc01641b9837206ec2e24f27882a0f5a792c41d018d3c8e1c48f2188423c7e3738f1d8ece1bf2242c27d0b1d11fe24285b508fd144e289860089df2f7c25c8bea89d713bc06184ea9e37174424e85e69e3315a42dd85ad1e2f0c9c3004f158b7616b4789c3210c013c460de82389e1f179429c87278eb610d63b58726885f10bc21a80c69e1b17943028f0b8eb23c263b7876c9e0f173c24a85e69e0b3c14596848d16a53c162488497162d3c0e2e885e69e030a542cd4eff856e0c5277ec1bd04fe07da77dc2950499) (q (ReplayFast.packedGroup 6 0xd6c203854101b2060c7cf8a69123204a41c786eb1f463f5a7f8c5eb0bda3ccc04085bb0b620cdc061819107ae121c01582411fd733ac678854108da2d7a7f2c5eb19da334c03f8281047a09041218027034e028c6458f9f060a03640c18c65066e01d40c8825b0812350a7cdc0090c2a028a637c5ed0bd63ccc7f5461580ee327c0d0809904de00242f685eb0c2a334c6188c731e663fbc2038cce8c2b026410f8d37042a01dc64f81a104de17b42f58615048a30b46578c6f1e66060c65684071fc9327e04c8ff51ff6068464f85491fee3fd47f8840300f202641378fe5030618541228c6f842a31ba30ac1af00ae08bc34b86990c221854355868d1f360a627fec30f06120cba7f2c05704de02a4325864f0c221864355868f18263f947bb4fad9eb2179264fcff71fea06842018079013209bc7d68f8718ee327c10f8bc6993f060c7c88215193d3eb67fa85f30be23eb410a825e9f5b3eb403d82431fee3fd47f881a1080601e404c85eb0502090401381a71f3e3fe412d8ffb81b2035410f8bba9ff3060c0c38c529fef3fd47f881a1080601e404c85eb1fee30cc03f8281047a09041218027034e30a47cf80d9184a060412d4ff780f209bc2a481af043e08545da8c2d01aa09147f1822f0ae21a647df829a9feb00240514ff180123fc46624ff38062018a7f8c0091fe231ca7adcf5b0bc9189e31381c90d720b327f8c1a100120264618840300f209bc7f7c183043e08545e18f91193934e666985411a713fb63b486408d631ac414d4feb9a760f746054fe985c23dda7f3cf090e493e5629c85a51f2a1c927f2c2e1065e0ce42b8829c9fc701dc02b81af182608bc7f0c68d1fbf1da434c4fb59f6a1a3a7eec0cf04960a6a7edc5eb0ade2aea7ecc02f0c42019c0f58633002a1844373838a9a6f036406a8bba8c4b1bc405486250ca9188634586930c22188431986ef1a6d3f5e30c8fd58c9e02a27e9cf9704de17b47d18c5b19d633bc5e384070b262dec55e815f0152192c32786110c3218cc3758d379a6e019a7e8c7570dd53f3e1408ce69f9b1a4c38f86ee9f9717ac5d28abd04520a6a7e4c07704de17b42f58fc907fa164c5d28b7b157a08a414d86ab0c22192c34580a91826057c62c4fc98bda335c69d8c13080e1a4c31086ef07160e341b184631a82105427a4ce1834e0902609c1af03d5081e0698c7a814717cc2f785bd0b620be41ac832e813306840518009198209d404c817f031a317403a8c128133081c03d8009198206847e4809919c13f262f5807500ee31746718f6b05023dee013824099c3028c13a8c1399ee085410f8c12980b015c2f581e91eee069c67182810481081e0d080a30012330413a80571f5a30147c3807319c6081c6708099015133860d7807304ea015c2f685eb0c9a193c30a86190d321a3c0f5854119fe3ccc6808549045e0924651821519ed081e60280cd18f5028e2f685eb0806101c6808f3319fd026661b818318f50026142800902fe3e22004c1a119c2026414285f30bde00241ac832f06660b840c8818d19ee01dc61d820b1ef5002613980771f5a3e1c14281fb05e2081c1978337067206440518c1300122fe45fa8bfb1f222eba609cc7b19462f2c7c88c36801301dc12380cf0011028e2f685eb0146100c204840718263f1e7998d3c99c302647d68f8719c13f16031800302553f0e2a48d189f83021414c86411f7f1da43564fbd8102102c0634fbb8eae198a7dcc46d18753ede3318fb58eae193a7bdcbcf00aa09bc06a8c7f18be3dec09c80f50ca23ca4095409983fe0262359c6210d653ece7d98c69031630927d9c1870312313269bc0070715002613785ed0bd60a6469b86ab0012015402c86111866310434b8f33045e15246214fa380ea01dc62d4f9781ba03545f14099850a17cc2f7809906660cdc1788358996f316c0c38c32994f1d9c32f4099850a01ec12c81a102fe06440c68ce100ee09cc04c8ca3185a31546378cb701b210247ce8139194e081c5df409983420a1403d825919c209cc03b819102fe026463d8c371a1210247c88f9717953e7602a8fa29f2f081c67b4f9180aa00cc06981391a17018c65dc0a90c3b1874319409983420a1403d825919c206ac0c6819102fe17cc2f8825f048a0824685809901b2037465d8c8f07ba322a685c27300ee342c35586110c963dee61d8d2300aa10240544d0b84e60a6c2c98c3b1a3a015465d83dd1a3133861048ce68ceb1d0433a4cbb84e601dc2f685eb080615244c4822f0d32185432680a901b2314c25c8c94982709cc03b8d01195e322c6a1824501b2102469b42598bd633820d0c5f30be217ac0d08c1300f6096405582851976097c670c1bd048132ee0558d2706630d1c178832e81573dec12c8cbb19c206a402b8c1300f602ac0d083311a1609ec12b8cf300ee09c47cb8f91066e0ccc170834703d21a3c3ab8f710c9e031c1fa80a89f230684609825719e609c403b80570322352c7ba80a90c9e18643478f7705c23e427cbc3311a1632640698bef1f2e3e467c8832e9f2f16f42d8821905f10cc612c8cbb19c206a4609807b0342090c2f985f10bd60a3412f82810482009c7cf8c6b00ea0cc412d80d919310cc614085eb182601ec120802101560fd47ba80c70322352a12dc26d00ae02a469b864f06721864197868f05c2) (ReplayFast.packedGroup 6 0x267a0fcd00b03f20cbc112c34718bd07e604c900b200217ac0fc82a51f0e269462d82050bd631641388fe30ae2162405541f9a01616f42d881f904360be20fcd001066606446348c2502fe02d462981f904061b1c12c8c55176e068462d8fa3081209cc7c8421386763d4436440998bd60264109900115822aec2c48f8c8427402c04c82250cae33e42f585f30bde084c2d442319eb20b32109cd0f05260a3c12186910bd6203c4068c3f19d2400c1228247199232a460481af042605b41188bd318421a6c65b81370eae18dc03146578132089463045a986aa29fa112c2430bd63e1c0fe8c5b18be3ff432b88d118a6309409c8bb683fb40040c68f7905ca33da04cc5bd0b6207f480082250b52401c0c68f7905f20ccc10280988b53089462f44d78baa134c303422583fa40041218f87137216a4364876f0d6e17b42f582e51ffa05fc0c6819118a6309462d8fa318d2089432b8bb70272230c482830109ae22cc7c88c6e83fb07f467c900b8436343a0fec9b918c230fc121869119d208942d486c90ede1adc1228247181205b461080ef03fa31be15982cc937316a4364876f0d6e090c17082b71372401c3488ce9044a31bc6648d0f200707ec1008ca9048a33e2637c2e1200e090c3488ce900ee30fc6879003048a092467c8c0904322f4c805817f031e34cc6418f91080210141fd8c6f1a59402e0708c3f00fa17b42f5816b003e00a464181831f220fd406383d704fa402669684031a691a4603e85eb0d21400e687807d048617ac65482cd042608345e98cf9200630241238ce9036e08fa801c0d5196e30fc0b68c2101de04dc30c8ff52005401e8009005831a0cda4dcc2b705c216a4364876f0d6e090c2f58c611f0e0cbc62d8c2518a6317c7fe830b068e195c62e8bb7048a04e416688b28d2308fc11e802701823daa345c5cb0bc9196624d8a408b530c5c18c82bd056e0acc11281fd8cb207f42d48bb718be195e10c821318ba091462a41fd98c22f4c61f868b181205b46108c83026a30fc641818302da308402a812b0cbe19943b387410cae1a448018f77007a33240fe8ca88d1709241238ca9041e33e232cc9b918c2320c61f80d3027232dc02980630c6618d43b387690d1619647bb8cc9200630241248247195207e467c500382da044c6104cb7805e00c4604816d184126e60298077200216a44dc833302fe06446128c6918a6034c09c812b0cbe19943b387410c661944054840508020fec65b8c64937317ac62f8305061626e22d4d001031a3de42d48332a0030a2413d80888b533e7c2f985a90b7a17ac04c82a3068e0b6c50b858914223e362b881a0813306342f985ef01320a247c64f79831a17cc2f7828d01120a247bc4fff856e0c5a7fdc139026e30627fcc5eb05123fde208858c8edb1dbc3b68f609feb19643b486349fe7316c2a48c6489df13bc5db4fe581ea028a7eccfd91fc93fc62f585909fdf10440634feb84d609b465e4fe5851a02242f985ef06b21b1a7cfc0fb1f3d3f667ec82890bd60b9406185909fb30a340444fcf9916060c6214615856618527e5cff9184a06046144fb598ee060c6194f9b845e02a47d286989f2f143c2414cb78bda17ac7998c6f188200bc09c8062996717b42f58ced1e6633aa12dc07f050217ac11e82410486069c12d4caf98de32b60178086993f3ed47bb4c2d8eae1a3a5f1c67d10f71d5c31b461980ae3fca2c2c1390339028e02a80a91f6e04c2044c0890012327c66981a10132028c2c28cbd00ee17ac2f68f33199e101c618826f1fde31ca044c009014608540444615859a070418b46118ede1b222c2c0810bda17ac140824100560f5c06182e586660c1419b408980ae161464f81a1013209bc2f685eb043e02247998c43195e2f7c0d480d500660b9430a829b0ada184230ac0570d5e186431b8be285cb090c1228f8719d9022610f8057193e068404c826f0c2a02246578cad177e21ec2038541185a32cc2c9862103d607bc5cd8ba903660b947874c2d977e32b402b83dd1fb22fea044c1a10132327c30a805704de00240d4808917be34e406a80330c2307ac34586110c662f8e0318139191502260d080990c2a16142bb809910f606a402b81a104de07ac34586110c6602245ed803300c604e46434bd786d20fca43dc0d5019e3e5c1ee8bae81130684203868b0c221aac31f80990c4221ec1ee83d9175e2f5c039824b0076022243dc1a1013209bc5f1859305363f2c1218f87178d1cfe039824b0111185602b826f185a2ed462081a901aa101c2a0862103d5161600485b10132327c7cd832f0b7a0be430a81a10bd63f3c2c28ced19a601fc140823d04820ccc12181a7191605fc0c8818d01b2350c632840900ea096a2c2c055065e0b840d0826f0bda17ac0408f331fca031414083d7197a33ac01484070a823e7c580887b03de32dc34786190c9e1cfc05482970b093f962f585ed1e6602042dd85b10666030c0c883d7090e00ac1208feb19793f3e2f685eb188630cc040828104820ccc01580c307ad3e6e64f80090bda17ac7cd8fcf188630cc0408ff09f9f3e6c64f8099001206842f685eb1fca02047e78cbd1fe30a04120802b01460f5c1828fd781860cda7e7c5bd0b623f5c17c8fcf1fe13f5e2f585ed1e66020402a826f1ffa0c147f880c505020f5c6758c770052))) (q (q (ReplayFast.packedGroup 6 0x407e43d869aa03340647f84d43896212dc6a1501d87ee014c1b1838aa037014c1c55019851234ca80bc023018d304660883dd1a8d40566788c0119de12e41ee8ceca0270cc4673501199ee339a7facf331a5a0f162a483c49f8b3fcc1398fc49fe733dc6744f738bda17ac7b94fc799d209cc69a4ce187ae33841b48d289f2702a432587670c66019a797c13702591ee602981390259027e04f82050f7131ae04c8ff318d50f1e2a483c699c3192c3b3863300a600d40334c918a063cba628c3311a4530de43d87008f73027c06180c10bd6163400487b8986304e46244c138c9602a25facc9119d11d462f685eb0802101469686919e6634aa338cd3504ea3322332cfc71a8518de2a08c12813f1d4431b809f02fe030405a80530bd630946188c4d00ea19943488671186609040158ce118a209d47c98f8101aa032c5fa8c369f27030c05d85b10b7615046208397074e12027c0cf8103d519c631b80c3018217ac338859118a119c631b8c3104e21d446268691013e309403a817f00a63e4c62184b90a9230a406980a90c9a1da433886f5078e004c0b14f93813e309403a817f018602d402985ed0bd63ccc1eb8c4106b615041c586eb0eae193c05480d318511d4631b8191187d199606080b50bd6069c0d78241186518de33286371905199631b8751192a027c6298665018603042f58c7f068e3fd4406c56b01111d460c88c828ccf1dac3a885a48ccb203431b80c3018217ac19782e10cca09d47fa466580a603d43328c8b097201d40bf86670d261c7c33b81628ccb05fc06180c1016a17b42f58f3307ae321c015846d048204c463b866504e23e4c7bb480d98e618de4068636937304e44dc46378c6e04e4069817f033932ce0298cb2a01f03d44dc500d90f61aba406c339201a2032034ccbb00d1403609c80d302fe40340cf86378cfa1d5c31b9002a01b027c170832f18c203d40c9813902fe014c2f684f709d6118c096865f0ece18cc801c1391eeb034c679c05300d1333623184f709d532ce0198062995f00bc0424ca38272034c1368010901b20342f9809f02f2014c09c817f195e312432f87670c6604e4069817f0186030402985eb0022018c136827104ea00cc6518f790b2233ca657c13901a6027c0bf80c1002209b41388c5d1ef2316a406c5f3013e05e409c80d302fe014c62c807501ea312432f86630ece1d5c319867302c6203466983df199a00d4032480d897233740c88cc8813f063404f880d199121260428bfe901b32bc0c78cf7200621247ba880c909317b42d885ef0bd616ec03b807300f231dc6008ced19663ccc1ee846d090e147467785031091203667b818d19d232bc0c6880d0272320a406c18d196e20327fdc0531a1532461358cf8901b06340bf80c30182014c2f58c911ff6187405482731019402e281846d152d1876029861c9ff7057404c80c3018217ac06980d7191e2fe41ee8ffb191532460ae809902fe014c0658c91044e342a801c18f031a34ca7bac40919c23dd27fdc5491feb163464c4fd98a9233a27e2c5eb10193e3e281842699c3030c0608ff08ccf030405a85eb1eee07a46708c768023014c333871f0d2607a400880051f1d199e029863b0cce3f12267c4cf033d027e04f8caf831a30fa5facf7917e91a462f685eb080210146218f331881027e0c680c100a632dc64180d30272018c31986350ece1da4325865f0c8232bc04f826d04e233e467486911ef23eae1218085181132be0c68c830272034c0c78d3302fe014c2f685eb195e3084077812d08da34ac7998d2d00f210040544caf831a320c069818f1a6605fc029816d181201cc054840107f610146578d2c9f4b09ec8024f919f7619ca7c6c01701523e94309469d8e3e1a72651c5eb1946338c03f8faa84ab06dc12a46e58eae1b92378c6d30de13de603d85eb04ae08f27a8c27d0b193c7678e84209e5f02a42138f1d9e3a192a089c03100a6034c0328ff5022533de03f81bc99531b641a142558bd601fc12a823e97c72f8c0ce470d8e2a1c32648c053019602140328c5590f6190a624c0f5025530560c6827b066508b603b822c97cf09dc12041bd8bd606f25e9c5bd0b6205447cf82f696a31dc4365c76b0d9526e602980d30306067409587779f7619f23aecf6b01f63fec60a813f18511b6636386d8837b06f413f82408c3b187403247158e2a30a40a28bb48e2b04f409d8bba8e1b3124648813917cd18b6316870e8d930d1c19746c78ebe1d7232bc65301510a2e38a87230eed09663b5870c83fb04d416741f985660b3a04cc5ed0bd602640fc81fd0cae1b1c67c8c3f00aa320c0c1828b0182030c0c78d330d9233a41208259005606dc66483d7195209b4696807908023e4468788b3843e2f4a364c5eb0d9220362c68d348d931024459428b987e320c0c1805519f2195c2f985ed0bd605ac01480fb02fa1b24674828b101a34d445983f508060f5c69648b384d601dc06c80a90c9a343c3b48699041208bc0d78cc8901b320c61f85b10bde17ac2dd8ff10822107420d8d2f1a66147469584870a0611b45a8428b8bd603142c3828b0f73082468746c9812e1a42363c1fd18c11a5e34b8f2f0531195e2f985f10bd601fc03d82630f7116a604b826683fb07e40fe8fd918b907e604c85eb201640040fc818d06660a944d285891f1a) (ReplayFast.packedGroup 6 0x745ff8cdd1a6a0ff47e2862497ff027c5ff8d3507fa340467680889a0319c43124ced8b7a16c4671c27b06660cdc66bc34705f1334e6958475187e34c407a8187027a30760548fb702592ffe00e85eb17fe00740af85ed0bd6303469586251e660fdc6964c0d8bd61906144858c8c4b057c0de85ed013e007427a807500a634ac23a8c3f1a62061c09e806883e301ec1f7415f837a17b404f801d09ea118c278807500a607c40af862519ba34d4004840719f22fec641826f03020514054864b0c9e1d9c3ab86330dd6019400383888c4b07c400e81bd00ea014c3208d35080e189442486eb0eae193c05481810112320a320c01d02be303432083ff02ba17cc7f882891a5e1a0e3418d2c981b17ac5ffc2690b192fee697850f1a6119060de85ed013e007427a846300ea014c32086558152192c32787670eae18cc3758c1d071119060c08ff10512320a0afc1f10bda06f404f801d09e213dc27a846300ea014c1fc864119ee337469a800919d233e41398593084e1c0438387570da61bac32a838d0152057c606464187f207c42f681bd013e007427884f709ea118c03a8053197a34d44248bfb02be19040544bfb97fe2fea65ec5eb0b0d07c610281f098a305747e54c0199ee17b427884f50b6216ec7cb8cee83e300740de8075013e014c6088d35080e07c460086250dd61d5c32780a9030231446458c83195b09ec8154c51803a304469a840700ea027c0f88c0100a606f431286eb0eae193c054815f03021b9c3b3863f077e31446568d4a8c4b101c1c185ed013e13d423180530c4a0d6c1b18c731a720e32639c5ed0bd6302e04083d6980309a413982750ce20ccc65e8cd7068e01fc0748be79ee2031a312c4070bda027c27a846300a60e220f8c01d182234d420385ed037a027c27884f700ea014c312864103e215045f382730152060463941f180a600740de85ed013e13d423184f109ee304469a8641080e01d40f88bfa97cf0e0c2f685eb1a72150404083d7197a00ac5f34bfb880e3f6c1c68f1f084d19062038f1c8c4b00746088d35080e17b40de809f09e213dc27a846300a60d8c79144b78dfa10820f8c15f015209a413a9026803b06f420c841d003a34ac044809f018a06f420c9029003b06f420e840f003a34bc044809f018a06f4207801d1a5e0ccc1a38d1c803b06f420e841503e2007400484b71a5900760de841d081e07c469a801d04e6105420c83f500ea057402985eb0c82152431280a902be2fec2b88ac08c83027c0298d011a723f22312c64f0eae1bac32587670dfa014c2f68363203a0e242a08463198213ac2c98c0a83e308140de801d082a031404f81f10c4a34b419983471a3118960de841d1a6a031404f85eb0a922aec2a0901483e306f420e8d35003a09cc20a83f5018a01d404f805302be02a432787570dd61a3c81381af0a8240740f890251a5900760de841d0c4a007467b800919d100760de841d081e189469a841508320fd406280b902ba17ac320823d048600740af8bfb17ff15046068cc0803b212403a8053003a34042c986b0909309bc13a8cc08c83014c0308ce3197a15047e946258c4a33dc8098ce88c4b06f420e8d35082a106420783f500ea014c3208bff180221243498cbd04ea350c7da8624909321240c08bf8980317c404183ee97ff34e45fdcfdb157919060de83f5018a01d404f815f17f61904424869319d20ccc1a38ce6909306f420e8d3507ea30044248bfe97f706f420e8d35082a0fd46768cd3109309d44244641805e0d8c04386430c821d5c3b486eb0dfe2fea64cc05d04f2031a628c5eb1822322c64c8c730a9231426a5cc770d262fe2684c0810bda17ac1eb8369004617c413c90172046031a66ec5eb1a1133362c98422993b014c60ec00700cd302e27b842697f7014c2f68389199a1082341c3dd02f1007603a80530152193c3ab86eb013e17b41b18bfb003a031427a84630711007603f864d0ed2184c32587670d0618cc03a80530bd608f41208243003a009c0d381b7193a00cc00b8063039e03c409982c9024230725fdc36300fe014c054864f0eae1bac04f85ed0bd615041c7846309ea031412081a71f01212603f807500a602a40de809f0bd609dc12a8693047a09041218021034e21245fd85ed0bde106427a84f1018e11d4074851e97f7192c3b3863f00ea32bc605484980ea014c054864b0ece18fc5fd80331092014c66e4bfb8c961d9c31f8075195e2fea6a1c09f00a617b41b18541071e40742318cef081e13d2684c2870b2130462f58f50837b17b42f590190962350c7998d3d037a3044699902f0ca7352c3298273080e01d402981af19bb15047c04c118196035c6084c0d8bd6164c2bb8ac0837b40642588d4b0bd617b46a18f331a7a101c6788c0d037a34ca606c4b119e2350c06a8c0d04ee3422628c54115751a4e13b8f788ca733746288008837b01d404f80530bd601fc0de828119ba090419b8275034e0b840f486930e3e194c054902f83023252816c247195d40ae80b8c8ea05334ac19983471a29409e04f901599924054199502585c20cda80bc0810bda17ac80b502381c20fca80bc40b01d2405c1eb5015868e331269ac1a11a693036040809f0bd6032406a80cb01ae40541208021018e102c6828f79181940860698c8aa03312c46a184172031)) (q (ReplayFast.packedGroup 6 0x333469a41a382be00742c883311a6a15fc2c981a319f115fe2f685eb16fe15dc5bd41a380a633040d185410c410cc63388849015509e67f582711981068e04f80c5066e0b8405c8c051981057e00e809f0bda17ac0af805d04f2068c1fa83311fe234d4201857f01d2031c2be885a8aff34246a0433187ea0fe41fe83f719ba3dca0d1cc510346057c13c8cf700ba01d40ae809f00a617cc198869106660cdc19c82e10afe3fc40d0865304e602a432787570cc61c540748d428ca731dc6198139201d15fe03a80530ca615fc13980a90c9e1d5c3318715081a30ea38ac053191e30c462346918662068c0af827900ba007404f86911fe234bc69a80e9202e1c5406346919a5e1034695457f8afe35242068d3e8ca733bc2068cea8aff104420d8d3a8663068c0af827919ee007403a809f0bda0e0c198833705c21a4460881a1168a03d42bf865309ea3004231827301451a46198815f013e09e419b82e1034633dc00e807500a61a440d08b450afe194c207841519de35041398a948aff0e0c2d885bb099a121c2bf4b4582be027c13c81a319ee007403a8053188e30cc80b827318862a5605483c717ce19322bfc0750bda17ac07a846d169215fc0514691870601d42f685b10bde17ac2dd841d08222d1428e848719de311c54a80f508da2d2411580a28663068c0af827919ee007403a809f00a60cc47f88690968b10742088d468663068c0af827919ee007403a809f00a60cc4348cfc7015219343b486f519d234bc69a9017078e34b2198c4111a5d068e628869102be027c13c833705c20cc40d18cf70bd62d142c68d348e2b1c54696469180ea014c0d1815f04f231047e280a90c9a1da437a8cf7003a17b42f5869119c531060d1815f19ee007403a80530bda17ac3488fc7015219343b486f519d234d41e38d2d01023382348c15f04f23fc40d1c15f04f233dc04f8691066e0cc462882e103461bac5a281a0987731046188c86968b01d40298ce704e602a432787570cc630ec624813918fd1bae20d8d1483471a440af809f04f20cdc1708333067231441988cf7003a01d402985ed193a06845a28653082a326413980a90c96193432787670ed21d5c33c86f50dd6198c678846309d613dc1e38c8b188604e40d143c786c60f1a678c38900260d8c0988c429933057c19890108ca7194c6784b458706007403a80530b6216ec2668b45090e09cc054864f0eae1bac7dc85ed0bd6326264ec69102be0cc420e8d230b76057c2d88383083a121c20f85ef0a3a314467b801d00ea014c2f685eb168a32740548a9504562dac2698b48952b17b455084d31529327620b8c5100a6193c3ab8663193a322c621813901ea11b40964c9d8c9a1da437a801d00ea32725a2c5bb0b620e0c243841f0bde14742f68c771866140c2368b4499c733a4669cd2b1fea34d264ec363078132665a4857707191b9e0c48d328d23343c100815f813e16f42d88ce302bd189604f827b06660d1c63f43c584e23dda0afc01d0bda17ac0af83f518224024312869082bf057c6978075013e014c2f683c51a66320c2078181182213d433884630152193c3ab8c3f0cc63c7a1e2c15f1a5e03a400e8075013e014c2f685eb03121b9c60886711a6a02a432687690dea1894695805f1e6634b438a80c704ee0f1238ac5ed0bd601fc7ec885a8c4b34d466485ed0bd61892373c15f1a5e332400e85ed0bd610342088d2b1a6a18962a08b790ade2dea1adc145033d057e38a8cc90c4a007403a809f00a617b40af84f509e2304423184f70ce234d466985ed0bd60d6c2a086e716f21d9c2b786fd084d057e00e80750832107420a8d2b1a6a34b42a0836302be40725fcc6e917cf1da437a471587ea0fe41fe83f718223dca332c07f04ee031a1adc05306b5189600e807500a617b42f586250e2a19946998d2b03123ccc6968c110ce202a4325864d0ece1da431986f5193a0f02332c5ed0bd60fec1fb8664901b014c054864b0ece18cc03380051f011c56312801d00ea014c2f685eb017203141fa8d331a560624799841b1a5a19c469a80a90c9619343b387690c7e1bd41e080070e2a0f161e28ce88e2b17ac3498fab0479189600e807500a617b42f583f90c4a30443388d33199234d40c4854101522de4325864f0ade1d9c3ab86fd0dd6109c269835b87060e241c6835b06c631cc69c8d448c4b0fe400e807500a617b42f58d33199206242c88d350ce215040548b790c96193c2b787670eae1bf4375842709a60e322c8c0c5037b17ac2c4415f8dd21da437a83c0803b027c0de801d0192034c06a80cb01ae320c63d8bf904f60ccc03d8c8f068e103c5f3401d8bd60074406815f0e2a0a142c8800882bf2034312815f0bda06f404f801d09e213d40ae85f31a0203a46988c989a0317bc69d84750a3d203668c8d011e3a203278fc0f50f713c766808ced813e33b26a1c0c71a6301ec0bc4d019a3215ac0af85ed0bd634ac6808f332011346600e8d3518221c545ffcd3517f70a2404f8f888e2b06f400e85ed013e13d4278862509ee118c0308bfb19061c540c08c3f01ea1ee432f87671f41189600e8bff19ba34d41fe8d19001233e413786249a3300740de85ed013e13d4278815f17fe337469a83fd19ee107c23180750bde09e468c833705c2314428f847519d631041398fe49a33) (ReplayFast.packedGroup 6 0xd4a004c09f01560024044828506660cdc19c82e1003a05ac7e5815f082a15fa0b5c1a3003b02ac044809f050a0cdc17883330be617bc1ac816b0156022404f8285066e0b84199833919ee15fc00e815f083a06820b5c08919ee00247d986530b21022614f80ab02d60222112c7410cb90076004801d01323ed42a48fce82d702ac14f8bfa82bf17b403e809f02d603b4004815f1372062c64a415f9852061462640098156057c11282270c820022113c0ab02be089c112809f050a0cdc1708333067233dc04085ed045605ac205857f01da105c19f8273034108ae04f80ab078e0892113c0ab013e034c06b8cad0c4908960af829f034702ac31b808882bf02ac00e8099013e17b41128cf7050a0ccc19b833905c2089c0af902104b601f40b5862501da068c19f85490341089e0558225013e0a1419b82f119ee0f5c2f6858d00fa027c0b580ed01563e7c19b82e106660ce400e809900c217cc3ae8bd3067e05f41158227012e224a2c6c01d013217ac2c88c5b04d608ac62e81a30b1a319c6298c250b6217bc2dd841d083631a4243851d2016318a1ebc0ab044a027c142833705e20ccc2f985ef07ae0d64205c5ed00fa027c0b580ed01563e7c142833705c20ccc19c8cf700ba014c2bf875d067e02cc1fa80771f3202a460c80310c390f5e0558225013e0f1e142833705e2007462f4225815616f42d8822504b6189413ccc1519ae3e9212dc0d3003a314a112c0ab013e17b42de85b10bd6096c1348333066e0ce4170822500fa05ac17c802701da0d1c1208279067d0896055809f04d20ccc00e8c5904da089462e425b853e02ac044825b07ea3034055425b8156096c80085ed00fa027c0b580ed004e02ac02985eb06660cdc120833905c21d7419f80770152192c32787670eae19e4331819d025630a212dc29f0156007462e8c6518b2096c2018bfe84b7007463280790156027c02980a904b6193c2c88c5b0eae0a243478fe9066d0a7e67680ab803a027c02985ed0bd60a7c6308cf9187e01f40b58625004e00a407680fb0c3234b479983d71a5603141fa84170816105405582411f8e34d4699807703160f1c0544619803a30fc63085ed00fa027c0b580fb184204dc14f8625196e026403c8619199233dc6748bf50a9234d43268ffb031634cc329c41d19b919361fa8cdc8c3330fc30c81831905186614f8cf9003a30fc63085ed00fa027c0b580fb184204dc31286190c661d9c32f864b04da01e40768053015204b41fa840108c613d469943c780a6192c32787670eae1bf43318ccd188e0f1c6a34641882e337231bc5eb082e161a312c0d301aa31ea14fc01d0132027c02985ed0bd60a7c6308c3f1a6a01f40b58cb7005203ec61081370c4a01dc13985491a5a0f5c1fa840b082a057c699818b1a151896055827719d115fe2f985ed0afd164600e8c6a867f30cc4dc8c76853f007404f85f30bda09f40d1815f18c201f40b5801f01f60cfc00e8c3f18c217b403e809f02d603ec6108137196e014c1fa8417083a106c6968d331a560d8c14f457f80fa05ac00f80fb067f0cfc06343c788da3cbc611433f81c205f214fc46d00ca0e24103cfa70c65068e2088c108157007404f85ed0bd63184674807d1ef605aa00ec0ab01a6035463d801d0156034c312401d815603540698c7b040a081c04f801d0156035406580d7034634bc06980c90bda17ac6048d3500f60f74696854910b20f1c20680c7053e0a8c4c48b7f15d20cfc36e86df0e9a3c021e3ccc91a6a17b42f58d2b0a822de2198c74d0dbe1b741a142078156035410380ab0196034c6a541a38346104460880ab01aa33e20d1c0ab02bf035c06a8d0504363472055c15f0346022405581a30bd60fd432041a3866202ac05283f5013e014c03085ed03461d446998d2b09ea320c23a8463187e1c3407a87b90cbe1d9c3198063006a18da0d1c331015605742f983ff0d0502ae0af80ab011202ac0af8bfa8157057c00e807500a617b42f5857f0b2233dc5fa80a90c9a1da437a86530ce2334c3388653015615fc03a80530346057c2c88cf717ea02a432687690dea192c3b3863f003a34bc69a83c71a5a0f748168c088ce33fcc2c84653815616442f582871fee34ba31bc3991a51164631b80ab0afe01d402985910ce202a432687690dea00742f685eb1a5e34ac7998d2d073234a41af83c08c6f15fc03a80530b2219c4054864f0eae1a3c3298cc90c6e34d2329c5910ce215fc0d1801d00ea014c2f685eb199233a469a807f0a822de47c081a70ade08fc12186b08b230cc42088cbc866302ac69741a382be0cc404483310156057c7fc8d04815702ac1fa83f907fa0fdc7b98c0d07ee17b42f581a31e6634b20d1c3f91a5502ae0af80ab011202ac198801d0d2102ae055809f03460a2419b859119ba0bc4375459182be1644606809f05120cdc170807500a6107420d8ccf1a7a09b40c4825b0152327c675459199fe106c606457f830e30fa0d1c0ab197a106c69540ab82be00742f685eb0346194c00480ab0b2215fc66085410ade2de2348c5911a69194e0af81a3003a34d467c85918b2615fa0d1c1a319790cc60af8cf88347057c00e85ed0bd6068c67b8591001233e419886e71a6a33a420a85931a5a15245bf433182be068c67b8591001233e47e3807500a602a432587670dfa)))) (q (q (q (ReplayFast.packedGroup 6 0x6a40e74ccf8ba61812656ccad168133265be8cc189922cf265ec4c917051db63b68758996f14f4657c7270bc932b62648b8099472ffc2a64c9f8b2e32763158760993330447814be397c60e2264acdcf027a36d200bc1fd002d0bbe02f847e85cf0b9c2cf82ee991f15241e14c8b8cea19140434161830e03d40b04c5598aa021239dc03f0e75321e03f8281018d320e2b2855c98ff03bc07a8db698f7184c31a46a380ca18d47f686a2983b015460e4c77809a00b212ac26b053209541164c6b84d606ac122822e98d3164c14e4c67857e0c9416d4c65831a0a041964c63812e05f2630c27b066d317e20e848498bb148c29c4c5b8a463e5262cc2a506b1314e22584c0910315bc302480b90162202628c537189b1a5c39c4c498d060b32623c3d3179d310e3ad868a984b168429b480b8d161d6c3658c251015056e037815a98830ac41754c3f863a180261dc4311e7130ce1e984c498631b3435d81f8985315bc2a74c2580ea01dc18c4c2387a612fa610c281066530661bb8536982b173c609c5e718231b6419e4c0d852a093a33fc67f04a13026159831a980b06dc11d4c0180f201dc5fd4bff8d8e1ce25fdc5250aa12fd6140900497df015c3778fd11f163f54006816a97d701e4201869097af2f5c60542078716081c0334be3840e0192273c4e717bf112c25f4bdb8ad20fc25e9c4a90a312f3e22584df097d2f2e04b8178978f00cc033434f8a660d3a5e1c32505b12efe4bc816a9777086c6fb4bb7843a368a5dac1a9196625e40f4475d8eba07b25d7c2bf05b12d1620c8226954b0fec3484a95805e021a1a5c34b0c01241601782fb00c922ce327842690b715942b04859819600bc032484984f6064404f47b983221d7a379c1ab045e1bcc0e847778a1610823b7c35d07111dae0cf8769810e3fb433d4767883a1cca3afc2891e491d767e6838c8cb7196c3214757986e10821b6c0d9006e0db23aac2b306290db6123836c8ea73d5c36b833a8ea3142c0cf474f825a3ca430d472381ea1c8a3a6c6390c96067a3a5c50108ce067c3bb812c8e83009c0f0473b88ba045239ac6911f411cce144858e8e5f0454112c2250c351cae2b0853303c1028e17080a28e53035412386a28e47131c0b141b983720782390c87b00cd1c7e2e383108e2b0d741c542618ace097a12ec2610bfe0972387c28906651c362b286008e130ce4196470790f60192368c62f0b490d5e123826b00ee1b4400283568df7159c1314647a03e019a1b6c22f0d3a191c042436b86da0dac2e246f585120cd2379c6870d351bae13686e7819e00e412586d08dc70b5c36fc04902410bee31a8fed010d0bce17985b705f51b767e6838a8da706247ce435784d60d5a368c0731f81111e02b8f80888b1114223462180b21882364c0d708411b061fd8f8e822703c4089425b8306096a055c05f01551ae60c187b88d53060c65146a787f2406a351c073195d13be1388fe280130024277406780a6019a032c05300c9058603a816083d3015c0f4422f80ee08ba0b1c07502c50e2e02c838a810b01cc04243c380f20f0a1c4c05907110e3e02c838e871b01641c641ed80ae07b20f7c05703dd04c602a8130825b0154096412f80aa04ba095c05502550f0603c83c0810f01cc043408b80e6022a34cc75f0ea51a5e3af87288d271dac35146178eae185a343c7570d0d196e3ab865a8d231d9c609460f8ece183a347c7670de51a2636f86dc8d0b1b7c36846838dbe1b0233fc6df0d5119b636f866c8ce31c8c390466f8e461c3a331c74b0e75197e3a587328cbb1d2c39546238ede188a329c76f0e6919463b7872e8c9f1b4c383464d8e3e1a22224c7410891192e3a0867e8c271da430946418ed21b8a31fc7690d0916963aa85a48c471d3c2d244498e12112200bc623002d187e30f80168c37186c00b46178c2e005a309c613002d183e307801680c7034c0298062878b015c1e242e5a0020b9231bc07f1e7d189603f8f3c85bb171c16e455d8bd615720fbc05d03ed090603f8240847301fc11c423b80fe08ea11ec07f0479187603f8f10847f01fc11f44c18bda13022b0c5eb0ac1130e2f684c2898b17b426244bf8bda12fa2afc5eb0abd158e2f585628ab717ac2ad42db8b8e0b6a16fc5c705bd0b662e382d883470efc0d1461980ba3bf22c8c00917d516360048bde8aff00245ed440d80122f2a205c00917850f5e0048bb4872f00245db43578d2e08ba031cbe300c50d3e298802c867f094435e83138e961a9a13cc3230ad2097a12acfbf0d31089e02f839684330d5c2fc834e834706842de85b104f206840d186c9044d07f636986fa834708740f581a104f601e41a383331f96064419f82550432068c04c833f034209ec1a3833303220a3400485ed0bd62eec2778bc715d22a94189833b0dae1dac35c8ffd060224140fe89fa83470cfc0d0827b068e0ccc0c88fcb00f2068c12ac2550d263e1c121821900122edc5dd84ef177e2ebc07a8039019a02140b1863f078f1d9c33741a3843200245e3854903462fba19fc00904322ed214fc073019e092c01c808484b703bc09a812a845701f40c7809e844f08740f5c009179d06f67e18d26834709f40de41a19a1e0024459416b80ae07aa054c6510151057e254851e815703a420680c6813f03a420780c681130a8c063401d8436) (ReplayFast.packedGroup 6 0xc7c7b450438bd21d6c7ab81f9059e0ac451150419ff6179a605c7390d2e3502014c027005209040628c0aa07f05746044b718aee2dc281ec4c7159540ee15882d0a07310cc0635037889a00b281acca90bc540ce2eb8604a063040c0ae817a9f8314ac2e68fc0a05f107c28e41c183821d52816c68b1e821d52815c1f91eb21a2a814d0211a9335243b950278ae23dba812c73720471d142ca50218ba615c4301501f967e15c459c501b8ade15dc5c750198ade15dc59d4b0d89a2134c586473f8e7e0d0a7fdce930eb53f4e268876c96cf13245b34fb5804202f412047cf89961f3a7d1cc09038231ba7b5c56f0c613da615282669e7b3c247e74f238ade3dba78fc6630eea18126a4c6c70d152ffe5ff8f62876305541d8815098532ffc6144d3780de054a634c49111cd0a9e15382668ebf15c4786474b81ae3c8a37ac5d71ed11b060c2874a806f033401b46378ba63f4a2c8c0d71e7916361af8f1e86db0374634435b81a60d6a1abc26b06d9033e06783568aff173c7fd440b80f61d7a1ebc03319a503460688086872f036c3604113827e044a12dc3f71f69068e0c78d488147064437a402380aa096a004c0210bd602f4120801f01763dac7d1805b07ae0e5c07a805f0afe008c2f680bf181616341ff81a300ba102c13680090b2213d42318187034234dc051833686070474181461d8aae18da13fc27f0c39011e02381e0a02f405440342078a82081a80ac07500ee3022809c41d0506031a128c1cd04a1404636385e48cff30040e6867f0e79403e266876ca0171f3426487c888ff129c23f50098b3632742f4500581aa081a800c5c305f13db67b680648c43105c14185590b15081e10386209ffb06442784ffb891a10e42394ff99b02369a7facd811ad6360409d8d7a9fe7177c17c46a3805e1a8a3afc05b01be1d7a318c5cb0c613ed61af83c08d47032c3514d49882a3ed22c4c5650a620f442ad45878b0e03142c44493891e124c24a8b2e908f17342918d490bc920c64238831092220b2423c497091a211a7e0cfc10bc93c962a08f248ed717e40be46318c62180a01bc0370ed5145628a86008caf08b434e86569fe30b846324feb830a067a7f4c18b08da04b239fc6d90bd11b9e25881628d0f092c0d4826d0dce1cfc19c86430d0e30b466981e905920b841884fe5852a0d0a7f1c1831fc531ce081817c8e0f1c1c33e465b806e033404345bb806e033432d4009899a02fc05d805f00b6008c00f85bb0b6217b41eb8c731ed6121c236800910893f8e06981390e990d363b085e886970d341a54fdb835207a27ecc2291dfd3f4e2b885428c5b18b42f44fcf8ae2333a7e6c5cf0bcd0cd605e80bb0c160cd27e5c60b0a353f260d784468e9b1d340324fc7839a0b4c785cd190a79366644582951051365e7858f4e8edb1db4345440d8c7e1ab20d1c05b03461032442c5d1104b3eb47a247fb817a02ec199805b0ff6221440982291b2d1fee02d82950ff62094114856f1b31068e05f805d00b6008c63981a30b193f163b685e2836706cc0d886229f87178c7e0c6230eb1002e3768fd11e523f54005812c9f7f16fc2d984829d273d5c1694e5d9cba04e47494fb98b96180a7dbc3d30ab53ed625e84f09f6715a404b83f29e6706a47994fab86c60f027d2c7bd0fba073443a4fa18a4614da693cd270bd13e760e6853c8cb7021c32d8114840f005400282069c0b016c7024f998c663e9c1c44f97996618cc0f386909f2b312462e4f8fa01a0a6a7c4c0bf0176017c2798f8909e13a2602e805b1b22393409c8e888c8319041be4f898896120a7c0cda7027635aa702cd811c0a355c02d8e11826a35aa702cd8100b635ea6c0cd81027204fc7024d819c2204dc7164c8b9916058a6b9c05b1ae6360409a8d5e9ef7211c265882c9ef33d3c7bbc33b1ee71a243bc4c63864e318a7b8cf57059d3d4602f805b1cbe368409c8e949e97017415f82f89cc7016c7318da502723a623c6c78d1e87132c3c347eb8fd63cfe26587e49e7b18e43768389000e0192799c26d088d1886310816a9e5f061c7a54f2d83523c9613a816a9e471084390c7210e013c7e1fb8f1d87820df437286f68263061c07a81309e230dcc2e24efd8796139a6fbc32702f205f407d8f469b47112c2cf859d098212fc0ae83bf062e34042a54d4b82ba0efc2614d498eb610d429b4d478bbe17126a2c60b1e59350e2d082d09a83149429b43038606319a69fc3d307e1309661282ce9a7b17dc1e683ee9a7715bc628c52518a2152a69cc56d0a56152a131c3270ad2025c1314d358ae23b8a699c6970e8d34c62928539189331243964bbf977e019a16cc31d05b134be040807d0985215e26a84d310ad34b603781589a573c243024d23810201ec2b28d228ac7163c2b14d298ad61812693c75b1eae07e2691c43107dd347629c8d198cba1af268ac07b00fa05ea687c3211efd33c605c80b5010201f467884f30985342e3ad8f5718dd3426114854c9a0b17747a14d018cc61b3a67bc2eb19ee179267fc5250a7133e62e882eb0bce33de3178764987f171c61f4cf1810201f4677c44b098933b6190817899d70c841a94ce98bfe05e2671c4310a3d33862e882b71e95337603d807d02e9316618f8c588387070c0e285c48caf01dc13586568c1f015c0d4860e99af01e4200869099a7)) (q (ReplayFast.packedGroup 6 0x21a21b6c26f06d92f8e09a8be297b7025c5ed4903864a240a8a2c60b0a39102e0c8840a9a7f159469f468781961a1a7cbc0571f2d1fee7da87fa9e5f060479746d380ea1b4a005c05500151b762a086dd1e492f8e0c191088d7300d403245918272164479486b90026000c5f142a985520a84063514386420d528a0c3230c013c5e2b48f16a27f30442f246eb9daa3acc6fc86eb1d8d44f603d808107e144ee03e808109890bde17b81fb05f944e62368ee6a26f12c47b051358b8216cc17b41c783e6071a831c5cb20c544ce190817c89cf12fc26284e7031e031a36fc17d02f203ec36f506f80960482570d06f15c22dba226c44d06e944b603e8f47017600b2684c52b1a113846192817d02f20464896424d845209326c0c4df18a5355e6c08d7b1c22355a898c245067544be1228754a25b01f40164d7f810235fa895c223063144460b49110a25309dc11e4d478896351a893c27704fa1572892c27704713e7e114831481a300ec0684e13831a3d1a704c17902fa3e7c0d04d7f86d200b26aecd7f1c26357409c8e08a21303bc096509b892e23226bfcd7f1ae204fc71c4d7f826a04dc6bf4df79bee24da831c5d522113e267c482ee9883426c2624b258bae310221fc43f20c62c92891c16709814486114911695ef2bdc56a46538ca615326fbc9cd045228625a6c11900590b0e16082c300592c3602e80bd1bed2b862698b4c91ef2c3447b48d991b22b8288fc4cd1a912c6e04b83ee9207047416f48f7961e135458d48f591ea240c26a88f6a23b059c262511b862a2d4430440fd81fa03fc2e250f18b9643c288cc18f02f1445e0e08c6e900b20142698800a22b342c3454df781760ccc179408d818e02346fb511188a213027dcc4e5090d28264f484cb141135266a48fb89a8b159c2f58d4495c32b8456a48d9a2221234888849b11b1007600e83549a5b0c24696510da21a123424d88fca22712544785111958e125446b4ae195c2123c4724bd797ae0fba887c5cb004b116481e401b804a006a44cd10f091a126c44c510f92d6125444b510d962a1254477510b886e199a4c1c9771306123c4524f0b9e160b32883c223220d44262e98b60a20f0efc2a851059346073450a51038a4a152a880c431077943fe0948e64a1f70a5487d50fd899227f287dc56f193e3d4a87cc377108d338e2518ce2a1ef0f9c28e401b8036048468a50f59352073450d5023886a408a879c4c912c543c62ea85d714a12f5e20a8bd6a1df133428e50ed8862057a21fc43b087e2c62875c491162143a62ea81291e9e0a2e1458470a1cf35248414fc58b963f121a6c34d0a712c7e2658b1ea1cb124424b896a867f0ac419f50e383aa077401650e183923cc234cc5d70d312e2e5c584cb166d0d3632e834c9817302c86450dda1ba17a232bc26b0cad3f0e2e88fc2a1bf178c86ec72719fd436e24d848d11ed34ae69587428e270b3c3898470a1b32db42648b2c9eef0a547bb4985930a13244b750d783fe0be286ac09302f9434e2658b32a1a30ac4867c10f059d1bde30b84030dee0f023a0c0490e813e168648f850c11429e14a90a68a770ddc29d4b4b89a2134c5a550cd898e132c4b650cb9e9e3d24788433f839a0cfa47ac4d109a623d278fcf1f2191114e015802708a54326292854ca18f024c0bc50c189964302591c4cb164543160e68d3086630cc42cd50bba1760cea861c4cb13c943062638b1ca0731054276442b885640e285fc0270056114c0e150bd82ee05e4022c045024141d683a8b2aa17718ac36d50b98ade41fa85bc3bf06ee0faa85ac56f206542ce14a8596a16315c42cb50af8ade175c30150ad8ade0a5483f50ab8ec2197c2a250a982ba05da853c19b0685419e2b785949947328c2f2433f867e0b32529c4c90996294a82fd05f20cd42962e885cd147d428e29585770a9942861088218a13f15bc786462d8c5a118284ec2b10ba20ba2571c4cb09922b8a84dc41509e5425684a905d098e27723e7c7cf0f8d2c8e2638b22a133016c0ac5097899222aa84ad05d13bd20be26584c7105d424e1da8158a1230ac47e0508f8a5615b42a6508d8ba2173c4d749eb89a613444f5508b8ba2173c51550899b321ef2843c295067542162e58f5ca10715bc7dc50819eee181283fcc9f0d1541f62b88594a0f709142cb507989aa180a83bc56f0a9616743025073a0e641d626584c7164141ce5b58b2aa0a707347cec5cb1f391c4e7ab87129f3b414c3454c49839a32dc7ce859f189141c65bb84c7171541be26a84d116a941b639385e289f341b428384f91ee70cf47b98f4ea0db3c0c64c875909fa3c247a7506b8aee412c7c28cce947328e42638a3aa0d318a42f2503d995e3502564d03d1591419e59284c7165d419658e84c7164d2ffe5ff904aa0c710e45a65041821e41025b5c4c909962daa830c5770ba6180a7e1c2b11f85417e26584c916dd417626484cb13ed1b1e363904e8ca319443ac505b8a46347668e8f10a0b3073482bc5230b9a3c3a82ac4971405414e3ad8f57059a16847874d199a320b4a57bc4cb15ed2e562658b94a0a30734118c2311e05413e2e685e4a09b0734788c2b105990dc61b88f10969f123424b8b4ea09714ac2bb854aa09307247874535851a097a1b9c3730a69411e2bb8cce84630ac4118504583f20b3c1588a209ed3) (ReplayFast.packedGroup 6 0x17ec10f8215177a07342d49148856b023427b91a10bf60a3415a8141093a2cdc5a18b3d0a4611f48a482a515aa0d0c19886d7083e10d429b80971ec911f60e68c5d086a1d14282859a856b468404688eb11e623c4476828d20a6413c44b87610eca0a94315868911ae166c2858342811b122415a91a1011a23a45978b2702822ca423e828d209e1d6c3b284350d120d0c56582a5100a227223ec489056a02348d08b2f11d22c9c8299147020617f42fd809704c605ec133822302ba07247d18a88856b463c416410b839216a2046d1a10912023447388eb11e623c447681058a4646b4345408d8282023458991a116322c448298899209e1d943448105051a0a941a188d8820b2c4458c90570392468482988990bfa17ec2d4408d821604140468843166e2d0c24f8b3d107e1c6415a86130e4a148c2e9835d06c218dc39884350cce0b2c62e42b5966e0ad48d1408d8912169c2fa85ad0d161d64784808d16622cd481084cd08fa0e8c28b408d8912345408581050b5617f42fd9053011a202c4b888370dc2149459c8f9d03923ee42ae825f0ac2105c24246e18d161d6c21a87590b9614dc78782cb0396188c1b086e0811b1a2c3b0865f0b9616ac2fd8523235a25d404683830a8615ac80c8b3f0aba3ee61199198811b1a2c3ac8f090b56169c2fd85ad08fa3ee426684e309be3524830856b167e1574119808ca35b1d6478487610cbe169c2d6863720420e0c266847ca35709b40b551a99fda196a8d3c3f90841469610a8bcca347072c7ca46b981ae1ae2392c5230e494686244919f820634da89fc5d1227d46761e784f0a3371b2c7ff5199a31e17d428d851f09ca10ba8cbcb29093a23b28cac8b7039a245a8c9c4970936242a8c8c4970936243268ac1030bfa34528c7c5a70b5a017c24148f9893623e28c6c10f1245462e48e810f1429385601f8e14a3130acc114831a994714ac2b68ca28a6b3bfc19d82230a693dee1468f7a81fb03f40164baf864a2eba71dc1870302062471d440d81aa09ac0d58033048a0a6420681ce9d1f035c0698e8ea01b4034659428b8baa0a2c303518784aa43228c2c3fd19991a363468fed053d460e07d80ff098146061808baea2ff2d8448e848f1679081e2038206a2fb032c033421384263bfa36ec4070db93e0664e859a9caf3e040a281391cc9366e6cd81450272395a6cdcd690276366a8bdc0f5025945e607a81628e0f070c11c41a58e0e06928bbc1830272018a8bac1c30c4940368068298a2e70d8c1ff838aa2e30efc25f516f926a07e44ae516d9f6219ea12ac1ab048a0952067c549019d1d4606d8750a2d7010c0904b85970a2cc424b8b9ca2d3104c1b7822697df2fbc1c5800f002a111a176c05500ae0bb28b3cfbb0c2e11048844f8f81aa3e3c033516587ee108a8b1c04d03c1458607e8120a2bb13347bc489da28e227424b8896a29325dc4cb84991149451e24e849b12dd260e44c89828e3713740b18fb10e3540962ca8d330a6d3cf619582188e4b14dc79e87249f270c747c94fe79f9e3f9c62e5005860e08627aac2ff1ea93e4e17f8bae9ef7149432e8663229214e22a5d0250a953dce0268d7e9e9309b48024aef95de132c5664ccd81ba333271cc0531f251ad606e829b0846193c35a4e1f87fe0d8c1c44e1981e206040b141c5847a08e40e2855a86b714040c2835a9c2b0d741bec45d06f9382e06a80669ae7017c71c846d1d4d304e2e78f5e906335cc4188e150272382a418c137027e38ea417c15d0f9d13f64318f7b228e134c7e28c5289a313f4268883109fa13442448817a01e0bba268c4fd09121344431805b10521f74417850103361e848a3815310aa040c2ef87f7102e3d3c7a481f8905f134441484fd228e20bc42a84cd0bbe3dcc3fb482f90aa177c41782ee89fb386426884fd1c3e218a27ec8631f8a13f46094f4380be1f9c23f8782982717246094e5f83ce151270fc4cb1035204e20381a90db9134670c8813106213447e28e18900b073462e47cf85660c5a268ce5f03161f3c4318e19102617242688f43100a0acc8b08e1f093a45747ae5161856612b42e4805b026620c42f38f5d0eb6040c07791090d9619847d8816302a23ffc18387e6a2bf1d8c7b14e5f9cbe3d0e26988629cbf204c70c87cf1e861f9c42788630b9220c42f3875b1eae397c1838e1f100a07e48aec10f1059397e02e8e5f1c8d3d0e158883119f13cfe2a3858a8c631504318484586ee107c1de44d190c6134c26888449c3f134c3c44d5d870a0e1c7c648139026218c6ae805b1c3e05647a14e1f89960c3c3c34d5d90c63864409805b003e0064099849d0242357270cc86318a7132c42048138bbe204c417c87f0fba210400f8019094e1e84090810f017a02ec02f805d102e0cdc0fc86b71c32387c7848541199d204e3e788630bbe3cfc2e4848910c6179c3ad86cb22ba1d7c417847718a605747ff8812a2bb12242f3875b1eae20e425390d10f2921a6265886290cf072462e486390d2219c3af8862a2b3177c8ac515b899a3f1264ecc9d0bc945661808f4aa2af04d419e515580be0174760846d1d91454e1598622a2a300cc3a5514f88c612aa1a0c0d501a60d0272fc05f1cbe15047864c7b98f6019a8a6c05f00b611b409c8d5aa2970adc1745149a1920724111825ea28f118c41888410916))) (q (q (ReplayFast.packedGroup 6 0xbc40758069013e41b2008c01100d20bc4058812d01d202ac6e68dd307f637447da8dc2802301a417081311b7a05ac1fd8dd1013e37240528db505e2032444c8d4d1aa2004423a8c9482d736d417888991a9a37340748db90d523702098c09f1b923db404f8dc9113235341fd81311ba1027e6da889907f2101c2028dcd1ba6027c6e840699f7236d444c8d4d0d5618e43258069067236e404ec1830b0901a644c8d4d025a19546dd81a905e203240588dc50d5618cc7d781e905c2104c0348dc10e1236fc0b58db5013a31947cb81871b6d1aae32a8dbb113235340198db505e203247d180648cab08546e1409d9b6a0bc406488991a9a01dc03a809d1b7e36dc7f8801080d337146da82f1019222646a68db9030600446e182e1068e01a403b8075177d01a66da82f11b72060c06488991a9a014c03444139b6a22647d6436f8922125c56342f19b060bc21b3c70108410bc61b38dbf05e2372402f812d06de321c6e2436f913235340298d9f1eca239c6de826d05e237242098dcb0832374466b86ab06de373420d8dd30b260a7419c83671b7e04b46108dc486cf0d9c6cf88e71b7a09b444c8d4d1eca014c03b8fd5113235346cf836f1b9a21ec3268dc705e237241cd8bb48c9b00d469d436f85e241b21b3c2f11b923db41b38dd11b8a0bc46e4805f07fa0fdc6e98dcb01021ee21b3cdc505e2372402f812d07f610242008dcd1ba6372c1448fbc85e30bc46e683670d82374a1b3c8991a9a367c4738dbd04da3d9410342f19b3e239c6de826d113235347b28b2f07f2374c1788dbf1b6a32441b3807918610d9e02986911faa38e432a8633185a0014679812903d10bc66c188e71b7a06bc03b83f9113235346cf826d1eca014c3488fd50caa18cc6168cf303d204a46da422784d63452100c64d0c7507b60f6803312f107ee1378fd4837f0fe438a413184020e9c6e7841900ba04b45f98bf11b820bc411381bf1b6a32547c88633194e3f240988db700fa07ec06342f186ce371c01a836f1b9610647a080670e42164c6e98287101907ee2448dc11b8632546e280b103f636ec064812d05e218643848dbe976b3d9443d8c9519e5203631e864f0c661a3c1fb839d1b8e0d7c66683c31e7e374a360cdc31cba36546e08dc31b723d94096805704da087c10a8d4d1b760ed46e78145176a32cc1708633101a37143b387091ba236fc3608c318c42372a360c18519ad09f607486c0813f36e46a6813901360294053809f00ba40346de8dc11b8637146c282e10021027e8a3812d186209f404f51478102372c1ff906d87463722806c05d201a36f2618cdc11b8a36e46a6900d1b7a04b44068c31066d403635482e11b8a44cc0514fef883a163a7e4c2851b893ee64738dbc9f6b36146e2480d85123712276c40f0a1e13b2000c00110193eb67d18d4c9f233d946794f6d874637326c1cdb51923060c6dc413183ee089c1708463026112ee27a84bb097a30ca63fc185192102ae1fe8407080637346e48dcb010202aa1c5c4070a820e2a3bbc3f90eed1b0613e8fee8b23034c0a280648017002c1c4412d9eda37347a08db9025a35346e2818d032236d463f8dd10b223eb43608dce8b2316446e4813b0752373a096cdb91eda37347a08f911ba237140c68d831b6a36dc63f8cf3025a18e27a0c0d71e813eb62c883a71b9116466da859108da3e446e845919eda37346dc83f901b616447a04f6d9e8237140c681911b0636e46da8c7f1ba2034c1d683a31b8e372401a8f6d1fd13e8e09c8db88483070c1204f91832237127b2c0d51e8322646a64d839b0636e272ec2091b790e36236838c840308046e14e5b87ee0d7c1e14d9f9b82365610d8dc292f325e40334d85868e028a6c1c1391b691c2613582450e124032648c3fb1921354e4bc81ee9aa30fe41fb8dc922d2372a6a7c1e912f233ca63bc36b18ed0e3e1c785410dde3e2c7964d3b81ae019a68ac245053530c61788dc2983b01dc7e44bbf9b7e31946db40158a82101c7e88c2d071600547924b2f81ba250613a8206800300040068bbe91cf08246e14899843e370a1c7c54106ba101c1c7486598621f3a23dc3270c49109606e83fd0b2610920b0c1311f22058223cc49b093a2c9a0dfc47908f606fa09ece9b1af604f4716458581a61612428c89d229120fe72e8d9e8e43035c3909164825f04e409744cfa2ca152437f8be7078504b60c38f290cea192c09684cf02c520ee60e800b0027004c1c44837936625040e68a5889e313c467880c6906b3c0c7a08efe8f2f1e5c24d883a8f271e4c24d88348ca7037412a424d849a08a432986a0900b163c2af44d39d2204e472d424b90a2134c43242478496091c6a782451aa5091e12382491b09158e05c80b7010201fc2b1424b9aa2360c1258d948e630764481471984ca099c7da86648e2f41b46a04105864e0412370c3f307de0ddc1df8d3a8c6f0f2c27084be8c2715a415082a9085e0f2c1f745a9882e1cca24fc5c7143646345a1447d882e12fa1cac39509050d0e06b80d51a0506c60d481b1059907b60d481ec856b17447d68f1082871684166410b9f4e1c5a082c2a906a9023622d84890b8e02344ed89e913c2279c08289e2811b0ad48d085fd0bf6023447588f311da414c82b810b112d023604681410286127463e8b37056a023427b91a10bfa) (ReplayFast.packedGroup 6 0xcf40c186fd81a61d32177c2c9066a007c00c86fd05de2da484c87890242123470e4b69866a1bf402d8b6885df0cd437e805b05de2da60ac87a085df0bbc26682c900b6056402f805d003e00640908e1b1c2e1e542a08d488dfb1bf42448b690996218c254878918261e125b4c7a1161b12a443446918266016c00f80190242355a19ac05d00b604f464e8f5109121a4419a8b6910710cd602d83350d2204f4269c4891f890cd602d813d1b7e04cc25584cd1c5a2c3428e833509a538b6099805b027a36fc21884aa9b7f016c09e86fd894621a2348c84110d221043be805b027a122427b84a310aa10e426484311cc6222c34890e9161a1fda348cf5107f2017402d8c9d00a211b426d8d6b1c5a034c21086ff0dfa2f9c3488dbf0aea09c47308d4d0c4239426f2c49b092a20b25b4c5411edd20fe02d883e9053396476d84691dbd209e29190aa904710c4431481f847e16fc611481b9036209c41490271045206e414882709122da440f848d10352da617784cd105240a441149f786ee11820abc05b02ad27ae062833692f743944bd848d12dd03f64f580fd13ed2ca62fa8516907717d42fe8358801f2da42648b28801720ec007800a866701cc03c8de4816b02d419947219de6164c76c449389261c8272bc5ed0b8a113e228844f005938ee2b488e88317060c71d818b1ce138be0c187508a9b17943ad873713e609142a642558b9a15b48278ca320ae27cc3b082550c5603742ca4ca38b9a328a245cf05172e2d942458b429c4706bc138822e9c13159c29982350ab9374e6e98187030639b26e9ce23030238ba6e8d01b17250bd613f8f7d05e9373e24691129b9b01fc8094a518196081a07ec4d513d9010e02d804301f912062258480918f26744d48fe71345123e6e6848f118e123445d448f891e126c5284dcd917228dc24a8a449b9700c4069813f00c906fe7788eb31dd63b9c0df8ec697f336fc5fc8e1e98cf0c0463341c7846a14cc0e34dc9894e05626e3c59f1ee11b6619e86d90d1537160e981db005926ae4df8fff1355370e07785ba9b83072430a4db9830236e21c6c405071904be0c1812e8dcf06243734dbf87fe3eaa398c30d0e6136f606a8e8e9b7700bc8be45f38be638226a3c5ed1a8d226625e88989b7303340cf4447830e45ea203c51f0bee0faa0dfc407037e37e2203c1a91e4a3ebc31980391a76369c346821d1da906fe0d48f250d2a1bc42a081bf1dca101c1ef8ee8880f06a479286950a8236ec61686af0c9e09d420383631b723b5406e836d084a111c0cb8e9a9b7706a479286950de2150403980791bf23ba41ee8eeb037e0f7c7724db98a823cb434a86f10d4e08746d34349831a321a1a2c345069218026dbc4bd1e4d36d62da90009a170ee41d98fb2993f0a442b9859699170a3420f859a958f05c41f74a1982522b1a502c3211915128619084a0926724cc8618a04926724cc50c4a17856e34124fdc43107d527ce64f85e493cb040c8544933a01e24ca4ebc3050e2924ce21889f30c16275c50c8a1713ca24cc14a86290d1527967d989e5099227ec5e9911120de318a4f9c9f313ae2846218914493e7285c50c902f0a3612242e585e70ec218ac685902f13e6146c5088a17091228642e585e70ec218ac2cd828d064e025c6cfc6df04cd284650b84891432172c2f387610c562842685cf01126528467808569126527ce50889f3094a146a508c5d5205e285c68585711421367609381251f193656337915e9b0b125487f4749852a15c43a490209b07117c4234d519aa22ea42bb8baa9aa315bc2b88ba689a7134c6ce4d4d9d3a399c09c8da89a8706147e244e789ce0f5406384e989d2448a695c56f20463502694c5610ab63466141858e987f182c61f4d0b9a561652384c5710e11340603b8f9a98ab45f40658c5499d70acc1684ccd9a32317264ece7f1c8e04e46c54285850a07da3a3c2b70ccd13fe265897709fe25c2363c5cd193a165227fc5710d8e13fc6a446c7a0fa1b1c3a34cb387f2108a0a1c1cd086a3d5c0a18538992b14842ce8d290ab932460fd85bf1865323e6858f5299170aac1ac4c699526132c5584c659686132c5cb4c318306067a610c2b31e15027e201809e913715bc86444a1860e0d4a085c4050a0211941c4810b094105060a0875111361cea60ecd3b07f23e625f9c0ff206d2fc62a68d0106292efe2b083df04c908fe2b28fb6805700ac11c823f050616225dac53303f52dc601d80cd1915240e186890296db10d47ab8d430a712d565b88b72965f0c747c980491ea92c6e0818c629633088c18a4b0f864e05da563c5e9028e19ac3b14aa5a176165a4bcc5690ca9126619181d92301124e2498499093612745874901a326465a24cc49309322d52474c43107e5126624984991631239e5a58b6c8e431c8448788f30916240244cc18f207120367fa8ff88e431c8486d88e88e43125c63447158c1633aa384c52320491b061388c1c827b395c09e46ab82ba13141df906a8cab171c8a045858ada1652279c0d90d6113461bb83bf17b511d67ec8a888827045c63142f18a4a3f0a126c19109e507ee1e9885a82d715a458d41318ada14ac126412d89a23e22075c0d903f503a606d8aa481570c747aa409f86be323a034c5870b1e105c2b040119f72370c008826d04363702008c8990022)) (q (ReplayFast.packedGroup 6 0x218c0288489103617342f387610c56017c218810d1cd20ff48598428821b10143184011824a04240288489103617342f387650d121d84315815300be007c00c810d03da019c31a863d1fda18fc3278271024e0e140088ddd0242150416483d7076a42cc2138dde870b1a1c19d412780a20494244881b0b9a179c3b0862b00be39046eb8541010a049c859842684e304240f680670c6a3fb40a9881b003e1b8c008820d00e60214701828f1c7107b60a98109003e00cc01780110dc6375a086c125021a150402884891edd049e1da8e42821b054c08480bd015a017c00f8e070dc605b47208e25006601d471c826d04e239540888e52820f017c719812500a212242e685e70ec619ac0a58147006204940a983b5075e38dc71883f906ba307423184ab09ee1d2a028c1530212049443f87a1103602f405d805b024e2104087810d020e1f7418087f703da014409b832d1af901463be805d00b601447148d6303ca086c1da83af1b7a21d4718837918f507b63be805f00ba016c028813f026a066c0cc81951ade359443181e503ce128c6ae8854824f049c09281530212206c02f805d00b6007c00c87a10336218c251885503da04e409487f7060204848a68d551ab620c42a082079ac21d9c6ac41ed9036049c0a987a10336218c21888411036049c0a987a10336218c0f6870b1e123f3c44541ed824a128c42a84390912042405f80bd0992118442e83771f663ce42c7821b2112354472c4127824a314c43188410946215421c877d02a61e84084801f003207b43fb83010242049a0f6c5d9024a12240a9810900be017402d8051003e04a47148d631c6637fc0a381e5070a14fc37186691c4e199c10d83b500660aec6de8c7a824f042410d82151c1e18b48444125903604241c7887d02a608543ca887f024a107c40b884f0b9e3c1c24a8f810ec21d8c14882970c5619c42ca81ed024e14320f6c05f00b607b46d8846d1ae107b602f805d040e3b3c7358eb7025207b2103c05d040e11b4726450d80be017402d8db31da2081c77a4127883e054c3ca881b099a208c0cd850c824b0e3c0928817109d0496390805f00b60ef41bb85cf0bca1d84315875b086a0e3c0a9805f00ba016c3ca880b10d60cd424a85370b2e1654294852701ba04946d88d911ae20fe40938f32824b017c02880331a7631ec31981251f4e1a9c73547218f6204242e785e50eca1a2410d838f02a6017c02d83bd06ee1e5424a87a30e4215ac40d85e50eb61b2c21a838f00ba016c028880b10d61ecc19a88790a6e159c29085a10a52149c2ae88091026088c18d8d911c9a2da407a803318f51ec62e7838f00be016c1de8377207a21aa3bdc48d0f0d0e3e1c781530212206c02f805b0f4221d410d852311161ec43de90890ef51ec60848215043618b23bdc7a31b360cc436b841f086a30641de438f871e054c3c885cd071e21b408485e50eca1a2410d87a30ef61ec23d1c81b00b60a546cd8fe48ef71dec084438f90520e3c084904f0f460c043f987591e1240ca422d1311dfd1e8e87c87a2825b10c4096438f903604248278829108a1d8c338805f00b643e41de8215083e10c4431849d033614347448e7d1d4e3a8c6b9838e909713347a7484582a61e7a414d04f0ec218ac3ad84350a46017c02d853706ee0ef420f907c8f471e8c096c12d09f91e8e02f805b2201054e084830902a50d962e6856d13e50cd665b886a82a7054c4208153066a1e8c1b285d10f8e17943f5c75b1eae1f6658d8f448f47042418681530f560cd42e885e50eb61f1c0a1883288df0a343164153866a206c237828d0fd6174441483650bca1d6c3ac8f571e12054c3d187d910da414431687ba8fb3206c14682950fb218b43d847d98ba217943ad8f571e8a18b46c187b28f470a343ec82950c5a1e8a0a9c05b0912054c0818f450fb23f3c3ea4829842a04223f5c46f051a04246cc87bd0ef70854316c327012e15a4133447f829e318a237c109061a11fc19a886900b612a40a9810308de21fc2468fcd0eb63d5c7a287d488df12a402d81530206042421c805f08620ef410d837708de1234316446f88de222a23fc77b10aa0cd440d805f22ba11fa3bdcb0d066a1dec429884f066a1744425805f00b6211c4228f808ef7174402f847f099a365c2f24365861a042219ac7f702660d9426683351e8511be05f80bd00be15c42c7882886cb1fcc3fb90290fdd0cd63f584a900b6054c3f2811d0f82040c2e7848d1ebe1f8a084c33502121e1c3a682ef09f90d063f688470fdd055e42387d482130cd408483410fba1e8443484a9023a055a1a0c3351036132c60a88631a921e242468fcd0eca1a243ac8f0908de1dec02e805122b63d847b7836509b613641a0873504ea304a6a4c4a3102d305626588630e9b12a484c446f891a3052177c05b1b9108c608e815082130cd440d82ef021221a2088c257055904260848111020613dc3a684890952128c3d087890b9e3f3421c87650d1208c41b28b6908dd304e8aa8e4696d3034c06a903488df019431c864b1fd60cf21b2c05f00b635ac2368da0846312247e687650d121d6438885cf0ef613dc02e805b08de11c419e833b030603640cf867d0cf221ec7dd80650046362c1188fc306ca183a3a6c4f702ae1e843a688170f111d3602d848d1f9a39946d387650d12) (ReplayFast.packedGroup 6 0x20cc62e88388043049401080010616048a09bc565187d049e2e48f4b024d049602d8021024a000402e88690616088441988390392415a093c5d10b9a1fba010c1250002008409383050f8217442f287590e22051c18787810f8e04dc434414780be016c1de837702ae1f4209bc0010c16174424484a30f8e1f2c21c812921de11c2093c05d00b608840e487d120ae1f52010c1250042000402e805b024e0c1411081c91f3a21b43af886a824f017402d87e5024e08840e487ed20ae1fba093c127091200041878783021e349c3f1412780be016c1de83770681008609281270ba217943ad8f570562051c01086270c590086158800100ba016c00c802103c208841878137209a1eac24d877e828f016c02f83bd06ee17442f2875b1eae10d4158800100ba0064010814703c208841878137209a3e843d94137826e20ca0a3c05f00ba18b40b582630392085431083351dce3b1c2a08ef0824f04942e885e50eb612247ab8435075e049c4198839209a31743d581c90c59049e2e885e50eb63d5c158800100ba016c00c80211f660784110830f024e04de8678790824f17440008339209a1eec3d9877f021e13247af87af04aa3ce43da4125824e21d409281c90c5a3e92092c1270002049418287f710fe416c3ee412580ba016c09241278002017402d830b024b08840e4888b10ea3f9c43f41238c160c841ac4113821e3d7a086c7a10f3e409c3ca4109827204d45d840bd80b608c205dc2291815014609482b10e2500366f2877b0f1100060a981250912014400087950b9a179c3ad8435001a1e240868787087202ec3c080bd0cce0b2c62e8790817b054c00087950a461e4205dc00102a600343c48787087204340848051024a122440d87950b9a179c3b286890eb21b0c3ad86cb017a02ec02f805b05920c043c18785065a452c3a38fff067a14fc0898daa821b054c00087870002054c006878900a20494244881b0f2a17342f387610c561d6c12c8439099212ac230878b06ee10c47d98f390efe1e6c3cf80118ada42ca006c15300020494251878c8003049400884a3028e213c00681090912014440d810d0eb63d5c09b8001026a20b4264812706021f9c0f382e30246173409c819503321d9434486cb02a602f405d805f00b6007c400832d1dfe0c5c6ac8dab0676058c37185410a7e19cc33b8d890cce3f443598d15087a02b43634127824e1f2a0a3c001026e04e409a8125001a014424481530212017c02d801f003204a40a388390fca0c040908d5b229a18c20a3c109000204a40a381250022128c2448137026a10e4028881b021a1d6c12c846106ee132409c87650d1202fc05e83010fd210c47d98f390f4e162c3fd833a828f01442e78439024a122400884a3021a1d64006875b04b2000409b81350366118409c815300be016c00f80190242356c8a6835d0dba081c6af4137824a0044251881b09120144608810c824f07e440041119f5e18cc705410d8bce3f342e6884e815b0fe41c44011824a122440d80510bd21d943448f4d10c5003609281531036017c02e805b001a218c0cd8e851af2004474380ad1d0600d41ae914f183902b61d7812480230ed4092400d824a0ed40928001001a128c27b80510912206c02f805d00b602b409a819502723634086846d109e20b46ca8010821b01442698124820f0a441b240ad824a000400684f702a6042402e801f015a04dc7438e0d0dc6454473c40ad80ba016c6bc40118992137438e8fd10ede0e2421e8460801b017c02e805b001a00441fc8d8d02723a12008c05d00b6363c09c8e86801b017c02e850f001a04e474284051d15003602f805d00b6364c2028d8c8003049440d805f00ba000472480ad0336218c006840507f2393c2878e4a801b017402d80011aca042440d80ad0332054c00f81250336218c09f8e010dc638f401980670c7a193c31a863f00320484164819500a2122400885cd0bce1d8431584311c96109c64f821b1c7239140068295039d02b602e80011c51004602e80011c52017402d80011aca206c02881250912054c084801f0032066c09f88631c02128c090884f06023f343f787590d860b9a000c81b00a204942448011000202b40cd88630946213c41c8fcd0b9e10e43ac87110afe101423840ad8002026c05380ad0022206c02881250912041c3b1866b028e00c403386331f5e07bc6708808820f0144092848902a6007c00c8fcd1e06213c3f79159107204843ea810f1bfd0006056801100a20494244810900be000408388631c663d24715820d1c4e06a40868fcd1e361d72086cca91035041e00880ad0002206c02881250912128c42788391f9a173c3ac87110afe3d2481a4001903601440928489033606640ca88630002128c136884f0c523f32056c01110360144092848900be016c6b781070336218c251884f10723f342e784390eca1d643368711029211c408184050159041e02d8d62815b016c02f8d6f0022206c05e80ad004206640ca8bef0d8209b46b38d6d1ad211ec088817c802302fc05e805f00b600446b785410b1e35d2008c1251036041c0cd819503320424028815300be007c09f8011024e00cc0868e070dc63902086c4890219049e09280510912019c31a863d0c7e193c093810d02a6042402f801f0032381c37181211c820b246694127824a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4199405580aa367207cc0f922cd133e1fb84ce90a7014c63d4687805e1a1a0d2c0d303491c6e0c4871a869f112c1a740e9830a03a2360c6c122fd213e7c391749093211455a48418bd21d643619053104520fe3ad8737086a149441ccd41106b33fc419c37710630724414482d94c6414c4a347e38fc624523eac75905621f52414c109220e2f6a411c8a3128e25fc50b895a9037410c49948179e462832409caf309962b42153c56901220a9a05fc68b017e1d82027c3810126013a2bec211024503ae2f187650d121d6481e845506f60de415b82b905762a0440886171ede326419d857d1a8603aa22ac525207a115431140b5816e02d20f6c1ed12051fb63f688ee8ff71fec49d48098912147c24947dd80de04743ee48018b96123c2f187650d1220048438a309003172c24785e30eb61cdc87d8a1d09ce28b23fdd0ad14511fde3ae87f716d608a431447f7a0ea08a43f9ca87098e2a223f7ca5314711fb65478a1716291fa629085c121c214e23f3c29513251d5e67983f70ead1f9652c84cb14791f8e85a89128fbb0c3c0a847d58d8634123e8cb9f0e9a2e6a3e5c19118c11f1e4438c0110dd1f064ba8fd915211ef66e78b17093623fa3d3c7a7092e127445c47af8f7a1ebc51d47bd892e124451b415b8952056a3ddc9b3092e26b23dcc497091a27b2269c31f054a134a3daca3d091a29223d9cb35091a2d6a3d8c26d1f1d1ebe2468a468f5724cc4e1892b1fb226ba3b7c76f147919965a786648f1b17343c647a7917e126c51d47a3959e126c46f47a1a0aa278a348ca5b092e28fa23cc4790d211e7e3ca81dd03aa1e423cdca5d09962902241c5c309051e561928bc305be047c1614791864a002416182da8f1b173c2e88a4a8f1724cc49a877d13951e265cf8a6513361df455b4787820641123c2c5cb0c091e0e266841f0a311e060ae808319d91dfe1978ee08efb08a441a44f39e061d943448f6f0812326419d818509e504d67a28b25026a32623bdcb3509962e223b7c4c914a91d7686689848a9f08a48c48d4b0a9d1d4e3058f128e9b15dc7b7474b860a1c8615281228e3b4644596849d11e1184e3098b3a8e2713348b844a78012319a1cac4a707291c3e47a8eee86df0dbc56b848d15951c2e0c6870e8deb2c442648b468dbb3d4c3b286890eb61b2c647912f067516362c688f916211b1e56684c915c91b063608b13092a23b2360c49b091a23ea353c4c7163d1a46484849711d519c650184cb13c519b657884cb159d13a622584e88cd307142af4665a1d62c9a318c08f018d18a626484cb154114fe29f8a008c4f132c4f3461389922dea2f3cb8f09962cea2eec9e70996281a2eccad309962bd22cdc4a31a59163624a848d11d5162e3a98c6e8a7f132c4f042ad855a3e4a269c30f09a5149e0e4846e8903137c240450d823a0556186815489fb0c9c5e541138936044a278c2291e3d139e114889a89bb182c8a144d38c160d62174c2b70b963dbc7818c990eb61d643b286f5030a1b2c361868908123bfc174833b01b21b0205fc56f017d12163b8888088f70f7428c43e99206047418683e8889f00cc7f1443d845243221e0c19b1931005e00b83c0885f0acc862442b99163eca214c1cd184101462ee8050884f43744994109864e04221f4c21702a102261558088800300046e6438f8002113a1c2c0011b890d3e00084e6869300041a4434780022fca1a0c00118ed0cd60008f7284fb000413e432d8002184a082c00102090bbe00084f08113000404442a980020aa2173c0011afd0b8e0008e108587000416142cb800210aa156c00121c50a46000866484eb0004643427180021ee2118c001109108ae000822a818f0004063420d800210ba016c0010059081e2c6859483df107c78041ed839233fa0f3c33b039f088c1468262836711543a3415383923da2093c2a50c5904860e48902821b0c4c32e8efb0a72088c290855c821315a404b8264817f18ac7bd8596817b13348a2405da24e0384156405b8e8a42ca010c5c5003f00041a740198002075487185311cad003618782188013000408f8b4c80030084108805d0032000405e801f00120484185805b001a017e1d7813c8013017c05f805d00020c84010800902fa0fa41a5405f821201741bb800100420a9405e8e0500bd0426000832100420c2c0a940bf8b8e008400082a5017a02fc1a38e050f421dfc3c890530f0102fe0108001054a01742e38377017a016c61e8c810212017e3d0877f0f2231243c0405d8042086c010805d00be084402d8e3f1b0e04e473d405f821a0084108800c80bb04340e4805d00b6003441f805f193a04b47a8405f80b6353401080bf090900360008f310b6e170c7c980bd00be1e843c387910f2a1e143c1812703661224241800c8367148c7b1875b086a1d1c22a8fa0821b06cc2448691021906ce00c80bd003e04840108001054a0a3402f805b077a203420f879f0efe1e443c087950b3607346998c5c82af182c28f410d817a04320a9c21105bd051e13a8a50825b0d744094125892a286205ec125017a13f2092c1250e9902f6000830f05dd008601083b5017904961878000817b02f40968020817b0004185812310c6314c431805b00020c2c02e82210392049c05e85e30eb610d42658124817b218c000830b093a125c05e8786824b) (q (ReplayFast.packedGroup 6 0x1a241c3c62d051a0cea1c1cb3f1f9e2ce202ac0eb00a90aee0758b070ba2178c3ac8f091f9e2c0213cc9671fb22a02075c2bb04f23c0c3ad873718023c8c2e880ea86cb3c8c3c542f1856e26fa15dcf230fa10ae678187590ba20ac422a427984f23c0c3ad86cb0e9a0abe4b88fd9151909e6083874d166109564368d40845b16dc24183930585073e7a2915716490496826812482972b344b0904d139d052644f8fd9119904960208c010a4a17441588f4503963f0c176836101e6187c30d869d089212cc25a910317f63ffc139822c820f174441f4011820e04940088a690f1a05244a3880114dd05260ec862d051a29bc2b889f2824b1e3400885e30eca1a243ac86c30eb605243f6812502961b2c5af897f16b2148c1a688451539052e008878d0bc61d6c3ac86c30fda10e40a589191226148c3a388d0829700443c685e30eb21b0c0a487ed024a1e342f187590d86285c3b286891046421c56041258bc604943ad414980221e342f187591e1205245af8fcf16c50526008878d0bc61d64784814912323f3c48f4149820e04a40a4814a836b10c428c414b83b218b410d8e64829312ac2b48097075e23a2092cb0115ba2bec29184390e8e29fa083c0111266041c41689330ba2178c3ad8f5710822ccc8688912820f004449981071482230c087881a820f004402ac5e90eb63d5c42e4017935a28f4829893a8023073c0da812502921e342f187610c56004400b80548023293c52580111279015653289430022298200bc78d0bc613243b0862b0cbe1d6c39b875921be149438b8c0106f20dec22a81ad08be015400b90fb14d5005e1c380110fe2289411482bd002e154202ac5e30eca1a243b0865f112225244a289391e760e1c08382bd10a601520a4c14b0f1a178c3ad8737024a076408481e5044629948478a6080ab1d9434487630cd63cec02a8148839f06d40928a3f0f1a178c3b0862b148600440e7893a829704942f4875b029622ec4d78a37021e371c7af8a1e8297173c092814b114e23042f4875b0e6e079482988908297052c21c85cf036a049412a827914ca43ec4a1427984f2249487d89ba84f3044c829893884ab17a43ad873704b2025c26581e5136a296408789f71c75079686f852510661c5a0a5c5cf024a26b451e85e90eb61cdc86f85250e2e414c0e48377105224ea092c12502963c8c47f414b836a3c0c3b0862b024a052c0f28f030ec218ac12a8b5b16ae073c43442559e061d84315875b0e6e1b2c3ac85d121be149438b81c906ee20a44358455056e2a6c008895083cb2c5c589801119460d940f2896a82970494781875b1eae17440a590d113de1cdc36590df0a4a1c5c0e4837710521eaa0a5c1251e061d6c39b8f5713b63c4458881c90ba2149438b905306ee20a44b54125836a3c0c3b0862b0296049412a84391e061d6c2e88279122214943a388ce84f33c0c3ad85d10a561d1c466852b1e061d84315875b0e6e174486f871706ee20c446980111125095647688f10022328c1b2889703cb088c1468278824b07940da8f030eb21b0c092880b10c610e4781875b0ba2149438b837b0cce117c15d82b910f104962e881b51e061d8432f875b0e6e15ec09287c70fa217440948f030eb21c4421c84710afe10143b1866b0e2e0dec22f857883cb06d40a58f030ec218ac3ac86c3142e0abc0f28254855f0c8c4a78a9100222a3212acf030eb21b0c50b8a8d0ba204a478187590e2211c423984050ec619ac3b0865f0af604947e0883d166a0abc86f87170392010416e81030af1079678187590d86168c682414b836a052c21c81e504aa3c0c3b0862b05e2161420f838285e322c4178891087073c0c3b0862b0eb61cdc29580111a723f0c1df816b111d095648d9091116907960a581b51e061d6c7ab90d10eb21b0c50b89cb024a27220a5c1b51e061d8432f85d1029623b447888ab0a5615b41588fc30a8611ac67c414b9e061d643618255024a1f544f1412582523c0c3ac86c3142e1d8c33587610c56197c2e8852b0af60e1c0088ca30ada0d942c28545052e015c0f28657045a065434d8125029621ec0188d3a84ab04a459289e6836b09545158a290872422c2f187610c56197c517852b070e3f045198ca30ada0d942c2826b036a151406e81e90d2a193c265842084ab422c2f187610c56197c3ad8737070613dc12a8adb15be14ac2b68d3906ca16142a183f71c3e03747904255a116178c3ad8255159e2be421c85250e8e29f212ac5e30eb614ac43e844504aa2b3421c874714f509562f187590d86285c12a44458bc61d6c56984390e8e2a0213cc1d904f10e0e84585e30ec2197c3ad87370cda14ac1c1882115b2207456f90df0e2e0954651856d1a7201040d587470a8611145fc43838a5612ac84585e30ec218ac32f875b086a21f46c2821f0bb215b42c28543083e0e0c43f83bc90fb14ac46b88e311ba10e443e487f86ee3504577483f907e178a424c849133121f63a382548af304a40928149032a066471c43878a5615e41c385428af714ac2bd8e5e90f3178c3b1866b0eb21c44094812508e605240cc835d10a521d65249053127921be4198d4090db0ddc414486b93023f6454f486992fa00445ad41cf9946073c1b2486392222d5c50b8ab290bb1f6449948558bda1c323bbc0db0eed04de2f581368667) (ReplayFast.packedGroup 6 0x15742af8081003d09267568df304923ae2157c8f30996243a13cc1a90d1a46aa132cb4b16a61354473422f818a3f5a112c19113d609320f6cb9309962cfa0f2c5df094a12020dac6510bc90556295857720c211942a1414992a613244a74121886a1cdc6a090b72205047655184c91515041e2e5856f0a9903ce5fd90c906be100c78e4029a0961c4c83040258c5a098c7d9816b036e0cd48888028802f0e0c24e849b1595004600b802501e6004408e8a41020e2934246846a823b005c01289330d1620b43ad8c631eae040c0fc8a2281e7009400b879a80ab15bc2209082802f004402a801701e6041e252850c81e700940798a490f6a173c2f1875914ca3c2444040f3820e005e02a8025002e26d4079868b0eb61b2c3b78d81105e2882079c017004a26d45168a490b9e17943ad8f570f6a03cc4a186dd144103ce3c38c62802f0044012805501e6047400b84c9024226c4829893e8243129415740f380aa0094008811d01e61d6c21a8d4106ee12a40378431077a45a4203411d8b9612d2083c0110f1a14940908f0e81d70acc7cf405580aa009407587e5221e14940088903214a4122075c011004a01543f2852502420d3202ac025020e03ac3f287bb002e01547ce40eb820e00940754107804a041c3f287bb0f5e0c9c7ce81c90575041e2f4875b0e6e10d43f2852510de0d32079c5e50b9e21d4846402581e617442f2875b0d960094008811d064a05dc0ae8fff156a17442f2875b0d9603cc008811d064a05dc0ae8fff086a00944818867157503e64c984cb12e503ce08380f3004a00444998133056a17442f287650d121d6c36588490ba217943ad86cb0eb21b0c1588f5b056a00f4176905303961edc4ad8fff1dfe452c83482eb1e5e09ac11784ef0d36148c07c9152820f009457d8149004a00442e8810715a204741928a7f02fa05dc0ae84c915d211cc56e848d0bc6466c3ad4149804a204a083c02501e62594829893281e700942e880110e6208946314025820e0044012811d02aa17442f287591e12079485a85d10bca1d6c36587c109962abc7ec8994804b03cc0f28107002204cc01284a50ba217943ac8f09109606d2012c5d10bca1d6c36580250291079600887310ba217943ad8f570fb212d43ac8f09216a28320a5c07f00f60992012c4cb004a2aac7ec898e804b174401281e4829317442f2875b0d9613e40a440f381e6041c008811d0296055625281548297004407985d10bca1d6c21a81ed15dd03ce0a58107002203cc25285d10bca11c42e885e50eb61b2c13c40f3802204cc17885d101e617943ac845515dd052e04b832702f205740be81030ba217943ad86cb05e23d6c4d540f3939e0ac42e885e50eb21b0c176875b1eae273c5668acb1eb63c44079814a88f7149441a903c88eb2b8c5644473894a2f3c26f847a88e31d6478487610c5615bc85784418f0616520a4c47512dd041e00881070292122428643c19e1e072481e83770bca11c43ad4149820e004408e8c63029211021b2d06521822d9a092c929099624ba083c011020e04941b289ef091a27821b2c5d1207a11642e885e50eb23c2485a89e686c31ee44ed849113bd04962e885e50eb63d5c09983611e8a199408183c0820f049440b8125020e0d92092c0110ba217943ad8f57026604943ec84419e461e220f2c1250ba217943ad87370eb2079415c82b70efa115449442b99382132c4e341258ba2437c38b80410bca1d6c39b8c010a4a1d6436186cb1eae0ac47a281cb1f860ae417681250882110c39744718e6e20a21e0c4a91a6d052e2e885e30eb61cdc7ab81e50996052a0a4c5d10bc61d6c21a81ec802300440a483c10cb2230a1e0c1490782004447784970ba223842f287650d121d6478487990f3a40cc7a78409067644fc06c826f030a1cd21e0c011093a126c0a4848916561db426681b4844b24cc0818824829300440a4822511721e9c2478489099222f4157c4df03690896008849b02921a2c3ad8737086a172c51e8525207a33fc0e4886d078105260088225055e17442f2875b0d9610d423884591a820522238c225055e17442f2875b0d96225c7ec88c8855f00442e88225093617943ac8f090eb61b2c8198577055d0e0e46b849711b50d862e885e50eb63d5c7a282b50eb21b0c15882ed01e5089611285d10bca1d6478483610fc508962e88225002211cc24d85e50eb23c244408a9086c3174425a422587061744345875b0e6e11c446e40f3807a17943ad87370a4a300481e81cb0cce03cc1b082250e7515e64558497115d12d62f2875b0e6e11c2239c5d10bca1d6436182b705d604ec89f44718a4a40f44198f0e85e30ac417843838022126c84f8ad285cf3ecc173816a802300441c1846b8bd21d647848a691f9e29ba215c42b0c5911261bb810318490e0e0088f530eb23c24791838287831fec5214383a08e29aa15dc7ef012e15a477e82a709d21c62075c5e90eb610d43f2801719fe0156265883680230aec07585d10bc61d9434487591e12004402a83c1070611248438fcf133d112627b85d10bc61d643618f090eb61b2c2318ba515820adc7ff8f4f1ede0bac2c080f509921c6a1e0c5d10bc61d94344846b0892247c1e08b9288d723bc4b98b3f214e2caa224c4cb0fce0cea222ca8f09962ab202ac05503b20aec2e885e30eca))) (q (q (ReplayFast.packedGroup 6 0x174c7e787710eea1de421a86cb0c561a240dd82130a6a065453341bb886a2bfc29181bb1f41084e21a8195157106ce59e84cb09922e445be819987a610c40b5419588560ddc7d041498b9604740ec824b029206542b8846f13e50656021824b061a04740ec85cb0bca1db47868765099a15ac3448387103e0ab20a4c30d008605240d985e50eb61d9436586890ace0c8c0ec8243061a3c342c08583042614d419d833d0fe21fd44628199032a1ac2109cf0d0b061db4121830d1522234c51288151022126c27941b394662a045698afd0bca3c3415b85230eb215ac3b68623099a10ec40f8aea8293246c59d8abd14d60ba4581411d8496010c186811d0292174c0c98923174629cc5a18ac500d6148c26582b7172e311c5b28d0508721b420c9c5d31f9e15c43b887750c5610d42cb81930a463e840dd829512be25dc0d9894a83772b5451a81b31505064e4ce90b315fd05265828ba914da268c59e8abf052a132c26482131ef22e445be8223099a10c48888f39103e07ec5da8381037504761258043061a0d1c2e5811d0b961794192832f0b8e1db478684cd0ad605242b2824d0b12183469184310c26415c42381c906ee093c1f58f6701260f3411282dd023200240b682bb046e064c06341498eca1a243ac8f091f9e0ab40a4833b052a25120a4c33b052a22840a4897105d3126c17442ad8f460ab42648ae6823b17943b286890eb21b0c3ad86cb023a1dbc36390c10eda3c3415b83151ffe1b6419d840905d609cc07a84b101b21b4c094871a868f1db4786831d899a15ac40f430b812e0dfc71d41dd802207745d1899d14ce2bfc7bb903285db2654265897483bb07745d1424b864a092a16cc53305b10b7e015802c85b72ae4114899c85b3007c0dd807f057508b61c984a304590a162648b548497010c1428011065e092a142c28505b2348c3cf42d985860a1216ad12504410b0e1bf856507a227ea156cad315aa409c5674285855a0a142c48043065e3b8c09ec2c10996374480d813c8583406480f42ad9efe1e7a0fbc79f0a6200ae01581f6850b010c2e3860d049a161a059c0b10166163a0ddc587003e155c2a980b7037508b6218822c84cb159442d82ed0ab50976491891d1fce245a125c5870495093e218856507e509362f5870c849735447714225858600ac112422d86fe0972112c5c103ee0b0a0eec56f174104f62b88b8c80871f7402140cf84720bc2021c30b008615f4021831d0616171c79891810b7a182c38a81230ea631840c6819121ee05e2021c30b063a033c16d804303b2343c0ee82c30b82075411682250c4a07dc24984ab042e203409e82d5099623ca116c31d0616033c16d80430156343c0ee82c3045a0e4c112822f04960ebc203424b8b6e170c0c88486844b0c2c8508042824313ac14240cf8242093c24984ab0232010c0ec81d5058218941128587055a072419c807b010202e41268d2f0422033c42b824b04ca3f9c42642ad8086048408c824f09560b041958329055a0dfc165825d22d20e4431883ec85ab172c2f187591e1204f426b8382844b07640ea86250652077411281d903aa1894194846a85830c2c850425d842e0ef2127c0430242177c16a830b21ad08962b281bb8a620aec0dd858e83ef0f4442d413d921e2434813890a824307dc0218d0f03aa002409082d503ba0c2c2e3813d0bda0e3c10c82250bc20dc425f413d861607dc021825d092604f412740cf9dba3bdc6fe8ef9019e3b4a09ec2170279097625581f783ee010c68781d500120e4c090825d1f7e0e4c1e782de84bb17b40ee8d0f03aa0d1c00482d5063a0c2c2e383cf19de12fc0b6847706b20dac2fb83f083ef417c16c804303b2343c0ea800907263efc0e482c104ba07da16cc2d920bd0da62658b90868b2ddc2648b3685b3122402181d91a1e075400482c11ea61d6c21a82d90b6612240fbc39303ee0b7e1bf844c83ef3d4c3ad8737077e07da16cc04303aa0774687834700120e4c09082d505b208bc7fe848685b30c7418585c706a217bc22085c48583010c0ee8d0f03aa046400f812103b20c2c10c822f0c4a1ccc64142af98821302142cae11ddd097623c905712010486108804280d732f45a1404386160b642db806b1a1e09742e3831d05be16f42e082c10242010c2e1820b07720ecc1d58375092612ac10c83c90e6606fa035c30b05b2343c090806b077608b212ec21d024107de1b287f717f641ca090c30b05b23e4c160812104420a1410c412186160b642e1831d05be0484255849303ee45a41ce83a3027a0fb4157816d098a23d47e2424f89d61c3a0fbc30b05b204847c98d0f05821e542e3849309560a8c15281f70b82170c127858704ba0dd41d681be84bb16f41b483bd07b60d14770424f84721704235412186160a8c18e82df05b2343c1528795023e0aac14685b70b82170c12e8393045a12241d7837507a20f2406384e9090e06440c7835302f217dc04181211ea6093c3ad41219aa241c463285970e8a0484656425d8b6e0ed41d18482848309741338567048111ae2b282f088831fa41b241df89c608348a241d78f2a075c0ef8790880f17042db85c3089a4674243424f8d261fdc127875c8807295c2648a4487af29142658a5e855f04f4157438391fe3c8c47e420184020f5a178c0690ab90bb614182388577) (ReplayFast.packedGroup 6 0xb5400e804f062205340e4830c829b025c12181a31a163acc6fc8da70072315200ec2c1009e0074196404f829a013c19382d50022089410f860d05d1087e2f287ef0fd64252027c14d00de0b542e582c10d161d6c7ab821f00220f4c677816919e232bc14b81930392013c00f421f86c21ebc826897a829b04cc16a80110bd618341a68243012e3c5c10f847f180e1a8c0a68bcc843f347c607821f0d462f921a6c2c1065b0b541808010809f046c027414d829a318a186d0571f3a19c20ebc565227a2f6c1e881d685ab00640064291812e182c2f98978850b025c2b28f6906421b7a132c32102fa33b408b8e12832715940c9422f8eb21b0c3ad822f116226dc4f88a17139108be3658f5702860c8c4ac402781f641ba006c00d012e33b40138bf5054a098a013c00d012e15a401341a3875e0ed47d9402786420a947b48219061e1b7a006c00d066e0c3484f80270bb9018e01980628293046c86a411d87a615940478284815f011c36f406b84420ecc1dc83ea804f414c176401d90a2414c2bc849b093a277a006c3370aca0034117801d0b7e16ac2d9884f0e660dcc2af401d845e0b542b2811c801b007401380af011e0aac006832c804f00742fa8d0f0aca17ac19b832100d6009c2df85b30a66099418782190292317c2af81a302ee431c08b80b484cb0cdc16085bf07a630cc88e8169065a024c00f402780d60cdc1908027061e086416a8c5f047d009e16a83d3047e07ec1328001004e063c85e406b803a0cdc035830f04320d341878d0f066e0b542b283d3047e07ec1b884c3052209f469e83eb02da0ec2035c337069a01ac1b882d586d60ae416a87ee86e30f4c0b384c2869b16fc61182c186d60b02035c01d065a0cdc190834d00d605dc85e80272306099419b837080d70dd403582d50f4d0dd60ae85650bd21d6c3658375079a0fac42d837704460e0c8298c09108e25621c1c8470ce10dd62b28d2906e70f4c1b8c2c107a60dae829875c85834174160434d8aca0f7442d82650ab608dc208858e865b1dac67680fb20de34fc7a3401d86420072140c9550996253a015c09719da063c2b48d0f065a12f413184dd050200aa1a3c0970ad20c8426986df1ed10cde2188289a01e45120d9c191066e0a041448c8280d701ac0d9432586420c3c1ac432383f227943e7430d9266414c07c412983a604a2180cf6f063a3f1217bc2b308a90ba642a82df8b5a0b6e2d582da85bb2704829894e85b708fc611856b223d0b56345875b0d963c3477f856b0446320a160c9e70ebe278a0dcc01903710afe06d8c7e855b0d7c267411983022dc2021ca91148604640214207840e440a0ccc40903310a5e29e8c5d0f421a2c3ad905316da11744b8424b860a054211cc3ad075e145a0eacf5b104a0acc51241c3a1fa279a0a4c1c3109e449410c40218bd60082098c453047104a611a8bbe823f0f147f08e2282332c5c0948a4280d7127484d40438ba20adc67b402b841a0fba00cc06b060205241928019008601ac24c830118ce460408f8119039207540158d5102622b144d48ba31756418c2784131826225a457f8b0515062c2462e8229189a226a098cd510262092c7f38ba720c63c7a125cd510262092c4638fe704522e9a125c95f049634cc859413195722e744ce8ba1052a04c2142c43307dd05260a48bae84972afc62e8ab8845b13fc4cb42138c320b520fbc2db1741006600c849900d505260ff8148805700ac05a4149857e3fca05ac01f05bd00ae05a91350ac500660358043042600641f4802b057e2f0c0a484790f2608b20a4c5c7008601ac15f801902920fa4109802b178607540e481f70496415c309424b808601ac00c83e9057e084c5e181c900563f9c3cb8901045b08b43cf41f79a8e0dcc5ef8bcf099a1c7400b889d0e9224020a4c21303ed00ae46c89830f7a052436040298776088200cc04300d60afc1098bc3039200640fb82971ea600ac1428f6e803301ac63382bf04262f0c0ea811f055a00647a9875b0eb21cdc784802917323c8c5cd40299f9e21c45cf838f005100ae3ac8f090ec218ac566824b1669006603582bf04262f0c0ea8c67023e046400c85b50b6644ec0154019857e010c2e38019016a0bda156c04303920b0415685e321be1d6c3b284350d1231745d2899f210e2c02160c1d50392172c2f1875b086a14e42908563005700ac2534297852e0ab62ce834c852f178c86f875b086a31745bc84c91671093e20e8d2884970b048598fcf12e107de1928f7f03ed06567ff81951dfd08962e685d10d21084e180806a8403132c55541dd955e132c54841d994f2132c53a400f8d4e003a0ddcb2321b106ce465849b1511066607a871a832b088c0ae8c9083273bf408ec3d31a5101ae021806b0022354408e8bab175229cc562852b20d6174c66787710d961d1c7ff843709661aac5c1411d808601ac008824b1aa20cbc2c3811d03b23ad412182c90326086c104821f1dae3b346d7829700660804033419380860b245848b0515fe174c78f821b043e3b5c2068dae823b00446a881dd023a064c0ca89a3174e08a45368ba70bae3c7a0cacabf12be05262b88fcf1e6e42ca08ecb0515fe28d44b48a830ae23f3c7f382b70ee21dd4365862b20f60c52035c043023a07640a481b30ace0c8c2f586550c1a06540cc806a832b)) (q (ReplayFast.packedGroup 6 0x93c029818717d609cc0e28a951bd108f61878e96843f0674080813319e618f43278633078e05fc03182ab00f6022413883f50832087c7548e6f1c6a10840c38722843f0a94187813319e618f432786330d1e3e9c1518e951d3a0d8c8b983c30a8e15b42a48423047a3a320cec13319e618e4325830f0672067404e81811c4204cc67986390c960ce404e81010c6a3fb4187806102a205fc155807d02da02241388419152a37846ee8941040a3762080c13319e618e432586351fda0c3c030815102fe0aac15183390e2a0bbc20c841d043e374c0b68101013a2a546ed425d952a3752080c061040a0402127ca951be1087e0998339061e087a0bfc30f02660ce40bf8191043f087c06980d71d31087e67986390c9606747484063861e04cc19c8081082a02240bf8191043e084475780631d21087e10e821e801b29cc0068a64843f0ce41878081082a02240bf8191031e1c5467683dd026636b46b58d77043e3e0c6be421f8cf63ec433e8fbb01ea111c0b1846303a712b427541318032275c194832b0262343c00081d3043d04c64eb832909a604c4040824f0aca19a2127c0b90b1d04c626989d706560ca4305830504ba093c098866904fa3fbc28e427d8cd2104405980c6849f275c195808904ba134c194860b0aca093c334425d93ae0cac3058329041a147c28e84a5082a12ea127c27d083a1472117c229038307040fc422596363a4a02dc14300b5086602c807907fe3f52105c26d1fb507867ce8426837f0b5400841b7836e00640f0416185220d1a07fc40301fe29ca090c5a11632325207fca27003226f407f84cd02420f5a07fc0ff003226f4159911b0c12088c3b886cb0f9e0574648816109fa252a0b0ca7107ae29142b782430992295c00c89bd0242252c0b08771144e1b2c0754161899a137c87886028243289c07f81610ee204843028a71188e43c20b0c2b30d961cdc3e7831502ba088c2618c91077e29c48818a668243289c302860921e213346d140ff8ae229b207ec3f70d91004e6538fa708da10140098fe880072254454905311b9000618280030c1603f41798721024604a45028329041a00048a284cd04e208743b6822f00d903f60018305040a048a036c23704b9000e18282e10006124c255806d020645ac16380ff01f6399473b820b05e60be419585c9055e13ac0908eef01fa3d7c1d5913902c101b6001821d060a12ac2498e1d0006093c6da821909260c14255832b044a01b419480c70672085c1dc83ab0dd606fc205847c844b13ac1128eee849f082c0014237a32a2292117cd511a99000e182833905c2124c2558da71cca000c74d422591ea03f408788f6843f0c14091421387aa12fa0f8c3271b3d000e4dc800322ed024618f8f3d04323ea4194809083bf10dc060843e83ab182c09181290546074e0ef8088838f3d4c3ad87370d963dac2b784cd0a9d06e61bb8d3e83472e545a041499a5613442a540918122031a057c0af2165051e35e86b70626184412987810f9d04c62fb85ff06b103ce16280f2800315943058123025216e41518089041a0f34000914481270e040498d3e82530c841958352821b025c0b58519097a05e2080cd7d1bd63a0474f81471d4103ce0e981c68183159461183d3029902d611480f2812b13a42258094815f15ac0864095872a031a035c095070238ea02ec56903a60cd40f8838480533d5c3658322804f025c1938c63004e05e200ec01d086200740148489201e1462021c235021100a602180290032007427b82d50022348c02e8311012e0c9c63181790dbe3a6c07d916b1d66369c2278e6480bb00a404b8327003a0b54008814918c605e407d801f08620c9c2b28fb302520b9a021c029012e0c9c00c801d05aa00442b285eb18c605e407d84a9062241bc7d98d3f1c26343428a402985aa00442b2801900520f4c00e84311e720e0402181a307de0ddc18885e90eb610d429b852103f6017430c806a808707840db872a80530b5400c81a3062200a416a877e80530074251843105aa00442b285eb0086178401485f90bfa14740a683cd09ea030417881310e0d00a600e84a30bc2010c16a8011034600642b285eb016a17d401488e902fa0e048b040298bc2006418885650bd6024c02e80af190611ac143802903c2114c0dc40afa17e006418880af0776084a05ac01d094610c416a801105860c4427b85650bd614743008b45016900062b283ef0ab6216c0478000816b346c63e8d131872036c1fc818308421c0c325819f02720eec5e640438a420074251878d05aa00446918019034610c42b285e90eb610d429b837711d20fac2aa8043016a0402021c1d508be010c478410185aa0cbc1888d35045d02d629985c10b7e024c0b88173020202d20d1c01d05aa004421890ed17a617e46918149034615941e984e11a5216fc00f8169186507560ea81c28347007487685e90eb610d42fc82d5002210c45e9806f09520b0c0d184e5043e3d1c0bc82d50022159400e843117a643b42fc81491a4612a4161806f0bd21d6c21a81a3043e00b427184e50eb23c24266808f018e08dc15d856b0c11087e08b8d36834715945a283bd06ee14dc290814d079a0f7c88c84f4829b093c2ad401d80320072027c3d10059007616a801d012e004402783d31a7e0eb40b5404f809e0074112821e809f) (ReplayFast.packedGroup 6 0x30e061800e81f3003c00b814b00421e140ca8771017e1b2c7ec40c38ad604f40b480c2804300840f540eb84520acc062402180422e2a062c56f062a2fc4342859d0ef2220205fd0d3170d008600b8c69004210bc0d14021801e04740078169004201fc05f80c3847e024c00f402182d207ec64885bf0b8216ac2d9807d0126008205fc00f002e090c63482b300fe0a0c30e834f002e07340e281df0ba6316a048cb8d09962ce2007c00f0032425482f801720b20d9200bc0190122417c00b80f906ca025c2b4909502a63e72048c105017e005c07c8cf1012216b42fa8305012e15a4190812901860a841548efd0796075415740c39f520d42048c0f919e2024406280c3079603aa048c01701f215a404b80bf0bda04dc0828090826f0c1c17f834b03e10246678856906422f2c04881670551041605f80170bda03e404b856906420f4c0b48d3f02d633c40bd8411037217d410140bf81f2005c1908137017e0f4c0b58cf102f610440dd85ad0bea16ac611911d036604120ddc3d302d60c84678817b0822025c69f81690bda15a40dccd290b8216cc2998557068204220bdc0971a7e05a41e985ed0ad208fc704855f0b7e17042d585b3046630cc0ea8341048104de00b905f05aa0d9205fc017017e0b540d18c6901f205ec00b82d5026e0f5a0bdc5250d9a1b3c34b8663107102fe05f87e4829708045454137864208ac7ff40bf81f22e2c00c8c630206221429f409582f6088c81f4017802e03e400c825315ed005e05f80f900320a0404b8137002e07247ce90570f4217a439381b8802f0a04265801d026e15a4193814b021218b414682770376176415380170bd240243ad841f086a3ecc0b5837707a635045684017802e02541b741bb821218b413b828d0ad20c9c0a584cb04c209744f382a70376122c38e80958bbe02520ddc28703b904de23a909503763e74293827c817f03e405f8ab115ee0c9c09b81ea817f03e40f0828108ea17b42b4801913a63e740e4862d051a1764193860d017e41fc78b8af30ad616ac11f41e181f2078410285ed050215a41938019043e183405f8f171e320b6c55641e184c603e20dcc53d03720782131c3270d161d6c3b286cb0d122f2c131833a85032bbc1408aab02fe00645004263851a05748958262850f2c6c693428195de132c545801902fe278213ec25d04c31424282873e84bb4024283833084a70c9c504813718d1093e0fc86b70c2208f615983270212088c18d822b82ba2f2a0f5c019141103e607c82ec824b0acc2e985770a56333c3b886cb0cce1f3c21b86aa81f3006409281eb0eba0a0415985d31f9e1dc436587cf0eaa05741118c9101f214ac88586aa82d305a42288c32843f0c9c2ec81dd043e132c09b8a06843f0c9c09b89e6840b18a43f941eb9322132c4b841958bae18143b886cb0329079e133821d043607aa0eac16b045612fa0e2c0ff157d05fe631810303f21adc7ab86110dae079c3aa40ff81fe0144582817f051a075488b822304c607120eac2c903aa44145ce41d58a4e05fe0288b050676162c36b86cb0eaa1f3c0ae8223039204244d1822902fd07164d18295175105fe5d38c91199104de04b81370dae3d5c36581f920621f3a09bc33b051a2f2c316815d1b8101460288abe81d70b2c0b5405180a203ac5be8019098e0d1c5c840eb81fe03ac028831f02fe29b42eb81c50d0a04dc4f28ffe838b1de4302831d0c0d04de075817f14da0adc02886830d0a0b4409b8efe81d72e745d38525167a03ac1df8ba9174e05fc53682b700a2175c44087710992132c3338b7d172210dc01584be81d72cf45ce8369174e05fc2648b7d038a03ac21c8b6109be128c7e541c5974e1ce46a8910281d7149453682b70d31014607f81d50c16268c1648b9d040a1af435b83130c2203ac0288565226616e40418251038a088c2b085a9190503ae4d18ba701d62afa102cb9d02fe4134536417f82fe182c0ea417f82fe07561028b9082ff05fc2508329060e0c841ac812911060834031914482ff03fc59e836903aa2afc0fc86bf0cde1a0c1598b3d19822df40bf8b6120c61b0421c85a508c20ddc5ce852518762e9a102c4cb1679080e1828c5883ab040c055918b167904de111831f03920a9413040ff80322852028c10300a204c407f40518c162cf409b8a15086243b46719145123a2d8436084cd087201420e2ca1509ba0a34190817d18c6020c4d18b9d220a094c35286bb18de2afa0cec5d50ade41e20bfcd0f060a0752080c0191265026e2e68827209d018e187806300de424a031c06301360c3c10e8d7a80c7026c1878101043a368468780628203026c1878c5f020208746d48541040a362a080c30f0202317c04d8133067245cc37686ef0c963e2c0ce817f1f0506766d28eed0406083c7628f2d1d6105fe0c1821d1ad505462a383c280c7018c1878321083202240c8835302b217dc1cd83ea8203026c031830f176d026e0bf8063054a040404d80d30196035c7548def00f6022420c841d1d4a3aac1b181510dd22f9c1e185470a9244a47464151871608147434101861e01840a8817f02660aac67986351fda04040ce81c500fa05b40448271049e106454a8ded128208146f341c5833a04040998cf30c6a3fb43198063054a0a8c10f8ce90ece08f413e81c504b909f654a8de2838b)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c76280db1d9200ec70b80591d820ecc75f80df1c290166003807b04e23b2c0c8800b1d861064063827504f63ae475d8593055a0e7c75f40139d920e9c760800b1d8600ec70b83af00b2004c2318e1f019a391a02cc3af1d7e002c761806109ee143c76280b30776362a009c3b51d7e002c76180611d8a0eec6c586b90c661a3c0e9825a8017002c6f98e7f0076385c01b80cb1d7e00fc0488061018202946c5400b80163b041d38090801739fc0058e73030201d400980d707ba3b140408061000e016413480c703223af202cc3f900b2036c28487348017004c06b83dd1d8a0fe473f80db07c202440408061000e330c662818f018e09a40b886010a2222642318e470306002a009c3dd1d8a39fc06d80610025035e1ee8ec51cfe036c030841500273b2400981850a06067a066cf2b17c5004e0658ebf0122018433e887b0d72362c00983a91d81004e33c80611d92004c72340cb87be032c6f9409181ae3b1476380cd1be60f7c75f803b0122385a06fc6e50e021dda06bc0cd07ba37ca066cec70076385c0308e7f006e0f6475f845d1b86391a065c3d9006f3b1401d8e1700c239fc72381830a1200da064c3b71d8d031601d8e1717c646a433040c187b20f740608ebf1be6190c3228fbb0c96032473983a50189032601d8e1700c203c46dc84c70231031601d8e17018a063c25e84ed08c62f8c72340c59d8200ec70b80611d92061405891091c8d030e01d8dcb1c2d030601d8e1707ba196c6f940bf800e01fc1388ec90076385c03084111cfe0d2406c81851ce612e40cf916d1c3102ce35c8c3701f9024672380ef1cfe060c0a0408f806a1642043c061073e362c06b8090807701840438ebf011e3b1401d8df31cfe05b47398181000213dc06d819f0cfa21ec35c8d8b0d02193c059851908420ff4765840b1d7902ce03080871d7e023c762803b1be639fc0b68e730302000427b80db033e19f443d86b91b161a0432783a9234e3b02047c0871d7e00ec6f98e7f02da39cc0c0800109ee01840478d8b006a1bf2047c03b1be605b4739817300020edc7638e4701ea13dc6618cc507ba0f9c76185131d9212e423384010e35021e01d8df307ca00ec6f98e7f02da39cc0c0800109ee018476280db033e19f443d83b31eea362a00fc3df003e108201dc0b31b1639fc01d808f1d8900ee05f8e7302de39fc0598d8b00763afc0008cc3198a021c76383e30a29021e01780cb198633141f180870a261914764864b06b502fe73f80b31b1600bc065800109ee01843b48db8816700ec1d98ebe807700ec0668e7e80770004723803b09ee018473f87691861029642c80cb05f502461ef87571d85023e06d80611209022e320863480c339fc72380611b1604ec1dd8ec680c3018464e4007800e023c6f940218ece3b2a003c0071cfd007e1fb8ec2800f001c6c5802f01163b1c2c886351fda007a003c0df1be6008476280071d7e022c7638e7f0a16032406886450c92192c3278421014a1d4409d8e46800f001c1cf8ec0800f008476283f91cfe022c76387770e021bfc7e88fed0122001c1c484691c8d024606f801f1be5022e04580bf1be603040108ec501ca3aec0598ecb230a1bfc7f68090818302fc6f98d8b019236ec01782fa817f037c6c58e7f193a3dd40108ec5074e3b041fc80c90c7a193c211808b01c23aec0108ec50b263b2c059c7671d79022e0458ec900423b142818e7e81173b240628ec1016637cc73f807300b2008476283fb019202fc06180211d8a0fec0718d8b01ca3aec1358eb901821c0437f8fd11fda022c7618e1f016311b4723408b819202c42ac829f1d5a3014121808a81c7008476283fb01920d9c030887b01c5030e7658e7f00b2008476280c301f20e5c380858301cd03e60108ec507f603242b9836701cf3f441c68e46818739fc03980211d8a0fec06480bf81d212da059c0c51d82016476480211d8a038475d8e7f017e3b0c03c80b31d9609bc2c982be817f030c31e864f00423b141fd80be8187037c6c580211d8a0f7c06140c59d92008476283fb01821c0437f887b1fda0312071cc9d10b103160108ec5018a37cc0688ebf1b760e7c6c540c581be362c0108ec5073a030e3268ebe8183008476280bf81921082048c29f042e3ab2010c0e301ce37cc6c5802101ce3272010c8590c6a3fb40738d8b01c637cc017801f8192021a00bc525012e1b8420f8148801f0f4c2b281950ad6207c2af84cd04463d3c5a88efe80030064007801703ba17742f38125000207b200bc00f002e00060b485650002183400f809305b1007e1e98565047e03040a68d290b5a130c2088ac70499005e0488017000219b200bc001002e003c04881d9003200841148ca3003d02460078017052a006419d86d70db61b5439b862b1e1202fc0488933045222042cf80c4817f11142b790771102166430483bf0baa133427d8bdf152d024619d86d70d96005c2c58755039a08a405f40218002204a00fcc6901fe04945044001801e33c400b802101860064000801f0572414c0a5401f8042003c00b801f0ce20244829877b170a071a00fc0170b9a17943ad87371a12005c05f90591265000607c8019001e33c42b283d302d2024c00f8193047e03040a68d2900023c5426184111a7a01bc0b6824a820b08a406240f980420b543f28d0f01f2) (ReplayFast.packedGroup 6 0x241c78a85b907a618dc694401f8206007a038c0a100e2248c452801900b20a5411b858a80e300640bf80588077025c36f402b8056310c01d807301560724038801900e901c603883d30d963d5c21a82c9059a02ec2d0853b17b501ce055807100f201cc1e98097177618b203ac6cb00ea01dc18c87c2807702fc349803b005601cc03b80b104a2303404740b1816a1b2c0604071805601c434580c30eb501c605c802b0d161d6c3658070807700ec05b40ab80321b2c80580b1202a02aa058c6cb0ffe405480540ab8992200a01dc0b1007602aa061c0190d960312060d0150f5102ae0608019015503063ad86cb202a00ac16a8806815700ac16a87d2807700ac3ad87370162030460080ab0002414c00c803a81571d6c05886cb01561d6c21a80c101861cdc60086cb018a032436590150ffe000436590150992200c063802a81931d6c36587370182300421a80c3018a00ac3e484c90f9a0004063c2df1a8903164999015101d030e7c981c918ba202a055c07500e601dc3d490150f4a2cbc17f8f93015606dc6fa816d1ce903063ad80bf8d96006405dd0170fa502e6015807900ee30a434540b1816e1d6c36580b0816f1a2c01540b1803202c205ac0190f4902c63e290150ff901c603a807706322052015c02b0d42184403a807706322062015c0710f7e00ac415807300ee30344464071864e00ac038807900e6206405886cf0cc602d442f809710ee300444483d302f637ec3858332805702dc00080b9111235142d688430992217c0158c22817300643ef887718021cf43429015103102de3df80b7111200643ef887700e601dc33f40b78f7e0004039807710ee006409887df067e1fe205ac4c9108502c680a80190fbd020602c81f9014101fe03f8081016e02e4402404f8102013a047c0190085015600c8090807f01542c680b101761a2c3ad8737086a172c01f84ad207a33fc23d808f008225ac05a8a848177443402ac03f0002122402a85cf0bca1d64784843117a613347b04055962a2c5c345876100aa1d6201fc03f091a00042448b590d161d843ac87b300ab18ac7848054807f1224000848d0862055c00884590162443c886815f0606172c2fc803f189204344bf40b1816202ec37a848d163902ee058858d000210c45e984cd0d1602ec3ac8f0921061eca05dc4c9166502c600081bf01624434181893320a602ec26489730ad2025c2188bd717a502ee5a4848d164102c68878525016202ec2e783c08177005c58b40b18162006405d40b1837e12542e785e50eb61d6421a8f09017e02c4829830313ba067404840bf92ea06744b640bb93b6414c4b5408f8d161d6478487610c56197c3ad8737086a173c24684ad207a33fc0478041167615bc10340b399fe24ca058ccff0032073402c40a580320c42050c8cd0032235402c905311261a2c3b0862b1f3a072446980270855027e2e89010812b061c8bc40918086286a047c5d302a9022e01981110415021e215844918c502164528937021e25da03ecf690c19016602c88b680f715bc05d4059a12e0164456406585aa04c400040618952056202ccf0d0eda13342b5881f126615bc02140178ade15a400b404393ce1f5c3ed8a0d008627d424684390b9e3f343ad8759086a1cdc0e184ad00b224cc01f852519fe11ec1bd83790c4624d40d689cb045210f415e86f70aa101660e1804313ea279c2468300808728343138a0713ce0074021849b116a079487e40438c4e281c50981c3179e311c1df8bff126500fe81e8932807704c4499403781f644b2010cc47000100265ed83d103ae0b5c0218008803f0c9c04b80950211004e2e681b50a89002e06a8c6b0066191a003ce7f000e004c762850301b6002c76184010076385c030801f1d82008475f803f06be02cc2108d8b0e020ea4372837d1d8d008600f8ec1002600dc6f980071d8a140c043401f80163b0c1b1800700263b1428180db0802108438080591fa202b2009c007030a002c761803b1c2e018400f8ebf007e008400983b70742362c76080d300ca21ec10c40139d8e002c7618079003e3afc0038401030a00840098d8b0076385c22e835f00c20e940858ec080b302c400340218042001c1d18ec108ca0ed476340219c8e0284134800b1d86007c75f835f0076385c01f80070802061403c806101de2f8c3a7866117ce00846c580c51be601ec02c8eba80f7069c0058ec3041e3ab40d58eb904ae054411d4059800e002c761826b04de3af475c8ecb017e140406440219e5218e4061401f9c8e001c00f80c500f5007e23683991d81001e0038ebc8027014c0698cbb011d001e0098ec700163b0c01d8e1700423afc01f845d06be001c6c5808b011d001e01d8e1700263b1c0108ebf08ba3b240308007003e3b2c20582711be601f42dd80f11ce5007e01d80211d920644003801f081e09d402c8cdd046101660058ec31d72152475f8ebb042e3ab4635869f03fa027a010cec9003e01646c58191000e103c13a8eb9042e08747568ebb004206ac0058ec30076385c2a4835700f70f946f9405981a600ec70b80311d920644003801f081e09d475c80131d8e164431a8fed07ca37cc04287290492084475d401f80263b1c0058ec30076385c0308ec5006e036c2858df300b2362c01880b30b223afc31e864f003d016601b8df30026)) (q (ReplayFast.packedGroup 6 0x1ec47d78014801b171c030883b1a3631f4048800d00ae035c01d82b5118900362e3806f012100162e3809100c2039c0098343008a002c011826d00720ce4182830f053a003435782b110f630b45e38067000a00c401a91ab2076176c35b86c305d6400c6368c17190a009c02c4039808a039c00580130046171c04880390e3e0b84045804700d2015c037cb0b018a238c345810f1ff501a610a8c6c80af0b84136805301721aa43b685f5168600ec0a2819b172e147c2518b6508720a2a023c215196100e602280e70016004c01180470eda00e2023c4cd17a6000201cc061068609b40998cf30c761acc14d82430b8e00e2017c5c7012209b400280332196353a011c061068633546388047004600c401a802f007e306c6658bfd0266053c1ef8cf319b2334431e850b07ee22ca011c0670c6618ec31e8ca70d66193c1cb8cc719b6008c18480a319be09bc1fe842506da065c05a40238b8e024438f82e1185e060c09c8023025e00ec478812b091a173c07b8f5c808f31c403085fd0bea0ce41878355007e019c31d863d0d66193c1b6839719be1d9c66d403f806200bc0198c1b17fa01a464d4039974643d42e38091174600e401f8e0b01c618cc03a8faf0a5246aa01fc031006a3f1a01ccba30b8e02442918c5d00ea1cb453986830612127c1694015848600545d181c5008e148c0d380751a9d005615a81e90d163d640d84013979a00540098bb101ce17d40a780e4802b039c5f0801517da0ff401f401581ce2f840058bc100ae01141368039002a2fa43b38bd0807f2f340098bb1007201140058bc104da039c5f080dd0d6a108c12187010e0a016461686b3177a0a74105833905c21c7a00ac0b91771004e01c803f0912005424f8f6f179a00fc009800b074e0854037403f81ce00fc5948000807f00e40098bd501ce16ac2fd8be5077a11740468b4308c600fc8b4814c802b040c5dc801517b20e9c69b40158072039c5f0800b1782015c022826d01722fa406e8cb30e022f4400a876717d900e600980e70bf60fac0738be1007201142c98bed234a002c0308221082e01842d385af0e66010617e806c8073004c8d2804100c2002c1108bc1008a039c5f0859317da18845e281af17aa09b402b80dd00720e9c0a78bd917622ee45d983f906ba03bc05b403980c2002c8d28221061201140738be10b262fb43108bc5177a09142fe85fb04be17d45f284ff0a3e08b400e898e802746940058061073a029c0668bc117b215040738be107f20ebc5f28bbd06ee011413680dd0bfa17ec00983bf07be18841238267175a2f1401c80790d5a1bfc7ee84ff084101e60d48fdf0c7e03d4711401381ce2f841fc804500162f04136805701ba2f741b180ab015a3f44009807881572f942348bb2814f002c1ce8bd917822ef40d48045235609e434a8bad0de203a2022c0e700c2340c5e48343014e18e432586351fda18cc0058cbf0bea033c06a8cf501f203f4650803301ca01842e383af074e33ec67e80d106ba300c05580ed008903f6030821519e903e6030814f1a0e30d47178c7881cb147c00040d580c2039c5e4834301aa039c06dc5f502be000206ac0cf0076018460f8031014e18e432586350df218cc6538c3501de045406a80db17c631e206dc0611a0e118c25584f7186231e206ac48d0119033e0308c79027230d2053c061178e36ec0338cf31942300c0188133183e33d4034c09700b1004e5d981831771002e073800b0412346a005c20903fe018407380e50686004c30c8cf5194a339407c800b1a4a151c2c3401383c601840fa8cf5194a2f1c31e864f019e004c1228ce5000213dc2128d251a320fd42104013978e18f432786350c7e18cc7d3803300c233d4053803300c233d42d585fb0b2634940348d190c42106c68b8d13203a004c04d852d03a1033e6528bc70c7a193c319868f1f4e00cc0308cf503e607d42d585f50bf603542a382f1019e029c2c98d251a32188420d841d01b6345c6898d211cb6387c688846304722b82067c5ab0bf6090c06740a79f1e029c21140478bf6171c8b1804707e503e601985c70b2602441378f8f1c16073431e8b350c9e132c21240f598a20742074c3df22e62f72073c431000103961048bcc80df2f545ec8bbd025a2f02020c06f17aa01045de40e384da354c70540d39a421d9c68640b7830602da037c035006632aa030c0d300de086c030800081a7086c10e8211179a329401980e301a600ea071cbcd18fa0a342e58c3920d245da070c0bb0c65037e562856f1585036e2d6821281a7034c61c40d7827230e206ac5871aa23492069cbcd027231f2066cbc117b215045f640cb8466449c37d40c98ad2025c1e7837f07e102c67e780b0818f43cc062406380c60c92058d0331e9e102415886890d0618bc19d833d1e223cd406c8185016103165678ad30ae23c3456a40c3803e40aa060c2dd151500ae01584f2817f00ac39a40bb805603a205cc02b057d02de0158f8c816b00ac71c40b180563cca055c02b0c1d02a601580a880f300ac7ea40778056185a03ac1cd1a3901ce4fe80719316414c5ba406d8bea17f41aa871e80b31b8c16b8740807700ec03888e500e6248400c8059024e229403a8916807701c4472806d00320c7c01d406d803201b203ac42f014101ce03888e50aca23cc00084c90c16) (ReplayFast.packedGroup 6 0x102026c019009a012602082d50d161d6c00081430092014c00c81310049014e345875b0286023a024c68b0eb6050c02a804100320b5434587610c56165c2ca80dd0eb6050c0008737086a0ce40988933016610f48c3404180320124020868b20a61d940218689210d012600c804900861d7c4ea4049a0a6010602480c700920064493894d0d161d6c7ab81f90eb20314020845b0601012600c8049008601363af893080930004345875b1eae1b2c3ac8f090eca1a247ce804712ba1d7c4ac40478db240ac81687cf06463d8419d80d901e21b9c2fc84cd0cee146c34e86b3091231ac7918226808325344938965018a172c17b400f801e002404f86cd0ee644dc7ff400f85c20ce40078010807b17c40f34021868a0064507804115fe2ae40bf899d0032283c1598021174204145d1402180422d745c58ab90baa010457f8019141e0acc01e86070ee21b2c0238316807b006450782b30baa12b443984cd09b601247ab86cb059e0b3418a831701e200f40d5815d02c613042618673086e01dc333852f07a62e82024c4db09b2010457f84f70baa006450788730dae1dc419e833b0c0a036413780bf015204cc33a804d00922192026c4cd2222136c00c8a0f05661754256815d02c6386422181c1059e42f411186b70bfe0c9c3118c9503ed01065c58027133a0c8419c804d0c16299c00c8a0f056201045d18ba1020a2ae2026caff0e960132028c5bd0bd60bd4673404d95fe2e8c00c899d0c160c845078005174203ac55c4049821e2cda023cab91eae07e4081815d161e05d40418ba3133a1a4c6068223192207da002c0050499011600287528083001442a403f800a3c5a01cc1cd199900ce4cf875f134900ae7a987590d861d6c7ab85cb0072090c0158033147a04d4062402b9ea61d9434487590d863c24460878f11ba3d3c058909d067609b401540399ea61d9434487591e1200e4460878f11d6227c46e8f4f06763dbc64c818505260a3c20484cb017d00e62e58f530eca1a243ac86c30eb63d5c01980c5039e28f2019cf530eb63d5c08990d11441009e0b08000804b15bc4994009801200e40134009804e0024019868b0eb61cdc21a85cb004a2dfc23d8b74804b002401380330d161d84315875b1eae10d40128b731f3a072404340258066002434580270eb23c243b0862b2172419c841828d083e1334012401f98de07e40e4801e804f0024019803f0082009c84f8988804f0024013905315ca42b45b94041808200fe01f801913f900fe03880088067002400c803300e6006401989fd00121a2c3ad8aa71eae0acc166803583920032019c027001200fc0229053006a258c345875b0d9600cc0618a76806b002401f804520a6151c01a81cb008e1eb44a9868b0eca1a243ac8f090eb61b2c3e7902d0db23d8419d8f0d031209cc06c84091a01011e01f8009008a1a2c3b0862b0eb63d5c21a8033010d011602080398032009c4e8803900110106013801913a2002434587650d12421c496403f803227e40138ae50a8e0024551800b801640b2019c1c90aca00cc00480190d161d843b28689007e01047ce9087130d010631589f9015e24b201fc0190066002401a803984c6271201ac009222a3e745514033801200640138ae51f3a2742013c027154600644fc800900630c84017c0291885009e00482d5060a343c000860b024604a4044842d0511008e1528019050a025c1329004802b175c7a78d051ffe18140cc82ea80132e0c5bb8aa9002a1cdc0048b8109ce005c4c64009802a1b2c7ab84350012263400c814313fd00260048023039208f2004c861001227fc58d8cea801314f41bb800918c500563a28015004e005c5ed842b1f662e0420f85950ad638246318049009e03ec27e4027800a2aa43b88745131a00644ff81cd056643146378b810d7a17ac2b2865d002614e42ca90b30b3a2bb430184fb0ea62dba00acaa906ee00544c68429004500560098027002e2e0411a8745002a05ac1e8809706ee2aa42cb828d0c5a07240268c2105c627fa013c377004e07245548019184227fa013c377155204244c6807b17021dc43a28013206616548598a5715da0144098902109f62dba011c01913fd00561bb841f0e120712009c5710389003658d824e8017172c786902b222a41a42ba803d048a1bca002c001086200142fa83bb0a3d001607380db001a00140738013008a002c00a8031042a008c66a8c8d196204fc04582e1014a000419c84f70349008e03085f50b26008c6388c6d192e022c170806d0ece147400040238b2604fc786803a802b003410a800d000a0184073801306860114005801518e200fc64d8c1b00ce18cc31a83c71fda0a7c5fe816d18ae30bc04a84c7089d005613680150b2601841a185a70b5e008c65c804118da014c3b38c2b196a0384801402384da014c0308bc701161a1c31986390c760b8432586b3014a01b419c8299048a008c04e8c9717ee31d431087671912324c66b8c1702da062a011cc27189e02ec3b38c4a802b33546468cb10066022c17080a5067245dc622400d801a18cc073800b008a004c0028d1b0b263494003826d00a631f405d80d2801b039c00980611a360d0c679864d00be3442002c06101ce004c1a18053008a002c2e38091000a08840e48d1b000e31f413680b9001a04cc679802f0c66))) (q (q (ReplayFast.packedGroup 5 0x73456182b309ee182c0148c6f0c2a1b143b886b7028e18441468123064a0c1401d8a71002a12c47a7400b800626a42b789a6800f00940484003803e002c007800700222374001817f1199004600f85cb0022000c24d8f530ec218ac3ad825920820724089810f000e2adc84285a313ee10aa008c003003e001c193802f1515003e19b80008017000c000806b0826006a001c0010032002c001868b0eb63d5c0038acd0d961d94344801f0eb23c2400e80c08017001c0018a8b0062007a001c003003e001c011800b0056126c05088c1001e2372005c003004600442a3801f000e00b45108a65001628b2016c0010952007c8cf8884804700040018023061e182c2188ce30a3a20248ad40238e2a048c3e58a108007000400f80070d161d6c001832102620c14091828d00522ad485c8ab680070004011810300060c240ad4003800e007c0008023021e1a2c3b286890eb23c243ad86cb1eae0064466801d0005008e345875b1eae007c0fc8259059e0b4c2d085a300461324230800906ee00040038957156e1a2c3b0862b000e041c55a81311e7207bc53d4023803e1a2c3ad8f5703f20004003848d0046166c54c402389361a2c3ad8f570032020200fc0070032010c3af8a0a803b011c637401b88620c2c00d805d1f65006e00f8108800f001c6318007003a1a2c3ad8097064e006c2b48103022e046c74981c9021200f401f807d003f025c19381790ad210c45e9830b07de0b9c6db85591c11006e003801d0d161d6c112868b0eb61cdc003801d0d963d5c00f84350b9611ec19382c900361d8431581c9021200b411a80330992002404980228067001c14280331521008e0648022805b07240438ac0804708d40b4802c803b0064345875b086a007405981c90e6e24cc003852504a900760118055000e0074079868b0ec218ac3ad84350067001c2f5803f012e0c9c2b4807f0c1a00cc0e4862d08560a342cb856b02f616240be8179009600da019c097064e15a429c853d0a420ddc0658fb308560fc410681db009e05940bc402380320074345875b086a001c15280970c5a0724059853d06ee34fc011400586420012003c0490d161d6c7ab8435003200cc0038d4122de117c4ba400780920104019801901220b54182868b0eb61b2c4d28131132a25742b2800703c609fc4d0809b0ad6157c1e98fd30011001e170800680670124029804d0066256a026c68b0ec218ac83380570067013402480530066172c345875b0e6e1d64292856f21ce454c88184cd095e10dc1df84bf0011015e029804100921a2c3ad8737086a0ce44ad8cff1136194c85c4007800e047c3aa405380ca) (ReplayFast.packedGroup 4 0x7600e82ce805f0a9414680190096006c0188091005e10c43a18f09017a4082018c003007200a42b885970e8a3d5c0fc8022805f42c4048401b820644cc0b0860b003614741908177005e05742f585b101320f740d0818d200e0ca417280511fee06f2017c1032266182c00d851d07ce011200dc1030c16018c01d801902c20134190817702ba00140018025039a043c30a801a805b17ac012401380260242004c02109860022013c4c5001100861e98008802f024401080170066159c013856b0006025c1e98d3f02d60ddc20f85950e8a1d0c21a86cb1e12048429b4027804e005e00780170005009e1938021008205ea010c0210011009600780490122012c85185d30e6e121200ec2b305620072010c4c90061003e0108027005a003c017829506761b547848fcf00950086080800f005e05fc012400380060082009c0030025013e00180de8077000c01d404d80060212025c003038901260018df6808f000c87a404380063542020c0030fc100fe0018a82807b000c585403780062762019c003139900c600189e8805f000c584402d80062eaa015c00312ed00a600189a8804f000c4d3402580062b0a011c00312bd007e0018ac4803b000c513401b80062a4a00ac003126d00460018b42801f009c00080030642006449989a70042)) (q (ReplayFast.packedGroup 3 0x640088013004a0acc00782290096010c2958bf08027003c00c8011001600ac00a82b3009614ac2e98fcf0ee23d5c333845703f1004600c800b0022008c01f8033009615c402d8002802300cc01f800b064e025c001804b0ba615c46398ccd039218b414690808017015401e8011003e05fc005800f0992004a005c2c902fe00a4005912080270b24004815d0c2a002e0238002801300842b28009004e16fc0a64007812200540038037052a004c5524007804a1594016804500010016508802f060a133400c801b0c160584002800f000600740058007045e013a00ec00f1f0a182402487711eae0072017c02f0245) (ReplayFast.packedGroup 2 0x60014000400380320034003800d0006004c0e6802b0022003c00584c900960024392815d08be2192009c00300220acc009400d8032004400b82b3000600340e480139f2a012a007c0190022003c00980170566000c01a8d308027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27437 : (runProg 6 (evenMask 217) (s27437,get4 s27437 0) p27437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h63 h64 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27437 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4386 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R Z5397 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7040 u75 75),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4703 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5518 u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u75 75),(R (R Z6314 u31 31) u80 80),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3475,(R (R Z7414 u31 31) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z436 u75 75),(R Z4874 u124 124),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1422 84),(R Z5643 u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2461,Z6512,Z2461,Z2461⟩,Z3691⟩,⟨⟨(R u7 Z707 7),(R Z5282 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5833 u124 124),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2842 63),(R Z6790 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4435,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R (R Z5425 u93 93) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6136 u31 31),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3326,(R (R Z7178 u28 28) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z312 7),(R Z4779 u115 115),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1210,(R Z5559 u93 93),Z1210,Z1210⟩,⟨(R Z2264 u36 36),Z6358,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3527,(R (R Z7460 u31 31) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z490 u106 106),(R Z4899 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5764 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2507,(R Z6558 u28 28),Z2507,Z2507⟩,Z3762⟩,⟨⟨(R Z782 u14 14),(R (R Z5304 u115 115) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1849 100),(R (R Z5858 u114 114) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2946 57),(R Z6841 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4582 u106 106) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R Z5469 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 Z2097 57),(R Z6208 u75 75),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7208 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z330 71),(R Z4807 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1270 121),(R (R Z5581 u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u110 110),Z6408,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3570,(R Z7590 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z559,Z5215,Z559,Z559⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5784 u106 106) u124 124),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2632,Z6656,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R (R Z5330 u93 93) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),Z5978,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),Z6890,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4254⟩⟩,⟨⟨⟨Z141,(R Z4644 u124 124),Z141,Z141⟩,⟨Z1125,(R (R Z5494 u114 114) u115 115),Z1125,Z1125⟩,⟨(R Z2160 u58 58),(R Z6260 u31 31),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3424,(R (R Z7251 u28 28) u75 75),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z363 71),Z4834,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5623 u124 124),Z1341,Z1341⟩,⟨Z2429,Z6448,Z2429,Z2429⟩,⟨Z3632,(R (R Z7737 u28 28) u31 31),Z3632,Z3632⟩⟩,⟨⟨(R Z620 u14 14),(R Z5237 u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1668 1),(R (R Z5809 u115 115) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2770,Z6747,Z2770,Z2770⟩,Z3862⟩,⟨⟨(R Z915 u114 114),(R (R Z5376 u106 106) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u102 Z1960 102),Z6010,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z6916 u75 75),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4402 u93 93) u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5401 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1997 7),(R Z6068 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7049 u75 75),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4715 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1175 71),(R (R Z5544 u93 93) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6326 u80 80),Z2242,Z2242⟩,⟨Z3495,(R Z7419 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z450,(R Z4883 u114 114),Z450,Z450⟩,⟨(R u84 Z1428 84),(R Z5648 u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2469 46),Z6524,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3703⟩,⟨⟨(R u7 Z720 7),Z5288,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R (R Z5840 u114 114) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z6797 u31 31),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4462 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5433 u106 106),Z1032,Z1032⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6176 u75 75) u80 80),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3333,(R (R Z7189 u75 75) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z317 7),Z4786,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5564 u93 93) u124 124),Z1222,Z1222⟩,⟨(R u100 Z2286 100),(R Z6368 u31 31),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3534,(R Z7474 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z503,(R Z5198 u106 106),Z503,Z503⟩,⟨Z1584,(R (R Z5769 u106 106) u115 115),Z1584,Z1584⟩,⟨(R u57 Z2516 57),(R Z6572 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R (R Z5310 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2950 121),(R Z6847 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5475 u114 114),Z1082,Z1082⟩,⟨Z2105,(R Z6220 u75 75),Z2105,Z2105⟩,⟨Z3380,(R Z7220 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z334,(R (R Z4816 u93 93) u106 106),Z334,Z334⟩,⟨Z1288,(R Z5609 u106 106),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6416 u31 31),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3589,(R Z7594 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z570 u28 28),(R Z5219 u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1641,Z5792,Z1641,Z1641⟩,⟨Z2735,Z6688,Z2735,Z2735⟩,Z3829⟩,⟨⟨Z864,(R (R Z5335 u93 93) u115 115),Z864,Z864⟩,⟨(R u102 Z1898 102),Z5986,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4666 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1129,(R Z5499 u115 115),Z1129,Z1129⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨Z3433,(R Z7273 u75 75),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z370 71),(R Z4861 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5628,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2440,(R Z6460 u31 31),Z2440,Z2440⟩,⟨Z3644,(R Z7755 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z632 78),(R Z5245 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),(R Z5818 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6753 u75 75),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3868⟩,⟨⟨(R Z938 u20 20),(R (R Z5380 u106 106) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1969 102),Z6018,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6934 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4409 u93 93) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5408 u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2013 71),Z6092,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,(R (R Z7072 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u102 Z289 102),Z4769,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1191,(R (R (R Z5548 u93 93) u106 106) u120 120),Z1191,Z1191⟩,⟨Z2248,(R Z6336 u80 80),Z2248,Z2248⟩,⟨Z3503,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z460,(R (R Z4889 u114 114) u115 115),Z460,Z460⟩,⟨(R Z1443 u124 124),(R (R Z5755 u106 106) u114 114),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2486,(R Z6538 u28 28),Z2486,Z2486⟩,Z3716⟩,⟨⟨(R u71 Z751 71),(R Z5293 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1792 100),(R (R Z5845 u115 115) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6814,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4562 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5439,Z1049,Z1049⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6184 u75 75),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3341,(R (R Z7194 u75 75) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z321 71),(R Z4794 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5570 u93 93) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2299 46),Z6382,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3548,(R Z7526 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z519,(R Z5203 u115 115),Z519,Z519⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5774 u106 106) u114 114) u115 115),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2550 121),(R Z6588 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3786⟩,⟨⟨(R u1 Z825 1),Z5319,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1859 100),Z5958,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2954 121),Z6865,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4604 u115 115),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5479 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6232 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R (R Z7228 u28 28) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z338 7),(R Z4822 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5613 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u63 Z2404 63),Z6426,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3596,Z7627,Z3596,Z3596⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5226 u93 93),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1654,Z5798,Z1654,Z1654⟩,⟨(R (R Z2744 u54 54) u61 61),Z6719,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1903 102),(R Z5994 u31 31),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z4684 u114 114) u120 120),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5504 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R Z6298 u80 80),Z2212,Z2212⟩,⟨Z3443,(R Z7304 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4865 u106 106) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5633 u115 115),Z1372,Z1372⟩,⟨(R Z2451 u127 127),Z6484,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,(R Z7765 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5272 u106 106) u115 115),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1703 65),(R (R Z5823 u114 114) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),(R Z6760 u75 75),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3882⟩,⟨⟨Z943,(R Z5385 u115 115),Z943,Z943⟩,⟨(R (R u102 Z1975 102) u110 110),Z6030,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3197 126),(R Z6945 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4357 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4415 u93 93) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1013 84),(R Z5413 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2021 71),(R Z6112 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7098 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z303 7),Z4775,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1203 u20 20),(R (R Z5553 u93 93) u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2255,(R Z6348 u80 80),Z2255,Z2255⟩,⟨Z3519,(R (R Z7448 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z472 78),(R Z4894 u115 115),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5759 u106 106) u124 124),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6548 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3726⟩,⟨⟨Z775,(R Z5299 u114 114),Z775,Z775⟩,⟨(R u100 Z1845 100),(R (R Z5853 u114 114) u115 115),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6828,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4033⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4570 u106 106) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R Z5465 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2086 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,(R (R Z7198 u75 75) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R Z4803 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,⟨Z3564,(R Z7568 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z551,(R Z5208 u93 93),Z551,Z551⟩,⟨Z1606,(R (R Z5779 u106 106) u115 115),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6632,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5323,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5970 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2958 121),(R Z6886 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4634,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5488 u114 114),Z1108,Z1108⟩,⟨(R u46 Z2147 46),Z6244,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3413,(R Z7247 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),Z4829,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R Z5619 u114 114),Z1336,Z1336⟩,⟨(R u63 Z2418 63),Z6434,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3616,Z7714,Z3616,Z3616⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),(R (R Z5230 u93 93) u115 115),(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R Z1658 u80 80),(R Z5803 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2761,(R Z6739 u31 31),Z2761,Z2761⟩,Z3858⟩,⟨⟨(R u84 Z901 84),(R Z5350 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1951 102),Z6002,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3032 57),(R Z6904 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4694 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5514 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,(R Z6306 u80 80),Z2226,Z2226⟩,⟨Z3469,(R Z7398 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z402 1),(R Z4870 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1391 u75 75),(R (R Z5638 u114 114) u115 115),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u46 Z2455 46),(R Z6500 u31 31),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3666,Z7850,Z3666,Z3666⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5277,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1720,(R Z5828 u115 115),Z1720,Z1720⟩,⟨Z2837,(R Z6780 u80 80),Z2837,Z2837⟩,Z3886⟩,⟨⟨(R u84 Z997 84),(R Z5391 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1984 7),(R Z6044 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R Z6997 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4363 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4391 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),(R Z5398 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7042 u75 75),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z247,(R (R Z4704 u115 115) u124 124),Z247,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5519 u93 93) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2239 u75 75),(R (R Z6316 u31 31) u80 80),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3488,(R Z7415 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z440,Z4876,Z440,Z440⟩,⟨Z1423,(R (R Z5644 u115 115) u120 120),Z1423,Z1423⟩,⟨Z2463,Z6514,Z2463,Z2463⟩,Z3692⟩,⟨⟨(R u7 Z710 7),(R Z5283 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5835 u120 120) u124 124),Z1765,Z1765⟩,⟨(R u63 Z2843 63),Z6794,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4450 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5427 u93 93),Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),Z6152,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3327,(R (R Z7179 u31 31) u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z313 7),Z4780,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1213 84),(R (R Z5560 u93 93) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u100 Z2273 100),Z6360,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3528,(R Z7464 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z496,(R (R Z4901 u120 120) u124 124),Z496,Z496⟩,⟨(R u126 Z1544 126),(R (R Z5765 u106 106) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z783,(R (R Z5305 u115 115) u124 124),Z783,Z783⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2947 57),(R Z6842 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4583 u106 106) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5470 u106 106) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z6212 u75 75),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,(R Z7210 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z331 71),Z4809,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1271 121),(R (R Z5582 u93 93) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2345 u110 110),(R Z6410 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z561,(R Z5216 u114 114),Z561,Z561⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5786 u106 106) u120 120) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6664,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨(R u65 Z854 65),(R Z5331 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),Z5980,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6891 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4654 u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1126,(R Z5495 u114 114),Z1126,Z1126⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨Z3425,(R (R Z7252 u28 28) u75 75),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z364 71),(R Z4835 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,Z5625,Z1355,Z1355⟩,⟨Z2432,Z6452,Z2432,Z2432⟩,⟨Z3633,(R (R Z7740 u28 28) u31 31),Z3633,Z3633⟩⟩,⟨⟨(R Z621 u14 14),Z5239,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5811 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2771,(R (R Z6749 u75 75) u80 80),Z2771,Z2771⟩,Z3863⟩,⟨⟨Z917,(R (R Z5377 u106 106) u115 115),Z917,Z917⟩,⟨(R u102 Z1962 102),Z6012,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6917 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4314 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4403 u93 93) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5403 u114 114) u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2007 71),Z6076,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3306 126),(R Z7050 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4722 u120 120) u124 124),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1177,(R (R (R Z5545 u93 93) u106 106) u114 114),Z1177,Z1177⟩,⟨Z2243,(R Z6328 u80 80),Z2243,Z2243⟩,⟨Z3498,(R Z7420 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z454,(R Z4884 u115 115),Z454,Z454⟩,⟨(R u84 Z1431 84),(R (R Z5650 u120 120) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,Z6532,Z2472,Z2472⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R Z5289 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u36 36),(R (R Z5841 u114 114) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z6808 u28 28),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4463 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z5434,Z1038,Z1038⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6178 u75 75),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3335,(R (R Z7191 u75 75) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z318 71),(R Z4789 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R (R Z5566 u93 93) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6370,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3545,(R Z7482 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z514,Z5199,Z514,Z514⟩,⟨Z1585,(R Z5770 u106 106),Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6576 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨(R u1 Z817 1),Z5314,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5869 u120 120) u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2951 121),(R Z6849 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4598 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5476 u115 115),Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z6222 u75 75),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z7222 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),(R Z4819 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1296,(R Z5610 u106 106),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6418,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3591,(R Z7596 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z571 u28 28),(R Z5220 u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1643,(R Z5793 u120 120),Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),Z6708,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830⟩,⟨⟨Z873,(R (R Z5337 u93 93) u120 120),Z873,Z873⟩,⟨(R u102 Z1899 102),Z5988,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6895,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4278⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4674 u114 114) u115 115),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1132 7),(R (R Z5500 u115 115) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6292,Z2204,Z2204⟩,⟨Z3437,(R Z7274 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4862 u106 106) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5629 u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2448 u127 127),Z6468,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3645,(R Z7759 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z651 u93 93),(R Z5268 u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5819,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R (R Z6754 u28 28) u75 75),Z2825,Z2825⟩,Z3875⟩,⟨⟨(R Z940 u20 20),Z5382,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6020,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6937 u31 31) u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4410 u93 93) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R (R Z5409 u115 115) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2016 71),Z6100,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,(R Z7078 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4770 u93 93),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1196,(R (R (R Z5549 u93 93) u106 106) u124 124),Z1196,Z1196⟩,⟨Z2249,(R Z6338 u80 80),Z2249,Z2249⟩,⟨Z3505,(R (R Z7445 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z461 u14 14),(R Z4890 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1464,(R (R Z5756 u106 106) u115 115),Z1464,Z1464⟩,⟨Z2488,(R Z6542 u28 28),Z2488,Z2488⟩,Z3718⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5294,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u100 Z1793 100),(R Z5847 u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2888,Z6815,Z2888,Z2888⟩,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4566 u106 106) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R Z5440 u120 120),Z1053,Z1053⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6188 u75 75),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3351,(R (R Z7195 u75 75) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),Z4795,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2300 46),Z6384,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3550,(R Z7527 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z546,Z5204,Z546,Z546⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5775 u106 106) u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2551 121),(R Z6592 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R u1 Z827 1),Z5320,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5962 u75 75),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2955 121),Z6878,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4610 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5481,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),(R Z6236 u80 80),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3388,(R Z7231 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4823 u93 93) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5614 u106 106) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2407 63),Z6428,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z5227 u93 93),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨(R Z1655 u80 80),(R Z5799 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2746,Z6720,Z2746,Z2746⟩,Z3837⟩,⟨⟨(R u84 Z891 84),Z5345,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1905 102),(R Z5996 u31 31),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6900,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4685 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5506 u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z6300 u80 80),Z2213,Z2213⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4866 u106 106) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1388 u75 75),Z5634,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2452 u127 127),Z6492,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3661,Z7823,Z3661,Z3661⟩⟩,⟨⟨(R u78 Z695 78),(R Z5273 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),(R Z5824 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2832,(R Z6761 u75 75),Z2832,Z2832⟩,Z3883⟩,⟨⟨(R u84 Z945 84),Z5386,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6032,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z3199 126),(R Z6961 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4430 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2022 71),Z6118,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7130 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z306 7),Z4776,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R (R Z5554 u93 93) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z6350,Z2258,Z2258⟩,⟨Z3521,(R (R Z7449 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4895 u115 115) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5761 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6550 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3752⟩,⟨⟨Z777,(R (R Z5300 u114 114) u120 120),Z777,Z777⟩,⟨(R u100 Z1846 100),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6835,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4572 u106 106) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z5466 u106 106),Z1072,Z1072⟩,⟨(R u57 Z2089 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R (R Z7199 u75 75) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z327 71),Z4804,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),(R (R Z5577 u93 93) u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z6400,Z2332,Z2332⟩,⟨Z3566,(R Z7578 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z553,(R Z5212 u106 106),Z553,Z553⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5780 u106 106) u115 115) u120 120),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6636,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),(R Z5324 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5972 u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2959 121),Z6887,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4636,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5489 u115 115),Z1114,Z1114⟩,⟨(R u46 Z2149 46),Z6248,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3415,(R (R (R Z7248 u28 28) u31 31) u75 75),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z343 7),Z4831,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1337,(R Z5620 u115 115),Z1337,Z1337⟩,⟨(R u63 Z2420 63),Z6438,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3617,Z7717,Z3617,Z3617⟩⟩,⟨⟨(R Z598 u80 80),(R Z5231 u93 93),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1659,(R (R Z5804 u114 114) u120 120),Z1659,Z1659⟩,⟨Z2766,Z6741,Z2766,Z2766⟩,Z3859⟩,⟨⟨(R u84 Z902 84),(R Z5373 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1953 102),Z6004,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z3033 57),(R (R Z6908 u31 31) u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5515 u93 93) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,(R Z6308 u80 80),Z2232,Z2232⟩,⟨Z3470,(R (R Z7401 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),(R Z4871 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u75 75),(R Z5639 u114 114),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u46 Z2456 46),Z6502,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3670⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5278,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1732,(R (R Z5829 u115 115) u120 120),Z1732,Z1732⟩,⟨Z2838,(R (R Z6783 u28 28) u80 80),Z2838,Z2838⟩,Z3895⟩,⟨⟨(R u84 Z998 84),Z5393,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R Z7003 u31 31),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4370 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4394 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5399,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7043 u28 28) u75 75),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4710 u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),(R (R Z5542 u93 93) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2240 u75 75),(R Z6318 u80 80),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3489,(R Z7416 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z443,Z4879,Z443,Z443⟩,⟨(R u84 Z1425 84),(R (R Z5645 u115 115) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2465 46),Z6516,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3694⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5838 u114 114) u115 115),Z1779,Z1779⟩,⟨Z2848,Z6795,Z2848,Z2848⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4454,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z5428 u93 93) u120 120),Z1025,Z1025⟩,⟨(R Z2054 u38 38),(R Z6172 u75 75),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3328,(R Z7181 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z315 7),(R Z4782 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1219 84),(R Z5562 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2275,(R Z6362 u28 28),Z2275,Z2275⟩,⟨Z3530,(R Z7469 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z497,Z5193,Z497,Z497⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5766 u106 106) u124 124),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u57 Z2512 57),(R Z6566 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R Z784 u14 14),(R Z5307 u120 120),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u100 Z1851 100),(R (R Z5863 u115 115) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6843 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4590,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5471 u106 106) u124 124),Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z6214 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,(R Z7216 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z332 71),(R Z4810 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u110 110),(R Z6412 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3574,(R Z7592 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z564,(R Z5217 u115 115),Z564,Z564⟩,⟨Z1634,Z5789,Z1634,Z1634⟩,⟨(R Z2635 u52 52),Z6672,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨(R u65 Z856 65),(R Z5332 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),Z5982,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2964 121),(R Z6892 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4263⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4656 u115 115),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1127,(R (R Z5496 u114 114) u120 120),Z1127,Z1127⟩,⟨Z2194,Z6272,Z2194,Z2194⟩,⟨Z3427,(R (R Z7253 u28 28) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R Z4836 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1361,(R Z5626 u114 114),Z1361,Z1361⟩,⟨Z2434,(R Z6454 u28 28),Z2434,Z2434⟩,⟨Z3635,(R Z7744 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u78 Z626 78),Z5243,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1675 1),(R (R Z5814 u120 120) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6751 u75 75),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3864⟩,⟨⟨Z932,(R Z5378 u106 106),Z932,Z932⟩,⟨(R u102 Z1963 102),Z6014,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4405 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1007 84),(R (R Z5405 u114 114) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),Z6084,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7069 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4723 u120 120) u124 124),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1182,(R (R (R Z5546 u93 93) u106 106) u115 115),Z1182,Z1182⟩,⟨Z2245,(R Z6330 u80 80),Z2245,Z2245⟩,⟨Z3500,(R Z7429 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z455,(R Z4886 u120 120),Z455,Z455⟩,⟨(R u84 Z1434 84),(R Z5753 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2479 u64 64),(R (R Z6534 u28 28) u31 31),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3708⟩,⟨⟨(R u71 Z745 71),(R Z5290 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1790 u36 36),(R Z5843 u115 115),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6811,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4554 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5437 u114 114),Z1044,Z1044⟩,⟨(R u102 Z2058 102),(R Z6180 u75 75),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3337,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z319 71),Z4791,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R Z5568 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z515,Z5200,Z515,Z515⟩,⟨(R Z1600 u93 93),(R (R Z5771 u106 106) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2522 57),(R Z6580 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3783⟩,⟨⟨(R u1 Z819 1),(R Z5317 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5954,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2952 121),(R Z6851 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4600 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5477,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z6224 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z7223 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4820 u93 93) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5611 u106 106) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨Z3593,(R Z7604 u31 31),Z3593,Z3593⟩⟩,⟨⟨Z587,(R Z5222 u93 93),Z587,Z587⟩,⟨Z1650,(R Z5794 u124 124),Z1650,Z1650⟩,⟨(R (R Z2741 u54 54) u61 61),Z6713,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3832⟩,⟨⟨Z882,(R (R Z5338 u93 93) u124 124),Z882,Z882⟩,⟨(R u102 Z1900 102),(R Z5990 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4682 u114 114) u120 120),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1135 7),(R (R Z5501 u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z6294 u80 80),Z2207,Z2207⟩,⟨Z3439,(R (R Z7298 u31 31) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z387,(R (R Z4863 u106 106) u115 115),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5630 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2449,Z6472,Z2449,Z2449⟩,⟨Z3647,(R Z7762 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u78 Z683 78),(R Z5269 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1695 65),(R Z5820 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,(R (R Z6755 u31 31) u75 75),Z2826,Z2826⟩,Z3880⟩,⟨⟨(R Z941 u20 20),Z5383,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6026,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4411 u93 93) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5410 u115 115) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2018 71),(R Z6104 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3320,(R Z7079 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u102 Z292 102),Z4771,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1197,(R Z5551 u93 93),Z1197,Z1197⟩,⟨Z2252,(R Z6340 u80 80),Z2252,Z2252⟩,⟨Z3506,(R (R Z7446 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4891 u114 114) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5757 u106 106),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2497,(R Z6544 u28 28),Z2497,Z2497⟩,Z3722⟩,⟨⟨Z764,(R Z5295 u120 120),Z764,Z764⟩,⟨(R u100 Z1796 100),(R Z5848 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6818,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4568 u106 106) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R Z5441 u124 124),Z1056,Z1056⟩,⟨(R u100 Z2074 100),(R Z6190 u75 75),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3352,(R (R Z7196 u75 75) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z324 71),(R Z4796 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R (R Z5573 u93 93) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2302 46),Z6390,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3551,(R Z7538 u31 31),Z3551,Z3551⟩⟩,⟨⟨Z547,(R Z5205 u120 120),Z547,Z547⟩,⟨(R Z1604 u127 127),(R (R (R Z5776 u106 106) u114 114) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z6600 u31 31),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3801⟩,⟨⟨(R u1 Z828 1),(R Z5321 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5964 u75 75),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2956 121),(R Z6884 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5482 u114 114),Z1103,Z1103⟩,⟨(R u46 Z2141 46),Z6240,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3390,(R Z7241 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4824 u93 93) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1322,(R (R Z5615 u106 106) u124 124),Z1322,Z1322⟩,⟨(R u63 Z2413 63),Z6430,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3614,(R Z7693 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z5228 u93 93),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨(R Z1656 u80 80),(R Z5800 u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2757,Z6735,Z2757,Z2757⟩,Z3841⟩,⟨⟨(R u84 Z892 84),(R Z5347 u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,Z5998,Z1911,Z1911⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6902 u75 75) u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5511 u93 93) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,(R Z6302 u80 80),Z2220,Z2220⟩,⟨Z3446,(R Z7333 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),Z4868,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5635 u120 120),Z1389,Z1389⟩,⟨(R Z2453 u127 127),(R Z6494 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3663,Z7827,Z3663,Z3663⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5274 u106 106) u120 120),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1706,(R (R Z5825 u114 114) u120 120),Z1706,Z1706⟩,⟨(R u63 Z2834 63),(R Z6763 u75 75),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3884⟩,⟨⟨(R u84 Z948 84),(R Z5387 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z6036 u75 75),Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R Z6972 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5418 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,(R Z7133 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z308 7),Z4777,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R Z5555 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2261,Z6352,Z2261,Z2261⟩,⟨Z3524,(R (R Z7452 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4896 u115 115) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u126 Z1539 126),(R (R Z5762 u106 106) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6552 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3753⟩,⟨⟨(R Z779 u14 14),(R (R Z5301 u114 114) u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2939 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4035⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4579 u106 106) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u93 93),(R (R Z5467 u106 106) u114 114),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2091 57),(R (R Z6198 u31 31) u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3359,(R Z7202 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z328 71),Z4805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5578 u93 93) u115 115) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2336,Z6404,Z2336,Z2336⟩,⟨Z3568,(R (R Z7588 u28 28) u31 31),Z3568,Z3568⟩⟩,⟨⟨Z555,Z5213,Z555,Z555⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5781 u106 106) u115 115) u124 124),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6644,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨(R u65 Z849 65),(R Z5325 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1866 100),Z5974,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2960 121),Z6888,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,Z5490,Z1123,Z1123⟩,⟨Z2151,Z6252,Z2151,Z2151⟩,⟨Z3417,(R (R Z7249 u28 28) u75 75),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z344 7),(R Z4832 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1339,Z5621,Z1339,Z1339⟩,⟨Z2423,Z6440,Z2423,Z2423⟩,⟨Z3619,Z7727,Z3619,Z3619⟩⟩,⟨⟨Z599,(R (R Z5232 u93 93) u120 120),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5805 u114 114) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2767,Z6744,Z2767,Z2767⟩,Z3860⟩,⟨⟨(R u84 Z904 84),(R Z5374 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1954 102),Z6006,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3034 57),(R Z6910 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4698 u115 115) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5516 u93 93) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2236,(R (R Z6310 u28 28) u80 80),Z2236,Z2236⟩,⟨Z3471,(R Z7407 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),Z4872,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u75 75),(R (R Z5640 u114 114) u120 120),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u46 Z2458 46),Z6506,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3689⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5279 u114 114),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5830 u115 115) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2839 63),(R (R Z6784 u31 31) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u84 Z999 84),(R Z5394 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),Z6050,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),Z7031,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4399 u93 93) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),(R Z5400 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),(R Z6062 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7046 u75 75),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4711 u120 120),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1174 71),(R (R Z5543 u93 93) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u75 75),(R Z6324 u80 80),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3491,(R Z7418 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z444,(R Z4881 u124 124),Z444,Z444⟩,⟨Z1426,(R Z5647 u120 120),Z1426,Z1426⟩,⟨(R u46 Z2467 46),Z6518,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R Z5286 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R Z5839 u114 114),Z1782,Z1782⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z6796 u28 28),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4458 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z5429 u93 93) u124 124),Z1027,Z1027⟩,⟨(R Z2055 u36 36),(R (R Z6174 u75 75) u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3331,(R (R Z7188 u75 75) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z316 7),Z4784,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),(R (R Z5563 u93 93) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2277 100),(R Z6364 u28 28),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3531,(R Z7470 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z500,Z5195,Z500,Z500⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5768 u106 106) u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2515 57),(R Z6568 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3776⟩,⟨⟨Z811,(R Z5308 u124 124),Z811,Z811⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5864 u115 115) u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2949 121),(R Z6844 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5474,Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z6216 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,(R (R Z7217 u28 28) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z333 71),(R Z4811 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5608 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6414 u31 31),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3579,(R Z7593 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z569 u28 28),Z5218,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,(R Z5790 u114 114),Z1637,Z1637⟩,⟨Z2719,Z6680,Z2719,Z2719⟩,Z3828⟩,⟨⟨Z859,(R Z5333 u93 93),Z859,Z859⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4662 u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1128,(R (R Z5497 u114 114) u124 124),Z1128,Z1128⟩,⟨Z2196,Z6276,Z2196,Z2196⟩,⟨Z3428,(R (R Z7256 u28 28) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z367 71),(R Z4859 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5627 u115 115),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2438,(R Z6456 u28 28),Z2438,Z2438⟩,⟨Z3642,(R Z7750 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z629 78),(R Z5244 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1689 65),(R Z5817 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2807 126),(R Z6752 u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩,⟨⟨Z935,(R (R Z5379 u106 106) u120 120),Z935,Z935⟩,⟨(R u102 Z1966 102),Z6016,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6933 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4407 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1008 84),(R (R Z5406 u114 114) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z6086,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,(R Z7071 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4768,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1184,(R (R Z5547 u93 93) u106 106),Z1184,Z1184⟩,⟨Z2246,(R Z6332 u80 80),Z2246,Z2246⟩,⟨Z3501,(R Z7439 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z456,(R Z4887 u124 124),Z456,Z456⟩,⟨(R u84 Z1437 84),(R Z5754 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2485,(R (R Z6536 u28 28) u31 31),Z2485,Z2485⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R Z5292 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,(R (R Z5844 u115 115) u120 120),Z1791,Z1791⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6813,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4558 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R Z5438 u115 115),Z1046,Z1046⟩,⟨(R u100 Z2061 100),(R Z6182 u75 75),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3339,(R (R (R Z7193 u31 31) u75 75) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z320 71),Z4792,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5569 u93 93) u120 120),Z1235,Z1235⟩,⟨(R u46 Z2297 46),Z6380,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3547,(R (R Z7522 u28 28) u31 31),Z3547,Z3547⟩⟩,⟨⟨Z518,Z5201,Z518,Z518⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5772 u106 106) u124 124),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R Z6584 u31 31),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3784⟩,⟨⟨(R u1 Z823 1),Z5318,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5956,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2953 121),(R Z6855 u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4222⟩⟩,⟨⟨⟨Z87,(R Z4602 u115 115),Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5478 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z6230 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7224 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4821 u93 93) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5612 u106 106) u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3594,Z7614,Z3594,Z3594⟩⟩,⟨⟨Z588,(R (R Z5225 u93 93) u106 106),Z588,Z588⟩,⟨(R Z1653 u80 80),(R Z5796 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6717,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R Z885 u20 20),(R Z5342 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1902 102),(R Z5992 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4286⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4683 u114 114) u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1139 7),(R Z5503 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z6296 u80 80),Z2210,Z2210⟩,⟨Z3441,(R Z7301 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R Z4864 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5632 u114 114),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2450 u127 127),Z6476,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u78 Z684 78),(R Z5270 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1698 65),(R Z5821 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2827 63),(R Z6757 u75 75),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3881⟩,⟨⟨(R Z942 u20 20),(R Z5384 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6028,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3195 126),(R Z6941 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4414 u93 93) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5412 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2019 71),(R Z6110 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4774 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1202,(R Z5552 u93 93),Z1202,Z1202⟩,⟨Z2254,(R Z6346 u80 80),Z2254,Z2254⟩,⟨Z3517,(R (R Z7447 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4892 u114 114) u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5758 u106 106) u120 120),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2501 u110 110),(R Z6546 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3725⟩,⟨⟨Z768,(R Z5296 u124 124),Z768,Z768⟩,⟨(R Z1817 u115 115),(R (R Z5850 u120 120) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6820 u31 31),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4032 u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4569 u106 106) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1062,(R Z5464 u106 106),Z1062,Z1062⟩,⟨Z2083,(R Z6192 u75 75),Z2083,Z2083⟩,⟨Z3353,(R (R Z7197 u75 75) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R Z4797 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2304 46),Z6392,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3563,Z7548,Z3563,Z3563⟩⟩,⟨⟨Z548,(R Z5206 u124 124),Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5777 u106 106) u114 114) u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6628,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5322 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),Z5968,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4624,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5486 u124 124),Z1105,Z1105⟩,⟨(R u46 Z2143 46),Z6242,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3412,(R Z7244 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z341 7),(R Z4828 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1328,Z5618,Z1328,Z1328⟩,⟨(R u63 Z2415 63),Z6432,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3615,(R Z7704 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R Z596 u75 75),(R (R Z5229 u93 93) u114 114),(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R Z1657 u80 80),(R (R Z5802 u114 114) u115 115),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩,Z3854⟩,⟨⟨Z895,Z5348,Z895,Z895⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6903 u75 75),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4301 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4687 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5513 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,(R Z6304 u80 80),Z2221,Z2221⟩,⟨Z3447,(R Z7358 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z401 1),Z4869,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1390 u75 75),(R Z5636 u124 124),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2454,(R Z6496 u28 28),Z2454,Z2454⟩,⟨Z3665,Z7837,Z3665,Z3665⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5275 u106 106) u124 124),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1712,(R (R Z5826 u114 114) u124 124),Z1712,Z1712⟩,⟨(R u63 Z2836 63),(R Z6770 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3885⟩,⟨⟨(R Z969 u115 115),Z5390,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1981 7),(R Z6042 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z6995 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5422 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨Z3325,(R Z7138 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z309 7),(R Z4778 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R (R Z5556 u93 93) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2263 u36 36),Z6356,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3525,(R (R Z7454 u31 31) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z483 78),(R Z4898 u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 Z1541 126),(R (R Z5763 u106 106) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6554 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3756⟩,⟨⟨(R Z780 u14 14),(R Z5303 u115 115),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1848 100),(R (R Z5857 u114 114) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2941 57),(R Z6840 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4581 u106 106) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),(R (R Z5468 u106 106) u115 115),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2095 57),(R (R Z6200 u31 31) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R (R Z7205 u28 28) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),Z4806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2342 u110 110),Z6406,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3569,(R Z7589 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z557,Z5214,Z557,Z557⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5783 u106 106) u120 120),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2629,Z6652,Z2629,Z2629⟩,Z3821⟩,⟨⟨(R u65 Z851 65),(R Z5327 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4643 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,(R Z5492 u124 124),Z1124,Z1124⟩,⟨(R u46 Z2154 46),(R Z6256 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3422,(R (R Z7250 u28 28) u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z361 71),(R Z4833 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1340,(R Z5622 u120 120),Z1340,Z1340⟩,⟨Z2428,Z6446,Z2428,Z2428⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩,⟨⟨Z615,(R (R Z5233 u93 93) u124 124),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5807 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2769,Z6745,Z2769,Z2769⟩,Z3861⟩,⟨⟨Z907,(R Z5375 u106 106),Z907,Z907⟩,⟨(R u102 Z1957 102),Z6008,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3060 121),(R Z6912 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5517 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2237 u75 75),(R (R Z6312 u28 28) u80 80),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3472,(R (R Z7413 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R Z4873 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1421,(R (R Z5641 u114 114) u124 124),Z1421,Z1421⟩,⟨Z2459,Z6508,Z2459,Z2459⟩,Z3690⟩,⟨⟨Z705,Z5281,Z705,Z705⟩,⟨(R u102 (R u100 Z1739 100) 102),(R Z5832 u120 120),(R u102 (R u100 Z1739 100) 102),(R u102 (R u100 Z1739 100) 102)⟩,⟨(R u63 Z2840 63),(R Z6789 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3982⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5395 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),(R (R Z7038 u75 75) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27437 ok27437)
