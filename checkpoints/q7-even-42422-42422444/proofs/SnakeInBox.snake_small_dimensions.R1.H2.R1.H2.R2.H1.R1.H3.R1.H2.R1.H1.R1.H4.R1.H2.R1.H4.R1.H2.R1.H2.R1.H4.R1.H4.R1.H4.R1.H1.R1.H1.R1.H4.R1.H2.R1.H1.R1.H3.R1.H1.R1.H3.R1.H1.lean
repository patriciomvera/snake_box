import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 1071961177267748926) (lf 90117)) (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924341892) (lf 981896877409255500) (lf 116561924341892) (lf 116561924341892)) (node (lf 16712016101) (lf 891795194289242132) (lf 16712016101) (lf 16712016101))) (node (node (lf 1663115) (lf 1035913685262712860) (lf 1663115) (lf 1663115)) (node (lf 1044936279761125512) (lf 1035922479141093420) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731143) (lf 1117019159881777254) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7674566193072293806102) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 116556688949259) (lf 3422740499) (lf 3422740499)) (node (lf 1369155862660497452) (lf 1035926878798266420) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441748167) (lf 972867688592605192) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 1044943975536443418) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 909804095509004300) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 1044943976207532068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3506545) (lf 15571026104) (lf 1138823)) (node (lf 15369347237) (lf 9150539909450900865052) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575395639430) (lf 8634103163766457532500) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 129207851638955) (lf 101166075904020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1053941277911760948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 8855274923874838855732) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223437) (lf 675614712372822024) (lf 6510223437) (lf 6510223437)) (node (lf 8121147479) (lf 7010555464011580047382) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 131948912312327) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 7305703361494888349704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7674593220167616217120) (lf 3293455) (lf 3293455))) (node (node (lf 1946329101) (lf 8855392002071987912728) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 7453376409769309945894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1071975471321563198) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8855247897879028072492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 1053959969005453398) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 118759067353108) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 14228217940) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 918833286473154612) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 6124994647185017716744) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 7674737329858134196246) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782145171) (lf 85772107743256) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167217918116) (lf 1035927976699232310) (lf 101167217918116) (lf 101167217918116)) (node (lf 50033349713947) (lf 8191210127429340741640) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 999900283084193824) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1035911485635477528) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 136354072559706) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 1044926382410612748) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 936849888971980842) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 10201653272) (lf 127557846040656) (lf 1630343)) (node (lf 12416508041) (lf 116559775957036) (lf 12416508041) (lf 12416508041)) (node (lf 182524098199564) (lf 1117012562812010586) (lf 182524098199564) (lf 182524098199564)) (node (lf 1974385) (lf 999907975236206612) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 15704342535) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8855401024664405458996) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647124) (lf 1044919785072312328) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563509310) (lf 7305631313796454940698) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001999) (lf 1044949471886704648) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 1071975469308297248) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 8412526031313100505116) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 15436071014) (lf 1663171) (lf 1663171)) (node (lf 135805726941383) (lf 7305766414088694906892) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 7305766433879904206896) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 999907981276201030) (lf 155659)) (node (lf 10773132750418740527108) (lf 128653330300956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 9150639015030982262860) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 127553415331860) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000833945388945089052676) (lf 918828891043889196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 6863008549512073887796) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 630578715964833800) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 6493992586751244533782) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1053959967663112203) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 1080962875072053300) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 7010510420318724866056) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681))) (node (node (lf 837755303000948874) (lf 128653061865496) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12416639129) (lf 125358016593996) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 127552744226828) (lf 1859683) (lf 1859683)) (node (lf 3178813) (lf 828759099599880230) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1204363) (lf 3473779) (lf 130857454469230) (lf 1204363)) (node (lf 99517413499013) (lf 981870489130188828) (lf 99517413499013) (lf 99517413499013)) (node (lf 22012362822) (lf 981902372954128470) (lf 22012362822) (lf 22012362822)) (node (lf 129207784521898) (lf 891803990382395412) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 12214255627) (lf 647185) (lf 647185)) (node (lf 8633913991695749628042) (lf 116560312827956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 747672307484491784) (lf 7584096337) (lf 7584096337)) (node (lf 8523800631) (lf 855785094336987158) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 136348502524000) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 918834387998048310) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 8781442887394336833544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227925) (lf 1044928582776078368) (lf 3227925) (lf 3227925))) (node (node (lf 87971467575436) (lf 963853889584152600) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454634) (lf 14362083414) (lf 104466155454634) (lf 104466155454634)) (node (lf 8634112179769926238370) (lf 6125039685380314759180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 1044943976341749798) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122437) (lf 3441023) (lf 972891882009526342) (lf 1122437)) (node (lf 12282355879) (lf 100067101294636) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 1053962166686449754) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 111063023042580) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695919) (lf 14630469643) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 8043735278220454035508) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 7674521149379438624776) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 7674755344256643710998) (lf 16712130793) (lf 16712130793))) (node (node (lf 963870386017198214) (lf 8412417942723020161048) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 1053942376819408950) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 7674737322161552801800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 7674701306558673305632) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 6715389547731715719196) (lf 53328528777233) (lf 53328528777233)) (node (lf 11732696719070832476190) (lf 15704342624) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13208400238163494748198) (lf 972870987395973132) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391829) (lf 1071957877793341482) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 963853892201398296) (lf 127558248759390) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 125355869110316) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 1053968763756265568) (lf 13758980237) (lf 13758980237)) (node (lf 202317723467824) (lf 118761215098900) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940557) (lf 16107266160) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 8412697181293080428596) (lf 12819243183) (lf 12819243183)) (node (lf 14497259730) (lf 6272613635771236352008) (lf 14497259730) (lf 14497259730)) (node (lf 3162371) (lf 7305658335394219212826) (lf 3162371) (lf 3162371))) (node (node (lf 119309428072601) (lf 8633886957998994522136) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015642841255) (lf 963872581281824826) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701855) (lf 1044957168468213768) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 972870989006585892) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 136355548954736) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 8191246158425383026700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 8191246178216592326704) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 118760813297738) (lf 548883)) (node (lf 11611185315) (lf 918820092333621276) (lf 11611185315) (lf 11611185315)) (node (lf 6912860231) (lf 8043744303011894837332) (lf 6912860231) (lf 6912860231)) (node (lf 1630363545429098570) (lf 101165807435796) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95118293082253) (lf 12080021515) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218878664867) (lf 819754094670823476) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 972867689532129302) (lf 2023603) (lf 2023603))) (node (node (lf 945853788618670227) (lf 119855827910746) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16174686381) (lf 116560447045686) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 972868788104249352) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 7010501426313609642016) (lf 3244301) (lf 3244301))) (node (node (lf 981886983751221386) (lf 918817893310365720) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622837) (lf 136353133035596) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 6493929530858903093260) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 909828290939273254) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1044943977952362558) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1026906485403975708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 9150566962934502342742) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 1071947978161569812) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 100064618610742) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 125356405981236) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 909801896485748744) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130791) (lf 118759605059606) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 1035953267949748324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 136354006221012) (lf 936849886690279432) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 981868288093667352) (lf 2214846487) (lf 2214846487)) (node (lf 483381) (lf 131955757547606) (lf 483381) (lf 483381)) (node (lf 195719848542244) (lf 7305631306099873546252) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260747) (lf 8191291208715307974694) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 1105931) (lf 1071984267951456326) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8855256905078282829868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 8855464095949909688410) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 15570763796) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731789) (lf 786443) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8634031088580233429044) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 8781325793804024987656) (lf 14698602707) (lf 14698602707)) (node (lf 16712016089) (lf 999917874599149590) (lf 16712016089) (lf 16712016089))) (node (node (lf 13745439023113) (lf 9150287705672744402968) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 116560715481146) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 8781541966586139164680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 8191246169420499304480) (lf 3326241) (lf 3326241))) (node (node (lf 10625756950164884619280) (lf 8633850931400998748188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015844192430) (lf 126459138850916) (lf 105015844192430) (lf 105015844192430)) (node (lf 135805726957799) (lf 855785093665898508) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539285) (lf 1044943976610185258) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 1026904287253135384) (lf 1138699) (lf 1138699)) (node (lf 15637717129) (lf 136350985551916) (lf 15637717129) (lf 15637717129)) (node (lf 5436465227) (lf 1117021358502264928) (lf 5436465227) (lf 5436465227)) (node (lf 16175194321) (lf 15571025940) (lf 16175194321) (lf 16175194321))) (node (node (lf 11879587985) (lf 963882479503720524) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 981883683269722164) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7305631303900850290696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 118759605092378) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 100065759117336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802505322663) (lf 963872583295090746) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424395685918) (lf 720652908340871180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178801) (lf 936849888569327652) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 102265050841116) (lf 11476967587) (lf 11476967587)) (node (lf 14295867587) (lf 8043744298613848326220) (lf 14295867587) (lf 14295867587)) (node (lf 9076870068535266164902) (lf 8781559983183671934988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 1044949474571059248) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 999913478834339920) (lf 1138821)) (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 963886876946251860) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164155175485482) (lf 118757993480212) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112710479093893) (lf 981883683873701940) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 7822257255745224917044) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 7674476113383164837896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135255098540210) (lf 972868789043773462) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46731190542357) (lf 119855223881739) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 7305676339897124077576) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162383) (lf 1044925284241145888) (lf 3162383) (lf 3162383))) (node (node (lf 2214830107) (lf 8043735262827291246616) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 14227865684) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 972859992279531532) (lf 15772459235) (lf 15772459235)) (node (lf 3457347) (lf 127555698212902) (lf 3457347) (lf 3457347)))) (node (node (node (lf 872488965) (lf 3506553) (lf 1044949475510583358) (lf 872488965)) (node (lf 56628540203047) (lf 7896017206044386557996) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 1117010363385905238) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 127554757672980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 12482723851) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 136351522422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823360118928) (lf 127552475791368) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 128651317035019) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 136354006220952) (lf 1071957875511640072) (lf 136354006220952) (lf 136354006220952)) (node (lf 3326231) (lf 855785095008075808) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1080947480969609240) (lf 4228112411) (lf 4228112411)) (node (lf 434205) (lf 125358956118106) (lf 434205) (lf 434205)) (node (lf 15638241445) (lf 7674584201973245181964) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 1071975469710950438) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 702645106632753159) (lf 999917878088810570) (lf 581639)) (node (lf 15637733541) (lf 8633913990591875072044) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 9150639022727563657306) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 118760006991892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 15301959780) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8043744285419708792884) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7305604282303086018568) (lf 14698569875) (lf 14698569875)) (node (lf 1121531562716496056) (lf 1071984264730230806) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1261021641035644936) (lf 7822194189957278826520) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091763) (lf 125356808634426) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 1044946173351772168) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260709) (lf 8191291205416773091360) (lf 3260709) (lf 3260709))) (node (node (lf 88521156264080) (lf 6715425576528734748700) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015844192430) (lf 15301853284) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108608413863) (lf 118759604977676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 936849889374634032) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 83571944439832) (lf 614411) (lf 614411)) (node (lf 15637880969) (lf 954857687458938924) (lf 15637880969) (lf 15637880969)) (node (lf 5302214727) (lf 136347898544224) (lf 5302214727) (lf 5302214727)) (node (lf 16175145137) (lf 7305604289999667413014) (lf 16175145137) (lf 16175145137))) (node (node (lf 1204243) (lf 112156629106699) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 98964503003188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672278) (lf 8191075019440519381000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 7453376403172240179226) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 9150422813661565763608) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 981886981804605498) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967062734) (lf 792710503452540940) (lf 14967062734) (lf 14967062734)) (node (lf 3309873) (lf 7305766427282834440228) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 9150422815860589019164) (lf 12013854883) (lf 12013854883)) (node (lf 14295867525) (lf 9150548943038434689100) (lf 14295867525) (lf 14295867525)) (node (lf 15638257893) (lf 999917873928060940) (lf 15638257893) (lf 15638257893)) (node (lf 3391845) (lf 936853188446388286) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 909835988728627270) (lf 155653)) (node (lf 1351717) (lf 10469769244) (lf 1351717) (lf 1351717)) (node (lf 125358017364100) (lf 1117004865827766348) (lf 125358017364100) (lf 125358017364100)) (node (lf 16712081641) (lf 936831191234035732) (lf 16712081641) (lf 16712081641))) (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 1116987273641721900) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449862223) (lf 9150666053121420951658) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 972865490508840982) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 117656804655190) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 8855491096656953032756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748119) (lf 6272640657369000624136) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 8191264180520473935898) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 10201333784) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 117661435084876) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818464) (lf 936825693675880460) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424567) (lf 1044949473765752868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3359091) (lf 130856380727406) (lf 1204359)) (node (lf 12148056197) (lf 954848891365916700) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575865442438) (lf 1026937271729553492) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130857656139978) (lf 891802890870751252) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046280383705464964) (lf 1053941278180196404) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 9150422829054728552500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965261) (lf 693629111150739464) (lf 7583965261) (lf 7583965261)) (node (lf 8121147447) (lf 7305703369191469744150) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 131950455947360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92484965266054652776169490) (lf 12214845494) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076770979996205891734) (lf 7674638242969750470664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 972868789714862112) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 9150539907251877609496) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 136353669906516) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 1071984267414585406) (lf 2483200005)) (node (lf 11745419427) (lf 9150395803058917769260) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 1080981566769725526) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332299202606) (lf 127555160375316) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 14362402902) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 8855355988668131672116) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 972886381230080022) (lf 25233924214) (lf 25233924214))) (node (node (lf 819738705199775878) (lf 7895909108658213191704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12349513906) (lf 1116992771199860790) (lf 12349513906) (lf 12349513906)) (node (lf 1558297154224275530) (lf 1044939576281907208) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 127555698163744) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 9150638986443679940632) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 14630764634) (lf 69823216672815) (lf 69823216672815)) (node (lf 65427854647335) (lf 828755799320117260) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260753) (lf 118759605223466) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 10201686040) (lf 1071975472529522768) (lf 1122313)) (node (lf 15637880999) (lf 117659287601196) (lf 15637880999) (lf 15637880999)) (node (lf 182524299550732) (lf 1035953265466703968) (lf 182524299550732) (lf 182524299550732)) (node (lf 62129856716849) (lf 127556636950548) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 15704342539) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 9150548929844295155764) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 8781343808202534502408) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884026638398) (lf 1044923084815204378) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 119307280507017) (lf 8043591147639215128600) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505339063) (lf 12483280954) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 999917873659625480) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 8486313007608072929308) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 131957099724906) (lf 1728707) (lf 1728707)) (node (lf 135805726941351) (lf 7453340366678639755276) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 1044939578966261808) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 127556637884486) (lf 286731)) (node (lf 10773348927599370608674) (lf 131951865233436) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839052867) (lf 1053954471447314508) (lf 5839052867) (lf 5839052867)) (node (lf 61030076801067) (lf 101165404733460) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017446539126980612) (lf 94567060471852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 100067638165556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 5682227753418909384712) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 828752501456273430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1116991672091082804) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 6272631663363885400096) (lf 3293449) (lf 3293449))) (node (node (lf 981870491076804746) (lf 131951596797976) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622839) (lf 126457528238156) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1071933684510261260) (lf 6913040483) (lf 6913040483)) (node (lf 3277117) (lf 7305703377987562766374) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1335435) (lf 3506547) (lf 7453376422963449479230) (lf 1335435)) (node (lf 125906229502117) (lf 1080949679992864796) (lf 125906229502117) (lf 125906229502117)) (node (lf 22012280840) (lf 8412697199984778100822) (lf 22012280840) (lf 22012280840)) (node (lf 1071985919098699946) (lf 936839987327189012) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 12214951990) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 792708304429285384) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 9060728928) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 8043744286519220420662) (lf 12148170899) (lf 12148170899)) (node (lf 119311441764505) (lf 855785093397463048) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277077) (lf 828759099197227040) (lf 3277077) (lf 3277077))) (node (node (lf 10537353356) (lf 8855401009271242670104) (lf 10537353356) (lf 10537353356)) (node (lf 104466155454618) (lf 125358687682646) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 6493974566855176880140) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7674755353052736733222) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 999917877820375110) (lf 11074117765)) (node (lf 15503581351) (lf 8043600165833586163756) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 1080983764853325914) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090799) (lf 114361557975060) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 927837190414745734) (lf 14630871130) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 95119165653132) (lf 954862083492184116) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 972859992011096072) (lf 14698586323) (lf 14698586323)) (node (lf 16712130777) (lf 972891878788300822) (lf 16712130777) (lf 16712130777))) (node (node (lf 963870385950048390) (lf 8486204919017992585240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307680295) (lf 1080963974583681078) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 972886380290555912) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 972881983854592032) (lf 3211553) (lf 3211553))) (node (node (lf 53328528744465) (lf 94568469331996) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732696719070564040734) (lf 16107044960) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407277777123) (lf 828759097855049740) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424597) (lf 7453376411968333201450) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10268778629) (lf 981868290710913048) (lf 1071978771601277022) (lf 10268778629)) (node (lf 15637815461) (lf 126455380754476) (lf 15637815461) (lf 15637815461)) (node (lf 14027432077) (lf 1080990361923141728) (lf 14027432077) (lf 14027432077)) (node (lf 16175194345) (lf 999913472794427412) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715081) (lf 16644104312) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8634058110177997701172) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 6493974564656153624584) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 8191120065332397817882) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278472) (lf 8855247886883911794712) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841239) (lf 8412679170193105797178) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451415) (lf 8781650052977196253192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 810733703289798684) (lf 3422871587) (lf 3422871587)) (node (lf 15235342531) (lf 16107159664) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 1044943974596919308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342687) (lf 1044943977012838448) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 999910180299456586) (lf 548899)) (node (lf 12148056227) (lf 8855355975473992138780) (lf 12148056227) (lf 12148056227)) (node (lf 6912925767) (lf 963886874932985940) (lf 6912925767) (lf 6912925767)) (node (lf 1630363545429098538) (lf 855771894291628052) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112710479126669) (lf 12080734260) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 8633895980591412068404) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 828739306377019400) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029715) (lf 119853210615819) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833297) (lf 117659958689846) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 8191102041038283653128) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 7305649331493499338784) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 8412634115505134338072) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 13691240524) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459523) (lf 828744804203675660) (lf 7181459523) (lf 7181459523)) (node (lf 3309887) (lf 936849888703545382) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3424633) (lf 8781541996272953114686) (lf 1597603)) (node (lf 1368103) (lf 6715425585324827770924) (lf 1368103) (lf 1368103)) (node (lf 58829174300739) (lf 981902374967394390) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856929871) (lf 792726996127137812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 1035927978913873974) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (node (lf 132505178579089) (lf 936823494652624904) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 999900282413105174) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517438318590189256710) (lf 125352782102539) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 8634040096878999814198) (lf 12550824099) (lf 12550824099)) (node (lf 119311374647448) (lf 118759604944904) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227927) (lf 972874287273082912) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 9150566928849641881624) (lf 4228128799) (lf 4228128799)) (node (lf 483373) (lf 136353804124246) (lf 483373) (lf 483373)) (node (lf 23891583012) (lf 7453205258689818394636) (lf 23891583012) (lf 23891583012)) (node (lf 3293515) (lf 1044949473899970598) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 112159246352395) (lf 972891882277961802) (lf 73735)) (node (lf 11879637157) (lf 819749698637578284) (lf 11879637157) (lf 11879637157)) (node (lf 8634058124478226456714) (lf 1026940570264436826) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 130854232637460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473613) (lf 1138784) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8855392017465150701620) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 5903651732698609958920) (lf 14430134467) (lf 14430134467)) (node (lf 16712016057) (lf 127557845565462) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143619768329) (lf 702645113209454616) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 117660227125306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 7674755336560062316552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178789) (lf 1044943975939096608) (lf 3178789) (lf 3178789))) (node (node (lf 10625756950164750401552) (lf 8855211860285916020764) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819316918) (lf 128658162139236) (lf 12819316918) (lf 12819316918)) (node (lf 131407277777095) (lf 891813890684928012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 1044957170749915178) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 1035911486239457304) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 11543756844) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 128651317035104) (lf 5436465223) (lf 5436465223)) (node (lf 16175194289) (lf 127558247759892) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027071633) (lf 981896874993221643) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1053941275965521972) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907479) (lf 7453205256490795139080) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 127555698114586) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 7822239225953552613400) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322647) (lf 981886979791339578) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099727) (lf 738667307118788620) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 118759605174308) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 7896044218846057807900) (lf 12013838499) (lf 12013838499)) (node (lf 15369609411) (lf 963882476886474828) (lf 15369609411) (lf 15369609411)) (node (lf 9076870067985174806694) (lf 972891878117212172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 1071975470382039088) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 127557308973136) (lf 1204357)) (node (lf 125906229436579) (lf 8486457122796149047324) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 981901273442500692) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962059) (lf 127554086502420) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 981883684142137396) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 7896044232040197341236) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 972854494452875272) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1044926383081701398) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029701) (lf 125351037239303) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 8191120055436793167880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211535) (lf 6494001599448057430048) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 8412670144302153367576) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341803) (lf 125358553464916) (lf 4228341803) (lf 4228341803)) (node (lf 15369789635) (lf 1044917586317459468) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 1071957877524906022) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 8781587032269226901566) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 8043591158634331406380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8634103164865969160278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 101166881308692) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 13690830859) (lf 1187975) (lf 1187975)) (node (lf 3288702989) (lf 12080627764) (lf 3288702989) (lf 3288702989)) (node (lf 131955422773392) (lf 1071931485487005704) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577650871) (lf 7674701301061115166742) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834835) (lf 131949851967499) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187621) (lf 8855419040162426601526) (lf 3557187621) (lf 3557187621)) (node (lf 136354006204568) (lf 7305766411889671651336) (lf 136354006204568) (lf 136354006204568)) (node (lf 3490073) (lf 891813892027105312) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 83571340214296) (lf 6375596059) (lf 6375596059)) (node (lf 368669) (lf 126458467762266) (lf 368669) (lf 368669)) (node (lf 127558718603428) (lf 972867688861040652) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440973) (lf 1044957170481479718) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122439) (lf 774702707851493400) (lf 127557845991498) (lf 1122439)) (node (lf 12416589991) (lf 8855274919476792344620) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 1053962168028708954) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 909835981346619412) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5435957257) (lf 15436144742) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 963869282746941492) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 7674539163777948139528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 6051252716781923729434) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954929289) (lf 8412490000317058220056) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957927) (lf 126456320278586) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 8781559980984648679432) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1044949473497317408) (lf 3309861) (lf 3309861))) (node (node (lf 10805805208) (lf 98966515908636) (lf 10805805208) (lf 10805805208)) (node (lf 5033746499) (lf 128658296356966) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 999900281742016524) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 118759605272624) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155211) (lf 10469212167) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 8043744281021662281772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 9150639029324633423974) (lf 6375989323) (lf 6375989323)) (node (lf 132506789224625) (lf 8191048005539336503318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 1053954470104891403) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1026919679543509044) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1044923083607244808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3482023) (lf 7674737332057157451802) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 112160387203096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 1035930175722487866) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967029966) (lf 101164465160204) (lf 14967029966) (lf 14967029966)) (node (lf 3309875) (lf 7674737337554715590692) (lf 3309875) (lf 3309875))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 15369609349) (lf 963882478899740748) (lf 15369609349) (lf 15369609349)) (node (lf 16175145191) (lf 127557845483532) (lf 16175145191) (lf 16175145191)) (node (lf 3424613) (lf 118760007991358) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 936857586492899398) (lf 286725)) (node (lf 55528894275619) (lf 125354795368476) (lf 55528894275619) (lf 55528894275619)) (node (lf 125358554235012) (lf 112158642536524) (lf 125358554235012) (lf 125358554235012)) (node (lf 1117024664621465828) (lf 118757322309652) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 11543085067) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432214152) (lf 9150638997438796218412) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027448523) (lf 1117021358905032810) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 1044923084546768918) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 1026938372113596502) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914795126800) (lf 9150639001836842729524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881991) (lf 6494001586253917896712) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 8191291202118238208026) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107974297) (lf 119860458373196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401457250336) (lf 118756651204620) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 127557845680164) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3391859) (lf 127558248497246) (lf 1335431)) (node (lf 15369412773) (lf 963856088607408156) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 9150621005030519259220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857656139946) (lf 936838887815544852) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980775231620) (lf 1080962875944468532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 837768495193604148) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 720650709317615624) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 7674638250666331865110) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 131948912312331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 7896125297933001785398) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061472918) (lf 972874285662470152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 1044926383752790048) (lf 3178773) (lf 3178773))) (node (node (lf 87971467575436) (lf 954846692342661144) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911211163) (lf 14228111444) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 7453178237092054122508) (lf 15772442819) (lf 15772442819)) (node (lf 3408201) (lf 972886382303821862) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1044946177512521798) (lf 9463472261)) (node (lf 12282290339) (lf 810742499382820908) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 1117010363788755030) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361574202983892762670) (lf 104465953177620) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 14362001419) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 9150503893848021368884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 7305586267904576503816) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 8191246163922941165590) (lf 25233924214) (lf 25233924214))) (node (node (lf 963853893275631750) (lf 8043483061248158040088) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148162724) (lf 1026920779055136822) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224275482) (lf 8781505937789120135176) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 1071957877122252832) (lf 3293467) (lf 3293467))) (node (node (lf 53328528793625) (lf 1116976278928293912) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216672799) (lf 15301640288) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219142) (lf 7305676342096147333132) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 999900283755282474) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1677795333) (lf 918817895927611416) (lf 1044957173300052048) (lf 1677795333)) (node (lf 15637733513) (lf 119858310889516) (lf 15637733513) (lf 15637733513)) (node (lf 14027432139) (lf 1117018059967332448) (lf 14027432139) (lf 14027432139)) (node (lf 202317723713616) (lf 936859778536783892) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 963869284760207412) (lf 11879702699) (lf 11879702699)) (node (lf 22817710100) (lf 6051252706886319079432) (lf 22817710100) (lf 22817710100)) (node (lf 2040049) (lf 7305649328194964455450) (lf 2040049) (lf 2040049))) (node (node (lf 119309428007063) (lf 8412526029114077249560) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 7896125300132025040954) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690001951) (lf 127557845450760) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 8633886960198017777692) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 136355146301546) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 7674737324360576057356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 7674737344151785357360) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 1071965575314260038) (lf 548875)) (node (lf 10773348923200854310916) (lf 136349911810076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912794691) (lf 9150666036628746534988) (lf 6912794691) (lf 6912794691)) (node (lf 61030076604459) (lf 855768595756695572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136196747268) (lf 12080021511) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 7822239241346715402292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 5903588682303826657288) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7305649325995941199894) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 117656804900950) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 102266795671606) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 7453232278088559411208) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 6493992592248802672672) (lf 3178765) (lf 3178765))) (node (node (lf 981886983818403978) (lf 136349643374616) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 136901614297241) (lf 128656551526476) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 6051207673089068548108) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 855785095410728998) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7674737351848366751806) (lf 1597579)) (node (lf 125905692565637) (lf 1116978477548699676) (lf 125905692565637) (lf 125905692565637)) (node (lf 22012362760) (lf 8634058128869695373398) (lf 22012362760) (lf 22012362760)) (node (lf 1957999) (lf 118758396182548) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 954863185621057590) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 119858847760436) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 101164196724744) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 909828289865531414) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 8456503307) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 963870382258569270) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 891813890416492552) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293461) (lf 7010555469509138186272) (lf 3293461) (lf 3293461))) (node (node (lf 10738704524) (lf 9150548914451132366872) (lf 10738704524) (lf 10738704524)) (node (lf 104466155389082) (lf 126458199326806) (lf 104466155389082) (lf 104466155389082)) (node (lf 23891583074) (lf 828750301761896460) (lf 23891583074) (lf 23891583074)) (node (lf 3195211) (lf 1044946175365038118) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155205) (lf 3506559) (lf 127557845958726) (lf 1155205)) (node (lf 15503646887) (lf 819749696624312364) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 1117012562409160794) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058063) (lf 14497021972) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 786439) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 8412670159695316156468) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 8191291199919214952470) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 8633778871607937433624) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 1116992771602710582) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 1044939577892519968) (lf 3244321) (lf 3244321))) (node (node (lf 10625473221738958618640) (lf 7822194192156302082076) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 96114251522628260181950494) (lf 16643981408) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108608643271) (lf 7305703363693911605260) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473749) (lf 7674737340853250474026) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10268844169) (lf 83571944194072) (lf 130857454731374) (lf 10268844169)) (node (lf 12416491657) (lf 128654404042796) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 126452293746784) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192074449) (lf 127557308121108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456905) (lf 16643981323) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 8855419039062914973748) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470487) (lf 828750301493461000) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227907) (lf 7305703371390492999706) (lf 3227907) (lf 3227907))) (node (node (lf 972865490711134344) (lf 9150395792063801491480) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 8634040099078023069754) (lf 100617327796375) (lf 100617327796375)) (node (lf 105784551419033653416149022) (lf 675616911396077580) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 7674638258362913259556) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 16644030584) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 7674755338759085572108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 7674755358550294872112) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 127556906319946) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 9150503880653881835548) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 8634040113371674230868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545428901930) (lf 891800691847462932) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 918833289090400308) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 819754096684089396) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 7305541231908302716936) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 46730922074131) (lf 1053962166686400523) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686353) (lf 119858981978166) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 1044926382142177288) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 7674584212968361459744) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 8855355973274968883224) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 117661971955796) (lf 16711622809) (lf 16711622809)) (node (lf 7181459491) (lf 7305586270103599759372) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 118759605190694) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 972891881472655422) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 98967589650476) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 1053959967663194198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 891806189405683732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647215) (lf 12482723847) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 128654940913716) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422773452) (lf 118756382769160) (lf 131955422773452) (lf 131955422773452)) (node (lf 16712130743) (lf 127555698081814) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546404981246148614) (lf 125353654730852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 9150548930943806783542) (lf 12550824083) (lf 12550824083)) (node (lf 1117012018962530456) (lf 999900281473581064) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3277079) (lf 1044931881311010848) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 981868290106933272) (lf 6375612447) (lf 6375612447)) (node (lf 483357) (lf 14362329174) (lf 483357) (lf 483357)) (node (lf 15638241507) (lf 7674566187574735667212) (lf 15638241507) (lf 15638241507)) (node (lf 3342667) (lf 999917875672891430) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 117656804573195) (lf 8191291228506517274698) (lf 188423)) (node (lf 12416508069) (lf 102266124582956) (lf 12416508069) (lf 12416508069)) (node (lf 8634058123378647646346) (lf 8634112174264247173210) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913796814) (lf 891817184522125332) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 6125012661583527231496) (lf 14430134419) (lf 14430134419)) (node (lf 16711884985) (lf 1071975468637208598) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619751945) (lf 6641602569237720039448) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 119859250413626) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 972888579313844232) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195173) (lf 7674755349754201849888) (lf 3195173) (lf 3195173))) (node (node (lf 88521223381137) (lf 9150359765465805717532) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819316910) (lf 131956697071716) (lf 12819316910) (lf 12819316910)) (node (lf 131407277777063) (lf 909828289194442764) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 8781650071668893925418) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 1080947482513244184) (lf 221195) (lf 221195)) (node (lf 15637881009) (lf 8043699245025388494892) (lf 15637881009) (lf 15637881009)) (node (lf 6376005711) (lf 1117024657037197408) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 130857453862932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 112156629106695) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1080962874132398132) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 7674566185375712411656) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 1071957876719599642) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454280) (lf 8855256894083166552088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 135801968320663) (lf 8634058113476532584506) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177982670) (lf 747674506507747340) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244337) (lf 127555698196516) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 8412553052910864777244) (lf 15235063971) (lf 15235063971)) (node (lf 15369674947) (lf 8412679180088710447180) (lf 15369674947) (lf 15369674947)) (node (lf 132506789404901) (lf 8191291194421656813580) (lf 132506789404901) (lf 132506789404901)) (node (lf 3514795) (lf 891817192172601406) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1071971072872398928) (lf 1335429)) (node (lf 12148121765) (lf 8634031075386093895708) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 981901275455766612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411962027) (lf 765702099425329172) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 98965106982964) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 8412553066105004310580) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223439) (lf 8190984947447971807240) (lf 6510223439) (lf 6510223439)) (node (lf 8523817079) (lf 6494019608349008805910) (lf 8523817079) (lf 8523817079))) (node (node (lf 46730922074117) (lf 126452897726560) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557187619) (lf 128655075131446) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 828759097586614280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 8486457120597125791768) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7305766428382346068006) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 999917877283504190) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 810742497369554988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 1026938371241181270) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 891809487940616212) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 7822338320538517733428) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422757008) (lf 5682272789415183171592) (lf 131955422757008) (lf 131955422757008)) (node (lf 1117028512710705334) (lf 972881983183503382) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118207768879251) (lf 6346382606463792283672) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 9150566945342316298294) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 7674701293364533772296) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 936849888300892192) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 9150611964845915668504) (lf 4228112407) (lf 4228112407)) (node (lf 1423169371576303644) (lf 128657491050586) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1892455) (lf 828753600296828940) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7305703380186586021930) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 1044957172897398858) (lf 1237127)) (node (lf 11879637129) (lf 837764097147093036) (lf 11879637129) (lf 11879637129)) (node (lf 182524299550794) (lf 9150666044325327929434) (lf 182524299550794) (lf 182524299550794)) (node (lf 1080995317645164718) (lf 936857579513495572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8412679166894570913844) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 972862191034384392) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 828750302701420570) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349911) (lf 9150359763266782461976) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 128655343566906) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 972891877848776712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 999917875270238240) (lf 3162407) (lf 3162407))) (node (node (lf 10805805200) (lf 7896017197248293535772) (lf 10805805200) (lf 10805805200)) (node (lf 11880144581317376917571) (lf 131956831289446) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 131407143526567) (lf 127555697999884) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 127555698294832) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1269899) (lf 10470088732) (lf 1269899) (lf 1269899)) (node (lf 1044936280432230564) (lf 981879283209945132) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449731147) (lf 9150666050922397696102) (lf 7449731147) (lf 7449731147)) (node (lf 16174948529) (lf 828750302432985110) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812111379) (lf 112158642372619) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672337) (lf 8855473082258443518004) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248573974) (lf 8781370829800298774536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 972886381498515482) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 116558433779736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 1053944574500405306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177982670) (lf 855760899175251980) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391797) (lf 972886382169604132) (lf 3391797) (lf 3391797))) (node (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 15369674885) (lf 981896875395989580) (lf 15369674885) (lf 15369674885)) (node (lf 16712016103) (lf 1044957168736649228) (lf 16712016103) (lf 16712016103)) (node (lf 3457381) (lf 999903583229689918) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 118760544862278) (lf 548869)) (node (lf 55528894341157) (lf 126454307012636) (lf 55528894341157) (lf 55528894341157)) (node (lf 125358554316932) (lf 8486529206778466173004) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925227) (lf 999881586956746772) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1116987274044571692) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1117024657439916144) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 6272631657866327261206) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1035945571099918422) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497424) (lf 1053941277307781172) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 135804653084887) (lf 828753600028393480) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227913) (lf 127557845598234) (lf 3227913) (lf 3227913))) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 13690994764) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556703776) (lf 999876089398591500) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391803) (lf 828755801064947750) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1071978769453793374) (lf 1597575)) (node (lf 15369281669) (lf 981870487116922908) (lf 15369281669) (lf 15369281669)) (node (lf 5436399625) (lf 1080980467258097748) (lf 5436399625) (lf 5436399625)) (node (lf 130857655943338) (lf 101166210138132) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 112162266251316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395921) (lf 738665108095533064) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800663) (lf 972874286601994262) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840616371454885892) (lf 136347495694343) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550840499) (lf 8043699250522946633782) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 8191147077034557440008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 7305676353091263610912) (lf 3195157) (lf 3195157))) (node (node (lf 10738704538) (lf 8043744270026546003992) (lf 10738704538) (lf 10738704538)) (node (lf 102816351084699) (lf 119861129461846) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 6051252709085342334988) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 8191246172719034187814) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 8781560015069509140550) (lf 11074084997)) (node (lf 15503515811) (lf 6863008545114027376684) (lf 15503515811) (lf 15503515811)) (node (lf 129207314784459) (lf 1026940568519573594) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 108863999754260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 14362435670) (lf 1695879) (lf 1695879)) (node (lf 96768634470564) (lf 7896161325630509187124) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839151171) (lf 7453160220494521352200) (lf 5839151171) (lf 5839151171)) (node (lf 3080313) (lf 1044943975268007958) (lf 3080313) (lf 3080313))) (node (node (lf 7896026202252887867526) (lf 702645111196188696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12349513892) (lf 1035927978309894198) (lf 12349513892) (lf 12349513892)) (node (lf 1558297154224209946) (lf 7453376393276635529224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326235) (lf 7305766425083811184672) (lf 3326235) (lf 3326235))) (node (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732412989545260630046) (lf 15435874400) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13208400242012121219110) (lf 7453250294686092181516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375445) (lf 127555698245674) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1677860873) (lf 954846692946640920) (lf 8781650092559614853200) (lf 1677860873)) (node (lf 12416589989) (lf 11543511084) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 125352782102624) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723713584) (lf 127556905418772) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 16107044875) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 981883681256456244) (lf 11879702695) (lf 11879702695)) (node (lf 14564368595) (lf 6125039683181291503624) (lf 14564368595) (lf 14564368595)) (node (lf 2031856) (lf 828753601236353050) (lf 2031856) (lf 2031856))) (node (node (lf 119307817394313) (lf 8486313005409049673752) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802102669463) (lf 8043744288718243676218) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701903) (lf 1071975467697684488) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 7305676355290286866468) (lf 3326247) (lf 3326247))) (node (node (lf 6644080675) (lf 8855247889082935050268) (lf 6644080675) (lf 6644080675)) (node (lf 13624729795) (lf 15704506474) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 972886380558991372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 972886382974910512) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3260783) (lf 936859785516154954) (lf 286739)) (node (lf 10773348927598900822020) (lf 10470015004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839118407) (lf 1117004866230616140) (lf 5839118407) (lf 5839118407)) (node (lf 58830516477995) (lf 891797393312530452) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 12080701492) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 7896026217641687826484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 6124949611188743929864) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7674584207470803320854) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 117656200593419) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 112162400469046) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 7674593206973476683784) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 828752502127362080) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 10201579544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 131955086458956) (lf 12416622745) (lf 12416622745)) (node (lf 6778806339) (lf 6272568601973985820684) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 891813892429758502) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335443) (lf 3375481) (lf 972886383914434622) (lf 1335443)) (node (lf 125906229436549) (lf 85770363469852) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 127554489204756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385031) (lf 963870384875814966) (lf 385031) (lf 385031)) (node (lf 3288703019) (lf 12080382004) (lf 3288703019) (lf 3288703019)) (node (lf 101553901350691461298487312) (lf 891787497707831304) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986667575) (lf 936849887629803542) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 1035953267681312868) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026649) (lf 909828288926007304) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 102816283967642) (lf 128657222615126) (lf 102816283967642) (lf 102816283967642)) (node (lf 195719848542244) (lf 7010483400919983849484) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 972891879862042662) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1351813) (lf 83571943604235) (lf 1044957172628963398) (lf 1351813)) (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 119855223930970) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058031) (lf 122058139484180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 1106016) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8486457135990288580660) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1044917586049024008) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 1044949472826228758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143619768341) (lf 8855139800492854706200) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1044943974328483848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 972886381901168672) (lf 3277089) (lf 3277089))) (node (node (lf 87046200935750735069642768) (lf 7895981168451274506268) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 1032288) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608643239) (lf 8191147079233580695564) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490133) (lf 972886382572257322) (lf 3490133) (lf 3490133)))) (node (node (node (lf 684626317392527492) (lf 1026904286984699928) (lf 1071984269562069086) (lf 684626317392527492)) (node (lf 15637880997) (lf 131952938975276) (lf 15637880997) (lf 15637880997)) (node (lf 1695823) (lf 1080992560946430048) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 1071971067906097172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940553) (lf 1032203) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 9150566944242804670516) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 7010483398720960593928) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 891813891624452122) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454294) (lf 810731504266543128) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015642742935) (lf 9150548933142830039098) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 693631310173995020) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 891813892295540772) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 8412670172889455689804) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 8191264172823892541452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 972891880533131312) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 118761215950928) (lf 1106053)) (node (lf 99517413499043) (lf 8043735265026314502172) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 9150548947436481200212) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630361895557480490) (lf 936836688792256532) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 918833289358835764) (lf 95118293049477) (lf 95118293049477)) (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 7453115184498247565320) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 1117012563415990362) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 12214599734) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 8781397851398063046664) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 972867690203217952) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 9150503878454858579992) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424628740248) (lf 119860995244116) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15504023779) (lf 7674521151578461880332) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473785) (lf 8191291221909447508030) (lf 1089541)) (node (lf 56628540137507) (lf 7822230229749414133804) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 1080981565830070358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574823) (lf 999892582073188372) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 12483354682) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703013) (lf 131953475846196) (lf 3288703013) (lf 3288703013)) (node (lf 114912791199888) (lf 999873890375335944) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577781975) (lf 1071957876451164182) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279848181766) (lf 1117019160485757030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6863008549520194945170) (lf 963870384271835190) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117012018962530456) (lf 127555697967112) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3293463) (lf 8781442900588476366880) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1035911484024815640) (lf 2080595991) (lf 2080595991)) (node (lf 434221) (lf 14630518874) (lf 434221) (lf 434221)) (node (lf 15369789605) (lf 1044923083875680268) (lf 15369789605) (lf 15369789605)) (node (lf 3375437) (lf 127557845696550) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 9060483083) (lf 1044949476315889738) (lf 319495)) (node (lf 11208532105) (lf 7822257251347178405932) (lf 11208532105) (lf 11208532105)) (node (lf 8634058124478159274122) (lf 8855491117547673960538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913796782) (lf 936853181466918932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 954862085505450036) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 828747002958528520) (lf 14698569923) (lf 14698569923)) (node (lf 136904835801273) (lf 1044957169407737878) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261025489527685140) (lf 94568200896536) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 12483035194) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 8191264170624869285896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227941) (lf 972891879459389472) (lf 3227941) (lf 3227941))) (node (node (lf 88521156264080) (lf 774704906270769180) (lf 88521156264080) (lf 88521156264080)) (node (lf 12819284142) (lf 136354743648356) (lf 12819284142) (lf 12819284142)) (node (lf 135805324288199) (lf 936849886958714892) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 891813893100847152) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 1116976279532273688) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 9150503889449974857772) (lf 15637815433) (lf 15637815433)) (node (lf 7449747535) (lf 131949851967584) (lf 7449747535) (lf 7449747535)) (node (lf 16175145169) (lf 7010456384819777716246) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252833928) (lf 112159246516300) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1116991671688233012) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 972865489569316872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 8191210137324945391642) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9150566947541339553850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062742) (lf 765688905285664780) (lf 14967062742) (lf 14967062742)) (node (lf 3260721) (lf 1071957877390688292) (lf 3260721) (lf 3260721))) (node (node (lf 11476983971) (lf 8633913981795782049820) (lf 11476983971) (lf 11476983971)) (node (lf 15369674957) (lf 8634040108973627719756) (lf 15369674957) (lf 15369674957)) (node (lf 136904835916005) (lf 1044949472155140108) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 909831590682116158) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 122060287705182) (lf 1597573)) (node (lf 11611185285) (lf 8855392004271011168284) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 116556689047636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 792723697592205332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 98965375418420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 8633913994989921583156) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 1044912088490803208) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 828759098526138390) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 128649974775819) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 131953610063926) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7010555456314998652936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 7305658338692754096160) (lf 3260687) (lf 3260687))) (node (node (lf 2214830101) (lf 8634031073187070640152) (lf 2214830101) (lf 2214830101)) (node (lf 11584834533905444192282) (lf 128657088397396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772475619) (lf 828747003226963980) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 1044939578295173158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 127557845893182) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 8633886968994110799916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 9150639020528540401750) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 936845484885409812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 7896125296833490157620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 6715317487938654404632) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387137825643986964) (lf 981884782781349942) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 972881982243979272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 118759605141536) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 9150620972045170425880) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 7305658327697637818380) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 891813892698193962) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 10200743943) (lf 999917878491463760) (lf 1368199)) (node (lf 15637815463) (lf 112161729380396) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104460) (lf 1080983765792981082) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1076488969238724782) (lf 118760543928340) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436088337) (lf 15436177510) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8634040095779488186420) (lf 4228243495) (lf 4228243495)) (node (lf 22817710162) (lf 8191047997842755108872) (lf 22817710162) (lf 22817710162)) (node (lf 1720444884563640382) (lf 7010483408616565243930) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307817394327) (lf 6715425574329711493144) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 8191291192222633558024) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 127557845647392) (lf 3211559) (lf 3211559))) (node (node (lf 10805772432) (lf 8043591149838238384156) (lf 10805772432) (lf 10805772432)) (node (lf 1630403) (lf 136354877866086) (lf 1630403) (lf 1630403)) (node (lf 127008828350631) (lf 1071957875780075532) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 1071957878195994672) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1400971) (lf 10469212171) (lf 1400971) (lf 1400971)) (node (lf 1044931881714614408) (lf 9150566939844758159404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 1080990362862747750) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 7305631311597431685142) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879504) (lf 9150620987438333214772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110882003) (lf 828752500516749320) (lf 122610110882003) (lf 122610110882003)) (node (lf 3547567) (lf 8191246166121964421146) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 117657945423896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 102263037886522) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 891789696731086860) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 8191246171619522560036) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 125358554316994) (lf 8855419052257054507084) (lf 125358554316994) (lf 125358554316994)) (node (lf 16175145189) (lf 101165136265236) (lf 16175145189) (lf 16175145189)) (node (lf 3506533) (lf 127556101013566) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p40168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ea3dac7950f691cf641e873ca31b122c2364765802a46343b251e981f6053c09851e780fa476a8f2c031003610128f1c13b022145fe8bf828ea11f01fc84750978092425a88ec2f10cbd02de05b8663223908f602b823ca3c30ecc4f8406f80b601ba8efc0e108ea02da38fc71f016d465e02b9196a3bb03d424380caa3b703d48ecc4890195475e8b4808aa3ab0c34065472b90221caa8e9c07722ed474639f879aa39f0e241bc51cd80be176421151cb85560bfa38dc0b70f5a1c6a8d8c3db236130b662d8c490ac630b28a6d14d016d448616c9120a39303d48e251c78f361eb641f87aca38b01fc17280ca88a7020422951c38626032a8a7c0b7229e04ca22bc08108ad470602f82e7019546f60dc8075237946fe1a79132a37b03fc8ddc34f22ed46e601c808a8edb1c1c3b651b78966032a391c723016d46d636d83cca367014c0a98132a363183421d51af8e3202da88ed11d060d448e891823c904b2104412868a8e2b1c543b251ad87822d528d4c053235146ae1ef841ca35300f403451a782a6035c1699132a2b7014c8a4513380a6456c3f487650476003c0029132a2b7014c385873722b545368a6823e87971b6c1e5519781fe06dc03b839d069e05ec8cb91a58e661d0289dc015016e44ec375476f8fd21dba8a1c07f2285468e06484baa34301742848144a33f07c416447a38f2a1e8a8b4d169016d467638d80b6a27b0e7405b913d02f5466e8bd81cca3331c1c388519781fe04c2145c39d05154656262855d0a89464e17483d4a32301dc145518f87622d723c3c8410f0d45c63b787158fd21c5250ec69d0abe1e124cfc07b01ce0b0c8b846f78dee1f124b4c99f12d22b4408c89e4933f267c08b811f1439267e4cf8121129946363f486f0a22b130c88a46fd8dfa1f3a8c5c4bd0b05462642387dd90821f72419c83510651c8639080b6a30f1f643fa884c8f9321043e451858d4e158c3704843908a210c88547278e4e20fc38251838916032a8c0c4970af1459e0719166a2ff02dc89d876a8ed320f43b4517d83d217041204761905a1d828bdc74d0e0f20b4383517380ae45ca8bcc153039945de02a80b7229e04e28bac0f303bd45ce01d80688e1f20fc38751718096027a8afc07700ae07a48af828d0ebe45be41f876aa29b45343b0516d80ae457a8b5c1af032e02dc04491698e3220f4386516780f6011404f51658f461bde05b86f70e451c7638e80b68f3b20b43ce51638af214728b0c7650fd21e828afc1e9047945761ed84f10829456e034800302610c1618280b6a2b3021c17f91578e1e455641f8772a2a702048a8c48501951de63bc80b68e6720b4399514f8e664536416871c8ef31c7c8608130860b1c8418286f38de61de2397c83d0e5d452e02a803d01ae054c8a4c069103b02dc40e87028e8720443a1512fa1920bfa3aed12f0eb9451e0db8130a28b20f43ae473f907e1cfa8a1c1f1055145060be913f816e44f639f913b907e1c6a89cc749039d44de06e9135839a02dc40e8748831b01f40c647358e6a20443b15133826201a4898c72f225f20f4381512d8e9644ae41f8726a253037488f50b3810242ca893c6f30ec9449642388079082201a891c765016e1bcc390419180fa0642890c1e9047506460838190a23f0bfc05b911d8ee2207641e87188df71bec40e511b81c601ba88cc07d0321445e290852309264272842c69d21091e1625490d68dff1bfc3c241fb83f207ec34c511589c2444e3e786c50dfb1bf441c47018e02210a888c1c70b05443e09f837ca21b1a7c360510b8d3a1b823bec8410ef91c06380882f0d894426355841309ed441e1928342a20b0f54881c0c90af5440634e86c4a1ff132429484e8a1fb1aa43704781908a1e021c9c32707260d0a87dc5810f9221043f750f983aa069a87bc1c3034d43d62628544a1e7132429584e8a1e30e3c877c327068543b60978354904f209c34547cb906a1f2a875c10d0d311cee37e873a8fb71f1c3c1c8450fb51be637c878306a943a627b87c70fa721143e950e787560eb419982a2a1cb1a64871c02f006216a2870c1ff05e20a8a86fc6af025e13e286ec2ef0541436e17682a2a1b31b743328843108a205a86bc6c121ab160425ec833106a1fc225ac4b5017e12f2869c4c109bd434600d80310801433e0f981f1075d43361d583af00fe07c417782a28a23145c28881108a4b0f9c29250cb810212341f38456a1931d7441e87708f1b20f43c650c7817e0762862c061083e1adc20e50c38f3e43064088734a17f107c85ec5cd0bae1a6285dc327068142e606180c7006942de0f981f50d3142d6030848d083942ce2478456a1631b5c0b4853aa15f125c06550ad8d1a1a4c29050ab8d621b62854c0eb00b6059c03747e5907a1f92853c0bb03b9429624484baa14703c418b50a185d61972292c081091a113a28fc5250d1e147a84ac08107c2425284fc487213b01841ef841ea137121c25d5099891215e284bc05b01de01ba84ac465090a113a849c48708394246117821b0069423e17882a4a11b07dc150508b8d8616bc844c8310ff321043fc508788621522842c6c30dbe20bc841c8451085420635086c4a0ff043c0c5507d8d461b1283dca0b076a2d7a83cc3bb14dd41de26684cf006941d60fb82ed04a141ce2ae84c50a8541c625184a91805) (ReplayFast.packedGroup 6 0x1f242b192dd8fde160296dc1850aa94b6625e86c4a5af167401a52d58abe151a969c8390d894b4617783d4a59f20c436252cd843a0d12965c59d0b3600d2964c49b0b014b1e2658552a3870c2c8e152c585361892961c5990b754b0614d83a8a57f1ef43f052bd864e0ea295dc1f105454ae603c807308bd4ade03c807725514ad630b92b38d824ac6419880888bf129422f52afa32a4ab63ef92ab90661b12954c58d0c2d4a9e2618548a54b0bbc1d283d8a547015c3d0879d224e4a8638e800b0479490e03c847d0f5507360e69243010d3bde02680a09d7f0f8422b4e779cee06dc75f4e77a54239dc0df8ef6a54306f40dc81c11cf54a7e07981dc9d7f06ec0dc8ebea53b03cc8ec50c380aa13c441490c302714a6e397870ca533067404352978b3e188a94ac2d50e421e4c1e352938ae64a462688552a51f041c0c4528d8a9a41fa945c0bf017a486c944c59f0cb547ee0d991faa50f0e240a55285837a0d3c098521785b207a490b52838312063408785528ecb1d9411e5281813a06a293fc675097547de2d391f6a4fb176c2f08698a4f716a434c527985d20c5a93bc3eb07d21a6289ec07705b644f28bfc07705b60e748bf4ff7869e03ec890873502613ab67568ff6a4eb45f42005273890e107a938c33d024546860b291a08ebb078c8d4875d047549be1928340a4db124c212526b88ea1eaa934c3df0a1a424a933c2eb0ce60c5a932c6610c8144e63979138a4230b640f4807700ae4842931c05d0195498622c8088a4bf033c01c8068a4bb032425b525b8cf612ea92cc39d037205ea92bc3d524ab0f5c19683aea4a70ba48ed525181da01ba927c65d0cb6167c314524d8c92032a925c04f0801492602e91fea48f16f420f5245839e0224921c70f0e9549068be8404a47f125c90d523d86e60dac34c43dd87ba1e22857c2f7215d48ee2cc8628a4731ca438852378b3e17ba91ac677097545ee8bd81cea4670f7c282923189261072917c0bd03bd48b622c84008ddf04cc86086eea45319dc914522b890e12da914c0e50975489e2ac857ca44b1c0c8b9522387be1002910c0330805485e8b987030ed2485a90fc4f1027148763d59138a4370bdc32e52118e42449c3b79210a43304cc8d2817ca42f0abc14652158c5216642d38230a4270aac051521184760a3c1a491dca41f42dc118520d892a4272905c04d013d011e023806ea4130bdc1ea52078b7210128f4c7d90d1547761cc83d0a3af1c1c03451bd87be100a8dcc0e908d6028a8d9c5b923630f7c20251af835e06540aa803b23f5469e8988068a2fb0f941f18698a2d70bdc1eb515f8fe616028a5c0d300820ae48a5515d81e612da8a3c153228d45661d88122a29b05340ef437f8ec208ea1bbc3770d220dfa38cc0e10e31452e0399158a24701cc8eb50bf80ae448a83cc05722992116068916a9083018485f483f8362452a145c077051520f616a8306906b01e48d8482d85be46f2415c05922f920a623d915c904f06c48f4482380c2477240fc1b1236520560d891a6902701cc8dc481185b2457a034c05300d105ee03a817a8477015c11d408b80e6022a046c07301190a3603b828c82fb01d40be417f80ea05fa043c073010d10de03c8436882b016420a424180ae090211fc057047d04e602a813882670154099413580aa04d209bc055026d04c602a8130886b01e421a443980f210e2044c0730111202e252845c851f01dc147443b80f210ea402d07914151fee41a88268faf20d43eb47f5906a1fea3dcc8410f711bb641686ec8eaf20b43ab4729905a1ca23d5c83d235d1ba641e86e88f2f20f43d5477f8f2e1dfa3f9c7f50fe51f8e3fa87e28fb31fd43ec47cf8fea1f3a3dfc7f50f7d1ea63fa87a887bb207c1ee4803903e202a400c81f10051ef640f87bc8f4f207c3d347fd903e1ff23bdc8450ef51fae42288048fd3211440047958f2a20523f3c7950fd51f163ca87c486471fa419147998fd2204a3adc7e90eb51bd640886f48f1720443f3474f90221d3a375c83f0dd51d5641f87548d1720ac345478990521a2a3bdc8230d150f763cc83dc877b1e241de46f58f160ef2191c77b0645005637a80148de31bc400a46ef8dde0052376c6ed00291bae37580148dd31ba400a51fb81ae014c8fd5205873a06e416d83c6a243015c890514781fe01548a351f9835e47e28e6c4872399438603f90e0a1b701fc86d50dd80fe4372849c0612125426e077909aa40703cc852444f8102113a052c07b0149028e03d80a288a30204228445581021152128c05f04a10aa603f82a8854301fc15042a380fe0a8a152c07f0549423603f908c854f01fc153441f80c2107a0a1c05d0285052602e8148829701740a540a180f6028204fc07b013d051e02e8146828b01740a2507f80fa41fa0c5c07d0315062603e8188831f01f40c7442180c21082211c06108451076030841ca16b0f9c85a5201809242a283ac05f20e947fe17b9182a3fb01740ae8142a3f7466c03451f980ea03f40ca817aa3ef169401a517381b245ca8fac0e503bd455616a80dd05fd1dae8aa876aa237011402d911aa3bf16e420151ab80c246aa38cd1df0afe1c6441e874903a147ce0118031083d10960308424a3e303cc25d51ef8e661e428f6c5790af647ae26885588f271fa43c94ead9f220d3c7564a7b8ac6)) (q (ReplayFast.packedGroup 6 0xd3c6a04fbb9a6a3acc0a88e4e920f3eec82785c120dd22b63688861072a14b429794612512241c45688b2920f4a24063852d0af6519c46d86ad0826241a944c0c7018a018402f86b10bde17c43729288920f031c2bd805f121a240c48385810fda420c36e85c11f75519e0309008a8cb1b84a31d15f10995186062805f00ba0ddc35a837d28bf0cb41ea545d830a069aa2dc05d28b3054c0aa8e08a8af11ac0d6545582a605547014727824a1c9c034545390e6104c434544d80be0174192837c915f017402d8eaf1a62054c79e48ad916222bca2688aca8a3018402f944f8b2e17baa26c4c1221216043e987eca7c7031c05d93e2a897047c99654498f5a45bc3068835051e14f41cc9118a88f187c31085e8a88b0b4c85f54438d261a5c1005441821a069aa1fc32d075550f60f1943b85c208f2a1cd0b9083d50de24a841ea86b02fc0af81dea86719442cf85e8a86302fc05e865ea85f11a4a16c3e1089d50ae07881dca8530b5c069871c8a9b153488c47b3886e19043cc87b2a84f14fc0bf51b583820b8c8da5425836e03fc09c542380aa06fc390542181ca068c04f541f89a650761f78698a8370b64120541985ce0afc0fb82a2a82f06f409c5415887e4a4a90cc1b701fe06540a79218959b170450cc0790c1a07a485f823d10221d9c17e87950c81266e248861b07de11424b2c9651336252408f8a189337045c090899a92cb25944f081191599504e02e81450052032aa08c831281f1fe42d647d189921dfe35d86988d0f13943e687d10ffa1dfc2d88687067d50362c685aca8170e14883540989a2154c98a8526a80f157ca0386850d06184489286dca80f157c99b93f8a80b1a142d8540388ba50063df87fea61b16ec027930ca7ff110423653fd8c6216349898610a7f70cac1a253f98abe150a9fbc09d05914fd617d8666a7e73e1c7c8860d1f354fc63fa881aa7df01ec03f822b05954fb610e8346a7d73f1c6ee82b11fb94fa6040807b08d94f9e2518664a7cb020403e8556a7c719b425d53e1a1061b7a9efc02d003210129eec68b27b71f3c26f53d99c22382c0cb8d7aa7af01ec03f82c8a7ab11f49e9c6430f321c829e8c3c121094f3e2188542a79b130c27053cb810201f476f50ed8d5e43b29ddc4310c2d3b7e26585589c2701ec03f82ca8b97172c34c4da1843a0b2a37fcda10dfd36be35193ca9b434eec709819b1b5d1be637c88488dff368476f43558dfe0d529e5c35510771b1437fc6ff10754f2641c907ca78f12ec23653c58abe15129e1c08100fa47aa9e0c07b00fa06a29dfc07b00fa06aa9dec07b00fa057c0d24e0d8ff621226d0ce0d033a36829ddc195032e35f29dcd13102614ede02680a2a76b1a0434284f6a22f04fc2649116a76707f40ff8698a7631a640ff83aea75f1f743f78582a75b01dc1688720a75711e41ed8415238e10ea9d4c05703c61ba29d3c47d07b6170420a53a581fe453a9d1d31f08ad4e8603c847b0f554e7e16f81c10e394e7606980dd191908260f18208a7370e940c453998d4a1b7a9cbc0f101954e5624a8422a7270b9415e939183e20a829c7cddd007e3942421c843105d4e368368fb70b8241329c5c4c30a894e262d98515a1121b0a1f5c4d30a2a0fac34c537780ba4dda9c3c4d125b54e162c685b0a707013c9205381a6da032c03e83aea6ff09bc1a2537d8cce4dee37d8836a6f346242a2537780c2147a9bac0f301ca360a718c2d305ae38c29b9c03908b602229afc5e504a14d769af935d03bd4dc60db80ff02f5475e8eb8710a6df4664043529fa34e04ca930c0cf00724a7c25b819324c14db603f82ef01954dae84a8d80a6c30364034535f8d2e05a4348815d0a424d74291936b06924da49af8333066a0e849b4916b09261a5403d862526c14dae1a483d2a6d30e8c1e9536781f603fc6b75365821a44629b0d36123d94d8e3758704a6c3018424983e708a200d404c81dca6bf06ac0ee535d86924d6e05e83d6a6b300ec034514f80aa453a9abc1b702f64694099476d8eda46429aac2b126a707a48c85351809e00d29a7c5a1269b1ae434c534b817e02f432d5349812a0b223b5c2d105fe1dac8c8428d85a20794156828ca2af455c18153478cc60c1a9a2c10702954d0e28293418926108a98ac48d2629381e7028e070a0a380299fc3a521b94cf62c087ef0fe21f2441984e10d061b0299dc61326730efc14383a8a66f1f8c42687e1100618c430886810db94cd607380a2a66702740d65331892e4282552c3950d921b2c8104a5d954a0edc52e532f8b1616ba996c4c109c14c9e2609326a657158c8c2858326531fcc4265327a30a13843e58848a64b0e441a15323843a0d02990c38f06854c7e2688554a63b18c436f531b85de0f5a98cc52926114c5e24b865ca62b0f9c20f53138b5a101e3fa880887ff0ffc00f8406a62303a4051530f809a11a4986c3e108014c2e2af8582a613132c2745307864e0eba982c7c90ff216b434284dea6071304980c7c909bd4bfe1158344a5fb08ac97dc32706894be604e92f7830a06aa976c69d0b32111c2a992ed0c454bd631686dca5e71ee43f752f18d76149a977c6bb06f54b869708614a5db18b42ad86dca5d71a4c2dd804f07c61002974c4c909d14b9e14d83ae8c2b18c430a52e58b32188a971c4470aa54b863f587b6a5bf) (q (ReplayFast.packedGroup 6 0x21ce030805d107a09d4751475d8b5613ac030875d10e60aac45b80610e061c1439787550266000c00780fb041a388a439c06110e61c0c45bd1a926b2388a439c06100a200943978133026e002407d80ff069e1eac7078e5505b24cfc71a475d82d2018405881bd036e06c47a38f131dc23d4428384ff0eba1a641a4936890df018402f805d00b6005c7618fa51cbe05b47be803b01f6078c8d487030e0a1cbc3878755026608340db82ab1dfa50848538de703260222432c4eb0e36127425084ab28d6018443b88650d8e20c441788390ff2420c3f9858310e621bc66083f70a7622da660d04d07ee14ea651c5f50d6e5142439d47510e6328c3168879197b1a7436e4ca380c2017c35b85f3143316242d648db888e188a45bc05d00c23b0c0d8805f1f4a00942d585b91efa00f48d481e30e061c143978755103e04dc106800901fe0d3c155883f1dfa40bc16c933f1f9d19be38d805b00c2353445b849d0956031c6a5866f029a05a46578cf111b62396275857a91b7016c030805d198a06c407d805f1a16031c062914f05b20b7c68c8d3b0af20f5429e83a52432336245bc05b00c2031c03c80751a8e3364459c54f0af119be030871b00b602ec337887583be33c2337c0610e36016c6a7805b0e36018402e8cc5036251ac6a5853909d614ec02f8d0b093a12ac43a8caf01f6053ca3d82e105a635443378d2090eb018438d805b00ba331443a814f195d1c6e254871b11c9214e0f194448e37109c24e84a128d6031c02d871b28e234dc6b2948509d622cc29d814d10a615e2459c42700b6359465c9471290a13aca3e80c7017614ac0ef857928f2053c429c42700b6359465c947d28e202ec429885128f1214e0d8853d01f648640998ce10e62153c3d6948b1ab11c6e213849d094212ac254946b018e017402d80510cd619e450c8ca311661c6c2bd8d631a6a333469385390a62139c0a681690aa632dc67c80fb0362214c45b8d6b05ae1de245bc0c506920f5c6a0485380b601cc429846919391c6e25584a1093a109c335867909522864651871b116714f405d805f00ba016c0288d111a0e344c6608d171a0a153c16b8d0d00f20f6c21a87b50e4606c4673885182d2077a38dc4d109d614f402e805b10a2153c459871b19a222dc66348b39ace22dc6aa4851818a018402e805b1ad6149c2e086bb0d6e0f5c6a088b28e3713ac29e946b004e005c428852b080a17d465e81b10e36170446d471b80b601446948d5b05a601e41ed871b086932f602d8cbd0b8234e40b48cfc997b24dc8c586c690a314f405d805b03be214467e8cf3116f0f6c9d38861a38e10d2428c8610362016c02881c7029e214443e8cbb195606141708305076622da651c4a909561274213866b0cf22864a3580c700b6337c2bd8ca3018e15ec27580c500be017402d8ccb1a2251a466e86bb105a0f5c69f4ca389d614f405d805d00b60144a43852b03be346c67182e1194632fc6508cbd01fa065403a81af2281328e68d805b1aae334c65181b101f6053ca3d4d57818a016c028807501fe06dc41693a5233a45dc39f834902fa0f5c0e38cee99c7017402d8cd119c632ec90c8cfc9a37017c02e805b19823354654921919cd337e6b18555263e139c2984a19a8d6031c062805f00ba016c0288027004a15e46b18d351a2633346b58d2705c21704a248cdf00ea06dc8ce87230e7e1e8c3ca86410c0e115c6ab93a7143213ac68d8539055205a41cc8cb723f233e2a24c05b00be031c2bc8d131ad61704170805d199a51ac02880230316512429c814d02d206b465b8cf9285e03ec0d88d5700f228643bc8d1b06924a946a0544980b6017c6898d6b0b82018402e94491a82523429386bb0d6e22caa46c06100be017434786930d2e17cc1c088b2a893008c88c805b00be344c6b585c105c2031c062806100ba009c1d283d71a360d2435d81e92836149c3af86932892189422b8d56a9170f6c21a5489836e4e928acc4c309be1f1c3c18545032a45648fc5487804e005c2ff84049917322c646819b19a5322e0ce81951915518605d814d03be5182a42c0c70af548e604492390249520e02d807300f2214c64984691a5d51ee8a788550a56213aa3bc2e105a634e43378d1ca8d751ac368885d28ee02ec0a681df28f651e4a3e814f28fd520602d8d36a8ff016c65c547d80ba016c667547b80c201742138ec702a63d4aa3cc05b19f551de42e947128d6031c372857b0a5a21d2a3ac58b0b59518602e805b28c151ce0958129227551c6030805b209e35a62138d68a8d72174a35946d80c2016c825cd63084e412a43ac86d095221d2a26d1a90e0608e43d550638d6a0e1ca264f5d8d663d72768c06100b6359c2e08d4a915b018402e8ecb20920d3c2e0903522d6418a42ec85d1da222b4a34c0c700c201742bd94690af13d76030805d0992148a768c0c70d6615ea42ec8ad00be3ed402e8ed128de51b406280bb28e2077c7ae8153071621741a783d7207951c61ca946ca8df016c6b1546d915a407ca35c0c700c201742bd85790d6651a62688522a8c34a24a308cad00ba016ca33c14f1985518602e928900b633b2944d28902a605546ff52899c22054473e523584821cd409c506f9992053c65948af8176031c91a48ad915a1b540a680c701761b940ef84bb115d350602e805b199a) (ReplayFast.packedGroup 6 0x8ec0a68d3b86720d241cb471980c2016c6578e631c7a11d402e8e01004e005c77e8e150e32100c2dc8857107e388a38cc06100ba380402d8caf02a638f40df80db0ab6014438c8d7f08d2396c2a993a109961c0c66391a91c451c66030805d1c02016c65781531c7a06fc02880730e3234ea77ec53d00c2016c6578e631c7a1b5c02e8e01037e11d406d805102d23bf439187e70ada13ac29c4eff83c608ea77ec0bb00c2005c039807900ea35fc72d8e0f03463b8623480a09c7b017c0308e2905a634ee13a8e3c922f031c030807300f235fca178e5a922318dc2e2490d80c20174349868d0a4d21e60308e731cbe00442ad80c70176017425b84651c02396c0df847b1dc2139c2a988790a56243448189110ad624aa486ce5f0022156c739806100ba031c05d84b71c0206fc2328e5b08f63b8427385530daa21e4295849b121a245c69d86c6921b157c2ae890c90f3018402e8e0100b632bc68d8e1502a621ac436855f10f13b8603080c7017612dc2358d7f00e6018402e8e0100be38a402d8caf018e02ec25d80510daa19f429d85311c7a05342758e689c1714fc7054e739ce622bc7284eb9995a391c2138e4a9ce7392c739805b084e32b2739c0611c8d39be34b86910a4d1bf637e84de9cbf39bc72f48c389e2230a737c8af1ce1215623f8051037e13c442a8e6981b20b4c3d5914f0e06000c0344e5f80c239bc72f84271cd139be02d8cb49ab701846ad90071cc3109c80b4e359c6238d272ac57f09e2240a6b5c2fb04ea38d47188d6a9c6b016c6b24e31884e4182712c1e9217d381e16c916c9bd31aec88b4da38572475c4094d6b80c2413413a8fe69087210c8804d5b80b634ca6acc3030ee71d543b9441185a6078c15c91230116104438887610479340e02f805b05a60b446814d57830a50fa6a8cf3d084e3cea6a3c06100be3e926a0c6c11a7720dc3d38428999b44c440f40118022233a65bc05b00be32a416981ed84ea32aa0f5c1ed03d61dea2f8c6c10ef620ba008c0c70176018402f805d00b601441ac85f128d632cc6578cad194232dc65a84bb096e11646668169194a06c400885750a7a11942358cb1191201e423c83db28fe10d4068867b27c61ed46558e310e4500460a6805b196613ac65c805d00b632840d880c7017612ec02f8ca900c232bc028867b27c632ac65d8e3101ba12042e08d3b082a0034008914e9a771e7c3ce90c10e3a00240994ccd818e02ec25b84bb00b6017c654805d1942018465780510a7213ac68d8ca508ca11ac0d88cb1191201e423c80d128fe19ec9f18cab197638c48b293a6926f1b1c43b47a98b2e16ea2e1c6930d1a148a2dfc6c7085a040e3d4883882030b4c028919d0e42511437591270b8616fc080810304761deca39882f0d8221da422c075108924be3d6875e91ff0b7c8df4861818e02ec8309069096e1164232886120b517c61ac946b018e02ec02f8ccd0be239b47178e73097612dc232866108b2399c23c83db10c219c473a82e10b821ecc49b8609267a1b1c47f883107ee1fe42d6892e9a4f0144a2d81b1229121861ed8479018e16f42bd857909d614f443084148be333340308e628bdb17c434685ec999b0d6406380bb00c2333472e84bb00c219dc72e4ccd999a0d644578d271a5309bc7124d279a2e39a402f8e2b05a603640f1805d1c06346c70b9455036220548d491bf06921c0c72b914522d608f42e08e6e9a3702ec4284d1784ea38fa671d0d50d8d337e01c9148999b0d6406380bb1c9612ec33b8e50998f009c00b920690cb19dc33e828286b3018438d83591c8e0d64030871b00b634b4803805d1d56017c7c7849d094212ac254946b02a200ec07d8cc70e061c14385872f0e1e44ac37992851fea33346e98cdf10ca05aca1581a303263bbc09281b709ba04cc275853090cb1c6c02d806106b234b402e8eab02a2401ca3588650a71337e02e80611d5603ec02d8d2d0076054402f8f8f0176014400b8fd705a60c0c15580a3013e11a40c99003024a01e426e87ab0a7606dc0b581a31ddd333602d80611a5a00ec01280891026064c0ce819b05563cec777933f28563efc1588fd6998f016c0308d2d00760174755815100d10d6638d806100ba0d6466f8ec486b30d6438d80c700c2331c2bd8e60998f0d64a3584ab09421c6c3378cc7199a14c426e8169029a02ec0308023002e00ec07d8cdf1ea2139c6708de919c6064c0ca80a11dfe11a42a9818a99c7017c0308fa7007604943958709235245cc7bf82671fd133860ce923899bf0d64a424cd199a23b840cd8db099a306740ca8da2999b031c2bd946c998f0d64337871b28d6031c030805d0a7251b47618e5f0aea0544984887710d2219c660c6c70dfa434a45bc0bb03bd0d661ac814d0cde1c6c05d805d116e077c43948b782aa054c703487380c2017473f81511c2921be2c6875da8221b1a1acc66f0e36127425084ab0952009c00b88650eba0d64202475d818e14aca3684ffa61215e21acc4eb00c201741ac8ec7209a398c0b4803b01f613fc7a943598b5613ac030805f00ba16e4437816906b23a5478f8e29007603ec27fd1a7103d0d660b485b90b6a16ac030805d004600943ae8e071cfe3b14746803b0a0e13fc0f191a90d321c0c382870b0e7a1d54379820f067221cc75c8359066e0e641d191f91cf1)))) (q (q (ReplayFast.packedGroup 6 0xd4665281030022055406b80bb00c2017c02e8023002e064c0ce819506a23e8c7608de51df606c404f818905560e64219899f057e3dec7e691a903c60b643b64433804606241cc805d00c23b0402f8fa31fca33c48b991bf0e0640b43b4939b26a63f321a8c011033a064c081815501ae018405d805f00ba005c40e83511d563a546ca8ec7013e0aac13a8ea319e245cc1eec70b0de60bfa1a8c02303260044081881d0312067403080bb00be005c1a88f8f1b7e3ea4050809f04ea11a47c58fa100f211c41ee8cb1074a3d947ce82d5107d0f7613a826f058d0d460d8801101f6064c0118103103a06740aa80d700760184028849d1ba637ac13a8dcd19e245cc40a91bf0e061c141a8834d1bc21cbc9cd881f1b8a01dc90b8cab0f56131c219859307b9127608180110176005c050809f093a267c15f8cbb00c2342c234827519b23e047e880791989342e238846919b3018413a9044893b06c4011818902aa035c0308cf11a2e342c24e8cd908e2411268bc0bb002e3b8224eccf1004606c40c4815501ae01846858cd9093a11dc238849f208e19ac4914d0b80ee01e47e583a5237e40aa678c06100460b4c16f82d91fc24e6c7de4cd98362055406b803b00a2452240ec1950326055406b80610176017c02e8051002e33447748eef1cf23c0405081b108d23be413a807908e23bb48b982d31039331616c883e8fcb06c43f247d989ee1f649694cbb994a040c008815500c2017402d900502d632be65b886c994b32940d8805d00c2031c05d84bb0cee3b1a652c1030022031c05d84b709763294657845900c219dc33e8155007637ac7f58ca7196746648b94caf818e02ec25d84b708ce018433b867d0ce24144170815501ae018402890451fd6490c9124ca5818e02ec25d806100be19dc7d44c958daa14c2081c05b00c2017466280111a5a040c6528cf1036203ec0a781330e661d343988caf1a92037c65b81cf032606746598c94996f15fc1ac4cb381be016c030805d198a06c407d814f02661cdc37990c100be342c05d8051002e027c1558cb71a3232cc15f84a9093e348442b82d30e3d32de06f805b00c2017466281b101f6053c09987330e9a1cc48b7805f1a16008c03b82d903d2453c8c8849d0732073c0c4819519b132be02d806119e2031c05d84b7196e00fc6574cb788b21c3c02d8061194e32ba659c0bb002e027c155805f00c2016c68582bf1a420b4c06e8302994f06746534cb18176005c160809e995f11ac64a4cab80ee07a43754ca9807e329e0688088994b018402d8d1b1a9521d60ce924490d700fc279c0d119c1040e06380bb020612ec33b805b00c2353a081c05b00c20044696886b072a016c0308d49002234b4435805d198a352c0b48cf110ea15fc2798103125121d6a35835912521a84081c6c1020610aa435c4eb00b6018402e8cc50176352c29c946b10d6352443a814f0afe21b2435c4eb00c2016c6a5853928d6156c299805d198a031c05d84b71a3633c40a7886d0aba21ac26584650aa5328613a8cea922f018402f86b70bdd21e69bd866490ab0d3c40a47e582a61c668bd80688def1c0c03444ad8572022a11bc8370d8d083e2b687e70e7101961a490788023031c05d820f00ca0044a3f8427096e39b2008ce5f004e005c0328401041e39cc00880c70176017402d8237029a14ac0b484b7095a32846528e55196512b602f805d084e380c71588551a2d08de72f8e730dae14e400b802700ca397c73986d70802139c008855b00c2017429386bb072e00442ad806100ba397c013801700ca100427385270d22100c2dc834483db017c02d8d0f01be339a032c1ed041e004402e806509e2380c4578e0880cb07b4008820f08fe39cc72f805f00ba12b437b86d7115e380c71581bf0e32360c2348e6507b609d471f807905a603640288e690e3a0534032879d02021054007823722ed1c6645784591a2e033c01c805f1c5601442088d288def12b422c847f018e02ec02f805d1cda38bc704846508d612ec0df8e671b1201e41ed8039019e1bdc9d38e750cea390c1698d271a36386a37bc0cf00f2017c71780c500a200943cd879d0f5a1c3c38e843710260b6430382ab054638e2256c05b08fe01746598ca10fca119423581bf1962322465c80c7017612ec02d805f195201449f1867b197632ac9d3879d285107b6008820f08fe39cc72f805d00b6109c6508cb909e21c641fb81ed0afe42c465241ed80b61f942dc8ca7196e017465081bf08b20144256857101c207b22b8c6f7095d12b625685708fcb01cc03c8c8908d232c22b8c05b00be32a40f18cb700ba32840df80510e461f9c2b890bf0cc2031c062805b0b7a18dc32e8cba8e33083c2138e7300b632e465b8e5f0dae004402e8ca109e206fc02f8ca908b211fc38c87e50cc212b430285bd04de4a8c653841503c6003485f47e580b632e465b805d194206fc06380511a36329406f84af0f821f949d087ab0ada32c4039853d285e322238cce5f1ce6083c02d8427002202ec2bf88511949083e7398e5f002202ec03088791cba083c2bf88511c29083e030805b195e398c71e86d700ba38040df847501b6017c7148051004e005c38c89170e3a1c8c38387570ec21f14107840308b212bc33086050b7a09bc11e81e31c45083e2d585b91c4600f40f191a9041e) (q (ReplayFast.packedGroup 6 0x34441698c94994b016c6524cb180b602ec0ee871b00be344402882df069e06f43bc8ca581c2325613a8d248e3701cc03a8c9b034633720e9c0c70176004408184b708b212ec02f805b1a2203ec04581dd0326074c64d803f0e3613ac64a87310e6e1c3c893808901a6349433a8d671da2099ca1e8d00992b016c02f8d11018a4a1409a8d3f11870d241eb471b80b6031c38d857b1ac51c6e461809e83a7016c06392291ac9040e02d8011029e33dc0a688b68117518404f801100ba016c0818cc301f632546ad8d3108e6520438d81bf09e2342c68e8ca503a6116468b805b0206004402e8cc301f632546ad8d31013e11cc38d81bf09e2342c68e8cf10e6244ac3878cbb2902017c68380c5017601446588cc719fe078c37583db1a5e11a464980d50116453c1559477062d32c602d805d198603ec65841d380b6040c008805d198603ec6788731225632eca408027002e100420184dd0b7233fc02181d29a2f33c4398912b0206016c008805d198603ec03980012906324c22c876c9a17016c02e8cc300be341c013801705a603848a7947b245a520a38dc10300b6027c64a8d3100be017438d946b1252342c4588377077e24aa685d46b1252016c02e8cc300be341c1a7892a99e3040c02d809f192a34c4008805d198603ec02f8d07250a207438d946b125224ae421892a9977040c02d8c951a6201740b58caf19d93296021826b19fd325602d805f018e02ec43284ba8eb700fc03980fb0362329c06887110e1a1ccc37687ab046a04c2396c0c701761d6a081c09f018e02ec2138103019e1cb480d8ddd0eb711ac25b472d8206035c06c80cf013e109c3968fd91b963294795472d818e02ec92d867900c2027c2138103019e375c008805d1d5e03ec06b8d5100be3e4c01d80c5017609ac7b881e306a20c5c04e90a686a302ec01380170806028c3b685ab05561cb43ad820c8207004401d8069013e109c008803b018e031405d805f00ba014401287030e0a1e5c38781031f323ad480d80fb096e1164232846b202a377423c83db086e022c655860705560a8c7e341038e0a040c4578c950022027c213805d1d5e03ec895870f0076009c00b8351080232c626e81d383a604921a8c45908d20d446eb4c958022027c213805d1d5e03ec02f8f930e0a44ac381803b00a2009c00b900f00f20f6c9d48cab1ee23f0466385b909ba100c0928193196211b242ed027202618347e2472789e221a2081c72700b6004402e816b109e1c0c3978705013e109c01d805f00a23cf47578f93104e06c407d81330816103c08186ea8e4f016c008805d02d61c14387809f084e00ec06380bb096e21b422c846b192a1c9c2ad885d21aa24da64ace7d194e364a393c05b002201740b5884f0e061cbc04f80fb0e4e3d0440ec1bf09e204ca393c01101f61c0c39787050076027c02f8051103e209c0d8840b09e2103c3758f97020708d43d5409f80c2027c081900a86a302240e9c193214d040e04f8103002201740308eab02a203ec01d81d306a2207480280db192a40240df80bb03ba064c65d813309d633c426e872699e3009c00b84050c0214c265dc103013e0184008803b03a601747558151103a401406d80fb0e6243048958709024a46a426e8cc71edd325604f80610206004401d81d300ba3aac0a8881d200a156c1ac88ce903b018406380bb194a374c06780690e0a1c3c930435180c2401c04fc1d300c20d4464a8fe7192a074c008810300760184013801701b232ec0a880fb103a33c46a382d322e61c0c382870b228a44ac3aa86f304de3df40f1823d0b7a027c20285ab056e083204fc76d0176005c26e83f7024a064c04f82ab060619840eb83950c091db605d8027002e028420081930ed933c6030904c903b018440e904c99b3009c00b8465212a4c24200481d9976054406c803b00c2351c8b987030e0a1cbc387875504de3df46f381e3004e005c40e82b908b208342d58402998b19dc901481d80c20094044808b033612b415582b1103a3b9499f8f669977018402e8ec2994b031c9144c959a36074a4cfc2b9010d21ce0df8130903b018402e8e8d1ef203ec94247e5a6fe0e5a38cc2670b750d4613a80611a3641320e9c06103a63cec1a88f2f04ea3d4a24ec4dd08010d46008806100ba074c73f80fb00be3c7c0818873004645cc16987030ed21cbc9428f4706a2064c24e8db119a24e6c0c48f2707324d5224ec0110206074c0308351032621cc02f8f1f22e61c2c37982d301b202ec00b91cb013d0d46030805d1cfe03ec439805f1e3e45cc381872f250a3d1c382875522561c3c01d812509ba017c0308f1f01b202ec0138017004a3d4c6638401080a3c4c22c85ab03c602241068db105560ab404f8f27267e069a0e9c0110206018402f805d01ae05546528351093a1c640d88e951d823a8c65b91730e121d3c0e94719820600440aa803b00c2017c02e8719200a3e8c7608fe501f645cc38187050e5e44ac40f812509d6137464a90488e33040c008815501ae00ec65b87188edb1374092449d86a2040c06b80110076018402e849d196e1db43f28eaa8edb127465b810306a2004406b803b0fca018402e82751d8d12761a88ca502060044030900500ba018476080fb02aa035c01d8d6b00d21c0c382872f2256207c09284eb09ba3252219c0d700d1) (ReplayFast.packedGroup 6 0x32ac677808919d2064c9cd8c8a8eb700fc03980fb036203443ad8ca691e305a40a680fb018e017c02d805111e21cb44588c97191a323c22c807908f20f6c0d8884f1922037416988af081e13ac491c4f10f5a327448ec435121714f42ba484f8cfa213a478c16900b633d447888f79a4609d46b048f180b6354c23c807900be343c0a680fb05a622bc27584f1290a357a475c3510206022c0b4814d002203ec04f80c70176017c02d8027002e23ac48584010806113c22884dd0a5623c46878cf5036223dc6918c9f05a6037464c80a1034e153c6af847f09e251ea47bc90b002e009c20180c708a21664045871984ea1c62478c09f123a23dc47884f106b12476030805f0942128c4818923082624742fa86470bd9327e01f853d01f633d40d8819d024a1c94397873d103a05f46af854f19b5242e08188eb06a2022c0b4814d002203ec04f805f00b6014422c84691216329464f8cb11a1e33d40d8819d01a232a43adc7110e1e1ccc2078133016a102c3ad4cb1802200fc1a88103011605a40a680d504ea51e40d88cb710e9327e1a8808b00b6327a652c05b00e6327e13a8c9e921711a408188eb06a2022c0b4805b121601cc64c8c8d196e215a485c46908b2040c4758351011605a404f801100b6008c4858cf519d63234239947901c232940df81b719f2334c2a781ad0315329601f805b00be339c169805122460ae4472490b88d2116408188eb06a2022c0b4814d002203ec04f805f00b6014401181b1121632646478c9108e6037c65b82d3115e21a427881cf193a064c6458c958a9e062a485c1b106a2053400880fb013e017c02d8051007e06740688ca910ea1c3c65b840f1a1e0b4c69148eb88ca22c2472c26f19c922be0d880dd229d103e398840f233922b61a492a48edb03ec8a787ab09d61c943b648698e9a1d2439987ab081f103c09941cd81a20732427c0c7017612ea1a8c3510e5a21a41a880110076040c0458169029a017c4278f251b5209bc45880cf1e12116413a8da31e35213e434809f002200ec081808b01f622b40b4814d00a209d46db80cf109e099c78c48ad90d20d44081808b02d2027c00888ad019e03646d548ad9162119422c8169029a031c05d88af115a198425d48b1818e02ec25b48af807603ec0288dab1e6a213c1378f0c915b00ec07d917305a61c0c38586f3060622b46db8db304de01e41ed93a91b4d22b615580fb22e61c0c39792850e0a1c3c01d80510046009442780890562064c0cd88ad04de3b8c7a6933f1e5122b67888f0b27363b6a434c351013e00440a688690e5a035c01d91a7018e02ec25b84590976014445880fb103a207c275840b081e1d6c2bd8dfd0cf6373a434c351013e00440a680d7007603ec06380bb00be12dc22c872d08ca22bc6e08fad10c3329c670847907b61c4438687290e661cf43cb881d22b210d23b6c8ad02490d4604f80110076040c0458169029a218406b886906a201a4213805f007603ec06387030e0a1cbc3cb912b103a207c3b68fb109d6102c207845908d215d47d5853d08690d4606b803b11ca01a41a880511162109c01d80fb0e061c14397912b103e1db4205846904ea3fb47b6807927510d4606b8427007603ec0288f8300d2078c381870506a21cbc234881f20ae102c03c86ea91cb0144458842704de099c7f848b18362035c07d917305a61c0c383872f228a207c209840f254121a621388b110d209bc6fb486981ae00ec43448b181ae109c01d80fb00be014447288b11f66213c7c148e581ae109c0638db923521c0c397881d103e23946fa48b18dae035c01d80fb033a01a438187050e5e44ac40f812509d622b626e853090d301a40ce81b101ae466a427c073109d2186213803b01f6017c0288f211eb621846da8073019e09bc78a884f83c6213c8d4840b26c52186430826f1e29218602f8f21007601440f1835108d209d47aa8f3100f20f6c9b19172909f078c03980cf23521c0c3979145275204cc20680b1047913fe36381d389861bf2081c0110206054404f808b09fe213c2ad84f126ee074c434484f89fe51ac47544ff818e02ec27f84bb0cee027c42788ad0206031c05d84ff0976109c030805f10c22474338938c915b156c27893771205213e06380bb09fe12dc22c809f020600440a8842700be014436388390fe6213c7db8cd90e5a416c6fd847907b61d6c2c3484f813e040c36388390fe6031c05d84ff096e116425d801102a2109c02f80510e5a521c98492e90aea213c20584f1081e3ed46fc875b0b0913fe008810302a2027c213808b00c2017471a890b0a3e156c27f8ce3115a21b227fc05d00c2147c06384fe915b017c7d78027002e10141c485f9116222b448e490b813e040c2138e35018e009c00b884f082613c427a905f0d8215d441c93090fe610142c085f91239213e008810302a2027c213805d00b6240c43486c702da20e40e1871b8fe6161a0e9c3951215040e04f805b020611cc23c8d5d19b23552081c10300b6004402e81d302da213c67b808b013e35940d8805f00b6344407d80c704ea349416980dd229e13ac278857b28dd074e02d8011011603ec081809f03a638d46ae8473196234fc06288c30116027c0e98e3500b6357400880fb020611cc65280bb03ba1c6c0ef8c9500a21de40df866f071222c264ac05f00b6))) (q (ReplayFast.packedGroup 6 0x21b6156915490d31244178861f0cb1219e0f4941a90c30ec44b0485b96a20ed44fe4857876a27fa427d015205218347e347c1898213ea3cdc3b90776290a3b6d2891a651d9635c85970bd10af61d782bd21991d666b28e31209919be01c866e8a9b043c2a6475580b6038c85747538e6a04da396c1e305be08ea395c4cb0aa91c9e34c917d0e4b168c01a43518d3a0d4238dc3df21251c561d783d88dd3174ca1b467583ee436a337c0cf26de01a232bc48f116519562d284450c4516fe01d936089e707bc12844338caa032432b440f85360b1a106d1a502fd07b63aa875e813f0afc905408b809201ba028c69f0b16504436140158b8250ea008c0c70176017c02e8011013e022c00a805103da00ec2138e991d963b4c39682751b323a9c06784b727c6116476a85c104de3a442568715287907b602e805b1995014602e805b002a022c04f805103da346c65f41ed80ba031c05d81ed084e017468d8e8083db12ec68d86771d09014602e80150116027c008805f038607b401d842702aa083422c8051035a103c74b8ecf1b2e09d46538cb31d49103e02e80c70176018402f84bb0cee19c46cd8e9b1db217b40ce85c111010146106872d08b2055406b842700ba031c02f80511d2e3b3c23482751d923a9403c847907b60b4c8b987030f2e1eac21a81b50a7a15e4766420d82aa035c213803b00ba031c05d805f004e005c25b8e971d9e100c2d585b904ea3a3c75281e323521c143878755020608349098d9683db016c00a805d03da332465b88ce86ff06cc42141ed80b6017406380bb097619dc6674103833a267a080c1a30141005600a810301160044080837f0dae07b40a788770b7e040c045837f0dae005400881ed029e06c407d803b01ae14e4275929e83db004404f808b02060054080837f086607b436b840e8867022c68d81028823130c26f41ed818e02ec02f805b00a205446738cf50e5a09d46468ceb007e4e7425b845903d90dfe081808b00220dfc208815100b6346c67d4411802a040c04f8411086614a4393946a8867022c08184110d9e0dfc0808015013e018402e8027002e1014433945128a621b4a35855b0a4e12fc26f87c90fde161a208c01506fe0404207c86d126e1c6c41c437f82020054081801101f6053c0d8837f0a7224dc275883702661e9c8608709085a00ec219437f82061b5404543518e021b72080c015002204040a78cae846b067c0e74127807e21d2080c09f084e0054081801101f6022c02d82351a3651e464686d704ea14ec67584dd024e116423483f719e601e41ed88e5013e109c02d805f19ce0b4c0708103011651e436b8473002a004407d804303c64ea41a881010f8219840df866f095d049e02d805f19ce0b4c05d8027002e100c05180a10b5616e4155819319ca010c0f1820d0ea61d648a2872b047634ec093435180b6017c67380510c0a16f4137876519c908d60818011013e022c00a803f06a2116406a84271a3651e413a826f00b633ac02f8ce70106014467282cd046907b60f688e486a3040c04f808b084e346c00b80270806020c02d94790b7209d467282cd19d60ae444584a1111108d615c885b03db078c16984ad08221c44095837e802b027c008808b02060d44475823508e6126c0b4805f00b600540f68ce71a1a345465b8079081e09d4682440f80b6017c0b48ce70362053407d8023081e04cc8a7873305aa340c3a68d09039e064c0ca939b19a9103e02d805f018e13ac278857b1a250d669be86c0802b027c008808b02060d44475823502d2053407d835909d614ac00a81b101be32dc09987330e9a074200ac027002e100422c847301f6031c062805b00a233cca3c807907b6331c672804303c600543d187b5274e105421b8cfd0b7a181c32f4359813e0044045810306a223ac11a847302d2053407d805b081e33cca3c807909e60d6425581bf09e2453c1698ca089e7040c045816906a2027c02d80c7120613c4392440f8022027c045810306a223ac11a8cb7120613c404f80110116040c1a888eb046a32dc42b814d01f60144207946b12520b7c495440f81be06c443481d0846b05a40a6805b004e005c11a8405080614ac22c84f30cea1ba46a98cf5081e037447b476583c61d923add1270479103e07d805b11ee06c41ed847900f2031c02d805105a622bc20784f10f5a24746af46e9829a05a411a8027002e101429584f30cea100c22c80fb018e016c028872d192e323403c847907b6213c0d88c9101ba0b4c4578923081d19d602f805b1a1e1cb464744f3802e009c2018459080a137407d805f00b600fc33a84f319cd19d60418017004e100c22c80c70176016c028875b19ea33cc25d847907b619d43748ceb273a322c0df87258af633e2374c05b04ea33ea33ac2d305c233ac33a8cfc846b05a40a680fb00be016c0288027002e23c4039803f0f36354c6878cf508f20f6c0d8819d01a21d6c22c840109ba14bc092876d0e4a1cbc3748235104d1e6e4788169029a22c422c83f7109e00fc07d805f00b61e6c6738d0d01a221823cdc03f010603ec02d80510eb633ac679939d05a611e41ed8c8b037e06dc0de8cd319de51ac29884eb19321e6c9d38cfd27c633ea64cc05b00a2008c3878cab011233a40c9939a991701443ad803f010601cc07d805b00461de4207834f0e1e) (q (ReplayFast.packedGroup 6 0x185c40687e31bf234546f283b925aa280266ec291050e1b941fb8dfd02ee10bc66e8d151bca0ee450092d5140a3b443ef4d4b8ac630aa66dc01b03150a4604084cb088610fc2aa8e8d1ac6336c04e818307f20a446a54cdb99b6132c2aa8e8d19c9336e26585551d1a336a76cc8091da31fd4a064d1189961554746828707ee3442148c1f105220b3406580f126653a362218081030a339c43ac187052e0fe401a443d90ea10f404e8e8d1d823b3e88c81aa9d8f1afc3734ec1805e00c415480c908ad3a9e3ee92dc9d4b2aa474dc3b116a13a561d88b609d1f0ec45aa4b7987622de2580d10d16013a3621e88751d1a3a542178e8f17422e5c5d28cab17313a3e74d8e95050e10bc7528e8f1d8218549548bd49d4b2efc5dc93fd17853a8e18d833e9d370a5c73c40c7804e031a74acbbd173e10bc5e48e9b17cd3a3643a843d052e0a1c2178e791d463a947538ec71d2a2e6c04e82870b1a185c40687e317323a3496a4e958d3a02742178e949d93047c88a4ec7974a10bc7478ec18c2e16345ec4ea78dca2fb45d1842f1d1e4aa4372842f18ca3a6e2af8e9b1b893a9614b8e791d4a2f0c34e8287085e2ee42c692b49d4b1b945e04ea390ea10f45de8b9f09863a8c37ec6fd0d8d3a8e26186e5085e31c4642855f27f23a6e3ee87ef1d33160c0e193329d2f0c441664d4f8986353a747c09d085e20343f18e8e9d2b1b1441887dd1d1f4a9c746c177035539fe34086c09a9f353c26f4e79813a0fcc73c80c7818e115a73cc08107e60fec73ac0351ce706040d54e6d81e606a2734c7e3109a1b72733c5910d3e17c2732c7cf0ffd07fe0ff81f10b75380e5648e0315a1398e9568dc49cbf38fc55c4e5d9c1233be67788489cb71a4c346851c9cab18dc8424e438d12138271fc3b9141937ae6f58ab69c07380c56b4e3d90621b1a71ccde5157538d61df8177075538c62fb85971bed38be4038e2b90321992714c6d719d9388e25486649c131a9431b86dc9c072b4c6558aca9c03080c2d9443d90ea10f46fac42f1bea37f66718ab49beb37d46fccaaf15762adc6558aac9bef1ac42f44df59a2a37941dc8a011956282a6f5c3b9141537a672986631c9537961dc8a0e9bc318c431c8c6a9823157c2b18c1092a7048408f89529b9f0fb401886b30a4e507c19681429b2f18c431c8afc887b10f46cb4dcd97922f945cf8be71b7e2ef26e2c4c327f137065568aa9155e2ae455d8dbf89864fe434e92ac9b7300d419a8d0589aa1a6221ec491087a12c41888d049b472bac5828b071b462b7a6dac5270a3a04f429d4db389861f6c9534db189864fe43edc7db09bd36ae26a814125e136a631c90849b4f4c144184da38ad6210a6cdc121023e2502682c4691a0a0b346ccc04f080935ae6b58c709b2f21d475f4d958abe210a6b5c55f18b135861dc89ec8fdb1e0c3f64a9f8f064a9a43aca9f013a06ac97c843f0886060c6b0417390ea05ca6b0c09d1ac235ac1664d61810235826b5cd63061e47126b1c025018a0aa26b0c1f1043e352a6aec09d035512f625e86c699d3104c2e24a9f99d22a7a30cc5910c7218626adc63106a135562b185829a431f5c27b4a9f9a4233946908cda93ef27dc54f4d53883a17ca6a7c7cf107244026a5c2a9018a00d26a4d0831a3134ee2fc85ba9a43155434b931f075634ec6904d478c62421269dc2871a760ee4504842f14060efc5078a0b13fe461489286149a770efc37283b9141a280c50789ff1a531a74693c701230934862aa869707564c7c1df8d209a47200c42586de9a4333cc55d8aaf13b62aac993819f265533a66748cfc9a37391472986db1c9d33be419910099d30a5c0c3843f088602046738ce9006a02546774d198c6e4e6268bcaaf1a2b0ee45014947823e04844a34d138d3a18e42c892b30c313446372842f19ca3372687c83122013436958910c9a17101c2d74d098d3a422a682c2cd0b7219fa681d143059933fe11085ba99fb339466d4cf9838e2612679caa9077227f2673cce7111d33c60fb82ed055133be0278ceb861e0b325bdcb7b0c722dfa674c293019527de1dc83b113ed339e1dc887c99cb0ee41d889f099c70ee45044ce185e2196a54ac69d0d462a5254fca9f076a279266ecab9156a2ac455d91010b1a4ac430b4cdb93b60ed454b47b388fa1eca566c2d11599336602791de99ab06e489e4cd3837245fa081c0dd0205049e068812692231a944884cc980e650a2663c0e1268d32fe02b939e997712242bd4cb78a5637a2659c1bf218532c60de8ff68f831a843e0475580f61d52657c0f103bd12b602084ac995718c4a034ca98376509a104c03d0411329e1749396994b03fc9ab4ca1807e4a62145c2db051520f606e883c906b11e441a482b85ba20aa414c0591051027e073809e993f00fc6534c9d85ea4d7a413c055104d204e0678812993314a47ae4c978c3a43824cfc2ed2119248e491899f014532460258230991f17ec20f4c8d87c21142645c27304f219fa521c15f218d267e00e801f054603242284937830a155a495c1851253155434b83ae924702f405f82a30066114248ec49712130bc40654903894a160247bc3b1117123c61db888491d701e44849073122923960c2872a919f0cb41bc48b38fea16ba445d2ad20e5222634a85ee91031a5c1be4877864e0eaa43ac1750291) (ReplayFast.packedGroup 6 0x684472843f08861efc0408d1100223b8a43ec617034223946f289db1b9a068447287bf085e21f45038d0d141d37961dc81a111ca1efc30b842f1a1e2aec34e887d1cf22aca43ecd1304323c42406c6b70d31185e30b81a111ca373430b81a111ca343a30bc80d087e110c0d087bf11ca020430b8de5077221f476d5015865a0f3c1d44de5887e110c040888f1db520360d088e5101a38fc40681a111ca379434e8515202941462c6940ea08f1214822c4910cfd40b606e8852a02b0ee45024ce78d721c9a406cab90342239455d8f09085e339c5589015205a20341d486910d2a2a042488c8ca05b1634217902b850e4c4c95450159a1a2aca673cabb065a068426587bf11ca02042178ce71a1a2acc35c8f0b0d3211442d180bf006a3bdc809c04f1d2d38d62af87df10924b5421ece352215068621e81a1173d403e31c8f79224a4e6253cc3b714f1068637281a0a00b0cb435a86989fd72b2456b8acb1fd62b3a7fbc4851d7d3fae2af8e629fcb432c7be849107e6115a798c3e108a93c4e1eb83a89cf34acc7bc41a1887a39e40d08f311e253f2e86a91009f1718448928cbc9e6310f41db8fe514c1145628a940c9e27432c217845308aa12441f78b97174a2e8c5cc869d0abe398c5ce8a810d6e222c5ca4d0d9a1a3de273cc43d1551398e7bc91251b811ffea0693db0ffd373e6e68d0e8c330fb430c4dcd87723e2a687cf3113b527461db83b913a12a062fd85e8887b1b9421e46199b9e14b428e443d834210f42178dcc887b1b940d08e63087a432c1f08457092211542588f7d1f9e10bc30c8bc11cf22f3230cc42f1e263fac5db83b70d3a2a04687859109861f744038825254e3f2c30c4feb9b7e3f82789caad155e37142af8dbf0fc62bfc4268dc09cf337142af87e3109a2f7c6e0c6390d4a1b7221ece63034210f47898454887b37040d08e79087a027410c82ca9fd30c6c2f84f67849a3d9a731ce63034210bc7e78fe91fd53fc61db8a709fdb0edc5334feb955a2ae46df8aae9fd33f841db8a671b7e29c27f0c3b714c93f3e55d8f1f876e29ca731c1a11fc23f942178e63179a2f5c5e08dc50fbe1f843fa880325520a1c78f4e639cc62edc2618bc51f9e2e1a731c69d1cc62ee4794c58d1e513f860d08fe11fcb370421e8fd09fc310bc5ec8bc31726130c7e74fd186224fda7e7c4df0f9a1ff43de8803270a1184954820301060a1c1654fcb850e3f2a7e6c2a3075125be08c896e9f9705dc7e2c319075d3bee0c58efb07593c9e79387fe9f83158c36e4fbf88261b1441b88010b893eae2c5869f21153d362dd83fb25ad06867d581a09e8f1f3c86941a183423d347d28f4713b53e9621f8fa49f7b0cb47dbc6b906f93ed698a851c92531ae44944fb38aa21a627d7c6e51f5b29c41db8ab89f573d1c7a6843f03423e2c7d2c1851256155434b83ab05de0a8c0128fa526d93ea61db8a689f4f4e047d2c09303553e8e585863915fd3e8618a91d49e333c6455d4f9d849a473a7c5c3b713953e0e23094010b613e0602580a493ab0edc4ea4f4d83423d344958f4713b60edc49589ca9eff0fb4a0e4f7d8bea344c2f68f7b84a619fa7bcc5910c721842491c92325ed3db61db8a609ecf1ae44674f5d877628fa7a6cf470342248c7ae8f4c9ecb0edc5364f5d876e4bdc4e54f4da5ee276a7a3c1a107723cc61dd8a349e03012c05041a18dca0682406cf3107ad06860d08f0110193cd618882c6925309342f741a183423c844944f31817a032418584510592007c0504f2186223bf278cc639156524a678089291bfa3c044948e5f03423c04494842f1e320ee45028f2113f53ca62d6908922013c9e3e784e49e4b1a845da4f2186220b1c164820301064e14a0084609e3f4e141888203058d3c6e28e8527027e14ea78ccabb15623c569828d0e9e270fbc2ff930c83431b940d0480d925233ca0d0cf01034224a46fe41a183423c044068297050e24a421787bf1e220ee45068a070b221a7c95a4f118b2e17d42dd822d07c242e42284d138b2e17d42dd480d83423c041438abb1572344c4068ab29a2710bc689480d8b2e17d498647bf89b2061c2aa41a183420a1c7808929085e37f41dc8a0513f64aa4404880d0fea1efc9c284610406020c74b41a1885e3c04494828719e62a9c55889db156a4aa4404880d0f961efc27281a108c13c3635b85e89e170cb49a74f0987ce12342284929830a155449484d907da0a5c22890b9012e06aa780c43d1256370277ec221058d3bee0c592549dcb130c5dc4dc18dca3b94679842f1b8234542178dc1077237945068dbf14013be60c583ae9dc7470c7718219058d3bb618882c89dd3119c33e82c89dcb020421e8443087e24a40c38ce71db53b8e8e180351dc3026c1644edba3860b1c164809b042200d2768c6db11dd3a3635885f28c2f33f4148c2910c2e031c1fc8297013a39d604083e11ce937e63518b369beb15ac2a14617852e020414880c707f241dc30b8df499bb41dc2744cdb81020f8401a46178c2e0a5c14982910dca0fe42748cdb0a720a4c14b80c701020f8466e4d63862219fa67cccf91409337601a83350756044409d83d699b7031c865808107c200d419a8dab07ae0eaa365d2d90b05185e14b8291018e020466d907719ba1b9c1488dfd19ba0e9c0bb8287085e13a436586990b12))))) (q (q (q (ReplayFast.packedGroup 6 0x297c6e284c3149e380e25084311507137c22e87bd0f9929f61db8a83149a29f46e2c6a322261042568d06b065a21d45688aaf155a1f2c3ef8abb156a2a9c2188dc48f971f2c2084ad18a862af456b8ac915a22b2c218855f0942380c7f592170fd941ae8358ff0a433069c0d580e50145485e0bb85f521c1482e2619086a397129486d51c5854645fe00e803308014596024827ea1c32c1c86685baa14f165c9a6506b90ea328c78f83b71fda3d9452f8a65086236fa82cc4c327893e962ce859b2395225e808902308fa225a7d1cb070b760fcc86791ca9b4700448df4ca38a863db264ccf6d15512d1e31c86129617157c86c490d8302061403e859d0b3642e448691ca960f1a542ce8d689603156498781aa95d702640d54ae19f4a24da56cc48f0af52b3603d80810172030c9e34ac188ae11b2010c07d004247d245bc1ff114122968308f5f0afe41a2451d1bf0751228690591ca913f10742f648758dce004443a489d80fa00ac6b4489b842a472a43ac3fb07e64efc8e5859d0bfe21d244bd01f20463ac48038f951fb63f0c80881bf1599225634e86a30d3e2d1a367c14506ed150e1fb83f507fa22542a1832707264efc1a2821b238a22dc8e5454387ee225437284b507ea459422a83fd21c2150c264852919321acc8a091cb113a22944518897113612a421890528a870fdc44a86e5096a45941fe83f521c215dc2a18ae115ea12a4a35905f09ce4efc8e591410d9e406244ac3fd07ea225419393bf068a086c00891ca912b459444a489d913e22748e548958dce43841fe83f507ee225426490f323aa2b044508aae9583344c65186b7216e472a450caa7094222845828b0b15de2bfc2af90a6914322842c087f110662c02450cabb0abe2ab244ccb070abe2baa44ac3f507ee115487083fd0aee2abc5608af515b205dc56f91d50a7246fc82c8899114210c444a4adfa1f24edc0d54ac1a1c20fdc2bb8aaf15ea2b640bb8d69075e45fc1d590cd03fe14e41df8d130cd6368c5608fa320d52b6657a8aa70942485c56c8adf08621fb289ec431094244f290bcaad1d4f46542ae8ea6a42710c425087ec9f170c9c11283449b53164431786129a431a8c3508a8e8fdb16043f68546960717bc2f4824b0cb52bb669087f095c32bd45708aed0d62432c7c54aed95862bb45818afd8862430a57acaf315e215745724ae195c22b0c5768b0316122bf42ae90a695e7158c2af8ad890f3128c43c490d8af22432560cb011062201c5598ab51576164431c933b15662ad46d48aba8a872b9c56d8ac115e62be457a84310a85482e06282a2a40f05dc86651f995c246145844b01a2022c028fac3ab075a01fc8df51df80fa01fc1d651d58172077c9e051cba37e00d48e3c1811ad147169df81ad034e4edc0c080bb00693d2e7a590350afe40f28dfc333066a00d28d2c59d0401466e35186a11625462e0d391f5035545fe0d58d6921f20074051517b81d212ea8b9c2e5054545b635086a31659325e1d48c970d3144b6092912d039d43868709165899606142ac88e5091e0fdc64651598c6232f28a0c3330b3a1a62870d0e11e3d44f62ae8ea720e5445e35394630db943861fb8fed1eca43847f051158b2218e499d9398a1c3157c1db8a5f0862128422e92f30b01436e3188664a1ab17dc36c50c389424152858c69d0abe435a855c563174d429e2188e629f3b1ae47ce481ba556206a846d37d2201415e1df8616a09f18dc332502b8bde17ac7fbc49508393e2e2cb85f71f15388e3189101106e1bec7114fe58ac60d422a1c4c50ad64cdc2a14f8b9c6217bc24882f50cb537d62628df48c2f1ad419683a9075619d40c086169ef314b47aec5fd21553c4630086d8924724ac7d289229ddb158c8884ee98826244276dc7df0fae437a73cc4f718ab1f5c3ef4b498d3a1a8c5a440c7818e3b6c79841a18286149a063c207156a39e462a809d03423b6c0634c55840e3d924f2c05118a927464e88f5d13c93b6e0d088e51cf3081c6fe4e3f861a09ea103c6e5040d352e2af8d4a8c2f0e04467838d0289081e30b8f31040e2ae471f8e79013a068430b80c787f2031c7744e79840e3fc271fc2071c7d37362b5855f1871343e1dd89ea85231adc29c42078c2e3cc430b82910066115c24880c9066600740d08207018e432c040842f1cf22aec6878dcd156539e61fb8ab09b9b3b6c2c6902a9a1f16349898f788523068468782911cf1343e0d086171a1e031c1fc8dcc9ceb01bc1424dcd88d239d26b4c3af07560bbc1514d0f9a1e081e30b82071e6134362508580840f3c440d08617077237347768d691a1a081a6b4c69d1e3d34362c690cb085e3c7c6868fe10abe3e2c3168fd10d8620e42fd87f30bda4094827858104c235a27e8c3b714d53ba673a82971fa1081e2c68bcf14ce1a74103908a9b9b16340d0842f1b9a0a447748a03141e2804686855f140e3e2c31685fb1ac53c460d083b90c2e3c447768fa9085e3fdc7f28f1f1fc23fb42af83b71cc629aa788c1a107ee2812776c2911fa13b8e19687d09db7168c76d83a90d1e0f5c12785f29db700bc199872707521ae41eb4e7988d23bb26f2c695075134463cd89e88c2f068447286171cbd21f62ce8875842a16ea30bc617034221f468888e50102110c21f8dcd099623942aa87bf111e343c43a8ee29a23) (ReplayFast.packedGroup 6 0x185e5ec8d4b1756185c5dc47e3949e05dc37292250fc60e4c54790e123f3484c55b50e1a15647e45318a6521c229b28fcd0ab21be43e61db8aab156a438635391950c6239a286fc3b715592a3e94f87e3949e05dc3729225151e1f8c53d8a6314de185c53247e3951e293c0bb92250fc5415e2af8563185d1f8e37287e321560edc87c90e10c2e2aaa3f1d0ab17622efc4c584c5232a1f7c3f187d7109a437c8c29057163d438619390ab21f2185c5d790e1070e0d0a870c63121562c4c8708af68c2f1a9c26291950fbe1f8c3eb884d230a1b741df86310c2e2c7486f8988a1f342ac5d38bbd0d4e18c436e90e1908e0ace3fc880724aa0acc9c24a8f949e05dc91286e517862ed45f584a91d4d293e527918b07264382527d18b0dca43e4912918b2542293c3728a8f077e0eac18c90ab076e29245318a6f14ca29b435492aa951f48948c592a1149e1b945474a7b8abe29ea547d2131eca42ac2c686310dc6211c424880724aa0a1c1d78319076e29245318a650d5213143fd4a4f87261b9457a8a4f0c2e0efc55a940d0fee420c8fc86310dc5293e1c98af50dca293c1df83ab06322a3c5568ab515162adc55592ab8b1a2bdc2628e0c949f0e4c57a86e5149e2ad2547c6a70d522a3a527c58d155a2a2c55b8aab0d5243f431884c5108e201c4128a4f24a94a868c5929f87263f3a94cc52f09d143e619686b5071a185c1d790cd079e19d487c831706fa069c0ad827aa4c30c9c83149a78abe158c4d350ab8abe42aa691cd2324a9496e31c8a6aa4ab16343095225830a489492a938709a215cc60a8558a4ab061491686971ad2007490c5225830a489435993c3270e13442ad855928d6110c91c924595d646fa91cd3b11ad148960c2821b244a1a5c26584d71ad20074202522d830a4b6c914cad90ab148960c2855925b6485e21f857aa4270edc53747ff94da298453287ff14d1471607581aca22712a49828e2a8fff130c3ff47cb8f964e2a870c21b20c53b7e0c28edea0c73ea455850499fc22ab27d2cf6515693b6e0c2918a9d9715742c14db3898a157476d91949a9f1e0c3fb4ca3a4ee109262ac5210a46124c2bc4c0b89461172583c31b15c31aac491c4c127b924360c2890c90eb02fc2bd421b8436061460588750dca2b8410d818512462c1c70186970ab2123c60ac451003e4862605c21b15270614193890c94971a84957490da19a0d1245bc10b028d226662a9072910f123c229454389a61a62117c6312119086e10d85430dce292c2ff8011064e43840c0822f113a3e942dd83f321211f6e2af869d25561f7c4249059221605dc1df88768a87150c3ed8b990fb62f3c5db87db0436353c5e647ed89864c023edc5430436292c1938a9302ee1f6c5d28b97173e2e042af92128fb7150c10d8a4b064e2a4c0bb87db177a130c26f87c70f06416444c47db8fb62f0c3ed8b850436292c2a187db064e08bc25090e7110e292c1938bc117764434418882f100e420c88a47db8a86086c5258327152605dc3f684c30fb6416244cd0491815221e5d385970d6e1a6426984008fdb41245c9421b8c02221c3f683fb0dca2b341f9821b155e1fb41fd86e5159a0fcc10d88870a862aa43f683fb0dca2b341f9821b110e2ab437288870986137c3e387831576157c82c946b02ee328a10dc8b7064e0ebc0c0821b21763d341c380251141086e10d906321211fb63f68b870fda2e143f68887154e1fb42a18393121a15dc2998b930abe41a23f6c8870a86116444c8327152605dc3f68b99176e36cc2188bc88fdb11642a18887113224341938a9302ee3b2c88984a10fda3a9c2188c14921b0c9c1178543152624342005063a0c622823f6c7ed1d4e304460c51138a8611644438899064e2a4c0bb90491d952436269890c91430c9c44e80351142031487dc3d725794126835855f1b6610c45f34ecb88b2150c4438899064e08bc54981810726128437292eb096a24342bb8533028a2e9c765905f080213c41ef9048921b1acc4868698845f08bc1a250e7a5be434a44ccaaf155a226455448878672221a835c4a11fd743ec20847cb8f961f7a6e2d219150b01340d5489b898a157486f488790ea150c6e28887030a248c372855b28d6328c54248879b8a3fb443a83b71e3e3d94532888714be10c465586e514dd221e441888707f6226a7e2c38b0db13e8e1c686d891373e9444d4e03875e4c6c1d54b07830a150c1968a928fd31fa440b4a85960e2a12636c62f18d93716300887495c32b842ad946b0c02328e1fd8acd1f452c1617283a8913716ec1f9889a9523206440b880721061b743718681267521d62a18a4b10ea2a443734af78c621aa436e4ad187ae439a565c48f08a12a4e1d783ab05de4712491c1851246155a548c185160e17fc542d30d25d61562541d04f26f6443253fc17721ed29f612385ee94ef0e248874a4f850e3f12525c8751496150c5688a77149e2b1456a8aef14ea2c12527ca4b10ea150c5688a7714fa2ab455384c3149e104421887cf27922a4a44cc4c30942293c20884310f92226496e4a7d9496150c5544a7795222bdc5658dc515cd292e56888750326328c53e83b7149629fc5428a7714eb130c7014a4f89422a0a525c3b7149e29d452586a309421b1441888390f721f243f9846309ca16042c3803f023e06d40e64a4f876e)) (q (ReplayFast.packedGroup 6 0x29de141804704f928fe2188bf8947704bc758490d85d20f5a450d33924a9227635c85ea8fc718bc6744687823e1a1a3edc7f91c551f5e35386a916691f2e353856b098a4de436e42b7817e15f2157c4c3098a305a10dc62f055d04160829213020a086c5e9810504364984082821b20c61f5c1a287cb0992013c44e83431a960adc082821b1142009c8be87010d361b14418882f100e420c5ec911517a11f2e082821b20c61f2c3ebc2b7020a086c3eb87db20c51f5e10d8105121a418a3e5c7d7056e041410d8345219a05dc3e547db97362f643ed8bb88f972ee45258baa856f481c082c105056e3fb2082c2b7020a0c9c55742b7856e3d9408282b7064e2ad22f8c63522510ade2f88a7f020a0cb419386950d220adc53b87e321e60e5c3e58fe1076e292435186c51e3e20bc2af90831ab6370436e8a6f147629aa3e5c32d064e1a543488a35155a2aec34e855f0f962adc545907d105e420c6e086dd156628ee31685fb1e1a17ac8658675109d1f8e0828a7714fe0cb43f18a3b238e298251dc3b70fc7041453f832d064e28fc0828a77064e29fc18c90df0b1a3f3c34e8aa909864f722f8c5f11b4e29fc2c68105065a0c9c3f145f1820a0c9c1968a7f1b4e28ec690858d0632437c55584c50be11f8e82483b70fc5369e0828697245933be31884a921b129fe15b8ff1020a0c9c6d347258b421c9253ec5a314f91f5e265818513ca48e435d929e820b04143eb8bc8949f06141d548838ad60c8a3ebc7d7020a31b42c683450406349a3ebc10521c113e68c384f88e031adc39341058e023d940824701820a293c845870114fe157c29e87d721e60edc53084c3238e0c8c35d8389221a443c1268a6a8ea31f143a847d78d3a352c44e83b71106255c7648a610d8a1324418882f1066201c8418e35222a10c453587d714bd29fe2af83b714c6223e262832322011f8e53184c514fe29223e5c631055d10f62618323906220bc3ee9083087a1512082c7cb156a04141918a4f21161f2c6a5889d0e021a742af8d5b156e1f8c35d8cef22161b741df862d1e320ea433a83810bf617b428692e88fc7223c2648a8b20fa20c44178833100e420c71a911508622acc55387d78d6e0fe439347018f963f3a191cfe921150416527908b0f961c041a4858d0a7a2bd47e7869d15563e9c262819307321f8c8c28177108e21246b488250fae078408284f906461d149b84701949e422c3e58d2115762aac38091851f4f0efc1d581771495349e11b85ae982b0b54070911e949f293c95087cb209206142689387075635a42ac8573079e00940198fa708a1293e60a8a4f1fc2422c0c283ab077e0edc34e8d2714c5293e87b87cb155a1f2c0c283ab077e293c55552a1a5424a7c7f04c15982a1f2c4f29048a5431f2c556929f830a380a87bcc150f962794556508b856e1f2c7f88da7856e2ae24f2c4cb24591f2e4f287cb182a43dc84549e5a53e0d1486681770406369c34e89e50abe4a82450c21304460e0c45052a18d8a20c43fc87dd0b621a142a249e5a6424a7c6d3869d068a43340c282030686352c15b86c510621fe410982230706228426684e922fa4e1429c86b713c9369e1a2929f1b4e2f9a94fd2a1056e0d14866817704060d0c6a5929f0abe084c111838311420fc45c88be5270a10c43fb87830a8d4a8615b8beca53f0adc1a290cd030a2f02922c213044600d287bc90d0fb63ca45de508b973e1f2c7f4cf29182929e653c8ad6982b1f2c7e78c1517ce369c87b4c1597ce163459186a321152b461eb8a9385ee0bcc2f647cb84360adc3e58bd68ff70c6c35487fa94ef061434b832d245a4b6c2ac93c30ae62b440628af318291f2e15b87cb1f591fd635d8a768f970adc5e68fe90fea0adc54987cb17d94626269934e8f970adc5e0855f231205dc3e55189864e433487bc38321752a4ea058eda8feb0adc7f48b2117ca2a4c193918910ee05dc5f68bc120b21f7c3fa90f6a44b080c9c2518995260c9c1df92fb219a05dc5f68bc10abe41648c490fca427086c5e2520784360adc5eb51c794da2994524858d098629fa51fca3f1466449683e9113a0a220c26d3c203211108de3fe82368567369c36042af855e0acc40c5089a1121b1a3ffd0f9064e1ffa7f4c2b7174529fe3518fe8947728ec5198a3920fa157441888390fba1fcc8ca8a7f0b0543e63609089a1124e12845c7ff211543de3ff9384a1c30adc5e647cb8f962f026a7cd4f27091a2e357831b0d1537869f088168fc71a9c262856b26f21b8215bc2b70fc631b26a5c02f238d2fce2b58bf29a1702640d64c6d9fda2aba579c18508864912548cde118da31da53dca7b076e2bca527d0f726551b8e92a91250dc51ffe10183448c2f1b945df42b784360adc3f19062856f1b9415b91f90dca185c87f9225056e2fac5df855f17420c9c1c887cb240e0d0215bca4f0436185c91282b7072643cc82487ff0726342c2af8631076e0abc40b8a9121060cb457b8a8a856f293c30b92250fc60adc4ab8a65146a43fc530811f279a1f1c3c190e0856f1f8c6858617149e1f8c6a582b6a1c341640bb918a9a170edc55a42b7a1fe3262157c58d0cce0abc15b8d0b24a9352e3189112951f0e5436c4a4f9f9e1f8e19393248c2f1b9410d87e317aa1f8c10d9225149e05dc5ec86170726352c53490f91771) (q (ReplayFast.packedGroup 6 0xf549564017861a0c542ff81930b761a5434692750032005c024906b029a0e248af85312425457e09f83d525dd41ae0659045a38e06b251ed0d10bfe4bac843948307a651c411385b7042a0044200930d066e00b41ef9407147a1c042989197208a3f3c978862d0bda09549d44a3da906421c2ff94710b6e4c34a0392eb07a6434410a83370d321af4113840107be4ddc330906b208a141c28c8a3d1fb640448038fc31ff63ac403c805908f20b6c0de915f019a50c4182867f01d251828afcfdb276e4c9ca308dd9202e03541824a3d8ab609b4a4394310cfe126c7e78fad22020d4441c915f1479521e35e8507264e1d62a38c5ff1a2616ec34a868d0b3a49d40268049050a09fc0d6839704a2075406482f528e1520e86885ff25d6421c18a830d2906089c2db821504ce0044200930d066e00b48be94870e0252362989020a90f004435e906b290b4a4c065506ba0d63f3aa41d087062a4edc18690d10bfe4bac68985bb0d2a1a342cd859d24ea09440248281072e3b3c33e81ad02d21d6498a93c90aa5520635c85eea42737649098fc3056a3dca978d0d1080200cc19b92750d363eb49789100a10f17fc08285990b76089c10a908707ea4efca3fc011256746fc9595087820a16642ff930d25d6352c843547d80da03da9a9c0ef0505421e7e78fad220220c43e49087076e500259ec3fd26a5217642e8b3ca8f7132c2679118a56741dc9598034a8f3167410c85baa8ef19f43398f7ca64b471c8ae9324a36f12c48db4dcd86624462608cdcd18223132a39c4b127fd51c625b867ea8df00d40c091f48cdf19bc6955467865a443a835d08707622d5c5aa855f20d5150e35d8542a8934a24676946719595006530841114c9422e32386248b0b422c9508584a7c34f149f0942d03e25002472c8390fe6297c5339449094216042ad855f11ca2992682c6b71a0951b62cc8d130bea191c9e2862528d7267ca1d5469a6d2077aa31c07d00fe0eba74ace95157143869038b2121c22d82a30cfc31fb60ac46ec5047a86219fa822d2eb0aa6411c6464f6987c2115422b84b1208936ee6dd82ad057237226ddcdbb05623da2a2dd33b0efd514e5548411155947ae8f58cbb0aad51469b4925d07a9512652a83b1146950ee2f68dc121694cf699e8169204a40a436d8ffe9f4f060c7d3542b85ca0a923bfc4d10efd227e6e0889ea8530b941758624a84f166433c8673261a4b92a0fcf731bb20ae47ed541d83e20a9aa0dc107028530fe4bc83b112d928fe6188a3f187d50463c192d4a80f501c972540f87660ec452254078b3245fc9ac4b3d96ee0f0459e540181920a82665cccb1c3232d40a98e04a7c703ec09953e18b32189431486492859332e9f08ccb02aa3a0a9f0c14f02a233da5bdc2ef055128f65bd83b1076628f29edc14506f921766e6885d17c94f4617b865ea793124c20f53c58b324b9431481f126b14f0e22692e4a6f34de453853c1962a157c58b4d519aa233b28b1c0c9083e458a062d0b9006a12dc0629324a76349cca1b867ea7533fec9d2d01f0db6408a9cfc4d903064e5c9cecacb0ab14e5e2a9855508a2060c85c538d8d2251448df52b399ba060408881a702be462a1aac69d06aa44023e5c6c5105e420c9c592b30f954e2e1d98b62a7034d541a1537f8d724cec34c4ead969a32146078c6108623ab29bec1a302d94dee1ef9354a6f30ecc5b05377854e4d64972537186fa4dbe0858698a6d302f41ea53638d7634129b0c18324314d7e2dd869506814d66314864b05414d5e2dd869506894d56194832b00694d4e1fa8f18a6770cbc99d4ff180be03147f851b9809a46e29a6c35d0d314d1e28785030d31496e92d8a6ca5b304f40b54feda5b2197c85c813b1fd94b6606282f725b200d299ed06d207e1b6c8344f1b8d7610041ef8f1aa6770cc401a5327891212da992c65f0cfd4c6e8049019084e34d28cbc57b092e122433f4ef59dea3f247cd9001232e3ada978c831105e1f2484186df210e48e41d8841116a907fe0ff92f10cfd4c4e5b083c116414bce25085869823158c61849b1982226c260cc55d18314bc692e82a8a5bf00d406584990aee060c2ac52dd96c60ec455d4f19a7f60d14194803496fb3c6455a4b7b96f62df296cc13b06ed4b5e17882a90cd607fa969c6bb09aa0cc434c52b5898a15ac88452b38dbe1b741e090dea21f1aec88752af813a11b2956c13f06ed484e699866f1bb1306e34b83789827484c88088310f92104458a93d116a926c6609856b1835269e4d389b10ad626a24dac9b5255715744d752a1a156422a930c6bd0d3148e65a883c11621484e58893d116a1481e5e0855f1799442e35a910a8f972c4c3e58b148faf1a743eb51c7817e077a8c3c4e902d206b2885c33106f143de0ea80caa1c30f047fe506b96aa2d3c8358b50a1bf42ac5ab4cd383d2334a845cbb7178e2ea42b584132011421e5578aad154e2aa42af906a9fe301747f6c3d506ed3fa604881ac9f4f13642aa4f6595160f0454b4f0d8b320a6c3128f0d030a0eb417b92569e1b3d947864ac389422b0a7b2c29b013a08841654f0d853616643148625092250b2715c63121b12286450931c9b831adc2f54da78286148a6a7cb1d131204bc5d74d4b830a1562690c2b90cdd15c6331857099d3353c8434b35848a0df253fc3df0841) (ReplayFast.packedGroup 6 0x34cc0a88eb085f3157c87e41ff809a069200bc5ff002e00861129356802f005c010809d04423a5a010c01707ee00440ff853b002e00841fd85ff10fa0fcc65882f90d26165c2db8315061a3e9c0c193c90ab210fc2bd81410b850c3618a868d0d2632c429d8c3f0842462c34686950052041c186824918aa0f541bd430d87024da41ea806f061a09fa62ac261049246dc3ac4315872e0c5405e830d1ce930fe8b18315113f050429193c90a410c561cb825124260c5413e42f983fe0be400b85ff10fa0fec1f98cb10306462a1b1c14106f90be617c81ff23150be601085ff10fa227c00b83fb03fe0fcc658810f021a041c0148c550a763f3c2bb85ff10fa0a9c17c85bd147a0e5c1e98fc31ff63ac480f93a900ee0b6c0de86991fee193c2f1864d200e3e54065847f03d2033485f42f98aee17fc43e82a70b76498461f82f926d20f54179830d14ee0d8c34c42f98bfe36d417c4c3f8c5a50c402381df1996269c1a88c3e85f319fc17c91b69b6b099c9784c55821e041c29d8c550d7633761cb9020913f17fc00b83fb004207fc2dd853b28da4f142329315113d32c68ea803483ff005c1fb801103fd2c0603e808123da4f9217cd3a904aa0be20ffc01707f617fc43e83f303fe1a4c34a8b011962336c01a807d0ab132c67d381830222156409e921696fb04ec1be4b019f5a3f3c88088310f9250041db945283ff005c01081ff00f60204236807d010247ac03d80291d9d225e186864f0cfd07fe00b83fb0bfe21f41f9803503fe13640c18b0083ff005c1fd85ff10fa0fcc01a85bb004207fc1538b7d0a6215dc66e8cb1071204ec51e81710842095c1348fed112d32c62bb80f903260f4c6da81ab034e11ac658815d02b634cc7fd8fc3203e4044778901700a6036c23d8cd499630f4c0a68ead02e23fec7e18eb11c9a095c6588f949d5b099c136867f1fee1d626e0c68f0d2204426dac1071b6a05c40b7825704d2068c7564db584ce0954136937d1d5933762ff930f1ed206ac1348267020e05c25bec01707f617fc43e83f3006a16ec0ff80211b822df4609d33b26c52df601a83d316fa11ac2588671035a15e466e4b7d854e3c6c2368c13012604f426a82a7029a064c0d181110d2231549008b7d24ce0a0c17a8c9d21ee125c6da4b7d87a619fc12985eb1dea3f3c92d83b716f9304e1e9813d09aa4b64a20816f04d21a64283867f0c5a3f3c60990e09e370f4c13382551d5a11ac33f862d1f9e304c74a4ead88da06b4258867105f243da6e0c01707e607fc01085ff261e3da422b90b3035a0c3424883d519bb4cf47e741ff802e0fdc00b80210bfe16642dd93c5261e119422080c50022020406590f7062a51f2062c30d0c9619fa010c105002e17fc1fd83f3004221f400883f307f651bc8df803503020ebc0d5809308d24db432492e4804301f403f80c124ae008200bc5ff10fa005c11083111e42344c2dd82cd00fe1a54346859b0b3201340489275018a008c95992d703fd29ee2cb8a3d8d720934815491781c6028a472d0a9035922c62dd859b0801227e3ac885d80de161688d91c4802f005c1fe85ff10fa16149df87cb802233722c2c0170b0a0fd4843946d0b2e0ff444f85ff10fa139c3e593cb273e4e5c01a8917232d1f2e843858510ba18b400b84e707fa165c90c81772232043434c90a70d361adc7d687cb1f9e2394362485d8b0a005c27385ff113e421c43e946d054e0fd42cb83fd0cfe126c4589311277e48640d6803528a2070c079915d22ea4e7c0869327090a43cc8c390eb214e1a6c51e885d17d928f636288390fe6161c63645858bfe21f400b93bf00220ff466e889f0bfe005c1fa93b1210e4efc53d83fd147a139c0d681c324023704879918703aa0a0c14280c500be16dc9cf90eb0d3616143168fad0aee3f3c95083508b0b19fc24d8fad0aee1b1441c87f30b0a3f3a6e0ca3d035a4c9405e92ee94f717fc2cc85bb07ea0ff410a93e100224d8401a489f9fe2344c1338253042a0c549db801707fa0fd42cb90871e3650ac2ff867328ee37042f5889f2876124c34d86b921724b1c90c81ad020e070c75686c510723f3c63687f314f6160a756c3d31d5a2176608885d1ff941ae2ce8215048a0cbc1004ff1a0d6421c78d8ff1002d4dde12d8380a5e30ddc12985bb255b1a54346837a9fe30ff41fa942b061a0c549df92ef21e60e242108ff126764ab42ce821525bf091410052ad87fa4bbc87993bf07ea00d483b939f1e6219f433992dea0d741ac1138315255a4bbe051915ea55b005c8358227042a00441fa85b721e61af4875d3bf15be00d483b90eaa0d70c3418a80170bfe16ec1fe93b70d261674128906b24270e5c0378280a0d713a48c381ad24020a0278dc30d062a005c84385ff0b3216ec9f093c5089600449e580ca947b028c98890468cbf1cfc38240278bc61a6200bc5ff210e484c51e906b002e009c05f94310cfe46e48ae81ac804f28f483580170bfe421c90992eb276e4bbc113915f07124bc41c48401004e00b478d93270cfe42bc24b92ad0492197a978c5ff29194bbe83585ff0b761a54346927500920a1413f81ad0712092499252138b324c34a034017947a421c18a9427276e50ac00b506b8bfe344c2cb824d2902089c9114017861a17fc00b825304ce41ac810515f83be06b2835c53b0a62)))) (q (q (ReplayFast.packedGroup 6 0x11fc8ec8d86aa77003c11d5539884e32249008d8486070ab4181553786ca35ea1f6c48f07d954d61af8d7aaa6742d46bf553180ae1c8c85f87b5002610ea712c0771c4954be6bb92a51add54b60da81b11b0e35b424485090af51bde11f9079228a000437b552b884e54aa646c4651919476623c84731b02360c04091d89ad30b4c02b90bf0e420c140f081e90f320aac6bb8641267e437430383a11ad154ae644952984da35eaa93c5d31b11549612a8d7aaa47098c6bd5521aa3a0524a8fc5091b095476a8a8d7aaa370bdca8693d0aa3311cc2408d831b1642bc4cd84b32515545ea8b8d7123fa0574083918b03b5545e0d78d6f283654560b28d84aa2700546bf551184f235eaa87c41d299714346c253d9991e12ea2e5c5d10b954c4e18894caa2f34b641d98a969b3f367c9ec4e8996320f045ac450b8a16140434c4d91949229541e08a7289e713cc1424d8da6262fb25a2d07d1689273658b83c116ad271e06b9178934b269415a82ad1b2126966c682b11d1125664a989a492ab146c34c493d927a25544e6811f138d255608b8119146d24f64ac893d02422552a7ac5e527294b661db83b114a9218643089769437054c09b42db80ee0b6a4f5d4f50595278e59b855d167d25be32392d89297252c50d811f13c5254e4a9896f13d5543634a861d0e29542e34c83a10c5154262bc8b010195541e0868188aa0b4c341ff5503803a00cc202550189922032943c175250e05b2a7fc24d050553f600c802b046253d49eb54fb849a0a02a7cc4a50b0d441e1c191069b4301ec03f8da0a9ef089468954f5803200ac18882309603030c58054ef818201fc03e94eb29dd0b6e16d87789c3f0ad41588e1ea9e71a4434a85e8a49f493c31354f182a23912a77c3d707593f1635a8fc499a30304a3183d4832f33440cb48898d222222a76c0b9003201baa75c32d28c553a6040807f0c51539e35c824d0bde1a541bc530780fe01f498351d19052474465454e5a62a49cc23654e384fa09fc1c494e1a2360b32a6fc6a10a29537601884d729b706242ac54d985d2032a9fec46d085e4ff2a6bd4d5052e228aa6ac035030e47d2a69c59900620a6c19a92c524760ebc2488187089d534603f80812475533e14d840f299b0b2c07380a0a9970874163519985ee18924b9c4912435204e8cc881292bf03ac023493f92be25cc090893ea99303ec0df8132a98f153c2ba413581f604d2a62c7f90b65119e23380e9090a12e2a61c1b5024d530604a82cca97f11ac77b54bd8e1e0222a5dc1bd27c5527e07882cc95ff0e24a4f4a219442047c4f449ad95c6047c4d649bf937e047c57f49b581ce06b24d3c9a7136a26ea05bc0e1016d52e635c8380a96f024416654b585f638ba2a5c50521690fb61f6854b08ad52ce14b83aea443007491054b1894619a2609cc13006952be2238936a95b125c247929699cf4cec673514b85aa452a012c0330056009400e88a287bb0f748d454ab899252a635d813f0a4532f62af8cbca25b1a842ae90d689f3130435391850ac613e248bc0fb036244b2022c045122d43a686984c121d14f3e26293cea94f0e34a4fc13f02e1422e31886129f673ecc1d74edd8b3e422a6cfd49f1dba367aa52c38324dd528e31b86a521b152863239296a93f06746cf4c1b8d1e306aa4ecbe116b60f0458d549b85e20aa291bc487084538562ff92c2832f065c6bf4e0f8cb648dc32e41979c2a065c7074d9f9b5a06546cf4edd83363b7240dc81b0cd152663a78776a92f00b420140ff81fe04caa4ad3b30541524e1d29282a92314f40c5548f87ca100aa46c65b0bd552269d990dca90f042c0a54c8d890a3232a38c01b28e1520e0e19448a8fb013c01a83f526c5367603b80751b3951de2db9362816f0b5c05b476b83ca0ab43b554718062100aa36c14f1af5518603b82d1055a447aa29c5970bee16eaa28c1070289513607581dea88312341f38424801b0034a13c013217d501e2b1897f038e27faa00cbcf131e071c50753f1890611dc2c04d3b8b2e34ea9f0c4830c894f5602a805706ad4f1688d827aa753111c2ac53978f92512a9bec2fb0cd14d8e0278230a6bf0e44112935ea6c31a542dd533d8b4210642f753258d2615542ac83ef1595383670686e0a6231a5c3488520a5e3128c977c66527e216b296cc59f0bd5305623a81c118294b5e400884aa567128c82752a1889a154a94ac1c107863c6e0708475223d38be2c687fd10063c6c2d746119c5e1842933c04f19b5017602e91f5020e00d2930c5c12015138e3fc87c90b660cf4271525b853a0a4c082515180fa03cc8a852578bb242728ecc0ef00b6476290fc07f05da032a90bc0fd035e05f2909c1bf243d47ae30f8ce0a38b166431251b79f2a0d3c7fd51978b3e4b1237cc6a70df246128b1c38906ed08e611c85c6a2c340042e08ff4a1d710bc31150e18a7213a2853c61f08a1421e2af843ca0233e3c2788f969fe305440a78cfa9fdb1a54346837c9ed3341c2e08d2c90770c6c41d83569e3749541018287058d3bd6962829b1bc9040e01f8102998f0b5c6634cb1829e32c244bc5fb112d12b606984ac994303446504ead80ae513274bc07927a91de602a87789ceb06cc94a4db58b824e9c8b0823e996306c49f14c558ec61c240348005047930fe03a9488862b03cc8c1430d9c9a) (q (ReplayFast.packedGroup 6 0x16f493e8d7f0ede35dc2ee857d0c0e187c6c38d8108fe14fca98476f837202b407c803103d20e747128e0702fe11e43af853d1b0245bc22b8607051d15f62ee861d0c3e1a642ac857c8e8f00a401180cb060e1d0c03281c9020e35bc0dc83bf004e35d4085810901f200c40178777101e1d1c6c087b10bba42cc6bb853d24691d1e0188065101e1d1c6bf81c9020e35bc03a80ad0372009c6ba80570212042c014802301961ddc39187b50e421dbc1df80f9005e0f6c3c585dd1aee07a466a83bb05151e2e02b8607087614f42be86990c3a1e2a2bec5190af9203e03281c9020e35bc03a80ad0372009c6ba80570062042408580290046032c3bb87230f6a0c1c3a183bf01f200bc6c3880f1b0214fc654839d1aee177430e86070d3210ec1ed8d7f0a36559a407cd6f0f621f9e2aa84568f63015c303861f0f17334c6bb47778eee361c23f847b1afe3604ab393a312a91dde3a38d7f08e6360c3bb84791b011dde32e84b313361a6428c857a8e8f145cab3430780ca07240838d6f0372009c6ba805700ea042c08480ad00621c7c3c58d87060e11cc2388d7f1b02145c93e9440860f00c4084810b00ca041c6b781b900ea02b40138d7500ae072438f8029004611bc3c58d870eee1d8c1df802f1b06476c6bc83070cc21d1c6bf84791b0219742de8e071aee187c2ee478b88fe35fc3a3d27d286d07260118029019a560c065848b1b0501960838d6f03720efc0138d75021202b407c8023005200bc6c58065019a560c0658d83090e12242428d7f1b0e36042e086db0a7e36140e4880f0f624f8441a856f8c0e17746bb41c9ab06360c2448d87090a360429f80a90e861e2c0be856f032607245218d7080cb362c0838d6f0372009c6ba805700ea02b43a387e70e3a1e7403284eb299635fc2e085e7a84e1052032c1071ade01d405681b9004e35d402b87e70e421e6401880651b0e179c2e084211afd179e36d80ad27c2181c2f340658fce00c49368d7f1af60194a8a814880cb009c6ba85c1020e35bc03a80ad037201923f3c109020e120c240847d1b0e35fc6c0851128811d1e6c580271aea015c08380310b7a1d1c35b85e70fce11dc2408d83212635fa3f3c6070b7a362c6b781b900ea02b439087990c8a1b6c6c394ad0af5179e0838d6f03720efc0138d75021202b401785e68e8f16f46c581071ade06e41df80271aea042c08480ad005e1a642cf85e78bba35dc71285df8212041c018848308ee12046c38d831afe144484945dd87560aa2013d537021604240178251004e35fc2e7c5df0bce1a62013c10b021200bc12881071ade02b42e7950f191254ac01381bb1b0e1224aaa42d988760e64a944027804e543c6448d8b0902016403a82d90bb9173eab680290046032c066810b021200bc12880271b16120402c81071ade01d405682d90b9e1776ab291488b9f00a401180cb035e35c4213937485b305340a486b70d32173c6c440ad859e0b646c5802f015a1774aab82508bbb02b4ab48d7905aa55c216cd56b015902c66548d80804f177401340ad859e008c014802f1aea0b8416982d91b1635e46bb80ad019602c415191c3269502c66ba82d91aee0b7c6be958f074a00c40148023003646fc05682e11b1600bc30e80b11b0e15b426a8db90a3204422b6d54f09b215f2058cd7505b235dc1708d8b0c3e360430382df1afa563c1d28d6f07320b4c6bc8029015a008c6538d712392360c05a80b101f200c42bf853f19521d1c3da87e7087615b41ed84eb1fee35faac7cd7505be35f416c92d11aed02be2138d7e815b35d416f8d7d059e0f541708d8b0922360424a8d7f07b6125c6c3802305b235dc1698d7905be35f405a80af015a03e4018801b00520e648df83a51ade14fc65487410e8e1ed421d8607057a35cc0f186ed007a55ca8e4c2e11b16122c8e453a38922186c9d1558d8382545c1b08d7ca84b0b8427885c12849208e23b848108fa360c6bf8d810102208aac5c47705c61c72a93d5272685460e1759182ab13057c8ba5587a24e219aac2c01f00dd560e06d9572ab03362413c946caaff360cabec4272ae555ee23f8d7f090611ec6c58d8107ce1ba2abcd3b3055155de98a8d80aaeb0364ab9d511191155c6a9a8d7caadf1204241847d1afe361c2a58d80aadb543c644552b81b254aaa91d5231b1155ae16b952aaad3096c6bd5567892a1092ab2c03d2a99558e0789262aa57362412f8d78aa1f09846bd53ad84ea35ea91ac39d02fd190e6c5866308ee03842de82cf019213aca878d6d00aa06f41208d7505da35dc9d687990c861b6caae4241837a01541a790c90e3a45dc3b0800f04814326004800b24690c0e33180e1059e0bcc1778d751aee54ac6b98e0721920c0aa87c4192a1d558616782e705d235d46be81e9069e509612087352849557e6c58481090635fcaaecd872ab714146c25559aaa60742aabc5d51b114dbe084936eaaab109c6c15553829a054caa8c1431ad9464616882ad23ba4642aa7c61f244d55366bd82551ae554a630382a88f4354a46b9479f8f3e1e8486091270266552e007823c80b7016c07680caaa930e640c98188aa8f06cc16a87aaa3930b4c16c8d79239235daaa2d3752a8711cc23884771afe36046c5952728814d468be9350aa2354446c4554182c63612a9fc2ad1aed54f6a9c9374a3b3) (ReplayFast.packedGroup 6 0x35dcaba8e24826755cc237851b05b20d240138d6d0062006c0118029005e04cc6c281532ade35c46c58c9d0bc2176c6ba834f1afa0bdc06583d11b725512099c0a9016611bc28d85bd004e35b405680f90062107427585df0265186e6be936d1aed17660138d6d004600a42ec451b8062146c20f45d9a4a603d46be91c1069e35d228dc0271ada02b407c801b017e11bc249848d090e361c6c08d83037e01e4ac1851b229e053403781df1912054c6b8451b806213ac21042d9804e35b405680f900620b642378493091a121c6c38d811b0606fc03c958322ee13ac21082d90926361c0138d6d08de06fc2438d832b0602b42468d8100f2015439091270b7a36242ec823f1ae90b66ab982d91af2146c6c18031083a1354275841f004e35b407c861b0a0a361c0df8139218219140a6815322ea35c2322d5750b7a009c6b680ad18aa35d42e785e5021a362c6b78483187d186e018841d09aa4314013955b0a41177e8608c550bbb35d42b7c5d91b110b6628d8d8300621074011802905b203d48c1955e8a3700c420e955d2b0600c420f85bd083a135427580271ada02b407c81bf08ea45dc03a90c91ade35d408685ce8a23495c6c442d9804e35b407c803105b20b9c17482e51aea35f46bb841d083e13ac2de941706e71cd443342d9804e35b405680f90062008c01480cb00b603340788c891ae2054c0d8877900ea35bc087c10d021e0b62183c493091a361c29f8d8083771d043b081e900cb0d3c11d4027804e01946c582f11aee0bac6bc8d8905ee35f46bd81071ade0e74aba826f0ed635ca032c02700ca35e417282e71aee35d40dd875f060e16f4703430783761d7c01380651af20b9c6ba82e51aee07a4a898027019247ca0ddc1071ade009c0328d7905d235f41728d77073a0b9c6ba81e90376032405680f9006245bc39f828f02fe181c306853d08ae3602032c0651aea041c6b7802705e635f41768d77073a55d43b5954c80cb55d40dd80270192041c6b78075006201946c38483060e32242128d7f248e55d41b94425aaea17041b9c8530f410c1e0dd8057020e35bc03a80ad0e3a1e743909127060e35fc2e0801520f2004c0028349082a4524275814d02910c1e01380c90216042401882d990823622032c03100ca11dc2408d830ade35fa032d5750376041c6b78075015a009c064803100ca35fc2e087468377009c06480bd020e35bc0858109006206ec6c3951119120b646bf84271b0612ec33b8d8885b3145c6c490bd0849009e0838d6f00620b642888d7f004e06ec6c380658a2e1072013c02900460b6406583731ae24dd41838d8b2ac635e43318477019a01946be80271aea041c6b780750a3635a21b9c3071b16177c1b9456f8a2e424a28dc5111afe0b64018924686e7041c6b781af05b214446bf8031248e009c6ba8057020e35bc03a80ad0052008c16c80cb019a1c7c3a185111afe0dcc6c080651afa042c08480f9006241e471283491aee0f641cc817f0a7a115c31086990a3636242eb84248a230dcc6c083071b1600a401182d9019603340328d7d004e35d402b81071ade01d408580ad01f200c42e084812a7a35c40d7871f0e421dbc83c92a3217e1d0c3cc8d870fce0d240098607082a19142b591dd02fd0dce1838d8b08fa00a401182d9019603340328d7d004e35d402b81071ade01d408480ad01f20dcc6bf856f028214441ec8d87073206ec89f8ca88adf0dcc6bf83071b1611f4217802900460b6406580cd00ca35f40138d75020e35bc08580ad01f200c421285bd0bba489c6c34373860e362c0138d750b821ec2183c02900460b6406580cd00ca35f40138d7500ae041c6b78075021604240568031101e181c1838d810c360dcc3bb86990c3a54346bb8349028207a4890875f0ec245bc3d6871d051e05e42b7437380ca35f41b983d68c37041c084810b00ca35f440783071b0216f493e87b11afd0c1e30d861f060e1a62407c2d900ca35f4085810927a2172c6c447b18052008c16c80cb019a01946be80271aea041c6b780ad01f211e42ee8d870ede06bc3c5d53d1ae11dbe03a8747a0f20d24a9045dd80ae01d40dd90790e3e0d243a183d90afb0e64654456f8c0e167c21d956707b635fa183c3730e290b660138d750ade0b646bb846f00ca35f40838d6f060e35fc249848d092a361c6c08d8b0376183490843078afa360c00d83068afb15bc16c8d7708de02fc0328d7d004e35d40838d6f015a00a42439249091235fc6c58d870b8206ec712456fab06360ca888c8901ae35c4ac48d8485b301946be82d91af60d84a8b42d980360b6424684851afe360c183c0bf084e3224aa0806e85b3041c6b78075015a11bc0138d7500ae1c7c3a187230f6a06e405f80f9003600bc6c082d905520e646548d87092612246bf8d83084e3224a90813b00dd0b666c08d8b08de01d405680570e461ed439087990c0e4b9416c853f1b0e124c2448d7f1b0617041ed8641094610da16cc46f0062006c21c8459080506e623780f9005e125424b84911afe361c6c0853f19520f6c16c4065804e35d402b81071ade01d408480ad01f200bc1df81b900ca072418387430afa11bc24a849709221c8c6bf8d871b021ed429f8ca907b60e742b7843a8afb0c1c3a180650392041c6b781b9077e009c6ba807502160424056802f0e8e))) (q (ReplayFast.packedGroup 6 0x361c0098d6f01920b6403c94c71b010b660e48d75004e35b402a80ad0e3a1d8416c8d8b05e244846bb42d9821e35fc05685c1047d072602d8d8703920bb46bb82f51b1601dc05682e71af255d40138d6d00aa0bcc6be81bd0e461ed41b9871d0e66032407c82d91ae210948a7881f28da0984644442589d615d21b9c0131ade043c6bf853d0a9e20d46c042d983920bb46bb8077015a0b9c6bc9575004e35b402a82f31afa06f439187b505ea362c064805b1b0e004c6b7810f1afe0b6427581d70aea360429e883485b307241738d792aea009c6b682f31afa06f41768d7700ee02f405680f9229a453a0e4d56d021e35fc21381c883af123ca6341c980b6361c0dd80131ade043c6bf80271ada01540568031004600a46c1929d091235c406581b101de32240a981c909d615d429e854f1b0201e41ed919d22b61eb401e84351ae6116466c8d888393016c6c380131ade009c6b680ad01f2453c03c8d810a9e42520ddc02300520334ac180cb0912360a02dc05b0267548c6ba405b80b635c40998d79021e35fc0e48d8b0b82009c6b680ad1af6075c06b81ba83af06fc278800c80b704cc6bc810f1afe07246c585c106e6009c6b681d700b60b641a4834f07a235f21b9c10f1afe009c6b680f905ca0ba46bb8d7d069e0dcc90941d78392362c0998d79002635bc0878d7f004e35b407c83990302075c1748d7d069e46d48f7921283af04cc6bc80f1021e35fc0e48d8b0b82009c6b681bf09e2004c6b780ad0046016cac18d8322a2360441481d7029a1e7a0e4c1331af2009c6b681bf021e35fc27880131ade02b407c82eb039202c48a79177084a05341a4834f1ae235f407883d10302075a058c0131ade00c4017807700f235dc0588d80884b04cc6bc82eb0392009c6b681bf021e35fc27880ad01f2453c0a9946d037709cc64441b98b820032099d57500b7009c6b681bf021e35fc27880131ade02b4018802f001a17046c58d8900b601dc03c8d771b020bc4058c4910c3e0aa40c3845680b7009c6b680ad037e35ec0878d7f09e2004c6b7810d01f2453c8bb814d1b0a0d2436b87e4801b4a8c00684148027043c6bf80271ada01540568075036e548c6ba805b1af202c4aba85bd0026361c278847f0e461e8c2f34013826635f4014805b1af206ec01181b9019602c40098d8b2a4635d401381771b82043c6bf8d6d0062006c28d847908e647646c08d8326ea3224a8c8d710bde2054336834923d6109228dc1331afa00a402d8d790376008caba81b90196009c6b681b700ea05dc02a80ad01f200c400d919d0e7e146c1a483d9073246fc0bf81110a7a135415b451b80ea548c6ba80271ada06dc02d8d792aea02c42de80ad20f104ce02d8d792a4635d40138d6d069e04ca02dc0131b16548c6ba80271ada06dc03a810f1afe02b407c802300520bac0e481b90196016c07880f5191235c46c1815308e61de41a4834f087745ac6be41b98026362c08781b91afd02c60098d8b021e35fc05881b9891655fa058cd79004e35b4a918d7503720d3c6be8349037605dc018801b004600a421280271ada05dc6e080131b1635e40dd81b90692548c6ba834f1afa146c6c380290046032caba81b7015a01d402a843b233a1cfc07c943107b2187c1cc80b08a3700a401180cb0062006c01794312a360f648df8db90ada0eba21dc0271ada548c6ba81b9069e35f41a48d790376004c6c58177021e35fc018801b004600a4237847901963604a18861f084b0f648df8714837335e40dd95231aea043c6bf80271ada008c01481b908de11cc8ec80cb26ea322440a8d70837335e4aba80131b16009c6b681b700ea043c6bf80ad01f245dc27584f11b0e05ee24b857a826706ecaba80131b16548c6ba80271ada06dc03a810f1afe01540568023005200bc212919d105a04cc0bd873f0f5a13ac2788d770732361c0dc82a90196181c30f8d8107b610ec29e82b6884b043c6bf80271ada008c014846f08e6032c6c180ef26ea322442a8d70837755d40098d8b2a4635d40138d6d036e043c6bf80ad01f20bdc1788d7d1aee0d3c1ce81bb026605fc23f853d2302361a009d5231aea009c6b681b7021e35fc05685c10902004c2128d792aea17741a785db1af9109600980c9021e35fca918d750b82009c6b681b701f20b941748d771afa07a4ab0839d069e5094275882b1b0e1d7c39f890b02fd004e0878d7f2a4635d42e080271ada03e401180290a36004c066958305b2032c6c1834f091212146be8d871b0247748e84013821e35fc24095231aea17040138d6d036e01d402a80ad0e421c8c89387a30bba177c6bc8425002a32240098005082a04bc8a445df804e35b4a918d751af6043c6bf8481036e02b403a80550e42449c2e08267287a35ca2eec10f1afe12040138d6d036e02b403a95231aea170483c451b821e35fc24095231aea17040138d6d036e01d4056834920f20b660878d7f004e35b407c802300520334ac180cb1b0612242428d87196636020bdc0271ada01d40db80f9015a1de40a68055233a1cfc73a817b1ae2064c0ed4133804e35b403a81b701f202b43bc814d00aa467439f9259073a064c73a81db1ae1043e28d85dd004e35b40188133037e06dc6c38d6f0926043a099c0271ada0b641a78d7d015a146c2de81331186176e17482ef1af2) (q (ReplayFast.packedGroup 6 0x146c18139000e35fc03080a72a4635d41699511191255d402983df01621c7403c8d81091a4db40658d7d05e205e432190b482f3001c6bf80792aed02c602d8d7700fe00146c180071afe018405380b1083e4db4065841d1afa0bc432140b18ec254446448053014e55d409c95231aea0b4c0038d7f091a360403c919d0e7e032402d8d77016235f41eb92d106920e641d2823b1ade003c183817e8163029ca918d7505a655d4a888c8900a6001c6bf848d1b02124c6c393a10ee200146c184951b16198c41e8d7b1ae236140b491c680b700146c18139000e35fc05395231aea0b4ca888c892aea014c03b8e250b7a0f7ca1b80b71b15001605880071afe05ec0dc8d811b16001c6bf848700c2001411f936d1aee1834a918d7503d204e405382d30026381c3af876722de1eb43ca828f0c820e6433084b908b210e429e817900b500160dc8d8100f2001c6bf84870272018405395231aea0b4caba82b71c4a001430d42b7800e35fc0bdc5bd213d001609c80a72a4635d41699511191255d40298013217e41e40028349069e45240bd8d6c847f35f424381bd038235b46c385170af506e66c480071afe0f9c24393d88273361423780071afe0184ab78d8b0272361c23a847b1b0636048a993150c9e12ea09cd56f1b16001ca938d7e800f004c00380b305da06e4275812daa3a0512003c0131b0a0c0c0038349025a35b40a581430a12057c09c8d86825b0c0c6c281b11ae221446bd412b8692004c0a6812b2aa1001e181957d1b06029ca918d7505a60b640588d8b047e1d9c3ca8007025a36d46c08485191a07243039264825b053400984eb025a0ada003d5231aea55f46c182d92a22322405382d3047e451438187670f460c0caba8d85002601a4003952d082a35c427583731ada06fc172437382be0512181d5231aea55f46c182d9014e0b4ca888c892aea004c17681b909d6052c0a28349029a1bda16cc5c1060506e60dc847908fe360416c8d86837355f46c180a72a4635d4169957503720c0a16cd57d1b06122416c42edaafa360c17683038162362a176c0a72a4635d46b6957d1b060b4caba8481037213ac27882e59976361a16cc465096d0ade0a28d6c841b35ecac681bf1ad9029e0538d788393119425c41bb80c2032c016841e82f705340a14139836a35c2087d3431b0902c66c480a71af235ec05882631aea09bc6c280ef191235cc05e80b51ae219b4245810f02f604e46bf417b8ba6427209cc6d705a655d400981390b7a104c32c86050b3205ec6b68153107e46a40048ccc82f705940a281430a06143c9a6413983c60b4caba8013047a451438191a9029a054caa98d6d06c205146be84eb03660032087c0132af6361c01191a11ad902c60588d88816b03cc058c66d015b122c25d40a987be1ba2053d3ad1b11016e88c8d6e804f03d48c140239ae232240a980a9016602d4011805f1aea009c6be916b069244ca013c0a90166017c47f8d748047009c01182eb23b5009e009802b003200b40408d811b1211e46bf85d32871008e6b88c891af2016c6ba80271afa02b41a48d711912008c059846f0af615e405384eb0d7614f426893671ade286c0fd87310e6e1cfc3c9817f240a0e646bb82a90c3a1dfc1ad8d7a815b32240a980a9016a54946c48d730baa0f7483a953e814f11bc053857a804f35c4644805b1aea11bc2bd8027014f195c6c084792ab635fa013c02326ce35bc01383992a6a0f6202dc81510aa0d2421d4027816611bc2bd918109d614f4106881e80470bd417b8d7510aa35f2009c10f1afe004c6b7802308fe11e46c386571b01008e0098d6f004e35b405680f9004600a402d8d8702f6029c09c8d8b0162125c06581bb1b064dd48f380ef1ae235e46448153115d06ee053805b1b0e04e46c580b1037605ec0878d7f004e35b405680f9039235c40d88427229e560464441c9821e54e46bf4139821e35fc0e48d750b82016c6c380a7037605ec0138d6d015a008c014800d036235c4a88929d2aaa3222053c17b039235d40878d7f004e35b405682b7014e0b646c585c1048235f417482ef1af235dc1818e071b061d9c3d193a726d5029e064817b039235d402d8d87021e35fc0138d6d01f2029cac195751b0635e42ec82eb05ca04e46c58d770e6e1704ac342d982f607246ba80271ada02b407c82f705e235f46bb81bd069e474a15bc17b039235d402d8d87002635bc0138d6d015a03e42a78d8100f20adc16c8d8b05ee35f40de91ba85b30adc0098d6f00b6361c2a78d810a7a05ec0e48d75021e35fc0138d6d015a170412093ab1afa18341778d76856f03240bd805b1b0e009c6b680f9014e560caba8d831af2176417582e50272362c6bb87310f5a0dca0bdc1c91aea016c6c3810f1afe13ac0bd95832aea06ec6c18d790192176417582e50aea362c6bb85c110ce24bc1b9417b821e35fc0138d6d09d6016c6c380131ade008c014817b036235c4a888c89056e4a74aaa42b7817a03242ba818303b905ee0bd834905b235f40878d7f082607246ba80131ade02b471292a51aed05ee275805b1b0e0adc0bd8d8a85b3043c6bf80271ada13ac0e48d75069e0b6415b8d8b0162104c05681c920f235d215bc2d9039235d40878d7f015a170483c805b1b0e004c6b78023005201e46c0848f0a9e0adc06542d980b6) (ReplayFast.packedGroup 6 0x39047028cb51c32215471646e98106269474382b91d391a0e93b841c8cb300bc019917f1e9a1012327c94b0c9e046409089668c9f267408b8ace8c8b01349204643809606aa30dc0b903b9182e14d94d31e1a3be22f3d11d27a20ea22f2c22b1e31178693b84208bbf31e429789ba8bbb1634a0185ac8bb750040ed8f3e8a8b157c9d785448bb312a42508bfe8bab18a41658491285d174e6088c78854f00cc15082a705e219522bac38f068d15be14d82ca8adb129433243ef87de115228dc4c9099a28f228bd4a11dba1494a2345118c8e465a280c64b2499055e36381570e7620e2276cfff1f8e0e7477944e18d06138225cc21d294908a611492fa88772d541da8a00886b10d408c811f13cd10d650f811715a510961ee8a17022e2b221eec119023e277a183c081091e032a181ceaf1c96054469840bb81762be20bdc17b16d10bb62ae8c4285cb2de457842d99896415c62f42b7865a3732158c68f0d2e0dea147d4510a721ad41bd42418b3e1664302423f80e60b441588304847710c499b8546841b162c97741e9a5ca523c311405b80be016a099c62f0cc9043e0998691021e2f3c88081790d1e1adc087922d176d06e62b5888e82f31314441410f8d6e2ea40878b5682631134311410f821e2f3c35b83c1027204c40dc88430ad605e41d88ae683730f044d388428263043c5e783c1108604c42ad872b02ee2f3c08783c1063e1a6c2de91011b5e4214418882f09da1e1c412878107660e7c1a9860b102105ee1d88ada82631a6c09892ce82f31a44990413987820c7c097835482671adc5d441318f921adc095cba921a62e62087c6b9162d02ee1d88b7e81670a6c31440b1806a169c14f80af888e18a2055c3f10069029e05d80f324ce11b201ec6950d1a0de2011c2211a75004e23a81c10f55003e4b8898f078225da006c19d2295002e06f926a8013013466d4007886619742488628800b110494b400388d24eda000c1331af600041698d7904ea3622000c005000200346bf800326ea550c23a955c80070004a88800f000a03dc0048d811ae200346bf80071ada32240058d7500061c0c3979145216a4c5427585bd2a96207a004c0071ada544423e847b0011000e6b8800b1aea001c6b695111912054c007800501ee00040068d7f019a01a4001909f0e3616f42758c552182207a005d54d000e35b4a888c8902a6003c6bc8013000a033405e91a90e061c2c3b486f3004635dc436800b1af9008e0098001001a35fc2b79074801f004c00080b3000e35b400280cd017a544464480f501e2208c6c18d711b16003c0a98d7522d623fc6be401380020d240098d75004611d46c3800d1afe556caa14023800e35b400295111912360c9ba80f51ae220546bc4013869200346bf80b3000e35b400280cd2a223224a928d73001e360c9ba8d7102a646a4381872f026e13ac8e68d88801f00346bf847508ee361c6c585e5021d00360038d6d000a5444239848108fe360c9ba80099b16008c6c34001801235d400080051af60d7c9ad400b83ca4642004d5111912004c6b981e3000a033405e8001001e1c0c8a2823b0692002c3b480091af246446bb823d000e35b400692a51d5a06dc6b7400b802635cc0f1800f0e06451411d8001000a0334a888c8900a604ac00587aa801f004c6b981e32a22322401e8001000e35b400280cd017e01a46c281531af635c49ba80f1084e35e46bf8d89001e46ac1ef909d09d614042de8841288a4d7486440139af609bc6c4400b80ee01d40058d771ade22b411d400f800e35b40df8d8724663612006c0071ada00140669511191201dc03a80ab1aee35bc4569132801300040038d6d000a0334a888c8901e235c40d891330692002403b80752a5d00260038d6d000a03c46b881b101ea360c06680bf2a22322402991490006453c21384eb0161000600280cd2a22322402980071ada35f40de80010e3a1d8439987ab0e9202fc0048d75069e41e403280af0b7a003c21394171afe13ac2114009aa223224ab2800d000e35b46be81bd2a2232240298005019a000400991492aa6029c6b84001800a02ec009807700f235dc6c080011ae607c4933400180f23604004800d000e35b46be8005000235c4a918d75069e1cb43b190c1282e54f427595328003544464480751ade01e46c080090002001c6b681bd000a0334009815323f646a40c987030e12062464a878d0e5e1d3c1cc8d87103e55642b183c8801b003409940a7800a02fc053412d826244c48d440af800e35b40de8005019a544464480530026360c9ba80f51ae235e48a38e751ade55244e340a7aa7a14446bf405b83de4d42006c0071ada35f40de8005019a544464488ff000e35b400280bf2a2232240a98d7126ea00348d580ae801b54446448005000e35b40a98d711b0a08cc6be80cd002613ac35d882d04820e046b785bd065a4464006850528110036a888c89000a02bc9ba4007800a003407a8d83000e54446448d850a1a02ba006c00700b635e40968d75000e13ac006951f1b0d0036169800508fe00340da878a801b001406695111912029c006412d80265474a9b8142814f0b64aaa4007802604b2002c0071afe00140538493041a361a053c0a7000e02c68d58d7e814f00140038d7f014e35b40df955c814f001c02dd4cb1afd001602d8d7700fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d922ecc6e105f21b7c16c863118590b9657283b116e10a8e35082a30d821764417883921061f4c3f9860f05ca158c8c284fd069e3ec2307cb3f164e177e2b18d0c885742d420e8493258e1084204842b0d420a8c360882f2106177c3078b3f0ac6356c2fd8b3a8c1f2d54841860f07622bc2307c3c12309177e6168c5b16722dd41e090fc88570e74215851515ba0ec45b545dd8bba2a6c1da89dc8bbb0ee41d889f288572ad41d88b6c80c314ac85a8ff708421074249817f065207f419783330d2a1a440fc902b258e18ac2ef852f0c1e2f9434a8ff7216a18ac20e849321260c6420480610bba183421545dd81861772307c52f258e2ddc1d88aee8bbf14bc2958c4d18e230e45a184c50d5e177c2fc8c648bbf0c642c687890ffa16b20bfc52b216a3fdc34a862302fd0e76351869d166d05fe0bf852b0a5e05341ce45dda58e30e42ef83f9237e4d545b783b115c50e7620e84930192030c7fb8319081201841ce83f707f246fc99d82a90bba2f945d9860d08562f32306c7d70d5e2d322eec5dd16921b1441787d3175e131427b855d0ad631ca2eec5dd175614543eb8df88bbb1a84262842b210220c441788250fa616349da856b18cd10ae262855d09ee1f543ee882520e618243078fd4873b42d420e8493258e030c849840900c210ac1ce860d05464b1c39f8bfb094210c482a845d0bba1eec61e883307fa41f499d89e28e7f2e0c365c55f15f9183620482a318822fdc2af84a11f950e762ef84c50aba0e746048c851a1a1a9c57645df947e31145fc8c1121850e762ae839d227a303a1cec6a7073a2e42215d0b5083a124c9638409085631c461c85d30bbe300c353839c885710242158c73186a15ac34e84c50fb110ae5d484090d4213142158c050ad61f62215c6a108120e741ecc56b179d0e762628e79279d0a8e35084c50aba1f620bfcbf100c214ac20e80c3216a124c96380c908423fdc849852f180205fc6148c4d252e4b1c624839d0546356c62542a3989217d41518350873b537c62342a38d2a1a442f5867f20ba18347e982a90546506480991be82ff14ac29790b521263fdc210841d09264b1c5f88c01185e0d4429590b5083a124c96380610a5e424c7fb80c317e21084600814d185652846178ca908de03242048b8507f246fc01a83d905524d9407c81091cee210c36082e3106e1e9c214842b095605fc7758f031cf601dc306877907822dd20bfc05300ea467439f817f0d960e7471b46cb832a1b2a5c2d2c7220220e43f98d0d170930be9638bc0985742d420e8493258e3fdc8498ca71856316462e84a90c62419a615d0b5083a124c9638409195230ac1fb8c3318ae30bca6f8c50986712a46a04c2ba58e17647e54c019866318462786a118021e1462f4c018d2a1a44a508c5b29be314c68985f51ef617aa5f8c0610a56107406190b509264b1c2108ff70a5e10246158ca7186232a465982d9196a2fc460084a1189d2fc65f88c9d002e17d41fe8a27271a0ed45b94bf18ac612845f84cb599523502659cbfd1a8132a6350869d1865329e34a8622986330446304bfd8952128c5fe43d98192030c8df933b07b130ae963852f0a560fdc94b83f9267630b464e8ca718662cac6188c2b0d521452653c56318a6537c6304c9d988e174c61494df189104ee09d8ce6992b03cc8ff43cb83820f2a407c6a5101d019616f8064943706c450d4c898d4e3f02643c44329b9320e29694a694cf00bc5334c8188f2522a40fc0f5103d31f61ca8f7898f70aac8bc4c79871e4fb20fac1f528ed31560ad944c987f14aca554bff8d6e4cf25bfc49123d506560ca921680bf017c90f4b7980e636725b4c60126bd2bce07494be95a7123c2bc4acf86624dc2564c08115e518661f38618951f1ac46a94a6780364e7a103c607040d083e10793e2948742d438d846c9213188c3148495121113ce2798282820303940804a1fa23643cc98740ff836e03fa1bac03102860db41ba927693bf1ccc3b0953b25091dd60f180150ec21dd44ef8cc71fb5285e02683e108d2100a4efc4271a6609dc81041c9890a07224e3c04908d646e4110840307fe0f8c27443cb85c60f2a4d2c0d322ae021a440c68f110126760e086db27a5259e34686950bc125564c481c7141112f625e91108fe334343f787f10ff220cc73f85ac9297031c49b48358b1620d2497c6d50da641b2488c56328c923fe097815691870e9c77091be915b1aa42af9464911f4c1471e48838d621ea412a944e833346540cc8eca90db180454748678632209241ac83521a5214ea4384e890a3125c32d48418c6e1a943cf483f80463e9241ace650b5920b63bb9075075120ae4158c7d0c72320a415c6310c6e31ea414cc81190e18bc642482380e6014c0678cde903f122c93f48158572034c89748119e02111c0c6480f8b2218e42e3437f836a0dfa406cba50242283a3f3d4850896032a3f2c5ff19fd1f6e2c58e0925ae24423dac6310fb650323d8c6290c461e86178865c8f3f3784332479d8c6e0832374c6e9134a363a3cac59710191e3631b8d1925ae171a3c5cf1d1d26054c683477785e609421c3c38724dd1dbe6a487f68ed713449714767807a17aa3b1d1f70c511d1e28494508e8714240a44735822e047c4fe472da3c2272a391c3bb14cd1c562478ebe8e1301849bd46f79cb2) (ReplayFast.packedGroup 6 0x3a0e0c187529cff0efc6944e7b9cf62d6273bce7716b139ee1d98a689cf30ee45584e7787622ac254ec3b507722a7273acacf27b51c0626987009ccb0fc44cc4e59812e100a48bc14f122d2bf69df8afc9c974efc72546f9825e1be2725cafd09d137966f2809d1c0939163288653019539063289433091a4a5a71bc26f25f538b626487009c4b0fe401a4e1f86120c3c0654e1989ce1a62703c0bd03b9381698484e9099e3b3a6f2d30909d2133c26691191bc9085e04e81ab03024efc11492fb042e02aa0e2c1c51bf3072c88f4de5950a100a6f0c3df11113736140827d009249426e5d45123153706a0d918a8a371a4c28d491da402446c0d6401180222472573c01115cd2dde0088b7696eb00445ba4955802225522a1c0110a85304e0088c1295ab004456a4afd80222bf24ccc011133104ee008813a965700445954909802224223f3c0110fcd32560088c94918700444614db980223e822f2c0110bc90c1e00883068cb3004432c472580221c92380c0110e01140600885009b6b00448a94009802200226d2c01126a136760089266815700440554d8f802253626c5c01129ad3626008937e9b0f0044a6a4d8580224b2a6c1c0112a1136060088db89aff0044a3e48a38022228a18ac011062935f600893809af70044a374d79802243da6bbc0112909336e0088cda9aeb0044a2d4d7380224d5259ec011167935c60088f189adf004499d4ac980222b226b6c011248935a600891f49ab700447a6472780221c9a6a9c01126d9352600891c29a2700448574ce780224242065c011019500d6008803499bf004483b4c858406321266cd45106f53356193838f2645334e63092c4999b4a0c2ab4cc7850e0bec9fb46858d0a16b265ac42f294132ce04e82ca99531beca5a866681630fc41fc80b08ec71cac265855908960a741d086210af61dfc1eb408f80224ea40c392e3088e0e943b18627215e12cc047846c994f0a6c6f280b2993b1a5c6a54c85871e42ea638cc71074a4ea2639c49723d931c622380af0c4e167c91f4c6fa5c652bc3498447015e524c2ab4c6780222dd495080348163004420193a9030e02c2632c69918c300448fb4c5f8a564c22495c09116d50ad698f941b28110a2e008892b25b60a5c5ba412d81b204b2043c041056a079404391710515009e0088b6b0536009c313489d849e227243cc8790d8131769b781448fc716443f14c5b84560b3262cd0071f2a1704811439d8d2e0e720e6c03f0399315e6768d350afe34c2629c563203d314629e844e989f087497d4c4d825e3a0a1acc69f0c5e0d62625c09d059931268db8eb0988f0c9c5274c4191b61a4c9714bf197e23af261ec29f075d30d614d92e7075a1a54196916b258930ce265907e93a7274c1dc8a40985f1a641d39494985b188c31482f1292930ae177818e90db14b4359886c8c6718cc24f8664985304649964c13a28236e20f7c59d03de16ea604ca27144a15ac5174af599e20b1a573c07d01952b6e57a8adb15cd02de23b80b69807300c6eb80e11b95300e06980d51fb1295e1d88a5698031ea42024bf981c22fe25fdc07300f236925c2c62317092fe606f8f2e85b703ec16d4bf787822d7a2a1c54318252fc681e84f1205d2e1667882c896ef1a645bac4d909ae00d24aac69312a90b6e0de82da96e716645b8c9f30f6113863e484e0855b1b0c418880706b20ab430949e981661244962462b8c562a9a385c3b5076227a20cbc413032d197e38586f322a906560ca865f164d141e05f85070af52dbea788d2a96d70a6c1644b67952231ba5b2c491214d2d260c3875389b20442032c1bd069e1d4c032491d80fe247257ccb4108262cb256dcaf90ad62b6a5a1d10d256236a259fc0c7258d170e2e190ac967718148104b39a05249847cc4b3785de46624b5c435129e04844b549cf8772273a599ce1f00012cae1e991bf1c052c9e01d80d702aa01a2415c0f509751dd68118f73202e401c3ba8f94905320ac4144b258536471257ec697099a133c92283448a9b15342744af18d221a542f54aef8532169c96f4aed8662478a571c15d03b52b76252866895ab4cec01a85a70fa12a6e00c949694471244227495995e60b324a9c95312b2288c08b8ad6947f0a543134a21828204422e1d3c90b8527ce329929693c70ac417988809347013c8d9496392c627c24ccc211043e00d24b6c0dd05fe52640e84963941e0f044f64425884a2664090896292a325445108119022e2b524a8c9a312a204844b6495582221c92412d08327311f6670d8ff11d091f560e38a0a8f772e7431c8b9e8f13166439fc60119fd1b7e7228f39029e3aa2365c25f19e20b12315c3b913f5183e16981e3102a01922ecc955179113de11092c2885741d412882f523890e76348852285474da40ee41f39d122f620c7c6910d2e55e20bfc109029505ee34a86910d2e4ecc678949b0bd502ee086818e80c314ac85a817f06520cbc19986951fee07f431581f900c207cc15180bb0a5642d420e8493258e05fc194832f06661a547fb81fd0c5607e403081f3054605ec8b68409220220bc3e982e515ce0ec45b942e5898a15ac27b42a38d2a1a44210902b216a107424992c72126102421583f71a260a8c1ce86c1105e420c1728b2b16662cdc3658b2485cb4b1c17285d907822d9c5b6855f15fa)) (q (ReplayFast.packedGroup 6 0x477c45141578d561f8a089cb9f13124e5c5d7406780ce1afc1c183970bf6044a08dc3b71491019e1c186bf072e019c2fc81138a724082033c11307061b1c41788370df615d435f83970b7a055c8cd91131f5239dc4c28bab163223645ea88d7025e18cc033811b02b202740d5941b030239947454159971221e43188bd880cf04bc46b86c710721cec417878121220cec47f90ed107605640d982df03c6019c85f415790de2ac208dc0430f020c6c9ea84c682270e0c41f8383156a1b1c417878110621fe435f83970b7a466c5f18d4f17a6262458e88e30b1e0c6c1ab8157067a046ca0281eb0225055e18d8daf05be08cc36388390e7620dc37d88310efa3a8c0ab8159040608140d9806300ce42fc13d849f26f9044e363882f0f02466c6a78989163a238c4708daf06ae044c37882df0eb5163e2c785ac8aeb0e0c6e78383004637f4363840990621fe4a068e7887070e0c20485f114da424ca0585751cf6430c10186a321f117c68788382881331e41c1d1070706102408290c30d460e0c204810514da14545448e7a8973089459e4409870604543969133081214d43518515151229a2204d307224252921c1cc4f097208740118383178a008c58c907d10721fcc41b86fb0d462f4c46a88d705561b2c5ea84a90c661e1433286690b0e06d42f84383870638f43fc9305281a2e7a1c1c383189e12e410e8023277e4b346e08a570d8e20c441b88390ff21e9c3f986cb096a10245e2898517122f5497984a30d0351542164409a81a16b45c68be30d0210221c1cc4f12ee3504011875f097208748a6915120fa1a8c41888371072201c3f992b707061b2c83d43838df60aac25486330f0a32a43348587036a18d406e81c710f6447a08ac1151d7e045408283831f1514d64f683bb14910e0e08a810522660e0c8cd87fe847b1c8c501411d94c60eec4ff41158972313c8cd821d004616f435f86c1106220bc3e48de50a6a454c8aa8bab130a2c6446b88d50dd62f4c5cd8b59025e047408a831f047a37047485155804612e46278de523361b0441887f9281a466c3608831260a2e7a8a9c0230972313c6f2919b0d8220c43af930510b5379635f91530a7237928a9d19b0d8220c43fc875f281a35028a8cb0d076a27b24bbc941076a25da8a6ca03076a2d5a42bc85716a53afe53691070e5a466c36088310f92451c73d8225167a3afc1d98b5121a62d4a75fca6121a6298a59ed3bf167929b653683b316b92a262fc8a88919f29841dd89fc87070c9c35c824d07063afc4674f8b9f1629a28a3d19b0a2944ce53683bb141135065ae83b514111b2e2fd914688131a5434886c1106e1bec41887b927ce128c6a084630c5a102404185f30d9653ca675c09519d535ce35b8695226635ca8a4c2cd22920b2a8a5ccb31896452618482a89ae300c46b851478622538457a514587e235f28a0d239174944fea15827ca26710642f95121864a1ae41c1824d06fa05048c48d6c9fa348942ba4715a1961c542934a9984460d1a52bc3f114ad134e018841909a5295e1fc8d72946f295c51b83b31531295e1db8a569e733f445594851848e4482145d45d25ee070c04b85830ab60a2a3afcf3916b1068642881a08dd72eac9968b9a8b27041473d44c7822608f63c0812f21da0d5c0f182df047a1d7c3758593098e1dea898c1ab238e2b9a161c2c3266944be0a384cf09d1448614b8200a23b071c2c350fd95660ee450350f78916196a871c3b116b1432683a82c6a18b14fc0ca5013812e404a57acaf504fd369e018801b11460a4c0654b318d3e2cc25a4cf19140d297619a8b48948f503c52e4a33948e0ecc1d88a329afb0d1c1118d7c89a7134c6d3432b8d2e0cac6d350c3961a0ecc52450bb820a31ee96c8c7b14692676241899ca1670ca41a249c9876e2722857ccff0d2a4bfa856d313043a0c4483a82cd04fe09f41c7911a96631a843518b30a14f06046bd81ab075e069c0888091286a354a7d8c31104423ec41665093844a15d2848c6c510621df47518b18a10304145afca6f07662d7a544c2250f51291e54483b7148d41de166906da2360e5c14250678e4a17aa20dc64d083617b270cc5b71c31417605f8316a0ab025423650479af206b2550c597289e0f7c8154a5b850a0d7c13f489f89aa227a520cb750aa5279e196911493a7274c52089e7020a0ecc55049e78776279a4e9c3b70762274c0828a5a9c87089c10a8034867f1b1441887c90efa390c19f503da69602b27eac0171b9d3f4e2cc92d29f632bcc7d84fc194ca0eec5004fb19dee039c823489f8d76227a7d0caf30cfd3dee6998e4d02aa3cfa6adc3f31ab5264e2cd85c292b712cc25880ca929302fc0ee40859292264c042895a96b72acc1d88b5a94d729ac1d98b5a9ef3438c9694f4d8622103a79cc3b514093cbe188829b27ed3c661dd8a6a9d7f3afc1be4f03817e15e2619d0cd020a30ca77cc4cb0d313bae08b8c089dc31024a794a55852e0b1a396c72d07760ed452a4ecb879e032a75fc32506c20d0a75ec3df1fed3ab62748e9d87f2337a744c69309d133661968cd907551916322846c911314344444a9d809e4592534ca05077629a24a7c3b9129d27d65af83b1156d278654e89e1076227d273cce7914091d9e35c82e905d61d9a5bec33116f93a1e19683ab28a20e02742c24f2901) (q (ReplayFast.packedGroup 6 0xd2e1c18bd10d461b044179083106e20045ec8639101e4e641df81f30696311c7728e6686b31a8c36088310f9226145588e79023e4f3473b8edb177107161cb8112822b0d6408a81c50812449453444098d46071436088310ff20414a068e7a838b1a8c1c185150d461b040e28bd111b220e43f9882f210620c44038bc50eb64bcc5c48a5717b244543af41c591b2261441c87f3106e1e9c10e82ab068a370452b8bc51712071425092f3215a19dc34041158de204541acc6a30d8220c43fc8239a81a2e6a08ac11504171a8c20486c0822b1a8c36088310ff204541058238822b045435186c110621fe41fc84bd040608449c28ab111b20d6225ec6bf18960d3417d851517aa206c2548bc484171a8c36088310ff212f4101938504162e2225ec6bf022a0aac35186c110621fe41a681c5281a2e220e2c8390fe620dc37d88310ff2503446b88d517aa18cc9f384a30c6a19a45e281c529f10d3618885fb20ed045635186c110621fe41a68115130a51d44c3434d8d461b0441887f90d7e0e5c1fc84bd069a20543ff44bd822653f41018211270a2ac41acd0e307e251fa1a6d40d17a9045635186c110621fe43ff86a30d8220dc40088310ff21afc1cb811517124e1410187d502262e3a08ac6a30d8220dc40088310ff21afc1cb81150406082e35186c110721fcc41b87a710621df487c8ab11d462f1425092f302aa10b208ac7d5022651d45ea411386221d9a033c20b175e044c08a8b3104161b0441787d300ce2e7c08a8d4f17b6104c3e0411384161b1c4188ab500ce044a173c5ff21590ab617382508417466c03386bf0d8220c43fc87c90a6e082c5888971162630a4a0689ed16320ab41c185f919b90ab6589919b0d8220dc40086bf1636055c00b8b1e8417019c35f919b0d8220c429b87f904160e0c1cb90210bf208e443d883e847350344c2420b80ce1afc8cd86c1106214dc41b86fb10021fe411c8bad281a16445d582ad0672089417f8bb1026618bc10585c51ee63e1421382791a010bfe11285ff26ad0ab68cd86c110621fe4a068bab0d7e0e5c25e8aab204217fc1db880514c508e6033919b0d8220bc3e98837100208e44be89870982164473384130b920d343e0423980ce466c36088310d7e14dc41b88010f9204bc156823921a62e740ab8ba0847317fc11c42ad82923b4a11cc12f0d8220bc3e988310ff208e43e084130ffd08e65cd8b9d0b1a3efc31c8ba48417164411c8b430c5e0d6409981e5055a038417f8773041521ee0a48a3a907725841db895689fb041453644bd95560d5e1dc89fe8473164431d8238814b337c14b944280cf0d5c0338b310d8220dc40086bf014a0e5c25e84fd10762c4c0ab8413163e17fc1fa8421201520ee35f839716621b0441887f914fe503459784130a72401a27ec357163912f61ab80671635029625e80a486af0d5c05284bd217513ee53183b7155512f635f84bc86af02940338b310d8220c43fc86bf09f612f41cb8357002e13f42c8883f1f7e20ec31c898e907f50345d544fd96621b048898bd086af1afc0338b310d82029427d84bd072e20bc3e98837100207b418d83571cce12fc4028157082613144c58bbf025e13f42ad85531f4e42d40a28eaa900b2ec440a880486af019c59886c1106e200405284fb0d7e12f40f6831b072e20bc3c086fb130e2eb45ee812f06ae08cc8898bd104420fdc5c584a30cd20bec9e282cc89f72cc4360882f0fa61afc6a78baf17b6104c27d84fd097e13142ad8bbd0aa63e9c85a81450a723b0a41dc6bf0a72370451d48159686331c1ac48058d8220dc400862f0faa21e4101822127122fd23b3c2c7059a41d49e244bd95fa43820f6caab1566055c55b40a58ece0fdc0f6806716621afc25e81db0a72205440283fd0bfe02947af8dfb033a39c2402c6c1106e200478c811d02ae201240ac1ed2266019c5988a0713fe16447df8639141d1d9e25e81ed00ce2cc4391c6c11062414453444bda26607b603386bf0e460c440f682210bfe0b34856906c83db019c59886c110621fe435f81ed072e076c29c8f3f0bb250343ad41ed8e460c44155806716621b0441888070d7e0ce410e9313050e41d4166911b0ece076c29c84bd1636205478b8f331e4633dc169820903da3bfa25ec723043a0c4435f85390672019c98990750ece4fec0a3828716621b044188807097a1644309863903b620544c78c4d176920562c88b4728011ffea068bd0897b20bc8418837140e2eb45e88bc7130e2f8471784bd0db646123b3c2cd2236198415581db0a72176478b8f331e4633dc169820901b23562391c6bf0ece0e5c3918067166237f46f582210d8220dc40087e3a1fa1f562c88b430c5e0d6414385c705f60b1411993c48ecf1c8c2bac3f507fa15d23adccf917891cee5e587d513151c8e033872316621b0441b880117a62f445ea815717551c8e0338b310d8220c43fc940d00a22f6a378d0bb1b9d1bae0148da68d97165c4c946ab85ce1d9a306c6a10c190b9635382e4898f00ac26346598b46227230cc03114cd17c603a8bfa87430e84615417f86d605fa2eac2d3102908fe2ea8624814f024c05340d381a608fa2f2c07b1b1d163e2fb88828aeb4fbc2f244c7803a196224fc0dd2a8d002e0da800a867b477c6c3405da3be0172102c6b30c3107ae8ef8d8a82b3) (ReplayFast.packedGroup 6 0xbb416c45359e4e51d2145ccfb1c5233da103cd851ade1f420e2c4cb0e6a0f842ac412b865a321c6b7411da69e1c946c44021823a2c74095811d004231e40e285348257081c145811d0ac22a2c58883b107722c344f6812b09fe2c522b0cb1319822c42103c28b07ee081a145c28b0ece081a145c11d162e13f408e86f10ac21b1c41c87f311562c3c5458b1107622c341458a7516291586103811d0ac214d42ba84fc8ac30474010814d0d7e064c87980170d8e20dc41c88a711522c5c5878b13163e1bec3f98560840f04740108b19111e2c448799146823b04741039133040e041408e8a6d040f04743048207004233546a04609823a081c6fe44e38ff21a142714207840e3b1a2b2c4a50ada53e4481866927e20b5c0da91368ac353e425289030ada06d4334856105ae44da103c6a3023a1afc010820721e62e7c159801717a5081e08e8baf023a2f241038b8d0d461b0441c87f326662f9c0e18d54840f04745e488e311c2064c010814d17ce1a8c36088390fe620bc8418563230a32247e58583078a0f0c9f884a72269047610387670239081e10385650e5a15941038a690d46008408e86c310621fe464293848acb081c01085650239081e0108c79023b1afc08e86e683db008c5ce412b89a2352c564929e823b1bc40f6811d02561a8c1fb86bf002e345c67986c1106220bc8418cfd040e38e42c98dbf098632f4843860910cd164e556820b87722802103c4d11c72082c1a8855b040e154a105c639004643f20f6c021023a04ac10586a321e607b428a8bb909fe2e6a0f6c1cd282a352462582030d461b0c41887f9270a4be473b41cd80fe01ec4f582c8825700840f690930de200840f6812b0d461b0441c87f3106e1bec41887c90f72164c15581ed023a00840a6862b1a2e18cc67981cd09c918ce3158d17094200842958c5f004608f487e8f31096a04cc8298431177d073668684a125e6118c0cf81cc8b931afc34045938d7e1a040f642399c263524a5b80ca839b06d40e641ed804208e40f6875f0b2629a20f6c1ed04731bc435180210b9208e473c82b319e508e60a686a30d8220e43f988310f921ee43fc8193055608e428a8bc5171212849798d0d08c606d40e684e48b930084879811c8acb1d7c2c9434d9af60d3401a423d804617fc7d841998d7e005a095c38f04560d1a08ec19902561a8c36088311072159411e85c9023a3d1c46745c9825606642b285c925fa215a2e4c565033204ac35186c1106208f411586c110621f2497d90d310b508f62ba87dd023a15d4396823d260e0c9c97d90cd02ee46547e0818707ea339a2b2c6a3033204ac39181ed98f200820ccc12b004205340cc85650d461b0441b88010b92276c0f683bb004628d22e4c6a30d8220bc3c0831b27aa1b0441c87f3106e1bec1dc8d1513fe21fc2e48a0a8acb04ac0cc85650d461dca2b2c6a30d8220bc3c0831b27aa1b0441c87f3106e1bec6e783b91a2a0edc73c89ff10fe282c65484a90f0a18cc31a881b0b0e1594894419983321a8c36088310f921df455590d315511df635186c110620ee4679930313fd066610586a30d821df45578aab13b620e43f988310fba0ed40cc8a97155a2cfc2ad8d0d07ee2a9a3bec6a30d8220e43f983b91a2a33944ff877d07ee27ea3bec4a11a1a44b42ad8b3f14011dce28a8ab08e131a54416468980660c444cc8a548bbf390c69d44bd80463262095c7090d461b0441887c90256177c35187090d8220e43f9882f0f0220dc37d81930042053435f8773002e1bf434484c127aa23145d886330952199433486350b0e037425e477383261afc5ca88bf117a005c2e48ba08ecf424c010475f8d461b0441887f91fa11cd6265939d0e55177e35185150bbe2f12384c6a30d7e177c38483f7002e2e1c5e588790c622f3a384d1251789177e35f85df0d03005c37345df8d461b0441c87f30bbe44945d5859317b2158c74c45df8d461b0441c87f3224a2eac5ec85df1711172631984a90f0a199433485870aca18d489b45c5876e258229bc3b714c512f62c390d7036a44d21c1cd9b0e6a25f21a6c1811655019e66d92ae8043008458e802100ce12f429a406780420d340338383043a2c6c58f910d0c5e2d0c41b82870df64fd416344fd9ac22a2a25ecec7004207141a6c02100ce0e0c17388950a2a2c620e2c1052185019e01080670237046c545406780422a2c4b881c500cd0d2e318822f1a8e456460a866480cf1b1c41887c900ce2c4408f84e480cf1b1c41c87f3106e1bec41887f9162e2c7c45488a70556019c58783f7281a2c620e2c6bf06962c642c686bf1a4e080c1a681c4865720c408ac7f928e900860108ec680cf240c252856d29f206d433493f105ae37e2010c067004244cc01084fd00cf008435186c110621afc1a58bd300ce0e0c1a682032989019e01086bf06962f4c35186c110621fe4a3a8bda8043045401084bd044a019c97d872c80cf14dc08a84bd00ce1afc857853b1b424fb497f82750d220cac62d804d0e1114de08a8575097910d64b58435134112f60108dcf0042045435f82210046071435186c1106e20041cb87e31bd51026254813280431afc37381150bfe008435f8115069642ea1accb51051229821a5c5ff0442008c9ab81c4822b04543519125130a1b0441887c906b20d2c502811909c9)))) (q (q (ReplayFast.packedGroup 6 0x192c42386dd17d9192e3fc85b10b162f7a1f3c6c510621fe42d986c5105e420c5ec8bb9197a2f12042c95d0dc625e432583e70109192e19385e701921cb442d90b2810b0214022839110510216042895d112a1b1441887f9134102163258045071e076c19388790eb64bec136826f1f0217cc0428db68c971b8c4ae8979064e192c789861f20ea19cc3358671138a080c59e8a68938b09fc8b3846c92f301141c889790dc62714022838f064e21e498392fb0446099c33f89ed212a189c0f4829d12b527b6111930714ba35b4630813093d7195420249c59c6e01121f5d315258e4f241f59340937b263453a8a0c934351d45a4495d989e26844ae81049343313c4ae8045072225e6010882892bb011437185fb0c8e52842cf943b04aa4bea47fcb63076a283a43dc327253d21e6a0d8e0290b74aec7894829941a0eec538481ba62a483431147d9819209423a5c0f524f22c1418b472d819205ec7e646e3808a0e4437345f38fb2216c65c44b990fa0ab21f3c2251c290b0e2d382c2868f50a418b43438b3e27cc40d4329961e0f045a742f5929247c20cbc963165e065ca4e42c398c20bd403f877285431eb43a54289801e40fa022d0ef008906860c284d7089a15620bdc0c907ad044e3b689ea808b1cb41448113008a068439682a105864c8c989817b21590b0e39680450dca068408982a1004236341e983df065212e482142a18b4a0a843119323215a0f9ca794113808a06841e9872d0c0617ec1618113054200841ef83470cee09c41a184b994d629b431c938b150d0d0e819903b084e3512150c01f006200cc32a88ff0ee6113415041138bf6044a150c2a1017a2cfa161c6031b1a21ec010421ba38e15ea022c1a1008a1954396803309720d0c10d83d30586400210dc72d0342011432a80211b1a2da401984b90686086a25cc21d2295086e0f9949d1b22420410d8a6c8687068452b83df065353cc1a1404587be0112161cb5f14da18bc535404587a61cb44ae802103420f94371804509722da48498d8d105225e2022c72d03420f842f983e50dc60f8c00f803107fe0d1c9f68dc50dce43fc94c8329035a01149db82c3017a13ca371c6e30dcd17ce4ae81a10e5a17cc4d08b690da221e24d0c02107a6363430288290972424c4bcc53b208117ce2d085f304b20d1a472c04511c925760d0887b8b4a1f361f086228be717cc34883428dc717f46fb41a18e5a0684144d3bf1af906861ef81a08227087463c811283431cb41448b3103421b94335867108da01ec04c8d7d0dc600846c683d31ffd0686144872d0dce2da443d8a99080a1cb41448b310dce257421985fd0d622a6453e8f5d10f62da41e9803107c60f9458185ef207a032403381a1068e31f41018257163a07cc8a08b2f21a61f343fe938514d906860d0853292bb2da454c887b080a1b8e019803107ca1e7c10e8067103e312a144c2890dca0a245b486e306861a5c94c83fe8dc70a245b48b310e5a2a641ff840328e22bf487f83e527da0d0c90c8691065206b49db8c2d2695193605e80bf0cb90ca68e391190af6154a17ac43318c2187406089a085131cb4144909310f21cb414486e7068631e419490930cd60ffc54d90f315be19cc9a28341050605ac17a82510c9a35e21a0c04502ce06b2144d3ed0e5a0a24371834091ff169450146e39c96005c1ff434186821b8a175c2eb062d1b8e39682891c9612d43ac83ff11fe0894961934a86831cb41448e4b096a0d04138834686830f4c53383ff21a22a642da840122fe0f8c6c6822500420d043488a8885131cb48ea8d7d27da0a24373801f006200cc39683e513da50c49db915e85131b9c598862d0b42528439680211b1a17ec1e9853b052214e400b834715fa17bc6e082570a4e156c46a89c312ba25e44de89c505121b8a5a3c25705d92cfe0518ece967b22549c44b2f965e2ed2598c08107c235f2597cb1307822d4a36ed2070db92c766a19039084e40c2564d4cd058d0ab614282ad05011e7e314879f0c452a2666d8c2c94eb071c5e64a67a06a34fc213902e85231ac41484a578bfa1b9a52ac0c920b91cb69f6872c949303b41664a3b8bf63b742cf94a10c8e51aa502c9810abe260a501d3590c4527b666d935903d127ae62489708e5b43bc39649b98542001a4b5c57712d526862d28773217219724cac4450c51264e2478626932348a42aa496b8ba6407a4abc44b2525174e60885d31862157462248ff808e0d1a470d20d0eb123565b78ea8919f111491d48ab959a3182285c5cd0a15229e7ad84271ea5228e23482c90c423b023ecd4590fb1227628585ee8e03341438080349107167ca8046338d5218ca43dd3bf228921e672583fe90cf34947f784271fcd216e7f88cce907f128c25487ff1809206e9c88628900b20144dc84a313211f063e08d06902b05447554805894212a44ca47ff85b22ff42548bf28fc7336c31447d5a00e398469947c19f1e109c7c94007800e18923cfc2f105411df63b990a1000e169485c47738c4a189c0408c608ecf3d7c6b281531da51d7e16083ae8e6b033c06b8dac8e473ff4759834f1f2d1b0601d8039000119a624991aa8c6b095481546338c621e7a315c3f709691826278900c85db34dc80d842720150b6617682d88aeb158c80445618942303216ccc3718ee15ac16c42eda0ae) (q (ReplayFast.packedGroup 6 0x1b0c41b86fb1b9e37ac14d899505f2421433383bf05f64b0446183ac85f3373c3168637232e43f2105cdcf15be29ac17c8cfd1a2a008454a83bf1c72210c2af820a952b0a6c4ca8ef525820eb433988c285f32a54361882f210633f471c8aaf00422ab417c8a8a95bf29ac0108dcf150e33f251fc44716021344a0a92e315be11b404a8d830a0228fa56fc671147e256a54dc29b1e252a6614f81588163132c0584a8989524472543cb01011d29d64ad905494db18b48cb4945997a25149fc408f888e02cc6538693011d194e14d91970ca63c4a412d32f104a1fda535ca3914d3080c11bc2370b6528e600989ed1cf2004c6e78cfd0e5a37f47948e3893bb167c6c449d78b163ba21ddca3907762772344c02b0d1121462d18850913f00c444f434f869e275a306c4eb0c1926562d2899494bb00bc8534a578d2e30ca522c013156d29069df90469427004c9074763874a1d8a4cec2e313392146199885094234f94633408f811e28366388c6e940b03245b949118d4e24424efc55b1149275e16f89de918701f446145e581ce1792426c84d076e343a426c84d13ad280e05989e9089d280614d92c51c8a001a17cc2f9197a0efc3168ef493e751d468684a1281a157c2b1845d275610a22b8c2d70ae127c69e584cb1b1127b669d8424939b336c52049c980261bc20ffc0191af207fa212c5c9084927169f38c0b128b18b487548ff802638e23a0c01319e5109647f80130e821b1c418882f100e420c4e243dd89ca10441ee8425128927166fe8e3919fa279c87e49b381920f52127c24f0701081e1fe83f5040d20a626588291df1268600d8ece8e031c0401a86970832149a4cbc631205125fe09f816e92f3109c6994977900a405a4b6c2871685046e009811a92c7004c63d495d9b461f2c66f90a70069255614f947e91ff17243a248b583023712371c8370df620c43dc86e290f70ee44e4485b8092100242ac49725c921361dc8a449053541c4c8480b8942284a3a2c0211a7638543a286f30b32202c409c44711b602cc3d884971999202e01085990de61c7c11fc29b047d1fc6409925e8f0f0b544b6476d965e104ca4e47579fea3fe42138d2a8e8b00843a0c6f30e3e1cb6a67804d0add1c7e0098cfc8df31adc6c046f5829605c200ac1e30baa0052371c80b0ada10bc37146f38026373a371c62d25c91b762f38d490cfd083e0df820e8d3705148ba876c8c9702447364643a2fa129a100c6990402337a2e3c9b30862265a2c1d315286e189a2b4c4410195159e5c88be508622f02253d0b724f511863219218877b1abc1de443b8c5e10c430843e788623e0a1e0c69512a90ef68f4889a8027441c00943b5809a45221cfc5a502090e4612b8376871f1a3459b83d486ab305c2098c2486a7091412489b8865312a42518a10863f16942014301a8aa41ba17fd22105cf45f42d442b38c4a189c2d2844e844b33ac04e8c4b061244c40d6421d993637cc2138de684273d847dc8d671daa3fcc42a904084133d5c7a7842719ed05f65998e1c82734da41bc41318cd61952094c5010c4902de3b9807f18c204c401a40858b16171a022c4970f61004e02283910dc6021400982251c2a00849bc80130dc653dc1734013802602143718045072200849bc931319e20a1c18893d7043a2f941c7898d1b1a2f5c5908bed16c22f34354831f076a348c37c8a0d0c5a18e45d9901317be35cc1a24013808a1b8c04283910426087418882cd016e36340f986c710621ee4041801316c60ed44b18c4b172601442308cb52939004e022838f0dc602141c88213043a0c449eb82cd262602dc6c681f304460a5419c801307824544625809106521fc4111856327821f9c59740139b1a088c00786c710721fcc09c82ab161a22e445a812907860f140c98c4b0dea0ef4194871f0396004a09cd3f10ace0d42009c5870b06129c0094129961a0f141e188b51172363434e81f30446003c36388390fe6076c4b181c72222161c985855b0db63c6c5aa8f370c3e4b1c1599140816f01141c880b7179a02dc3718213062208749898287052a4f5c0228085071e0b340418bcf16ae2c5c4c1914d0272312c0488ba9170e1f9c5db831f1086440441887870f720e7c29f8460816f1b8c1098311043a4c4c14a93d7008a0e44042838f016e26341668b2117da2d8418f83b50df228345d98c4b01222e443f38bc1240e2c8417c884d0fe6343205bc08504261b8c188821d059a0bfc04180b717b22e4c591907d10621ee40288461196a2f8205bc6e304260c4410e82cd26260a549eb8085108634a405b915116260f9c9e040b7808a0e3c04282130dc60c449eb9313052a087416688431a5210ec88088390fe620bc3c088310f0e157c2b4855b0d3a421417f828705560f4c3308339016e064c048864b063e0d541cf835302520b840be87410e8a1d5c37983011ed608247f182791a3d192e5a987e716a902de0ed80b7076a0c7c500839f02ee1cac1ff40b793e222e445a81c71e5a02dc2c3443b92ee25fc50283e781221f9a17fc09d22a241f4417908311fe210c84282f90ab618b4620843a844727345e74213808a0e4404293790dc6021451d80851cf601445354085989e1b8c17f8085020a02144ae8045064e4c1c1c8887b068a080c1098223069a0f948be83e10d36188c31683e717ae) (ReplayFast.packedGroup 6 0x3e460e8699088e1624310808719b20efc3ff8f432802317c505878d140d317e0e38c6c8fff269c3ff408783b60a3c1ea8d9f1eea37747e38ef3010e3ffa2e2c24d161e3f1462f8532873f099412f839f0a663f6c2e281b79c9a372c4d88eb10b7e06dc0d881bd1de23cfc7fd818528d117160ed8f7b1c9a171449e4c5f87e209149b1824d08420924142831701ea0bb2096c4b51d720d246a89449100a34c47ec8f711d5e03ec0d8812c8fff393c6ed886b1e810e7e12686050d6a09941248245073e1a4c2658cdf1b9e0fe462d87ff020a462c66c8dcb074a51248e3865d0c491ffea3d8dc4873f093430286b504ca31ec1cf84b51b9e48b466c857718b60dbc1818fbb15b61ffc78f4c5b8aee12d440289a720310e7e1268605200a09146e7839f13f1307e245865c983b0cc4872428f87aa0a3a60cd41d227d2fce1fb842496db175477f49b18aee407c4d38adb023e26c460e8c19183d213e3478bf28b7f3ac46998349061a39342df80fb277113b680590251d6a13b442784f116d9313e21a89530c6e193a626c11118c9311e96891930591310614b91a48fff0b6425187fe93c751e401a822d1ab504c64f1813086c71aec1b14c3396ea4bb23c6c6a50f1902b605690609863104c87442b186620ac21f4d341288210841f48552909b04144264b5f89a22d7a616c44729b530ae4ad846c96bf16645af4a7b8bf229ea614c3f713d930962fc859707e628f260bc59911b530562b18c118b024ca47044b338c6e43623d4c6b50bee1ea42cb824d289e2b3c1ef8e428a8716ec027854295f71ad429480c526c528c65188b3315f5302e1f983fb1add2cce0908c2293ab336c236477da8521df23cdc79b13a91516261854494034abc2178db09257000459982b91c6504a6196831116d64b9c14d8091181604a2187c32d25824b9c1e78c0b14020c3c4954c0d849a3d742fe83772216539c2868144981716940c08c611332025c2b7436386620d8a602cacf00692bbe1978aee8d9f442c3674991a8a226425fec3f107f242e25b9c24d16e651444c88bfb8d6a2fce34986971ce92e266e58b7295d751445754b73849a3ef47db837715e3482457840b189962cf497193a90d2a51441bd80b122092a8e35a85fd049a167c2f58ebd29011dbe3b7947493f30fe4a3f470b8e162a8c1dc89f896df0cb496049558d7209344aa415782ae10223edc5630fb5170e2d285c296bf111c61641578fd2055a175c64d05d51586838856118e91bae76586ea8d131a2401a4aef84222bba052c99901492cf697188db015e21d40084b058a5e3d72575c4cb132128862978fc493d70fe450949b5a5c6111c02249a5849a3eda4b7c69d1e490476196811c92ab17ec4b748679b2e2ad2384c281050a092418b90a313691bd633e846c8ad3019c3388654888b125c33f441785322cfa158c4d5144106ee09f910f11024c44a5493c9082e06ea012c29700490a764cc8de11b4909d604b89a0843b16ac1ff413187aa0ac2062c02f065e09149ed403986222daa01bc20b006e02741558ec70cc200840c986bf00260c4480993f716d60a541e980c5096212cc33b8a41072e01bc69b8fdd1bba3ffc16a80391349031601b8ec7041600841888c4b04064fdc957861f0cfe17ec59e40378416258ca7780131d8e00dc25980210d7e03141cb8677204214ec33e867114ee0fe432a8a9905e604c2062cec7006e19c410580211d8e00dca778afd09624254311862724b635e45988d0b18c100de1058021006e0fc41fc80131d8e0874062813118f508760108ec7041600dc1fc896329de19ac5af4131a9de368c4aa8f12806f00dc09891c70d7e004c1cb853b202e1afc7638013072e14ec81080210b5619ac32a8c8f200e109c69981ff80921012098c6bf002600dc1cb853b026240820eacd0b080900de10580211d8e11140ea85ab03fe140401b867f1b722dbc04c93fe806f3b1c010820b088a07542d581ff0a0200dc03589ea806f3b1c2fd8021041611140ea85ab0e1207fc280865516de00dc00d809915d611b4a7284470cae446472d856883ff01f401680c1018607fa01bcec70bf60084384820b088a075433081930a022dbc32a801b006e0264575804f08421bd423682750882111c433821d01964464167829d1b762692384c20b00423b1c22281d5277e1c242cf8b0514751c260108ec70416059c0b481d5277e14045b7801d00360264575804f08da110422380cb223238fc384856896df008476385010caa16ac20244459d8e008410585ab1a1610140168655088a11b404985008263082c6858ec7004216ac098840496d30a549fb4b63846207c490a4b6183020eba0ffc1ff08090116022862296bf19544aa947f005e1dca581c06b16bd2bf6581869315f92d7e854933296931b1c418930519312d0e69b87f11bb92cfe7d38a10967707c413d4b378b3e2c12598c181034d02b632680ac961f14e459d4b0d81c203646984b059c8a15a2581c4471a9515a6312862324b615a257ec44711b652bc0c28c7280134884a38800895bf20e43f988370df620c43dc92b90ac92a6654c8d7a94d7506c0a183350755082e009820a8b8340c42e08f9e91870a6c2f28653132a0cd44cc44fd8882189a105ca6b0042082c67e88c309f9179614d840f0ade265404d815902f61792461ce390d46))) (q (ReplayFast.packedGroup 6 0x33ea339c7ff272619cc8e28f090bd6204e134826705d91ffe1f085bb13da4b0c2ce84510dca02fc3ff83fd002e0cf477b914926f11ffe2dd92c30dca1a543c6865721a2005c0c48345018d1f56346869526ee4ab23c6c7d50f1a16ea3eac59926491e3633983e101021e34247855509b2390a3c6c4510b3218940278d69272517ae64692c3042a32342cc92c3090a50b4a8285eb0e5636740c3829d258613dc9c8867123891d7634c90b7021a36722f5c485285a0f842a7829d2586013c2cc8cff1ad219c49c886248bd3016403c84790e39148e1698efe8a2f148c28f84d11e050a4650381c7178d09fe14880210d7209fa1dac04f07690476a75811c854b0414152427f8522008412685fb04fe145c2f585fb052200841268517290216ac8de8673153916862fd824d29020f7c6dc8a9d1b11145e2c4875c84ff16ac14880210a2e1a4c1fc85a1049a09fc27483891fda4ef409d427f8d7e16ac14880210a2e17a49df83f90b42168c34a824d0bf6004c74487250f1a027464887d504fd1e363c687d58a7209342fd841b1b711e361fc824d0bf6004c13f89f90a7208c40a08c47297117a61fc885c8a2f17ec12685eb07f20fc451e851b21e6362400980b927d253f4037881f04fd0a464aa8647294217ec1488a3b062219fc2428465096e45747f442918026167c2fd94a10c8e3b742d586bf053600dc14890f3216a17a434784e9245a0d040049095230e0bb2148d4a11dba0e5c81082910a72145ca238505270d1c266978d350a7e335a367c6e5002d1a6e0f880130461197e91d8a052721187626483f507fa304a2e2cb2505360fec4ca81591b460bdc54d45bf8046166405788db088e204c14a8c1f255d13b6418882f0fba420c4a244818d661b621d1c3a326c90fa632681de873f0a54165437f9e5a3a840a98d1e86eb32bc0d643698eb246e417481ac86ab3dfc22742e9a38e47c214ec0bd24b90a3e70b8cf502a23a02142c423084202fcac242539ba6324c2138dd6843b014c02c8d2c825b120c2409008817737a471d408781621afc29c80871f2a087442782530d7e14e472684e9136248b409680ba84a702c435f8539010e3e5410e81db017508768108349223609dc1388dd91fb63dcc0cac2d316d904b64c8946906ed02ee7268f3f069234cc59387030e5e209c0968eb0816302ec0ca80b0836f446c60141959eba25ac9848e4d12a206542fd8b88832b3d7437340b18176021c0ca896b01620fa480341958dca2fec7e284e91c9a065488d827704e2300ca0f82cd127906562748e4d136206546e581b7245a0ddc8c98fda832b34cc72689b10a7a076c62789651e7e408c0ca821d08663bc459e94511fd902ee04385390a6602ec5518c0d0bfa2dcc2fe86b5018a373457d829d00620cc4a388fb728a2094c1418a772236425c05f8ac084a70af48c940bb8176247405d80871b9e446c29c8bfb0d6a094c13486cf188e0cb45b5864284a714e43688dcc8177021c29c853301761ad40628bfb1b960ddc7f6837d200a2b3c8c5910523260adc9638d9d04f502ee043853917f614cc05d86b505d102ee14280870a722fec14786b5018a1b94299825307e20fe401a8d6f221630741be945125ce4da41ea80c9097602ea142c0870a722fec14786b50a660a14174caeb1fda4014414428f92ce108c80280c907aa1b3a142c5390d6a03140438bfb0dca14cc12983f107f227ac01a827b22160ba418b80f50175021e04386bf0a724084132825f049a0a147ed81b7261213a42bb8a7f099e407c3ea869b134d0a1635f85392042097c13281db0bb63cfc1bf8f3f1fb634cc72685bf025b51448d78ef0810f021c0968311050a1b9429c83111fb625ac9848e4d036e2542096cfaf010d02c69848e4d06aa26fc20989ac810f021c147824d025a02c41ba824d096a372c1cf836886eb12d41ba839f87d20bb21baca7f04a504b6058824d161e099412f812d06ea14cc0db8fda86eb372c1b486d126110da625a857718b60c0c7dd883f05b104b612c825f04ca09340ed84b5025a14cc7bd8976825b076c0969441268210841ba92c72892316a096c1db04a62bac0964253896a02ea058c24d161e092412283691f8a02c4129828f84ba0a1612b94e08163027429981ab07e202c415b83f928fe0a3a129c24d161e0da47e2853307e210840ed84dd0d6a116412280b10aee3d0ca0082ed050a094c10f899919be35bc07c8c1d08d6119434c82c9004e1ffc968861d073d0a16126842105da076c1228b0f1f8a14cc0588f430d6a09241428ceb103e20ac6da84e708420bb4a00857703b614cc26e845917fa11ac07c8c1d0596009c3ff92d1073f346c0aa8d3681632c3c35a80b109963074712436984be096462581db04ca0aac126823306d214cc2ed8f3f1c9a3dec7b98d331fb61d6c327843500860364034858b0cbe1e321b4c24d161e09141fc8cdf0da213a205dc57703b6354475c940126362b6c4d394071dd5021e1268b0f04920914043839f1f8a171488d8c030a662c3c35a8a7f009251c4201806f19b645f41f280bf10ea19343d892c7065a0da41b6818f017613b22e2cdcf048a4d8c3844087873e171488d8087180751340d64087849a2c3c7e2853307e2076c2e2911b04ae097426e86b508b2092412282330092425c273806f006a35bc2368c0310ea) (q (ReplayFast.packedGroup 6 0x1434a648e92827b002c09e87c10cf6072215dcd071ec6034c6908f8880130aec00584691dee034c98780090a5614a400b846708ed083e09e820f1f26142e232804085774ba4987420f87c2126c2758e2700161f047ca8049143e4804045852b080236f478e816308b2327c74987110e6632c209ec54b216a13ac98a83e10102389c069800b1f2e083c77387490a161164232846900923e4c6de806f007e066c06a90f30112101438885df0e6604f415d420f87c2123485a800b0f0e149429e820f096e3e4a107c4eb1c4e034c005849b08ea1e2c749820f095615fc3b48f1d1b7a068c77b478b8a1a0dcc974885a8f0f42d42759315091a0f84040846508d23e4c6de80d508ea1da4749850d06e6041c97480490bbe10123b4c0731c4e034c00580fb037e453c1678ae68a17341c2a590b509d6389c01d80d31dce1d2422c846508d23e4c1b98dbd01aa3a4c0cd850b01111d2685a931f0a49152e2a58f948e8f002c91593272021090e71380fb033a00fc0698cb10e624304895824302450106242800b096d003674980fb1039000e71380d3001600343c38dbd03a20aac00180410e911c5e22c845b080201346de45d19f360b5c7c4450ba53603fa256c6771f3111de4028f92857703fc74940e79ec6034c68382810cf63e2415c87f081a73e540738f1d05763e4c0698d071c4e0544ac48e9288a31b9417442bb8576039c78e814d195d0dce7ca850d0f810b4622c83fe8577126c0738f1d029a002c53b808b1a0e1f0413d83df13463e542738e2702a23a4c066850d217a1082081c3731d25039e4678d0701a70534005808a819b0424286837280833e4403c849e80173e547cc800b0152002c15d8f93019a02fc7cd80411f2e42741ef91ab0b7a142c275850d1d2601540df810301a63e2407380f11b7a3c743c5857f1c4e067489c8cb081a701547cb8f9b05763e4c06680bd0172198c0698dbd009a368c6b783d11f1a3b444ce40d385763e4c7cd866305ae3e5c0df805508ee03340399423133a1e647c686410c0e0e840698f8682070aec7c98477019a03b407180eb1f1236f478e82d700e645a40814041a466002e15d8f93019a1f047c780ed01c603ac02c84731f1236f478e8f9900e6040c386870f00823e6c16b919d001606bc0d88f97051b3b9c74981630e8d01060768f8900b20aec7c9847301d63c740718dbd02061c343cb8769009211441688f9700823e44640853d230101060768f8901d63c740718dbd00e6127c7c683e1051a3e1c02087aa85a303b47c480e31b7a012415d8f9301d63c74081870d0ed2114438b87c508e603342bf81b5095e19842e8428d8c3e0e841f685cb28610106020876900e60aec7c980bf05a20a34422800b0c0e3b9c7cb854f08ad114615d8f93017e116422d8f9107c22d9422884031f0e181c2dc828d1ec5040e02484ad08b63e441f081031c4d12b625687ab84e23d8a2e8c2bb1f2611cc02c89450ba23e42081c92b020616e47b145d18092038c6de807301d63c740768f8904e23d8c15c85d10e1a328471345d1819a127c3d58f8d05a23e1c30f88690742174448e494581c636f40768f8905763e4c2398059019a02fc22d83db04e23d8c02084ad05721c34891879705a210dc7c3860719c124762fc85cb22fa072a15dc0e901de36f4683891d24be03cc78e80e91b7a03d47c48e270e0a1c3c15d8ca0923b03bc079891c927b0e947c3492b8806116464f8e26923b3c7468388cf82aa389a449c09d27fa126c3da488d84063852407c433205120060c28c348ebf08844f644d9830613649d4471395fa041220bc2cd058e025c20b463f87e6390c6ad42918522261a31ec441231a4b92304c6cf0dce1e241f98681013a08843008e1328f2278c739914882b33c340ac451d899a133c4cc44d5a3022b4c313432784520c9c0c08e730ebe35c21bfc091293e3fa21b2c4cb18590d7e14982c886b71aa42af8e2a860b409c3048eb683e7363401b81f284c3147428f84d523f9096e35686a5169909562b1911684871c4c1db8ca08467122406541118d261a5408841f9848607e478941cb89ce1012042c01315761a74009825b04c2095413182330d8620dc41c88010fe6233c1c4835f06b609241b2891d101e2ad4961889112c22ac44468893010a18b431f86370c7a2adc33f849b155e42c4556892b152e0ecc2c38fcb038606d40e586db060a0dfa495ca4f12b628e248ec0131565233e559802125862ac401082330d3a1b0c41b880120ea02143168625058e1a542d3882d18f505f6495817c914f18ec21b48738a7a15da42ec0351ade2cd241fc0450aa51e6e3cd8d10905314b424046538d6243520acc59907f6023c14d92c50166233c0ac8da312e64b9c329907f13b92096296897e847f1664786829b047e02bc39646358b2e17dc3588634902718e441247ff87163d9a341c32d1f3a3a1a02dc05b06d30e54582405b8bfa016a127c6970d1e093a02dc61b099a133c26486970d261a3c8e381db09ce1b946018e0503be32bc05e805b16d61a0c1b4405b8cb60414547805b0599186e9df861a8caf0a6c77d45eb8bd60f8432b852508aa113c9618491102619fa32bc3e10bd6195c33f899b16ca16ec027815900261f9463d478d845a086401a467381f621ca32bc7ff0f1a195c1f080810ce61efc7214827914e) (ReplayFast.packedGroup 6 0x19042b584a30871010600684931f2e3a4c0df803f1a0e036c7cd80c900a600247c880791c4e034c02087030e0e1cbc39e958b0ce63e341a492a507a215f47734041807e341c06d8e270076034c034400b8082002c7ca803f1a0e3e4c06d8e270076003406992331f2e469c23b4041801a3e6453f85d70b9a3e542fe806080170034005922b001600340208dbd0e36121c7cc845900863a4c93492e9134612ec01f80e68087002c00680411b7a121c0048f911f3202a47cd847d008603447cb4043807e341c0678e270076034c0df876927c63b9c398819b29790106235922a807f000c04f8f1c801b00340018f1d007e56247ca403f80063c7400580a3008213ac7ca816703b2064c88d80031e3a36f4050803e80833a4c02087312256028c71380fb01a63e641388f63008603540c9927081ab000c78e800b03b902d61d28b7a808300247c88f8f1d2601041ed84790146389c07d805900f2034c09a881d01fe52ec1a48f971dce3e347cc82711ec6010c05a84370f5e1bb40f292a51f0d02d6005807d1a26002495293f28147028c7138d070076010474980fb00123e447c783db08f201640018f1d00f2034c3e08f99016a3e6c0688f97037e207437787310e7207843d687a3086e105430393f30c76453c06c80cf1f1236f415f917281a3000c6628f1c81473a4c7c784eb09e23e5c65d87c080833a4c0208f9308b23e3c0688dbd00063c7405180cf1c4e03ec0048f9108f201e4069800b096a4c9c3a38f97037e453c06b8f9881a301047c9845900063c7406880d510ca12d206ad201138e12d433b827c81a319f425a40a39a0e027e9008f948083126c006c0031e3a01047ca40039c4e034c0058003036a03447c9812701be15fc6de809f08b23bdc0c981cf0e9a1ccc0518f8f01aa0032051c003036a03447c9857f01a6037c0938dbd0016027c22c8ef70326073c3a68733009a028c03d855b038600247c88e2707be1c5c20192c7034e04947498cb109d6008c53f41258322041c6d1895d0f1a310204fc0d1024e36f40018f930afe002c04f805500a601647498d071f1e446c1ef816311ea3e6413b80a91f123e6c3318921191e1b942fd85ff0192249c53f81bb006e246a04fc00301a23e4c2bf80df00123e4423d81b500f2389c069809f033e487204fc0d1024e36f403d80031f2615fc06f80091f2211ec0da80d300160b3c0928e9301aa04f47cd82d705ba3e247c381af013e19840c984af0ea2073a06ac0d1024e36f43e080d5223504f624a80ca824b03440018f930afe037c0da8e2701a604947c4819d0cc206bc7cd813d0e661d3411a413d9c4e03ec00180d3027906be16780d1024e36f400582dd1f0e0afc18b419d81a2000c7c9857f01be00247c8847b036a034c25787c30e9e0742092c00301a23e4c2bf80df00123e4423d81b500f215c40928f9a827b32c440e84eb1d7a3e3a092ce2701f6000c0688f930afe037c0da80d31f320744054874d1f1e1ccc40e40d78cf619b42e840d181ae3a4c001812501a2002c1218dbd08d646e425a84b70622122c2e840d18006035c74981251c4e03ec0048f9108f606d403c80d3229e22bc0688f891b7a11ac8dc813b862212d2092c4eb09e2049206bc0091f22000c23d81b500f2389c069813b1a0e00ec06b813d1dce3e540ce853d0322456c03e800b059e032c2458f9b05c60b7449e8f8c833b49a47c7813b1a0e3e6409e8ee700fa035c713803b00123e44001847b036a01e4069800b164e456c38182cf0f2e032c640848b08b23e6c25a82d70cf63e2209ecd071c4e00247c890c5000504ee06a9096824b1c6c7c740039f2a3e5c0048f9100f2389c06992331f1e016423c83db02763e4c09387c101be36f40928f99223609dc13881631f123d8c749804301f6000c7c687551f360b5c3318779115e44ec357841309de0c840f38e0d1d2d000e06f80091f2201e400184a9107a127c3b8413b9f2e122400584ad0975049e713819d007d04960d781b10519048e30f908e820714f422b40f99c4e03e407d81028143059c228853880133e5471380091b7a083c85a850b007e067478e8041a4021f02004c00b08d200247c98485096d00260208d07001242d42138f8e80830134005846901424edc7ca83e10116100450b852f0046005c1108041084a15847c940fd8382208a01fc125024e0a0c092803f1c4e048c07e8ee701f63a4c027807d0f820dcc1ef89a31f2a1084a28934509ce04ea093c03f04d63e6201fc03f024b389c09180fb1d26002c04580d582c63e5201fc2810576341c7138f9301aa00fc06980690e0a1c3c9b9813d1f21048e7ca8f9301aa389c01f80d30246341c0928f9123ae4dca092c123041e42d43e041239f26035471380d300160124900808b1e3a058c74981251f1e11cc0918f9107c2049c10781d6824f06c401f8127122e116424e41d781023e4c2bf8f97091e075c77384a100aa389c01f800b108a0b3c065412388e6015406a803f00e6116c1ed808910d61c4438687290e661bb43cb812319620c7421b84ef09ea16549ee4125a4023c74005808b02c63a4c0d88f931c4e034c91981251f2e42d42bf8f9108b6049a092c0d51c4e00fc06985050a1a3e5c749847701f61cc4387912b0112049422c84dd0092488a030c3df0a6214e427380610d3111de71380d309d6))))) (q (q (q (ReplayFast.packedGroup 6 0x81a073c18f0fa20adc1108e130b3a13243ca90ff02760fdc5f983fd0b6a081c12082b1020202d452d8ac91e4232bc0c184b50ac20fbc07383011319039e70d8e8119ea3d540a880e68203063c26487950fa2167415b82211c26081c15883fd048216d45f983f70b3643fc09d87d5059a2bd4080947f15e608f44de8478856f04fc29586ca831f0c94198839100f6081c23b86e505820cbc01a83f119b60cb434a813b0992063c10792930ab6168474a86c7106220e43fc87f3056e014473b42b7856e50345ed42b798c634346034225a8920c820c7c18f056e069c1124477a1fe1b9a1c8d2e9065e0cb40c781ad0a5204ec8a4820304420cb4192870b065a0c944f0908913ed0b06197832d02760ed20c7c13b065a0cbc1da818f0c3635ba0c7d0f303b60cb409d83f1231604040ef8caf017a063a14ac26d0721062633884b48277062410f813a84b7189451186288277062400983f902760cb41048a3921fe1c2a104c019012e2684027837f073e1f9a0c4c13b06620cbc34a81891c2600d466d83df0c5230fc14a820906fe35dc15b918a841304ec19783310312384c01a83df21fe30fc34a8cdb0c460fc419680131472076c4de825b147209046a8882704121b5c385425b903e2562120d11b149201ba0c4c13b0d2a0cbc198832d03121c7c0d58cdb058218a2112c32d0e3d062609d832f06620cb4009818922322cfc98c80b70ab618b474a835125b904ee35d87d11106169c2d2813b044a518c14d8b6f0b06013c01a814108ee36aa112c13b25d214a412d87d10b4a16642d38013009e084c23d80ab031a0ac401a81cd115502ae04e91d5266602ac8ba8caf114611b209dd2e90a52096c3e885a50b321aec2648e13027631941588403048211ec112818c88f728fc37342419e9a1b9a09dd2e904b61f441fc8e130a5201342b7839f059a0b2c310847b0276090223dc37f1aee2682120c1db147226f4188824108f1096e3e8813f0a56096a23cc5611eb511de264847728c64b9c14d84d5030a061c5438c65009e1cb223bc3d525a2311c9b491930182032417b82c70af2189c4cc87530306204222bc2c71b9d114618886e6831f063c164444f83b625444de8e1088870094082443980921f2a212c7d70c1a31121c3c4eb1812158c1c340f7916e03dc34c4415817a468a202c405009a0b32051c93f014627bc08f89d887db134483f43dd94fe1d621afc35f28e10ef6210842300661f621ddcd8d0ead099e13782670cfd0e5e1dd83b7139d0e1e2ae8a28824f36cc093854107790dce0278a1281a306140684367952231a21afc02f00523ab48f240b18d7e3f141c5860101610d760098396864f4b941e985ea8643004c430431f8716004c2948086863b08ac1c342dd8af64b8a167c4a918290b0e3e7868a857f132c76f92db030a0afc1f08acb186a371215fd2f90e250216a688084857700a4193428d871a20920e5c3e30395098e350888a84b7167c2e1425581a6283207bc10901ed090e2d18e84846b084442840058ca20012118c02914b908b635b8700843347943f142138b320c7a107d3e5139907ae2cf82c283cf180443e838b0d6a1664a6887892586035c3d483530cbe0f8460241e58bfe21f41108f2106224524a4d8fa083c31664a6880b31b3a1714a6941d98df61ef43fe85ad0b1227120ebcecb16dd074608a884683770e2c3d441af8192113a0cfc30b06bd0216042823e833b51d43fc88190fee420c31b8d190f3a382494a866683374ecc16541918c6e42320a3c38313b504f63188254824f226444d4125822e28b2089c0130772258207fc5bf07b903ee31b89d70fd2199207cc4cb25d503de1ae814681cf171c4e140db80263f5206cc3af19f9035e02785ba81a7004c06987131b9d034e00980db01ae2c0406a80d301b22a1c372809d012a360c80a80211cbd036618880d3092e035c94984b10192036c58080d50136036404e809503ba1b9433f82c704e2039c1eb934503d60fc413782590a6205b408940e78dca2c0406b80d50136036404e80d301b612c424b867f058e16e4009809504e24a4c0c381dd133209bc1f8853102ea021a06dc0d71602035404d80d9030e0274069928d012a077454386e5052e0a4c05a83a7057e0b04008803512b6032c1f9929309260fc48be80130cfe036c2fd86bc81b714c433f934f01b6098c645838906ce084c37b864f12d218e44a940db810e1dd4132817481b3156434b94b316e9035e18880d7088602044cc82cd058e026c14b803481af4be422380d307da110c21f854f010200bc00d8335067a0ebc6a98d49012a12cc1668b2b01ae15ec6ba86bb028203dc2db84a704da095c7de40d7803600bc19e8b2b15da076a069d3e501a61efc9f2855309ae035404d868881ab11b437a835f12b5034e0478013018d034664e83ae819f39148cb40cda18e4572054c5290901028e08c8117151902862a8907e813f18243af40858b3202cc10c822d29a6113401a4061898613b2021d2ad010a0e02020c56b177100fe019801f0461003604b82c880173da469c40098d3e096a001cf95001a0f7c00584eb083a3fdc53f80031e3a03e400480cd02be052442790bd1f31002600684931f2e13ac38d8f9308de16f47498041037e00fc68380db1f36014c0048f9100f23e1c9f982dd284646743cc87ad27c2) (q (ReplayFast.packedGroup 6 0x2242012c2b1023606ac08d807300ee00941d28dc30daa3722012c0250302046c16080d90dca009c03980e700ce013c0248c4b0ade0dd4865839504a5039e3728465004f1824038807900e601dc2368dc70be2009c14b8293016a43dc6f18df1213237bc36d893912663b6495b40d9823601e403982e701ce03641c68dd481b3046c039807901ce01dc6e3829b058203642ad86e50af208ec24488bb1bda129447340d981ce01e4039811b1bde01dc6e38297053617c405a8de305ce0b0437282e501b21acc29688ef035a1b6c6f8849504c2375206cc2c105b2090406c88d081cf0b04102829b01cd081617382c102362de4180832505fe039e4438455040a039a192c3a302f60d8a180c07300ee0e346e142e785ce0b0408d8301064a2de41d1833706c7114c1aa8b6b0d6a243219bc11b20890c961d2829b034a471c229430182360b041738f3105ff01c45b58ef50922387a173c11b208a046c03980790be201dc6e383a51bc60a6c16086e505cb01cc03c80771b8e33842bc8df11bde1b6c120893a81cf0b0437288d101ce22ea160c11b25ee0ac213ac8f71121046e372809d023609d2120c07500f224b448c88fd04824ae487f87b7153e240206cc07901b223cc65588fa82372344473809d02360ac645c83b10533004c448411b9002046c45d427580f201cc46882750f6e239c22f88ba84eb23243c1807500f24b5447740d980ea01e4039845f01b21edca088914847701d447c891f124a24b411d8912848301d403c807312762464487845f257e4652073c8ef11ce01e4039845f01b21edc3c188ea819f024404b809d1002060414d840f019e039c0f5877c8237238c06c88ee821f04644b040d980f201cc03b92e108bd007e105801f01b2128415886c681b301445e385ab0d7e008408d8299041600dc0f993bf056e4884a38827522da1b0c41887f90b5a162408780d90d31046e120801f02361a8c10584a10d860ac641888390f721fcc23192f30106070c0d6401f822a00dc52f8037004216aca389221003e09d60b48a171b3a15ba0b4c29b194e45ac313401f8416008401b8299277e0adc2d586bf03e60ac400f809704ea012402784e9073e0b340d6837f0a7235e40b4844b258e0b049e493270dce19e417642b184161afc14c80370b5607cc01093bf05624884a388cdb18c2188c3168b831fca2e4a160c29904161afc13f86e6856f1a4c26784cb099a039c501827500690ac601b8b86853300dc0108299111e2e0458886a3094201443628b9d106220dc3dc81d908ba32d45d04299911e2e62147cb5304df0ec4131c013155509060098c6c8463004c752422da20220e43f985631a1a20bc3e98fe510860b8c34e82e504c64ad43c2840b0f650456009811505563f3a08ac11507660edc0098a96822b08b411882ab0d7e041412090f3002609bc00f85a503423b8c01b835d022a1adc26983b7051e23946e0948312c1045615591011062045479c426f846253bc1558105048209bc2d58013057e100c02681ad03860a3e88088390fe60edc557930b155909be01b83f913f200bc56a4241802608c415589e5076e2b6c42183bf04820eac1968a85006e4862120c231076e2abc4f281771556292c55642318556004c5a4422d80260aac6e742098cea3062103c07f01020304061924e83e702ac0c48013031d06260c4820683d30c041474189a1e602aca0d807d031207a40f98209045a100c72c804f06ea0b32116d0f3013a27e41ba819a83e702ac01090ff21e6363410481f3013a4ccc1ba922f1a064fda104d0ff0d0107ce05583d321fe43cc1ae81930556100c72c80491ba2235433741e9a1fe0084879835d099213a4a0d801f07e20f7c0f481ad238e48bc8ae90a907ae0eec879941b21fe1324274835d00420fc41fa81e9035a471c8ae801f21520f941ef8031006601f40c285791cde08b45ef8bd728ea1fdc5f690830fd64c6c88a8d6a83d3068c88d94491319062687f90f301560d74373801703e6082400f83e107be07a40c4866b05da09042c280468413100c72c8209009e15ba0f9d0ff0dce005c87980ab06ba11ec04e933306ea300c917917516d60f5c9b2846d03e6220c98a8756840f43cc8c5419ba33e0b320c7ce5f041639e20c6d05b1bf6116c83040e78066169c073410180fe096a073c29904b503660098336815702ac06c80e7031e04ec35d84c90c8502ae06c821f031e1f4435d80d9099242dc9a78207056209340a08381015600a487f813b078204040c681870dce311c1ea846b112d06361b1814100521aec38a818d202a1b9c4ad846d012a3b2c137841a81570504014819b031e13243e582311d0602aa158c207031e38b49f493d70cfa2b32103c4c9031e4d3c07384028337063c65b8c3f0992173c3fa40d9a1e6384c06c818f02761aec264819b058e0b3402693b30e4e0934080419ba1fe1142080c6bb02820ac405a838081b3063c07390ff027603643028311058e1aec26487d127660b9a06cc10109921aec1f8813b01ce063c3e885a9276632cc7bc834503360fac0c580d88337040426486bb07e204ec073818f0fa216a49d98cb303b604041f883f904824ccc0cd80e721fe04ec4de875b10de17620cdc0e7031e04ec35d84c9104e1f44579819b0b510406073818f02761aec17f87d081cf088470980e70282) (ReplayFast.packedGroup 6 0x1ce2ff807319fd06463df820e80e701cc0dc85ff0dca08f418882210382064416681dd15e622920dcc0730d2a2abc372823d01a60ee45138a2d145e06e451240738d2a01cca31859b0bfe51e48098d7a80e701cc05f8693018e1b942a981ed0916005c0ee8e5f0412067429842098bfe41a44ef8adb070e0e7a0f6c0c700e617fc0f684871ac507b637284990962005c11e40738d2a518c2cb868d0d26031c2ff94790bce328c37285531a9219fc0398ecb01d216dc1664073804220b403941d981a62b4c06341d1905e420c418880721fa38e488a8dfc83830c4ca60419187ee14c20acc59905364c3491d4157871a2df2099c39b1742055c5c080fb17461b1c41b86fb173215b40098aa907622d445d2823b02662e741cd8ba10c5a18c41d94157802608ec0ab8b9b026607b20abcaa901f62e8c36388310ff208ec1d88b5119e602742d9940d040615bc5cf40fb82662e7407d839b1742230400985fd07163f141268ba5173212a480d8ea50ffe0cb47de83bf12222e5416c850d249217b2099c39b174204cc31b8ba4826704cc0ab8b9b01f605645d18191063a3a920c8c13302b22e8c1cd8157173616f407d819108660d64300838b04123f220c8c13301f605645d1839b02ae079c5cd4133847603ec196815917461ad45d2839b02ae2e6c5d088c102664e64423884b100e1bec0e08b9f0322199a0e0c59906a9064617d815717360e6c5d08da9050e3bf2099c0fb065a0efc96083a9173e0a1c2c88613100e20640c882d5026506461cd8667174104ce07d834907320e6c5d08ba5065a0efc9608b9f0b220ea414386131006212c70481c1078e1e4c4038819117a04cc070847505cd05665d280fb06920e6c5d088bd0d8e421441b83bf0df608c41cc832d02b2298496083a912da2e7a0acce5d0382064482782d505fa11d41a583c682af2e941cd8ba103a21dbc70483bf01f6004c5cc855f19e63a946ab8b9681f70e6c5d08b1107762e743568b99095208c407d8b9502b2156c5998ba481f70e6c5d08b990952055c5cd83bb173a03ec5d241598e820e6c5d08b9909520eec5ce9387172e2e942af94a282af07645d18b1107762e74356839b1742055c5c084a3174a4acc4208b33104245042ad87f317320b3c2af8b95172e4e1c4fe8a89077225f41c98aa882af08ec0ec8ba316220eec5ce86ad07362e844608ba5078205645cf8b9902ae12a45998b9506b6156c43686b3056a2e5a1e0c39b17420eec5ce8ba50c6e07645d1914107a618043c4843320850766010823b002607641e08b9a83b30e6c5d08b110d4600dc5c086c3106e076401043bb80260e6c5d08b9909520eec5cd8b11174a1aa41f58b9f07362e8455483b714c20ec45a88cf3232e20043168b0b172d0fae58886a907362e84254858d19de18c41ad86110ab6158c5cb842f25222e521ddc01309790ece8cb8b9e873708ec1cd8203077608845cd439b97322e941f58563172a157c5cb855b0dca2e8c1d988c107de0e6c0108b9b0d7627b4069931f0d9e4a3ca04439b87662e943dd8b9f0dca2e8c5ce801f221a20c4417880721064954842839b13ce2d421f7ca3f1472105c4ab8d4887d71b940098aa917460ecc5d2884306a20efc31687bb1dea3a6a1e0cea51e1a33ca1ddc3bb0dca2e8a1ddc3b31f562e721d9c01315520ecc5cf8ea50a223db21d9cc990c0e2e940118b9b0b1a1b945d183b30042080c2fd824d0622538a1d9cd0917450d661ac8b9e87470fec4f6437f86fe0cb435c85f9049a29ec93b944e873f0ee4512438787720e1a1aac29b13d202cc0ac8fb306a90dfe01192d900260dfc2cb80230bf2146c51e8f0b18f50dfe612837e872331ec3048cfc86ff004c1bf4381909a291a1bfc6c7155e20c43e4837f070229142cb85f501ae1ae41c88fe50c5a488c3b243918d8e20c43e486bf158e137c25f8699065a005c2ee438190721fcc41b86fb07222afc1c091cb15690e462b1890319822af21c0c6e3157d0dfe57290d315ad0d2e3c982e6804b00941a54363804a159219bc02520590c960128f1a8603009465f42ff804a1c72173c0250e410b96012907885b34d1c286928b0bd90b0629c80ab0a7507263268433183e122c0e48b70808301045ec42b189522b0a14ccbf717d509d60bd857a84c3229457c42538abe15ac59642418b56073211dc0131931081608f833e833b0884614411b8a0622da07bc16501ed039e0b2941a81b31adca2740a381463932042c6b51f4501e6012819c80ef42547be40758fda28043f792c880e7174c4838bde80e302143054025853223c403a807111ce009403c807701ce20c44178807210623bc30a88e305622dbc1df90851a3201ca03ac29911e20ce4012802100ea235c06c83b910fd036678688f680eb009445486a3004201d403c820b0d8620c43ee8275100223249538549117e13140c488c480e3009408d8205111a235c00f8115110a004c06c887f00e204a413a420591c6039c4188807256e08ea08dc11b11c6081411dc8d7004a03640cc887e840b4e1420392b68237234406c887f004a046c46b801f022a22140098891076222e41968801258223bc46483bf1b29046e14c80d910fe0ec445c8f0d11e1039e363802585320ee4012887e81b30ee414c407394da2372012c02511d9009e08f8b98804b00944428013076e))) (q (ReplayFast.packedGroup 6 0x1b1441787d310621f741e080b7004203dc05682bf1ced03de2ae84c520e644243c2842f17a252845ea40b780261afc0108b9b031e418c73b8801016e074c05640b7a2022d12059c1ef085502a613482ec814702b4051887d002203e407b80a90b32035ca68803519b6284405b83f52476156441f855b01f618b433880170a0215eca6d939b01660e9c64b85070a322384075801302de113c1a885da81ef004407c859901ee154c06b802f032202a408686e70bd64824193410d802200bc07c80f70aa6166406b8191258615543ae810d020e0e3c1bb410d8b3210ac1b88cff0bd60d4a07bc02f0b32206c96180f70856095c7e98cbb05d903de2cc80d70022434407d80f9021a03dc998864d050601bc879857a81ef03ec018802f0022166406b81a10bd60cf407b41a1a2d63f4c2bd410d89ee0044868802f0b3202a431286230dce17ac3b190dc81f7112c42a40f7a9a21664972923b0ab21e84086854d0a02141c77c40118b32035c96194d107e6111c60b80af05e207c45ba803527524b8c0c3849700221e7c53a87b0814702b401192c30b32035c07b80a307ea27c443e94d11c86033c51d80a90dcd033ea688187019d03de2cc80d7258653441f98447068621f419e8b7504a9028e2cc80d72586534407c930d0802488ca508a0525ca48ec2a98559068606847858c2f254a391435b85e30a0e32ec9a28759002601b462480a2819f2cac19e40a98dca166406b94d110fa2dd406780a901ee26d4986883e819f03ec07b86e50b32534406b887d16ea2cf425a8789107e206c2268cdb261a06e406781e71372003c1e980bd00de2c720dcc33d0f7e401413a40fb829a53442cc80d710fa2dd43c486e501ee26d441f881b096a336c98682ed015201bc05e88750f7e26e207bd4d10b32035c43e8b750f121b9496186b11eba06e407b852901b20fcc6d18b5e81b3036425a9223168d03de72092c305ba2a848d584b5168d033e2cc820f261102b606780f70dca2efc5db84a901f62eec05686d50da22f0c31b901b101e40a42cc81c8815b033c07b86e5177e03ec5dd8bb709522f0c31b82cf174e1acc78886d3015a24ba07dc0f70026008c82440f781ee0f0c5df84a9176d03de07b83c3177d03de0678bb91786075458a830b17761ac415a8ba70f6a2ef42cf80fb130204bc2fe8bb70aee42ac834902501ee3b5a07dcbb9056a2e9c1858bbb019e2f0c1b480fb21ce2eda15acbb9019e0fbc1858bbb18fa2ee45e187b5177a004c06780fb13020fac1ff8bb903aa2ab434383b7040629942f282b487df43fc06741d587de2e9c06786e5177e07545dd8bb7059e2f0a1f7c0cf0dca2efc0ea8bbb176e12a41f78fc50c022f0c3ce8bb887df033c1c586e5177e2edc25481d51776004c556852d0a52260407d811f06162ee43008e5086171e745e141d59196033c0ea81bb177107560678617176e033c2d5801307d612a40ea8ba707de03ec1b4830a83ab12a433085ab0026033c1f5838b18fa09342fe901b06162ffc25a82e903a90ff60488b6a85871304161944a85670a6c1d48f1302f60bdc15943c58c624bc21e1c6e5019d0c2e2fe838b23aa02a40434293812215ba08ac09d033e53ac61540cf87d60a4c5e080cf002e299408a8bb881330264236429385260f0c5dc42c1813a0c2ca398a410582004c0e68aef1d590f0e1e18bc1019e0fac13f805117750f0e1498bc105fa2ee2149cbc1013e0faa12dcf0d00b9033e5e083eb04b6027c1498bc1019e1b1c41887f900262ad4a068ae885272efc5e08bc30d3a033c01086c710660ec41494359849a1ae4341429397722ef45aa8631065a0d6212dcfe10525033e5df8bc107d6096c1e18bc3220220c414983b714ca0f1406784e3210a395442181330c5a2eec0c491970762437a067cb1511962f041df80cf23590f161f58293076e2994465830f1d1d0f0e1e18bb884b70fac1018bc107860a4c4658bb91f560edc5dd8e8f14ca167c059830f05360f8401b825a8787004c5e083eb013e4122192c3f507ee22d472141af8b32096c00b9391035e197a117d101105e420c41b86fb0d3a4c7411790db15ee0f141e1832487f7387c20743efa1ce2f0a1f5c0130b250f1e5b7829b14060f3c0188efa8317169c017829f066602bc0c543c18692082c0098e78819f008414d83ad0bca15bc0678a388777224c08243b381de42921d1cb99128e2aba03ac55f00e90e7e2cb86b107ea18746d186351c32194a1c9c8090303130c3fd40918122025c5b7832d1d964b9c4f4818118c10e1e1588aae86b742d4484859f12cd0c2e1858b6886b3202442488a086ab17fca3c8013038207860f0823e8697089c1d14333866630f218ec0131ced0bf6447813285b33a944478e76856b47941ff809d1d9d0a4e0098aac824b0494557423da0b641a429f8f0681b3488c06c423b9b32101211ccbf1175a17048214231a38e498a0a9cd4d1d8a054c7a8420f8a5e4c32104c01300b907b602e81e48383017400b81e48373165c3588b7680bb17fc0dc85ff00ba53bc0118f210622088414982cd0382111436e41c1891208e457941b98d2a33fa039c0c30af50176039805d0bfe51e419694eb0a86165c2cd831104420b340268689276236aa02ec0730bfe51e401183110fca0884349868d0b360b1c16693b10526013429383d700b9) (q (ReplayFast.packedGroup 6 0xa7c83541d7833223fa0dcc20903c906660cc81b90026027c7e74199802606e404f8c990372004c0cc8a45155e440441887c9143a02b40eb855b03de388c55a41ef8b320d2c59f821513da1dac08e41d780262914557869d0f09074600d831c8373004c00d8ab08333004c00d819915610646009801b20c5047620884df015a12fc59e4115956a27441db810514b104063bf80ac816b20cc00d855f02f238d421e80b503122fd42188c3a816b30842188bee811f006c0698021015a1b1c1968115106220cc21781d90fda38d410b8c2280a3006c5e2401f8ed602b200dc01b0d8e20c43fc801f1c0228e200fc1b9046e080c709805103720bf4047868f0d2e007c34982cb012e337c1228200811f06e417e80510d2e0a1c05a8345046e023c36382fd00a2132c05681b90036026c4188807105e132434b84bf0202163455a918f031e05e45f34101a7762ad419d818f0d421dea05ac07f0a39026e26584cd0d26040415b4051803e06e4534809b003628e402882930d8e20dc37d88310f721fe4009808f05fa16b4a3a858916b6271413f89f480a31b1c41887f905fa06e400d8a6914720624009808f00a2007404b9013150a5034a3a8ab5023a0bec16280b507622f6c1ac8b5c823b1b1c41b86fb29622f8a028c6c710621fe4009940d156a014400d85ab28e2463c08e8bda813706e45348e12811f07bc17e801b0372023c04d820b14721b1c055820310621fe49c28b9317062e345c38e7f16dd026e00d8b8f05fa06e40c4808f003609fc5c3818f17262e2c7f289e50c720642047c2fd0036023c04d827f17262e2c195910083232e1c11680ac8137006c5c7408f8416006c17e81b90d8e20e43f980ab17262d3c4fd8b8307622a9ca05897b1dda2e1a01bcedb0159006e17e809b037200dca7586c71062006ca62820302561fe4a06808f19c504ae6598297021b0fc40c8409b8d8e20c43fc940d011e463c00d408f94d200dc36388310ff206e404794eb07f628644f4408f80360ce467e81b9011e006c19c809d0ade07bc4fa4095a9d6144414d81d7021a26542c184410c9212c424c408f80360ce40dc831118963d3467e404399fa384c196808f03a1006e36388310ff2004c00d940d1569006e00980370d8e20e43f981b915de07c40fe8955041e02540478447147e2abc021801b01360d94616846d097e126c37e858115ae158c5634043888e04ac5ba93a90aa62cf494791050d1a010a04ac03703fa06e4188801303e2083c10f829b202a2dac77d80950dd6140427e421f802607c467e420f848206e20fec1f1002600dc0fe94eb19f907f600981f1006e33f452286c7106e1bec41887f903720a6c1969015075e023c4ca865720fe006c4ee80070b1216bc10182c705f6199c17c8e3883e306e401b8aef00261b1c41885ab0d7e07bc52281cd058207c426c80ad0fda0e6a0f8c3111896404c2b4899883df198476341d58aa602b20e9c72b015906e60098b49002631ec2d580b70d8e20c43fc81b914323b8a0dcc0131b9e31ec0dc89e5015906e60098fcf18f6007c63686c7065a157c41883230ff21a120d7d45d015906461fc895c822304446c2418f83221b940c781b9175e2ed40e98bab0b1a2ec40d783c5170506e65d881b9035e2e0c4638ba9094a09bc5a9829b10020c3c5da8b13056642ac35486950c4a18b486c41d38372074c0ea8f0d051d07560dc89ff10ae0ee411f822b1555074e0c7828f035e2e0c5d88ba9094a2ebc0c888c703a607545d68591081218bc21d88190c2202b4403842f0c260a1c06841d58b2e17dca2980d7073e488c2c741d3835e12d45c18bb1175212945d781b900462eb43178433203906be0d781b994c60edc13141af835e2eac304818e835f2ed40c888c700262aac1d883b707722d4c53189ff0dca2ec40d08893175d068604e829b0ade2dac1878995043e0c246d18a9a8323004c555835700262aac0c881a11756182429b41a1976625bc0c8801315560edc53183b10a2a2d4c5d78f2f0dcd06465c18bb5034220e43f988370f4e20c43dc87f903222eac4f98ba883232ecc0c880af034220dc37d801706fe2ec49598bac8323004c5558bb302662ed478a83b703222eaa0d0c6c71765064604f8a62831f27fc00983b91555060e1e98239165e088ca4e855d120d0436a758b6f0536075c689899281f7047c270833e815f01dc00980b7015e08846e740f9844201da07bca43090e45ea06dc38707720ca44058a2a815f02dc03b802100265344110832518f502a61fa94d11afe0c942308183035d01de01080a9015a02dc4f68c2900ee182400984ff193102a605b859918524b0c4f680770c1200440098afd088e02bc3cf81fd015212fc268919b0d8620c49808a368153236c2e589b480ef1d1405b4011804202dc2cc87e5016e17fc05b94d1258601dc05b80db0b3203dc009881b01f202a4316889500221b140568831105e1f2484180fa81531664961867f0e3202a207dc411173232f453c40f988ca19c497240db816e27b411080da81ef02dc0ce80db816e1afc06d40cf89521664a6891011f962a0c41b8a330ab6157c2b186fb015a199459f862d072e4f0c37c8f3880ef085411082270b3252843238a3b07c2336c37c90b5019e01da05bc01f016e004c58c83c101ee2eac0c4906281ef2c643518bc50026) (ReplayFast.packedGroup 6 0x8c204ac01d0769024637281e680e307dc03840838d6a055a038c24503f1017684593392639012e00980fa80733cec36b8f4e8043008401c801301a500e6010803903e604ec2ff947903c100e60e2805d1dba067401c94eb065a0ebc03881770022162c0258b6b0ade0c4c6a482030a02189c217844b015a04542a388b30fbd012e0e2802100ba00e419683af29d602443968083009621d404a92c7030e11343444095838a017401c94eb01221cb40258213078d00e60e2805d02f64d6c01c8083100250b40b440839e021cb202ec05d012a05a47978469033e43ec07c405d86264d22010c1c51e6a004c0e081c5077e008402e85ff02b101760208edd033a00442c582030d4a16c407c87f71002420c07f86e08043080c00981c1038a06441df807700ba004407c8101033a00840bb818503a202b2010c07700420104094900e80431634068842f0352403c0418f83004104060e0801301f20714080818501a20ebc784832d0bf62b42080c1c10026080c03b805d002202b4080817703a305e405484c319d1040600980f9038a06441d78101012e06920e6c33516c10406056807700260174008858d039a080c0e081c5077e0c641968da3062217ec164808303ca040420c8ad0820302b408a810103a238320f2c58d07ce00820e0c013038a03e49fb867d038107160c883a5038a4a040d141c5802603e414d805d03890646188819128d2068c0f282c9074a462c0c8c191071207ba0f2c1ef0346004c9eb81e5012202740e241ef8322068c1eb817b05ee0bbc9fb82c722ba099a0f2c19103ca0d540f781dd03b603941c28b6b00b907be2ff90af04b507962ff81e501e6005c0ee419183220666009819883cb482433f41918322068e00980f883234f5c0c883bf03ca0bdc17783cf033e19fc163800d06aa068c10190cf00220d342fd8031033a1dcc03b8813008107960c881ef03be03945b5801303c907be9eb8d7902f60ff40c890ef03cb096c0e081c5818e0ffa0e0cf2f03b24aba0c8c0f303be07749eb81c1038a31540b381e512b608cc6da922b126e147c0c841e585de4fdc14e41c5838a0bcc33b8282838b03cc0ee81c121de096c9eb8c9512b636d41ff80c70536189a0e0c0f303ba4b444d993f722b9034e07c80c7838206240e681c5013a06640698577018e1bd40cd810c838b06640c480a9016e063c03b913d015a06140e2401180222f5a092c0110249075e008898c83a3004421241b9802226f20cec01117bd06660088e94832300444b5417980222e8a095c0110f3504a60088566823b00442b041158022174a080c011055d03fe008920681f700447d640f98022397a067c011187102de0088bcc816b00445f440af80222b12054c0111721027e0088a14811f004455c407780222f92030c0111641010e0088a70808300445f640218022303a00dc3a525a1004601080110026006c73c819d1b9d00860088013003602bc01085c920c639dca75812b04220432012c4cb01590086010801100261afc012809f18520854054402583a20084a778011015e01dc009801b20c60044057802129de01dc00986bf185207940544021804a004401084cb0026006c8318e77031248b2012c0210c3200449e58013013e30a410a8d7e804302b40128021002202bc009809f29d631ea012c011015e004c012809f185208541138cdf0082010c63d8051865a1a62021c025013e004405786c7105e420c418880700261a4435c8f3918f63f3c88a8fa480830044614809f002607d2012c0ad0043006c00880af0d8e004c8318e7703120cb45d5817917b100460108011013e1d040088021004a088436388310f9227b404f80f900460664009811f279a010c056402580220084363882f210620dc37d809f00820aac0cc80510772018447f8859004a004401082210d8e20c43e489ed013e06e4020819900260ee407f894c80a30084008809f037201044a781988043010400d89850026006c02880211cf1014600d8bd88043004400d81990d3a00840e88801015a3b245cd4021a20220c4009808f05b2004401080412202014419680b5006d023e020801103320274763831127ee312c0d68203245e03ec8a1808f1731010600886bf0082027c0dc86e68083004c00d8e79008206641d8801100362d6446c80b700ef04a4187404183320ec4009801b16b22f645e98021065a1a748808389106220bc4039083222a2f441268f6728ce0efc5d58843263a156c020894b17a90186008809f0e8100460f780cf0692066418d86a300260edc1d886c5105e1e049ea806107020454117801113a5018606786a303320c6c362882f0f024f541a480770406081403083b70772004c6368a5f00222b7c8fc4061819e1a8c36281990692064478f8599105e420c03b8227042a004c08080ad00c231b2080d4d11865033e4e48191019e07bc36388310f921664a68811d13da302c080411d832216640eb81ef0d8e20bc84188310f92004c2dc841109be02b425f92ed2a0a373c6a58c7a820313fc080811c83df3db40cc40cf832201dc11382150332004c35f81ef076e28cc5298a4d020a005c0678a5083df21ec0cc41d79e3e06660cc8013003639e40cc801319fa07bc11086c7105e420c418880701f2008c0eb8013047e0cb455a9115156506e61108e15037107be0cc86f283cb)))) (q (q (ReplayFast.packedGroup 6 0x746369800883971b3400441c78d9200220e0c6b5001105f6359800882cb1ac4004415d8bee00220acc6d90011046636a8008822f14bc00440e787be48347fb8017180102b66c0839080870e5400440378026010c09980ad0fde1f240dc80091eca1394208839512c2046401b89da815b00240ac86b3022e004c07380431eca161c2c081c30ab6157c06981af0a4214b40564159822e04cc873818e82a32a6422140438012039c02180130372395c75d81cb02a2053c81a8d3d24023d22073c043002606e4073815d14d63d940e0903481cf05640218013022e039c0b28f6503a205345354165837240dc81a81650e85039e0dc855b0abe06bc7b280e71e95056600481b915c60e54056c0131552045c0e38960808700240dc80ad06c20f4c1ca8042815b002408b8013015a07640ac81b907160efc1e98a8d115a03e20acc00903720e544b0817d238e51a40ac80f882fb258400d81b903d2075c88d826d04e60b1451a817d029e1ba20ebc00902ee06e42c387ef0fba416407c81d683b3004c08b8aa903c20762056c0ad03c300241ca81b8815b004c0568aa9022e07664b081db038f276c0e381191c2d02b6056918a83af0e2c1e941598abe05647358ecd029e05447ac944d1abd02b60048193077e004c08b81b9029a0e341e9817b073202b42af81591d9a3c144888ca4815b00241c683d3034e380c34b80ad26ba2a2a0e8c0090372072e1ca8960838b03c4068411780262aba073c00907160e540738743022d070600481b90dae40e2094c9ab175a528c4d740ad815a2b6409441bb80121ac42f68a931c1d06e600490170da2406a0d4c873030e49020d1c6d10011067e6d182970751067600b8a7e83330e2c004412b886a04aa0c4c6e50011007e00f84b4830b1a943538bac815702ac43980f907561a5c09441818c0200220bcc42d260a1e920bac01f10cd05a62af80d282a712a4608414380121acc2ad855f0a4e4c540ea4027804e2aba09dc0f9075504ae0ed873b1c21049600486b10bee2a8207bc0f7255626ea07bc56b01ed04764e0855f136d03ee59791410eda43a207bc55f1351033e2fe8008819b180c00440c78352002205bc7670511012e209856b02a500260258009033102d616a80e10bd102ae8818306815316e41ee409f804a075200fc55b0abe007a04ac427102a391a047c0952481020e384842720123bbc29f900280c300fc2fe803f0b720964041804f0d6a0184349869503d6190a030c38d007e16e412c808300c2023c02780130d6a1a6c1b98b630ee625cc60d408f80c253a401f8259010608444cc8d9d0caa0724236406180c200fc2dc825901060cbc6ce86b50d2e0dcc19682c9055202f406493c680c300fc12c80830b72013c1c686b50d3245f492091cf039633440ba899914ae3814151403f871a1ad40a68a210dca34dc04f900b00c212d422c846b08ca3774054808f1fba02ac7ba803f0b6e07243118fdd01563dd414182211686092495d93ea807f119423580131b324e0c1f2803f05060cb40e48b84811f12d422c882b01ea032404740ab816a3772054c38d013e402c03086e5096a2b3451080a9015653ea05ac2b9168502ae8f2804f0e4a24a2054c6e5096a2b340dd409f8dca0e344148a21216a019c8d583df14fe030c04f846d009a06ec8d8409fa496514c1ff408f862e0aac3f8406781ee12d2030c1851a6d017640c8817100e420c02e40098012068a021c06710f1005e87f8043002e07ca021c013011d005e87990ff00c20d7487f804307ee005c08e84b52035010e87f83f7002e047425a806125d243cc2dc85b503ae027c1ae81890152446c13b81c1008502a6181934700cf04240a140178bfe43fc00b83f700c24ba429581d70152019c84b80cd0be5019e00b81d706ba076c0dc809f1c22004c03340a9a1fe4ba4295801700c2143c0a181091c324b0c00981ed0255027e1ae81db03723cf2047d0ff01f501de3008fc480cf027c250812480c343fc055804a804300bc01985a7004101060bb8ea701f100d60b48698804300d414f87730c5212446284011806a0f8c6324009833e1a04008806700ee002407c80410dce00841d6943f07560a1c34b86910d2a04a4056842f1e12156c73192a9033a200c0308a8110961aa497a4067801203e414d83ad00421b9a004c00900ce023c14d83ad004202d2047c19f00120104340801100ee02a40108877018e04ec43b808f075a0a1ca1f858d255201841c98132815302d4033c6610dcd0026373817700ce02a401080410d02004405b800900ee163406787df0fc2200c9dd8287257a0ea404780c7065a05e40c080608013157c0108511194e3bd45b7819d085e18b40048e6925a9033e21892d51bea482c06781891731040606981010159003614d81cd0cca2b7431682fb001a334a0cfc0670dcd04060808d82827710c405440d581f204ea033c09d0dca00840cf94ef152a110c06a82bb0452256c03340d58dca008454a81d929de027406a411b81f206aa08bc11b015902be06981d4813f02bc08b809e8383375c7ec82b91ee106a637284b483234d6c0bd84ba830f00942744185884e406a0b4c53d09b5056629e857882af14f488c40ad8aaa02b209dc557015904a62ac80ac822b10fc05641018ae602b207fc187015903e60c280ac81a7134405640d1a45e) (q (ReplayFast.packedGroup 6 0x471c0a6894902f6003c064803303ce3feca8183ff04a2000c16f801d014a056c69980ab037225e4803848d013246c2055c00f00660ffc004846f0312480c235901f01fa3762052c17d09d6003c05080331d6201940f18f732706268c1ce401d801205ec7fd80c903ce00cc007950304a2000c16f805723ca471c0a6894908de02fc0c48a7f0296401c7588c490eda06f41a78af907321e4417f80ab079a12ac9d28c1f0371003e068800901420624007894909d200740dc897904ca3154440401d8d26030c2458485096a188c1fc8e9d08d6091470284cf099a0294082400f8012003c00e8171238d0076004817b01a2079c00b80c30872252400e876d1ff503460f3819d200d003e00b8852801306248f8800f0012053405081e7031206e405380eb00d6056c13b827104ca000c7ed8f731d62393407081e301c6108c20f84eb02fa49dc03293111ff648fc06840e39d6206e40f381890eea401c90d87a108e63fec62482db1f8503461e98d5303ba073416380218ee60412007c0a103ce062400991f10372029c0758c5504ee09c413283771fda354c90d8625058e1bc2004c0a103ce0624004801702fa47c40ed91d50372003c44f802104ca029e6998427213a401a010d22f016e31540688021014d02de1be945f06ed029e0ed8033038a3154068827b014e0ffa007c189001247c40dc922f03b6079c00b820504a237040798c4901ce260c25489748013079c21180e3001e15ec91781db0066079c00981df195e513405c800901e202c412891e5029209ec18680b71b3a03dc06a400f83b6004c00791d50161003e076946901c6079c2118149020603ac0074103a8d215ec9178ae703a6022c53380f101ca2cba076c0e30066062400981db29de021c0a480ed01e74d6c0ef40eda9de06e400e8ead100a039ea26830c81c706248f840b787a6003e186800f1ff502860c480a1238e47c405081f103ce02a6a2683dc8147095c12e90c8814307640ac4085a16a4d040ea4077997612ec24281d480c3039487a4033810a06040f8807702b21a44019806107564d141d481e710fa20b434681f503120bc40e482eb0c9a1e842198b7f262e29dc0b780a303e24d140ac868d01ae508431e81f1189241a40c6825316510216030818103ce07c40ac86910066518c34680d703ea16ec43e8189010a028417a81dd01d602a2050c1050f9a35ea042c18103e201dc0ac8691006601841d5934510fa079c416868d03ea062404280bf14aa05bc53b4085830207c403b81590d2200cc03083ab268a21f40f3882d0d1a07d40c4857b010a1d2c9a984ba810b07c453f904d18920982030c0330302056434881f100ee01849a28e0280c306040ac868d0b7607c40f3818900ee0644054935b011607d40bd921b0d2200cc43e8e03267e471478981051c0e05ba019c18102b21a340fa896280573d9455d401d806600ac00e8150800f001c0108033040607fa003c187000e060443e400780c202fc019802101de4884071846d0206002400b890b083a03b401784e90d1e06b4050819b0316001c0fb8123288e02140a281eb0305021604281610305001e910802101c6007401980bf01de11b4081802b005e318400b841d017a001a050c02104f2018600e802b005e02fc019802101de4884071846d0206318400480171216107407680bd09d206b40cd818b00c2001e100800680c34da40508033017e107401080e3001200bc0fb812303ca306c0a5819700da2fc436f86ff1285008603080b701ce0a7c00e802b005e318401080bd000d039e07380b7006600ac00e819f0026110c6e740e7a6b6039c00b8033003a00ac05b8da3001200bc0e08199048a4a1c9ed4061819a0182073d50303020186010818900c245fc00b84b507b90186073802b005e0182073c021016e02fca819221002e0f7407a80e908ca15ec04f819b03d600cc00e802b1b4602f40178e031e26524414f82a4816f03cc09c8009016e021407340b781e604e40099369001200bc0158145016202da09cc0f3002e131c10a950281e703cc00e8033005635bc0e08199048a04e2079c00903020334a81801701ce00bc0a580bd07a202fc0198021083e061c665890b001e03dc5f8904b0251039e02181728043033c010403983fa109c01c4021805600bc00e872502ca00840fd90b70bde039c8334021831202fc05e80330042071c07982430cb21074289865b049e0ccc9b440f382ca03cc34b8021038e380c015802f003a1c9400482470bde144c0b68ccb064103ce05f803301e5071e05f803307da03ca010c0bf00660084079c41d0401008600481a701a600bc0ab802b003a03cc0108093812606b2079c235020903c6825905e81cb15741ec400981e603ac01980bf040a005c20e801d04020f740c08403019a03c4072864d03a2071c2368209048a0314004827a841303ac07880bf041241d459d4209806600bc00e87730206061a102d5030407060410a84c6840305940678a7c80c3060431f400980c2002201cc039001107f61458008807f00fc004407780ee0022042c085001102c605880088123024400441f9863e00220fac73f0011016e02d800883e70a3400441f1890200220f7c369001107b63c4800883d73f1400441e9990600220f3cf5d00110796746800883c338c400441d9954a00220ebc52d0011) (ReplayFast.packedGroup 6 0x832042c0150a66002200ac189002a002408b8017004a0104042818f130e262c4c184130fb502160048117130a00560048117004a010400a80f3010a06e400b8009022e471c211821b012a06241f492011f76235436d8d38810b002408b9174802b002408b9449212e0054019ceb51e86053c7284015802e0104004811728920a1488d80cd04ca09dc1388003010a02340198f2b1b5a3c3c04580150c9a3d12046c009022e446c6c98e9f1d16022c00a864d1d6d00ce0dc8473029e06c400b8009022e0a140458e3b1c4200cc326935b22c20cda042ceab1e76053c7234025808200940c78be1002e04cc00481d70026263c55d8bd9023e14d2012c0410012004c012808517c22aec5ec898f0636162c08b8ae10265021658d89711632045c41a8132804b2c8c0208013025e13ac5f08bcf15762f6418d858b024e0b0c099802508260214755407581ea0c5a038c013003a3942032c0090026005c0eb812a808301940c4801300e201e404c8acd095201046e78cfd1c7239e446187b51bf90106067818900ca026425481b902ca01c403c8acd0026023c067818900ca026425481b9032201c4009804125ba3d947ff40418012062403c81b91aba004c07c8041011a07bc0eb8ac700ea2b92046c189011902660c48071148901e600984b5056206e2038c0650312004c0388deb13ea47e458f8235063601e4049c4b5171e12840dc407997d62c7c3548bd511d2068404e8be30b1a01e4957810d085e04cc6d8811a80f3105403c8075124603e40c7864b020101c603281890012004c25481b9096a2b340388e7920c639dc5ec81a117a604f40c781d7011b0ba499940718312033c03284a9037212d45668459032210541d883b70772004c0388a0f14e64b7404e81a121ee3ad47ff8ddd205206f417183c90f1e1c3c9c7808c80e306240678065095206e425a8acd082a0edc1dc801300e2272c67e88c321ee265c5044071831205940678065095206e425a8acd002601c4047cc7b0de2390459b91f1012501c60c48165019e12a40dc84b50322224c038918f1c8247c49994071896a2b3420a80cf046a068487b807100f304340994071a60a01d43d2813b1dc210a2032c18900262abc5e78d1507622f146368bcb16ae019425a8b87094606e2032cbcb11a6224c0d08bc880b305a40a140578012045c25a88050371003e0078bce8067446c000827104ee09947108e3b0c1e000a00ec383028e043c099400f86ce18dc5b34009803a003c0dc8189001232ec0f392370066401c80f805718fe104c62140578ac62ec2019c01d001e06e40f38009246e06246358057186d0076004818f001e06e40f39237031200cc25a8acd0026401c209806e8013062401981e7001e06e425a8acd00260024037800903ce06245ee4009803a005c0c4800f037212d401981e70012004c0328071156e0edc79f8a6f213e016409f93330e7501960998189001e06e425a80330012004c5ec8abb0a6a515c406401d801e06e4004803303ce0624009801d00ca005c09984b527be01bc0388bd9157614d440683b7266629ca038c0710f3a2f12038c17d1822156c2af80d31f6a02ba037cbe117a21ed479c8b5b21fa06845ed4065801e06e40f3818f197601945e38c5317c101960c78413001e06e40f39237200d01660be8517214a147a02bc413200d00760c48beb163e079c5ee800f037206445e5801d002e06740c78cbb082615d200ec189001e06e425a8beb03ce2f740198bd50b161aa40098ab70636002409983b7077229bc7fd93dd1416016414c400f8066079c0c48013001e011400e8bcf155e2f2c4668bc5162e0edc03c401d831212a45f5801d095212840c481e7001e015c0228017001200cc00986a5171e2c7c5ea8ab702660a6418d858b076e0ee49ee8a6f1416016626180f92501015e0f38189008a003c0f381891ff605ec02b921b213a316202bc3d300e21dda022cbdd09522f1a01ad103262d007600481e714fe3cfc06f800f093600cc0c4900700b211cc4bc902104ee012413882651fb63dcc3ba800303c61934037814d06be007490d87a11ff63f0c0d99460803b125c0bd814b203e3fec75884f100c9003e0f581e7001e00d4132800300ae070400e8b7d00d609c413b803303120d2424d800914fe3cfc06f808f08e63f6c7b9877505a6148c21987610baa081c63082ff1bb206d450b8045203d023e06f805703820d247eb8f6f05a6148c3b085d51ba6285c801847105fe06cc0da81b11fea4024755836b035100d64bc8a7f200d007600781e7002602c406194ed014d003e01981e70936002400b889f03e6540c1ff800f12f2007402691b1200d00760f3849b0066227c00481f3002e540c1ff800f12f211b498a9006801f012488d89d48013079c0508009019200748e38099001e25e48038aff14fd003e01980a1001e0624004801d03ce032404c80a52a0647944a491c70382030c0dc920309161214055808f016e0cb40d0917d0b5207a401a40b78066003c00e81c1031200244a480a50372480c24584850156023c23591e502ae06aa047c1d501aa1a4c34b8623011d02ae0c48009037212149018949002602ac06a8c7a8157002406480a1003a02640528013037211ac4a491c7035605dc0f48c6d1d4e13ea052c00f00660ffa04cc1c104ca315405b401d8012))) (q (ReplayFast.packedGroup 6 0x12ec59c81b9175a0c14020812d05c2037c17281b503623aca005c011002a003c01f8d351a72060412c826b1a3a009400a800305a634e469a848300120d240af8ced01ba06d41728a7f0015004600a8009001e00440178033834600fa017c01503820024007816304ba00b67f6888106ee01448c94029834e33f2008c0150012003c0a68349002234e47ef90271eee058c75b8e530ce61cdc893852300060994814401180360024007801503820d240088d3504f6347424182d7004a057c1b6836f19da178469580dd036a0874173879307950096004800f022e053466181bf00aa0b5c2418015069229fc1ff8d2d09e204dc3998cc905fe324c2358b0c8023006c00a81c10012003c08b806b00520044017802d00f6003c036800900d6058c00a81c1031200c40128033007206e425a84671606195409892831ade313201cc49b006200540e092d100be0dec24c84491add00ce00a8fed142e188a018c015038233c41be83a106ed00be0148021858e004603d800f0012059c035816322ce0044007800902ce01ac0098c7b16620082008c015038200bc0fb899f0cea0cb45988010805f00540e08fed11020ddc02894888053003c00d8029059a01fc004806b02c600540e0811707fe00bc4cf82a716fa2172017c0150382002408b802d865a4902014c00f0012059c0d68013058a373a00dc0150382002400781170026060401f936104fa058c0358167049216ec1bd88b119a2356c08883d500362cc422b4027802a00fc0dc8039029a009c2138d3518ae530c6494027a012374c2bf94c28033076c009864f011d003e0c480270372003c2d580150382004c062802f010e00c403e8019005200b404094ed2872020a013c00f0b56005400984b5159a021a007c009004e06240078533006612a431581b880833cec7a084f11cf900ce00780090a66009c0c483f70125003e0048533004e00cc0138189001e06044074033802a06040e0800901224b0c1968e18804f009c43880150026021a013c0150026009c49a8086804f009c00a81c1002603140178031010e0064014802d0172030406194ed120a50e4a0981df009500c60048533002a004c0e9807d010d00be00a801300e6021a013c015002624c40434015831200240d180150012009c0eb941b002e462c0384027809200bc0138031082a0104141803300e9010600a800900ae0102018c01500b200c401382ec80b300540048041005e049402bc11723ca052a017c015029600540048041005e059408b810902161a642cb91e4805f005401383bd0092052c0178251082a0bb2024c015029606040048041022e4792020c1490029009e00a8009004e011400a800902c6506c00b8c5522360694020404583460022020c0150012058c0384033844200ca018c4210062052a019cd3b030212e2012c0250845009e0b18148804b02fc1ad4015804e009427580150312002401981250496095c02084b50c56019c566806f0a65010600a802509d600cc02090b5004e0494a7a92e504422722020c015030200cc013802509d62d1c0924033802a009c1138025030206240048033029a01041348257215201dc024841503720164001805708ea011203bc4eb14fd01861a080da809300cc020806d0012005401382272152095c134814d044200940c08003009206e402b847500b2011602284131ffe3aac5fc834f060101160c4804480b3009c0208257002a06240c0817b2436016202bc015004e010412b802509d606040c48057006a016659c804480af00540c09024809306240098db5183e4b943784041802a060402082ed002a009c110818103120122019c015004e08840c08189006601041768049882a0252020c015004e088401284eb030206241de842314aa0a0a019c02509d600242998027002a06040c4895f07ee00cc02b4027802a060469d887d055a01040138dcc808300540c085bb0d1a34ec43e82ad00921a4c01284eb14fe0624961843326c2002408b806d24ea2b3408881770082126c20a8191197601dc12880e51d4e1c8c4838b408083002408b8015030216ec2c48d3b004a062400981b900822f3c2548c2716122d2c5838c7e8083002400a8d3b030221f415685bb00921a340c49361022e49d4566811102ee3614349802509d61a9c02080a3026609f486987c721061e0c03080ff1c3e04540ea855b01f61b82020c01503024b0c4e44025802a063c0128d3b0081009600a8181031e00240eb81890442016401281b9082a425c04ac07509e5009602c818f0012075c0c48045012a00942548bce812b00541108189002647e202cc015044e06040c7817d002e080c0c480130b2e016403c4085930612a44c54079802e062406c406f83c20c540b5405987e62b340564041802a060400b82030012075c6e682ad004f094405e808a804b00540c081890c6e40a4407864d03da1664059834714ed0056004802703ae063c0128189002a0104004802703ae061402c806f008a439a037c563186101665e388351789005600a8132804f009c0c480250082261c4c18985131612a43ce4027802a0104009813300b22f1c5e280270a69016600a8133004a02140c4804100f2047c02c806f17ba14d45ea406f8312004c25481530372237c03784b4811f0a44708407980262acc5588079156e054c0ba808d8952) (q (ReplayFast.packedGroup 6 0xc00c40078006004c41d40058006004c41d80030642002c0018985000a001c431898f03420eec4c440058026000c003800b032625844c2897b13060014099885f09c61fbc40c8362801b218c25291cb001a2622005c0031315001e00189410226000e0098005000600440034003956e001400b8aaf002a000c007802b029a001c00e84a91576002c01b82e9034d005e00280150006003c0a68007003a00ac0e181af15762abc2af8ab709523faa00ac017000e0014557834902662adc55d801509521aa40c78633006e519400f8ab4802f000c545401589f2053c995400f800a04ca003c00f1ce10016007818900120014045800729da10e2002c0170006003c004912f000a008400a8ccb0036003c00b802301e203dc0c34023802e003c43981868037005c001800f225e062485a801b100a19a40008017013e03dc832401b800a003c66540158042000c00b800f001244bc002800107e200549188767114a260a00ac3f903122b34007801b0002005453e87ca8043006c00b800f000200540c484b500ce2b3453e8eac8037005c001800f001244bc002800103120f7424d84b5197611943b3809f047a03dc0bb89831d4e04a2002c0010312003c00b800500120ba40544019800625c2000c1d1000100560e58000800b033c002800f82320002002c001008605940ed91d5238e48bc0028189001e3a24274805b012e02743e5809b048e5232007c00522ea003c01183fe801f008c0ed809d255e0f841ba823a801705dc2a280f88013010c000400580020624002804305d100160099061000a12a46364005831247e2001c199000300540008003000a000c0008015049a033ca7f86ab00120ddc7de83d480130054000824d0016033c001828129fe0624004800f232648f41b594eb1e16167c15e9451020e14344cc8a550375003e00a81c100120ddc1bc803d11123172005c0150012213c2818880800b033c01f40038002002400181b702c6005412680cf134a458c7de8af0800700040c4800f0006426c1d980ef096a0bd425d80c30916001400c801b00420094005875a804b00240098e111e8a2594518863103ae058c0208c3a804300040c4800f0006126c07784bb0186006c031801302f233ca00dc0150012004c00b8117010d006600180010312019407784bb0186003c00a800900322e8408b81f88033062407784bb0916030c00484dd001614ca001c1890006004c6f540038372004c001400f802a0704004859702ba34ec06b8257024a075c44e807929da302a005c01503820934067806b16fa419a001c4a91a2d000600480130016005c0eb81890002000c88d804712be09a4077864d037206b403284a9074602ea001c00f0005000600780010007011469b40018012002c0eb801b1b9a002400581d7002e006c001911b04ee06040009201035a008400c4001802a0d2471d8001032a3882010c00b0312019400481d7002e004c4b283a3189e023200dc25d0012002c0eb911b00260b346018dce8023047c099400f831200540e0800f0012002c008927324ee0cb40eb850d00c60ba411240118012002c0dc800f0a1a075c84e91c725120624042400f80c6003c01d8eb9031212d423586c0801f002c00d8427037200440108155001e002400a80c708d611949448509028206b40578e491c9e52447054021801e00240d18f428023002c004801b084e06e400781d7002e004c0c484b5082a116460f802500d21c1438780111e8a11ac6d68e110112064c62740118016002400d84270372003c0eb8189096a009403487050e1e1c0c3978021004e142422c801312c2014c00883b9011100460058009096a1194057846b0f2e105460f845903ae376c6ea80111bbe06d408e83db114e490a013c4591cfa11ac6ff8c9f1b2500962358734804313ac00a8349026a286c708401b8012068c805400f8012075c8ba400b802a0024007800b00c600ca008c46f025a12ec0748dde80170054004800f0066002c0078009002a070408b816300d60044882832d06fa097412b801b24810046004800f0016058c03580150382062401a8011091e21d48528073022e0dec8b18295065a35bc12e826526c20ffc32a846d00620082008c87500e6440c065400b802a0624004800f022e002c21993950c0e004401f8d35030200940af8cad004e00a432e87a12142092413d9503007a013c10c40299a6a33b40da8d2d08fe002408b814d0026122c24881b918ae34bc06f83ff155e2e641ed8459024210dc15081ce804f00240af9395022e00540e0921b02fe122c1ff924108b20134013402580124e5400a8d2d08fe00fc0c081890866181c08b814d0692330c0df84f1026e2eb43988733081a1eb401289731a5e0b4421b4025802a00fc0c48d2b22c6092412f8c1f0cba34740dc8491016a34ba008c01503820624007800902c600441328fed11020ddc02889b324350046007800902c6004400a81c1031210cc08b801325860094124825d183e19740dc849100520cb4207864500c100a6004800f002a07040c4816300220094124865d0922059c009920902620dec0ea833102ae00a2012c015038200b413e4011802a07040c48433052a095c90d89731fda2204a8589b2801700540e081890012003c1a480110016058c138829504ae059c0368fed1102000c02889b30846) (ReplayFast.packedGroup 1 0x189000200240028003002625844c7898b000e0c8400586a919fe07b41dc85890d2a26244a0805d0c12260c006897a8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40168 : (runProg 6 (evenMask 217) (s40168,get4 s40168 0) p40168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h112 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s40168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4983 u32 32) u96 96),Z859,Z859⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5731 u127 127),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R u84 Z2707 84),(R Z7046 u74 74),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4102,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5293 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1996 7),(R Z5868 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7197,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4587 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5411 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2217,(R Z6802 u44 44),Z2217,Z2217⟩,⟨Z3341,(R Z7381 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z631,(R (R Z4830 u32 32) u96 96),Z631,Z631⟩,⟨Z1393,(R (R Z5598 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6895 u74 74),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R Z7550 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3831,(R (R (R Z7764 u28 28) u44 44) u52 52),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),Z5019,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1815 u100 100),Z5775,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,(R (R Z7085 u28 28) u74 74),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4298,Z295,Z295⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨(R u36 Z2041 36),(R Z6731 u74 74),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3021 57),Z7239,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,(R Z4661 u112 112),Z459,Z459⟩,⟨(R u57 Z1250 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6832,Z2238,Z2238⟩,⟨Z3388,Z7418,Z3388,Z3388⟩⟩,⟨⟨(R u30 Z669 30),Z4865,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1484,(R (R Z5614 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7612,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7793 u44 44),(R u1 Z41 1)⟩,⟨Z943,Z5205,Z943,Z943⟩,⟨Z1900,(R Z5813 u127 127),Z1900,Z1900⟩,⟨Z2848,(R (R Z7124 u44 44) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4432 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R Z5366 u112 112),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6751,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7273,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4738 u32 32) u96 96),Z535,Z535⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5489 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2313,Z6853,Z2313,Z2313⟩,⟨Z3445,(R Z7450 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z4897 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,(R (R Z5630 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2632,(R Z6969 u52 52),Z2632,Z2632⟩,⟨Z3689,(R Z7647 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3998 u32 32) u96 96),(R (R Z7844 u44 44) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5237 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5837 u127 127),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2878,(R Z7155 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4453 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5387,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6777 u52 52),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7300,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4786 u32 32) u96 96),Z580,Z580⟩,⟨Z1373,(R (R Z5519 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2406,(R Z6876 u52 52),Z2406,Z2406⟩,⟨Z3501,(R Z7485 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z811,Z4946,Z811,Z811⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2656,Z7002,Z2656,Z2656⟩,⟨Z3738,Z7698,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R Z7751 u28 28),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R Z4987 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,Z5748,Z1765,Z1765⟩,⟨Z2731,(R (R Z7051 u52 52) u74 74),Z2731,Z2731⟩⟩,⟨⟨Z269,Z4210,Z269,Z269⟩,⟨Z1032,Z5313,Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z6713 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4607,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),(R Z5416 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2222,Z6809,Z2222,Z2222⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4834 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u84 Z1428 84),(R (R Z5602 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,(R (R Z6899 u52 52) u74 74),Z2507,Z2507⟩,⟨Z3598,(R Z7578 u28 28),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R (R Z7768 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z907,(R Z5035 u127 127),Z907,Z907⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R Z5789 u112 112),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7100 u74 74),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4319 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1075,(R (R Z5342 u32 32) u96 96),Z1075,Z1075⟩,⟨(R u36 Z2047 36),(R Z6735 u74 74),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3031 57),(R Z7248 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,(R Z4666 u112 112),Z496,Z496⟩,⟨(R u121 Z1270 121),(R Z5463 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,Z6838,Z2271,Z2271⟩,⟨Z3415,(R Z7432 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4869 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2556,Z6933,Z2556,Z2556⟩,⟨Z3658,(R Z7616 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3883,(R Z7823 u44 44),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z948 84),(R (R Z5209 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z5819 u112 112),Z1909,Z1909⟩,⟨Z2854,(R (R Z7131 u28 28) u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4439 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5374,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z6759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3102 128),Z7278,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R Z544 u79 79),Z4745,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,(R Z5505 u127 127),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,Z7456,Z3469,Z3469⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨(R Z1577 u32 32),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2637 u52 52),(R Z6978 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3708,(R Z7651 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4014,(R (R Z7849 u44 44) u52 52),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5241 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1957 98),(R Z5843 u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7163 u44 44) u74 74),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4460 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5391,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6781,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨Z3317,Z7325,Z3317,Z3317⟩⟩,⟨⟨Z591,Z4795,Z591,Z591⟩,⟨Z1378,(R Z5552 u112 112),Z1378,Z1378⟩,⟨Z2411,(R Z6881 u52 52),Z2411,Z2411⟩,⟨Z3517,(R Z7508 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z7019,Z2660,Z2660⟩,⟨Z3756,Z7715,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R (R Z7755 u28 28) u44 44),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z5005 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1771 36),Z5753,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7072 u28 28) u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4263 u32 32) u96 96),Z287,Z287⟩,⟨Z1050,(R Z5320 u112 112),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7211 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4622 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1221 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2226,(R Z6814 u44 44),Z2226,Z2226⟩,⟨Z3375,Z7402,Z3375,Z3375⟩⟩,⟨⟨(R Z651 u79 79),(R Z4852 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u84 Z1435 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),Z6906,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R Z7591 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7780 u52 52),(R u65 Z32 65)⟩,⟨Z915,(R Z5046 u127 127),Z915,Z915⟩,⟨Z1879,Z5794,Z1879,Z1879⟩,⟨Z2827,(R Z7106 u74 74),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),(R Z4342 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5346 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2059,(R Z6742 u74 74),Z2059,Z2059⟩,⟨(R u121 Z3046 121),(R (R Z7253 u28 28) u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,Z4676,Z514,Z514⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6843 u28 28),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3424,Z7439,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4876 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5622 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6939,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3666,Z7624,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3923 u32 32) u96 96),(R Z7832 u52 52),Z88⟩,⟨Z969,Z5219,Z969,Z969⟩,⟨Z1920,Z5825,Z1920,Z1920⟩,⟨Z2863,(R (R (R Z7135 u28 28) u52 52) u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5378,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6763,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z3114 128),(R Z7287 u44 44),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z548,Z4749,Z548,Z548⟩,⟨Z1361,(R (R Z5511 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2339,Z6868,Z2339,Z2339⟩,⟨Z3475,Z7471,Z3475,Z3475⟩⟩,⟨⟨(R Z783 u32 32),Z4933,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2644,(R Z6992 u28 28),Z2644,Z2644⟩,⟨Z3715,(R Z7671 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,⟨(R u84 Z1012 84),(R (R Z5245 u32 32) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1981 7),(R Z5848 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2912 128),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4518,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5396 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6786,Z2207,Z2207⟩,⟨Z3325,(R (R Z7358 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z596 u74 74),(R (R Z4800 u32 32) u96 96),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1385,(R Z5558 u127 127),Z1385,Z1385⟩,⟨Z2426,(R Z6886 u74 74),Z2426,Z2426⟩,⟨Z3545,(R Z7526 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4966 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1743 98),Z5717,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2664,Z7026,Z2664,Z2664⟩,⟨Z3760,(R Z7725 u52 52),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z7760 u28 28),(R u65 Z20 65)⟩,⟨Z897,Z5015,Z897,Z897⟩,⟨Z1805,(R Z5760 u127 127),Z1805,Z1805⟩,⟨(R Z2745 u61 61),(R (R Z7078 u44 44) u74 74),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z291,Z4282,Z291,Z291⟩,⟨Z1056,Z5330,Z1056,Z1056⟩,⟨Z2024,Z6726,Z2024,Z2024⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7223 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z453,(R Z4647 u127 127),Z453,Z453⟩,⟨Z1235,(R (R Z5437 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2234,Z6822,Z2234,Z2234⟩,⟨Z3382,(R Z7409 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u30 Z655 30),Z4860,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1447,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R Z6913 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3627,(R (R Z7595 u28 28) u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7789 u52 52),(R u1 Z36 1)⟩,⟨Z935,Z5199,Z935,Z935⟩,⟨Z1895,(R Z5800 u112 112),Z1895,Z1895⟩,⟨Z2836,(R (R Z7116 u52 52) u74 74),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4371 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5350 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2079 u100 100),(R (R Z6746 u52 52) u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R Z4719 u127 127),Z519,Z519⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6847 u28 28),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3430,(R Z7444 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R Z4886 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5626 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u98 Z2602 98),Z6954,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3672,(R Z7629 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R Z7837 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1000 84),Z5231,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨Z2874,(R (R Z7141 u44 44) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4448 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5382,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3121 u122 122),(R Z7292 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4774,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1368,(R (R Z5515 u32 32) u96 96),Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6872 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3493,Z7480,Z3493,Z3493⟩⟩,⟨⟨(R (R Z806 u79 79) u112 112),Z4937,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2649,(R (R Z6997 u28 28) u44 44),Z2649,Z2649⟩,⟨Z3722,(R Z7692 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5276 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1990 7),(R (R Z5852 u112 112) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u128 Z2922 128),Z7181,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z387,(R Z4527 u112 112),Z387,Z387⟩,⟨Z1177,(R (R Z5402 u112 112) u127 127),Z1177,Z1177⟩,⟨(R Z2212 u44 44),Z6790,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4824,Z615,Z615⟩,⟨Z1389,(R Z5565 u127 127),Z1389,Z1389⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6890 u74 74),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3550,Z7532,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1756 98),Z5723,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u84 Z2696 84),(R Z7031 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3776,(R Z7736 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7748 u28 28),(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z4984 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5736 u112 112),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R u84 Z2710 84),(R Z7048 u74 74),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z247,(R (R Z4202 u32 32) u96 96),Z247,Z247⟩,⟨(R u84 Z1021 84),(R Z5296 u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1997 7),Z5869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7198 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4594 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5412,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2219,Z6806,Z2219,Z2219⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R (R Z4831 u32 32) u96 96) u112 112),Z632,Z632⟩,⟨(R u84 Z1422 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6896 u74 74),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3575,(R Z7559 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R (R Z7765 u28 28) u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R Z5020 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1816 u100 100),(R Z5778 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7088 u74 74),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4300,Z296,Z296⟩,⟨Z1072,Z5338,Z1072,Z1072⟩,⟨(R u36 Z2042 36),(R Z6732 u74 74),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3022 57),Z7241,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z461,(R Z4662 u112 112),Z461,Z461⟩,⟨Z1256,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1256,Z1256⟩,⟨Z2239,Z6834,Z2239,Z2239⟩,⟨Z3390,(R Z7419 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z680,Z4866,Z680,Z680⟩,⟨Z1485,(R (R Z5615 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7613,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7796 u52 52),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),Z5206,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,(R Z5815 u127 127),Z1902,Z1902⟩,⟨Z2850,(R (R Z7126 u52 52) u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4434 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7274 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),Z4742,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5492 u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6854 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,(R (R Z7451 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z758,Z4899,Z758,Z758⟩,⟨Z1571,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1571,Z1571⟩,⟨Z2633,(R Z6972 u28 28),Z2633,Z2633⟩,⟨Z3692,(R (R Z7648 u28 28) u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4000 u32 32) u96 96),(R Z7845 u44 44),Z141⟩,⟨(R u84 Z1005 84),(R (R Z5238 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5838 u112 112),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2888,(R (R Z7156 u52 52) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4455 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5388,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6778,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7305 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4791,Z581,Z581⟩,⟨Z1374,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1374,Z1374⟩,⟨Z2407,(R Z6878 u44 44),Z2407,Z2407⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),Z4947,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5647 u32 32) u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2657,Z7003,Z2657,Z2657⟩,⟨Z3739,(R Z7703 u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R (R Z7752 u28 28) u52 52),(R u1 Z13 1)⟩,⟨(R Z886 u20 20),(R (R Z4988 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1767 36),(R Z5749 u127 127),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2732,(R (R Z7058 u28 28) u74 74),Z2732,Z2732⟩⟩,⟨⟨Z270,(R Z4226 u112 112),Z270,Z270⟩,⟨Z1044,(R (R Z5314 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7205 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5417 u127 127),Z1212,Z1212⟩,⟨Z2223,Z6811,Z2223,Z2223⟩,⟨Z3357,Z7399,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4835 u32 32) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1429 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),(R Z6900 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3602,Z7581,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7776,(R u65 Z29 65)⟩,⟨Z908,(R Z5039 u112 112),Z908,Z908⟩,⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z5790,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52)⟩,⟨(R Z2771 u125 125),(R Z7102 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4320 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R (R Z5343 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u36 Z2048 36),(R Z6737 u74 74),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,(R (R Z4670 u112 112) u127 127),Z499,Z499⟩,⟨(R u121 Z1271 121),Z5473,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2272,(R Z6839 u28 28),Z2272,Z2272⟩,⟨Z3417,(R Z7434 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4873,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5619 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,Z6935,Z2560,Z2560⟩,⟨Z3661,Z7618,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7827 u44 44),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5214,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,(R Z5820 u112 112),Z1911,Z1911⟩,⟨Z2855,(R (R Z7132 u28 28) u74 74),Z2855,Z2855⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4440 u32 32) u96 96),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5375 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z6760 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z3103 128),(R Z7283 u44 44),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z545 u79 79),Z4746,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1352,(R Z5507 u127 127),Z1352,Z1352⟩,⟨Z2332,(R Z6865 u44 44),Z2332,Z2332⟩,⟨Z3470,(R Z7457 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z776,(R (R Z4924 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1578 u32 32),(R (R (R Z5635 u32 32) u96 96) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2640,(R Z6982 u28 28),Z2640,Z2640⟩,⟨Z3710,Z7667,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4018,(R Z7850 u44 44),(R u84 Z181 84)⟩,⟨(R u84 Z1009 84),(R (R Z5242 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u98 Z1963 98),(R Z5844 u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u128 Z2909 128),(R Z7164 u74 74),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4462 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5393,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6782,Z2189,Z2189⟩,⟨Z3319,Z7340,Z3319,Z3319⟩⟩,⟨⟨(R Z593 u74 74),Z4796,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1379,Z5553,Z1379,Z1379⟩,⟨Z2413,Z6882,Z2413,Z2413⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R Z4951 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,(R Z7020 u52 52),Z2661,Z2661⟩,⟨Z3757,(R Z7716 u52 52),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7756 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5009,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1773 36),(R Z5754 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7073 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4264 u32 32) u96 96),Z288,Z288⟩,⟨Z1051,Z5323,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z6721 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z443,(R Z4623 u112 112),Z443,Z443⟩,⟨Z1224,(R (R Z5434 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2230,Z6815,Z2230,Z2230⟩,⟨Z3376,Z7404,Z3376,Z3376⟩⟩,⟨⟨Z652,Z4853,Z652,Z652⟩,⟨Z1436,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1436,Z1436⟩,⟨(R u57 Z2524 57),(R Z6907 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3611,(R Z7592 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7781,(R u65 Z33 65)⟩,⟨Z917,Z5193,Z917,Z917⟩,⟨Z1883,(R Z5795 u127 127),Z1883,Z1883⟩,⟨Z2828,(R Z7107 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4350,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1081 30),(R (R Z5347 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2072,(R Z6743 u74 74),Z2072,Z2072⟩,⟨(R u121 Z3047 121),(R Z7254 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z515,(R Z4691 u127 127),Z515,Z515⟩,⟨(R u121 Z1279 121),Z5477,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z6844 u28 28) u44 44),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3425,(R Z7440 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z4881,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5623 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6940,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3668,(R Z7625 u52 52),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R Z7833 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5221 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1921,(R Z5827 u127 127),Z1921,Z1921⟩,⟨Z2864,(R (R Z7136 u28 28) u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5379,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3115 128),(R (R Z7288 u44 44) u52 52),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z551,(R Z4750 u127 127),Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z5512 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6869,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3488,(R Z7472 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R Z784 u32 32),Z4934,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5639 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2645,(R Z6994 u28 28),Z2645,Z2645⟩,⟨Z3716,(R Z7685 u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4030,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R (R Z5849 u112 112) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2913 128),(R (R Z7170 u52 52) u74 74),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4523,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5399 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2208,Z6787,Z2208,Z2208⟩,⟨Z3326,(R (R Z7360 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z597,Z4803,Z597,Z597⟩,⟨Z1386,(R Z5559 u112 112),Z1386,Z1386⟩,⟨Z2438,(R Z6887 u74 74),Z2438,Z2438⟩,⟨Z3546,(R (R Z7527 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z4970,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1744 98),(R Z5718 u112 112),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2665,(R Z7027 u44 44),Z2665,Z2665⟩,⟨Z3762,(R Z7729 u44 44),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R (R Z7761 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z899,Z5016,Z899,Z899⟩,⟨Z1808,(R Z5761 u112 112),Z1808,Z1808⟩,⟨Z2757,(R (R Z7080 u52 52) u74 74),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4284,Z292,Z292⟩,⟨Z1058,Z5331,Z1058,Z1058⟩,⟨Z2030,(R Z6727 u44 44),Z2030,Z2030⟩,⟨Z3018,(R Z7225 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z454,(R Z4649 u112 112),Z454,Z454⟩,⟨(R u57 Z1239 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z6826,Z2235,Z2235⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨Z657,Z4862,Z657,Z657⟩,⟨(R u30 Z1449 30),(R (R Z5611 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2541 121),(R Z6915 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7596 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7790,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z5200,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5803,Z1897,Z1897⟩,⟨Z2838,(R (R Z7118 u28 28) u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4427 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1090 30),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6747 u74 74),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u121 Z3060 121),Z7260,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z522,(R Z4727 u127 127),Z522,Z522⟩,⟨(R u30 Z1293 30),Z5485,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6849,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3437,(R Z7446 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4888 u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5627 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6955 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3674,(R Z7630 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R (R Z7838 u44 44) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5232,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,(R Z5834 u127 127),Z1928,Z1928⟩,⟨(R Z2875 u127 127),(R Z7152 u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4450 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5383 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z6774,Z2131,Z2131⟩,⟨Z3231,Z7293,Z3231,Z3231⟩⟩,⟨⟨Z577,Z4778,Z577,Z577⟩,⟨Z1369,(R (R Z5516 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2401,Z6873,Z2401,Z2401⟩,⟨Z3495,(R Z7481 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R (R Z4939 u32 32) u96 96),(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1672 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6998 u28 28),Z2651,Z2651⟩,⟨Z3733,(R (R Z7693 u28 28) u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4069 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),Z5277,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z5864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2923,Z7185,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z389 1),Z4539,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5407 u127 127),Z1182,Z1182⟩,⟨(R Z2213 u44 44),(R Z6791 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩,⟨⟨Z620,(R (R Z4827 u32 32) u96 96),Z620,Z620⟩,⟨Z1390,(R Z5567 u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z6891 u28 28) u74 74),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3560,Z7547,Z3560,Z3560⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4980 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1757 98),(R Z5724 u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u84 Z2699 84),(R (R Z7032 u44 44) u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3778,(R (R Z7737 u28 28) u44 44),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R Z7749 u28 28),(R u1 Z6 1)⟩,⟨Z873,(R (R Z4985 u32 32) u96 96),Z873,Z873⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5737 u112 112) u127 127),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨(R Z2713 u100 100),(R (R Z7049 u44 44) u74 74),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z267,(R (R Z4203 u32 32) u96 96),Z267,Z267⟩,⟨(R u84 Z1022 84),Z5308,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2007 71),(R Z5871 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7200 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4600,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1206 u32 32),Z5413,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2220,Z6807,Z2220,Z2220⟩,⟨Z3352,Z7389,Z3352,Z3352⟩⟩,⟨⟨Z635,(R (R Z4832 u32 32) u96 96),Z635,Z635⟩,⟨Z1423,(R (R Z5600 u32 32) u96 96),Z1423,Z1423⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6897 u44 44) u74 74),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3579,(R (R Z7562 u44 44) u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R (R Z7766 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R Z5022 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7090 u74 74),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4304,Z298,Z298⟩,⟨Z1073,(R Z5339 u127 127),Z1073,Z1073⟩,⟨Z2044,(R Z6733 u74 74),Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z7243,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z462,(R Z4663 u112 112),Z462,Z462⟩,⟨(R u121 Z1265 121),Z5455,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2240,(R Z6835 u44 44),Z2240,Z2240⟩,⟨Z3412,(R Z7421 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4867 u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1487,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2550 121),Z6926,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3653,(R Z7614 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7821 u52 52),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R Z5207 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,(R Z5816 u127 127),Z1903,Z1903⟩,⟨Z2851,(R (R Z7128 u28 28) u74 74),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4435 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5371,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7275,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4743,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5498 u127 127),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6855,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,(R Z7452 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z765,(R Z4903 u127 127),Z765,Z765⟩,⟨Z1572,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1572,Z1572⟩,⟨(R Z2634 u52 52),Z6975,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,(R Z7649 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4006,(R Z7846 u52 52),(R u36 Z156 36)⟩,⟨(R u84 Z1006 84),(R (R Z5239 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u98 Z1951 98),(R Z5841 u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7158 u74 74),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4458 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5389 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z6779,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7313,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z582,Z4793,Z582,Z582⟩,⟨Z1375,Z5533,Z1375,Z1375⟩,⟨Z2408,(R (R Z6879 u44 44) u52 52),Z2408,Z2408⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),Z4948,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5648 u32 32) u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2658,Z7017,Z2658,Z2658⟩,⟨Z3750,Z7713,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z7753 u28 28),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4989 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1768 36),Z5750,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2735,(R Z7059 u74 74),Z2735,Z2735⟩⟩,⟨⟨Z272,(R (R Z4261 u32 32) u96 96),Z272,Z272⟩,⟨Z1046,Z5317,Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7208,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4618 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5418 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2224,Z6812,Z2224,Z2224⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4836 u32 32) u96 96),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1430,(R (R Z5604 u32 32) u96 96),Z1430,Z1430⟩,⟨(R u57 Z2512 57),Z6903,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,(R Z7588 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7777,(R u65 Z30 65)⟩,⟨Z909,(R Z5040 u112 112),Z909,Z909⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z5792,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,⟨Z2825,(R (R Z7103 u44 44) u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),Z4330,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R (R Z5344 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u36 Z2049 36),(R (R Z6738 u28 28) u74 74),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3033 57),(R Z7251 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R (R Z4671 u112 112) u127 127),Z500,Z500⟩,⟨(R u121 Z1274 121),(R Z5474 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R Z6841 u28 28),Z2278,Z2278⟩,⟨Z3418,Z7435,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4874,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5620 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z6936 u28 28),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3663,(R Z7621 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3885,(R (R Z7828 u44 44) u52 52),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z952 84),(R Z5215 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,(R Z5821 u112 112),Z1914,Z1914⟩,⟨Z2857,(R (R (R Z7133 u28 28) u44 44) u74 74),Z2857,Z2857⟩⟩,⟨⟨Z334,(R (R (R Z4441 u32 32) u96 96) u112 112),Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),Z5376,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z3104 128),Z7284,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z546,Z4747,Z546,Z546⟩,⟨Z1355,(R Z5508 u127 127),Z1355,Z1355⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,⟨Z3471,(R Z7459 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z779 u32 32),Z4927,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1579,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1579,Z1579⟩,⟨Z2642,Z6985,Z2642,Z2642⟩,⟨Z3712,Z7668,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4022 u112 112),(R (R Z7851 u44 44) u52 52),(R u84 Z184 84)⟩,⟨(R u84 Z1010 84),(R (R Z5243 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5846 u112 112) u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2910,(R (R Z7165 u52 52) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4463 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5394,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2202,(R Z6783 u28 28),Z2202,Z2202⟩,⟨Z3321,Z7346,Z3321,Z3321⟩⟩,⟨⟨(R Z594 u74 74),Z4797,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1381,Z5555,Z1381,Z1381⟩,⟨Z2423,(R Z6884 u74 74),Z2423,Z2423⟩,⟨Z3521,Z7517,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4953 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z7022,Z2662,Z2662⟩,⟨Z3758,Z7718,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R (R Z7757 u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5010,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z5757,Z1791,Z1791⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7075 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4270,Z289,Z289⟩,⟨Z1053,(R Z5326 u127 127),Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6724,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7220,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z444,Z4635,Z444,Z444⟩,⟨(R u84 Z1227 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2232,(R Z6816 u52 52),Z2232,Z2232⟩,⟨Z3378,Z7406,Z3378,Z3378⟩⟩,⟨⟨Z653,Z4856,Z653,Z653⟩,⟨(R u84 Z1440 84),(R (R Z5608 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2525 57),Z6910,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,(R (R Z7593 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R Z7787 u44 44),(R u65 Z34 65)⟩,⟨Z928,(R (R Z5195 u32 32) u96 96),Z928,Z928⟩,⟨Z1893,(R Z5798 u112 112),Z1893,Z1893⟩,⟨Z2829,(R Z7111 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4369 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5348 u32 32) u96 96),Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u112 112),(R (R Z6744 u44 44) u74 74),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u121 Z3048 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z517,(R Z4692 u127 127),Z517,Z517⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2291 u112 112),(R Z6845 u28 28),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3427,(R Z7442 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4882 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u98 Z2589 98),Z6941,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3670,(R Z7627 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,Z7834,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5222 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1922,Z5828,Z1922,Z1922⟩,⟨(R Z2872 u127 127),(R Z7138 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4445 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6766,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3116 128),(R Z7289 u44 44),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z557,Z4768,Z557,Z557⟩,⟨(R Z1364 u28 28),(R (R Z5513 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6870 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩,⟨⟨Z795,Z4935,Z795,Z795⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5640 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2646,(R Z6995 u28 28),Z2646,Z2646⟩,⟨Z3718,Z7686,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4038,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1014 84),Z5260,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1986 7),(R Z5850 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,(R (R Z7172 u52 52) u74 74),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z370 71),(R Z4525 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5400 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z6788,Z2209,Z2209⟩,⟨Z3327,(R Z7361 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z598 u74 74),Z4810,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1387,Z5562,Z1387,Z1387⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6888 u74 74),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3547,(R (R Z7529 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),Z4973,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1746 98),Z5719,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2693,Z7028,Z2693,Z2693⟩,⟨Z3763,(R Z7734 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7762 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z5017,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),(R Z5767 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2758,(R Z7083 u74 74),Z2758,Z2758⟩⟩,⟨⟨Z293,(R Z4286 u112 112),Z293,Z293⟩,⟨Z1064,Z5334,Z1064,Z1064⟩,⟨(R u36 Z2035 36),Z6728,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3019 57),Z7227,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z455,(R Z4654 u112 112),Z455,Z455⟩,⟨(R u57 Z1244 57),(R (R Z5439 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,(R Z6829 u28 28),Z2236,Z2236⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z663,Z4863,Z663,Z663⟩,⟨Z1461,(R (R Z5612 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7598,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7791 u44 44),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5201 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R Z5806 u127 127),Z1898,Z1898⟩,⟨Z2842,(R Z7121 u74 74),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4429 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5363,Z1103,Z1103⟩,⟨(R (R Z2082 u100 100) u112 112),Z6748,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R Z3069 u127 127),(R Z7261 u44 44),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z523,Z4734,Z523,Z523⟩,⟨(R u30 Z1305 30),Z5486,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2295,Z6851,Z2295,Z2295⟩,⟨Z3441,(R Z7448 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4892,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5628 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2613,(R Z6961 u28 28),Z2613,Z2613⟩,⟨Z3675,Z7636,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R Z7840 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5234 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5835,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R Z2876 u127 127),(R Z7153 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4451 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5384,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z6775 u44 44),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7297 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4782,Z578,Z578⟩,⟨Z1370,(R (R Z5517 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2402,(R Z6874 u44 44),Z2402,Z2402⟩,⟨Z3498,(R Z7483 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z4943,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R Z1680 u34 34),(R (R Z5644 u32 32) u96 96),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2652,(R (R Z6999 u28 28) u52 52),Z2652,Z2652⟩,⟨Z3735,(R (R Z7695 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4070 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5285 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1993 7),Z5866,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2924 128),(R Z7192 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4551 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1198,Z5409,Z1198,Z1198⟩,⟨(R Z2214 u44 44),Z6792,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,(R Z7379 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4828 u32 32) u96 96),Z621,Z621⟩,⟨Z1391,(R Z5568 u112 112),Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6892 u74 74),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3564,(R Z7548 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4981 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1758 98),(R Z5725 u112 112),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u84 Z2701 84),(R Z7034 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3780,(R Z7738 u28 28),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R (R Z7750 u28 28) u44 44),(R u1 Z7 1)⟩,⟨Z882,(R (R Z4986 u32 32) u96 96),Z882,Z882⟩,⟨(R (R u98 Z1764 98) u100 100),Z5738,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2719,(R Z7050 u74 74),Z2719,Z2719⟩⟩,⟨⟨Z268,(R (R Z4204 u32 32) u96 96),Z268,Z268⟩,⟨Z1023,(R Z5312 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z5872 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z7203,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4602,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5414 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2221,(R Z6808 u28 28),Z2221,Z2221⟩,⟨Z3353,(R (R Z7393 u44 44) u52 52),Z3353,Z3353⟩⟩,⟨⟨Z644,(R (R Z4833 u32 32) u96 96),Z644,Z644⟩,⟨Z1424,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1424,Z1424⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6898 u74 74),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3591,(R Z7568 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7767 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R Z5029 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1825 36),(R Z5787 u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7097 u28 28) u74 74),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4317 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,(R (R Z5341 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2045,(R Z6734 u74 74),Z2045,Z2045⟩,⟨(R u57 Z3030 57),(R Z7244 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z465,(R Z4665 u112 112),Z465,Z465⟩,⟨(R u121 Z1268 121),Z5456,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,⟨Z3413,Z7427,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4868,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1490,(R (R Z5617 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u121 Z2551 121),Z6932,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,Z7615,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,Z7822,(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z5208,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1905,(R Z5817 u112 112),Z1905,Z1905⟩,⟨Z2852,(R (R Z7130 u28 28) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4436 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5373,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),Z6758,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7276 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R Z4744 u112 112),Z543,Z543⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5502 u127 127),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6863,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3449,Z7454,Z3449,Z3449⟩⟩,⟨⟨Z771,Z4921,Z771,Z771⟩,⟨(R Z1574 u32 32),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2635 u52 52),Z6976,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3707,(R (R Z7650 u28 28) u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4010,Z7847,(R u36 Z159 36)⟩,⟨(R u84 Z1007 84),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R (R Z5842 u112 112) u127 127),Z1954,Z1954⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7161 u52 52) u74 74),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4459 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5390 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u98 Z2164 98),Z6780,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7322 u28 28),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨Z590,Z4794,Z590,Z590⟩,⟨Z1377,Z5551,Z1377,Z1377⟩,⟨Z2409,(R Z6880 u44 44),Z2409,Z2409⟩,⟨Z3506,Z7505,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z821 1),Z4949,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z7018 u44 44),Z2659,Z2659⟩,⟨Z3754,(R Z7714 u44 44),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,(R Z7754 u28 28),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1770 36),(R Z5752 u127 127),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2738,(R Z7061 u74 74),Z2738,Z2738⟩⟩,⟨⟨Z286,(R (R Z4262 u32 32) u96 96),Z286,Z286⟩,⟨Z1049,Z5318,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6718,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7210,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4619 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2225,Z6813,Z2225,Z2225⟩,⟨Z3373,(R Z7401 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z650,(R (R (R Z4837 u32 32) u96 96) u127 127),Z650,Z650⟩,⟨(R u84 Z1434 84),(R (R Z5605 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2515 57),Z6905,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,(R Z7590 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7778 u44 44),(R u65 Z31 65)⟩,⟨Z910,(R (R Z5041 u112 112) u127 127),Z910,Z910⟩,⟨Z1871,Z5793,Z1871,Z1871⟩,⟨Z2826,(R (R Z7105 u52 52) u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z312 7),Z4334,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u30 Z1078 30),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2054,(R Z6741 u74 74),Z2054,Z2054⟩,⟨(R u57 Z3034 57),(R Z7252 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,Z4674,Z503,Z503⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2284,(R Z6842 u28 28),Z2284,Z2284⟩,⟨Z3422,Z7437,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5621 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6937,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,(R Z7623 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3895,(R Z7830 u52 52),(R u98 (R u65 Z71 65) 98)⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨Z1919,(R (R Z5822 u112 112) u127 127),Z1919,Z1919⟩,⟨Z2858,(R (R Z7134 u28 28) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5377,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6762 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,(R Z7285 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z547,Z4748,Z547,Z547⟩,⟨Z1358,(R (R Z5510 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2336,(R Z6867 u52 52),Z2336,Z2336⟩,⟨Z3472,(R Z7470 u44 44),Z3472,Z3472⟩⟩,⟨⟨Z780,Z4928,Z780,Z780⟩,⟨Z1590,(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127),Z1590,Z1590⟩,⟨Z2643,Z6989,Z2643,Z2643⟩,⟨Z3713,(R Z7669 u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4026,(R Z7852 u52 52),(R Z189 u100 100)⟩,⟨(R u84 Z1011 84),(R (R Z5244 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1977,(R Z5847 u112 112),Z1977,Z1977⟩,⟨Z2911,(R Z7166 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5395,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z6784,Z2204,Z2204⟩,⟨Z3323,(R Z7355 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z595 u74 74),(R Z4798 u127 127),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1384,Z5557,Z1384,Z1384⟩,⟨Z2425,(R Z6885 u74 74),Z2425,Z2425⟩,⟨Z3524,(R Z7524 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5711,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z7024,Z2663,Z2663⟩,⟨Z3759,(R Z7723 u44 44),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R (R Z7759 u28 28) u44 44),(R u65 Z19 65)⟩,⟨Z895,Z5013,Z895,Z895⟩,⟨Z1802,Z5759,Z1802,Z1802⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7077 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4272,Z290,Z290⟩,⟨Z1054,(R (R Z5327 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6725,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7222,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z452,Z4642,Z452,Z452⟩,⟨(R Z1232 u96 96),(R (R (R Z5436 u32 32) u96 96) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2233,Z6817,Z2233,Z2233⟩,⟨Z3380,(R Z7407 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z654,Z4857,Z654,Z654⟩,⟨(R Z1443 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2535 121),Z6912,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7594 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7788,Z35⟩,⟨Z932,Z5198,Z932,Z932⟩,⟨Z1894,(R Z5799 u112 112),Z1894,Z1894⟩,⟨Z2830,(R Z7115 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4370 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1087 30),(R (R Z5349 u32 32) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6745 u74 74),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z3058 121),(R Z7256 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z518,Z4702,Z518,Z518⟩,⟨Z1282,(R Z5480 u127 127),Z1282,Z1282⟩,⟨(R Z2292 u100 100),(R (R Z6846 u28 28) u52 52),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3428,Z7443,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4884 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u98 Z2596 98),(R Z6944 u52 52),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3671,(R (R Z7628 u44 44) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3947 u112 112),(R Z7835 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z5225,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1923,Z5832,Z1923,Z1923⟩,⟨(R Z2873 u127 127),(R Z7140 u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4447 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5381 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6769 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3117,(R Z7290 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4771 u32 32) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6871,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3491,(R Z7479 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4936 u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5641 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2647,(R Z6996 u28 28),Z2647,Z2647⟩,⟨Z3719,(R Z7690 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4042,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),Z5266,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1987 7),(R (R Z5851 u112 112) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2921 128),Z7179,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z386,(R Z4526 u112 112),Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z5401 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),(R Z6789 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,Z7367,Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z4813 u32 32) u96 96),Z599,Z599⟩,⟨Z1388,Z5564,Z1388,Z1388⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6889 u74 74),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3548,(R Z7530 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z849 65),Z4975,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1755 98),Z5721,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2694,(R Z7029 u52 52),Z2694,Z2694⟩,⟨Z3775,(R Z7735 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7763 u28 28) u44 44),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5018,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),(R (R Z5773 u112 112) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,(R Z7084 u74 74),Z2761,Z2761⟩⟩,⟨⟨Z294,(R Z4288 u112 112),Z294,Z294⟩,⟨Z1067,Z5336,Z1067,Z1067⟩,⟨(R u36 Z2036 36),(R Z6729 u52 52),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3020 57),(R Z7238 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,(R Z4659 u112 112),Z456,Z456⟩,⟨(R u57 Z1248 57),(R (R Z5440 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6830,Z2237,Z2237⟩,⟨Z3386,Z7416,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z664 30),Z4864,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1473 u61 61),(R (R Z5613 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2544 121),(R Z6922 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R Z7603 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7792 u44 44) u52 52),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z5204,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z5812,Z1899,Z1899⟩,⟨Z2843,(R Z7123 u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4431 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5364,Z1105,Z1105⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨Z529,Z4736,Z529,Z529⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5487 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,(R Z6852 u44 44),Z2310,Z2310⟩,⟨Z3443,(R (R Z7449 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4896,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R (R Z5629 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2629,Z6964,Z2629,Z2629⟩,⟨Z3677,(R Z7645 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3997 u32 32) u96 96),(R Z7843 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z5236 u32 32) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5836 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),(R (R Z7154 u44 44) u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4452 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5386,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6776,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7298,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4784,Z579,Z579⟩,⟨Z1372,(R (R Z5518 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2404,Z6875,Z2404,Z2404⟩,⟨Z3500,(R (R Z7484 u44 44) u52 52),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4944,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5645 u32 32) u96 96),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2655,(R Z7000 u28 28),Z2655,Z2655⟩,⟨Z3737,(R Z7696 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4071 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1019 84),Z5290,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),(R Z5867 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u118 118),Z7195,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5410,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2216,(R Z6796 u28 28),Z2216,Z2216⟩,⟨Z3339,Z7380,Z3339,Z3339⟩⟩,⟨⟨Z625,(R (R Z4829 u32 32) u96 96),Z625,Z625⟩,⟨Z1392,(R (R Z5571 u112 112) u127 127),Z1392,Z1392⟩,⟨Z2463,(R Z6894 u74 74),Z2463,Z2463⟩,⟨Z3570,Z7549,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4982 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u98 Z1759 98) u100 100),Z5729,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R u84 Z2705 84),(R (R Z7043 u28 28) u74 74),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3782,(R (R Z7739 u28 28) u52 52),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40168 ok40168)
