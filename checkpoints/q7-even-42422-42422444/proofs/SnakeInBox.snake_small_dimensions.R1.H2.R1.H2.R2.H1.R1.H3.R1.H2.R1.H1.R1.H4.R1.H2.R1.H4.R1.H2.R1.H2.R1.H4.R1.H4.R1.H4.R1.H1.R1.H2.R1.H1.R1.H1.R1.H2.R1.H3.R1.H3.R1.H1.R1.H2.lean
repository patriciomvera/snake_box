import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s22858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855301941074556616748) (lf 90117) (lf 90117)) (node (lf 12819243183) (lf 8559955859918876213260) (lf 12819243183) (lf 12819243183)) (lf 9076770979996205891734) (lf 3318163)) (node (node (lf 1155211) (lf 100062672257078) (lf 1155211) (lf 1155211)) (node (lf 1107989974220161190) (lf 7305703377987562766374) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407143297191) (lf 11275321355)) (node (node (lf 30238650343447) (lf 131948912345160) (lf 30238650343447) (lf 30238650343447)) (lf 55531042086981) (lf 132507124957360) (lf 83567984574488)) (node (node (lf 10773348923200854310916) (lf 6124994647185017716744) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7449731143) (lf 3440925) (lf 1080963977402253366))) (node (node (node (lf 1204359) (lf 1035922479141126188) (lf 1204359) (lf 1204359)) (node (lf 106114751783081) (lf 7010438369321756573716) (lf 106114751783081) (lf 106114751783081)) (lf 14967005339) (lf 3162479)) (node (node (lf 1433739) (lf 1035927976699232310) (lf 1433739) (lf 1433739)) (node (lf 105015911276715) (lf 7969930279830390702118) (lf 105015911276715) (lf 105015911276715)) (lf 132506789404841) (lf 1080963975187660854)) (node (node (lf 1253401) (lf 117654858416212) (lf 1253401) (lf 1253401)) (lf 127008023044291) (lf 8523800663) (lf 1080963973643681820)) (node (node (lf 100616656707747) (lf 7231871349203642138632) (lf 100616656707747) (lf 100616656707747)) (lf 62128917192777) (lf 3211569) (lf 11275108424))) (node (node (node (lf 10000343173) (lf 963869282075738164) (lf 10000343173) (lf 10000343173)) (node (lf 3959857203) (lf 8781397859094644441110) (lf 3959857203) (lf 3959857203)) (lf 6913040483) (lf 3359103)) (node (node (lf 11879456905) (lf 105560230395968) (lf 11879456905) (lf 11879456905)) (node (lf 11732417495893935570974) (lf 7674728344649111994430) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 827437) (lf 9060728908)) (node (node (lf 1269787) (lf 117654858530902) (lf 1269787) (lf 1269787)) (lf 57729259986953) (lf 1900760) (lf 131948912345116)) (node (node (lf 128104984289447) (lf 8781505937789120135176) (lf 128104984289447) (lf 128104984289447)) (lf 46734814781461) (lf 3506497) (lf 131952670539860))) (node (node (node (lf 1122313) (lf 98962758172724) (lf 1122313) (lf 1122313)) (node (lf 12148162724) (lf 7969885235038023893014) (lf 12148162724) (lf 12148162724)) (lf 108203214782563847118798886) (lf 9328918556)) (node (node (lf 12013756563) (lf 1080969471202197568) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 8191327255104513048646) (lf 1597507) (lf 1597507)) (lf 131957436235950) (lf 131950455947364)) (node (node (lf 1573008) (lf 8456585316) (lf 1573008) (lf 1573008)) (lf 12175328513094792527882) (lf 3162383) (lf 98967321477172)) (node (node (lf 783720904639398026) (lf 8191327221019652587528) (lf 783720904639398026) (lf 783720904639398026)) (lf 119311441748167) (lf 3178833) (lf 126455112515686)))) (node (node (node (node (lf 155659) (lf 1080958476085690412) (lf 155659) (lf 155659)) (node (lf 16040452267) (lf 7231799293808627335180) (lf 16040452267) (lf 16040452267)) (lf 53332287348821) (lf 3490145)) (node (node (lf 42334217805837) (lf 1080963973643862070) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362526773) (lf 7453340380972290916390) (lf 4362526773) (lf 4362526773)) (lf 8781695141208057757862) (lf 98965106884660)) (node (node (lf 84023517438318590189256710) (lf 8456585288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 13222035588) (lf 811091) (lf 83569998069784)) (node (node (lf 99517413499013) (lf 7231799291609604079624) (lf 99517413499013) (lf 99517413499013)) (lf 14966989007) (lf 3211559) (lf 102265856704570))) (node (node (node (lf 1335435) (lf 8855473077860397006892) (lf 1335435) (lf 1335435)) (node (lf 132503030833321) (lf 7969930269934786052116) (lf 132503030833321) (lf 132503030833321)) (lf 53332690001999) (lf 3309935)) (node (node (lf 1695919) (lf 1080963973644058678) (lf 1695919) (lf 1695919)) (node (lf 104466155454618) (lf 8560289140584953397286) (lf 104466155454618) (lf 104466155454618)) (lf 7449960523) (lf 9060384840)) (node (node (lf 5972893719) (lf 131948912312404) (lf 5972893719) (lf 5972893719)) (lf 1035945575395639430) (lf 7986667575) (lf 126450682888220)) (node (node (lf 127005338427555) (lf 8191102041038283653128) (lf 127005338427555) (lf 127005338427555)) (lf 101553901350691461298454544) (lf 3326257) (lf 11275321416))) (node (node (node (lf 11074117765) (lf 98962758008884) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 7305766419586253045782) (lf 12148170899) (lf 12148170899)) (lf 15504007363) (lf 3473791)) (node (node (lf 14027202705) (lf 105559827841088) (lf 14027202705) (lf 14027202705)) (node (lf 106115691405487) (lf 7969885260326791331908) (lf 106115691405487) (lf 106115691405487)) (lf 69826572574827) (lf 131950455947348)) (node (node (lf 102264984453258) (lf 1080981566769725526) (lf 102264984453258) (lf 102264984453258)) (lf 57730333745221) (lf 1720444884563509310) (lf 810742502201393196)) (node (node (lf 128104447385737) (lf 7969876220142187741192) (lf 128104447385737) (lf 128104447385737)) (lf 1531272257522401300) (lf 3211591) (lf 1035945573314510934))) (node (node (node (lf 9740205138888510980100) (lf 98964503035956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 7969930271034297679894) (lf 1499191) (lf 1499191)) (lf 128108608643271) (lf 100066833522742)) (node (node (lf 46732801122323) (lf 1080969472141819968) (lf 46732801122323) (lf 46732801122323)) (node (lf 5570617411) (lf 8781650087062056714310) (lf 5570617411) (lf 5570617411)) (lf 131407076245678) (lf 819747501359153176)) (node (node (lf 2885984291) (lf 5534653800828964536328) (lf 2885984291) (lf 2885984291)) (lf 44535388921869) (lf 3293455) (lf 1035926881616838708)) (node (node (lf 1417261) (lf 5682263784414951669772) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 3375445) (lf 6715425585324827770924)))) (node (node (node (node (lf 548883) (lf 94564711563308) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 7010510422517748121612) (lf 1450033) (lf 1450033)) (lf 53332287332425) (lf 3506533)) (node (node (lf 647185) (lf 1080963973643927606) (lf 647185) (lf 647185)) (node (lf 171528109342772) (lf 7305793449980110340134) (lf 171528109342772) (lf 171528109342772)) (lf 1908841) (lf 1035926879402246196)) (node (node (lf 100615582834835) (lf 1080981565829988428) (lf 100615582834835) (lf 100615582834835)) (lf 1630279) (lf 2023635) (lf 117659019165724)) (node (node (lf 810742502000967812) (lf 8191029983444245594120) (lf 810742502000967812) (lf 810742502000967812)) (lf 16040714443) (lf 3326247) (lf 105564391342144))) (node (node (node (lf 1597603) (lf 819754094939258932) (lf 1597603) (lf 1597603)) (node (lf 132504104607913) (lf 6272640665065582018582) (lf 132504104607913) (lf 132504104607913)) (lf 69825364418639) (lf 3391859)) (node (node (lf 3288473613) (lf 1080963973644107830) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 7674737340853250474026) (lf 35738356244535) (lf 35738356244535)) (lf 925803) (lf 126452897726536)) (node (node (lf 10268893321) (lf 1080990361923141716) (lf 10268893321) (lf 10268893321)) (lf 48933166964805) (lf 16577781975) (lf 117654187327516)) (node (node (lf 8486285992611741450374) (lf 7674611221371986198536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 131955422773392) (lf 3277113) (lf 11275108428))) (node (node (node (lf 73735) (lf 963869282075836468) (lf 73735) (lf 73735)) (node (lf 12550824099) (lf 8191210135125922136086) (lf 12550824099) (lf 12550824099)) (lf 6778560549) (lf 83571943997464)) (node (node (lf 1812127763) (lf 105561572671552) (lf 1812127763) (lf 1812127763)) (node (lf 105565935583406) (lf 8191291225207982391364) (lf 105565935583406) (lf 105565935583406)) (lf 69826438324327) (lf 1080981567373705302)) (node (node (lf 4228112411) (lf 1080990361923141728) (lf 4228112411) (lf 4228112411)) (lf 48933703852041) (lf 3318163) (lf 94569274966060)) (node (node (lf 1044928033423917192) (lf 7969885227341442498568) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 48934106488855) (lf 3342663) (lf 11275108448))) (node (node (node (lf 684626317392527492) (lf 837769593363054646) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7986405415) (lf 8781650060673777647638) (lf 7986405415) (lf 7986405415)) (lf 135805324288199) (lf 117659019567190)) (node (node (lf 46732801187861) (lf 6711574600) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235326147) (lf 8781650092559614853200) (lf 15235326147) (lf 15235326147)) (lf 62129856716849) (lf 774702705502683160)) (node (node (lf 11476967587) (lf 7453115184498247565320) (lf 11476967587) (lf 11476967587)) (lf 5436465227) (lf 3227927) (lf 100066833006646)) (node (node (lf 97318390243469) (lf 6493920523659648335884) (lf 97318390243469) (lf 97318390243469)) (lf 118211661586583) (lf 3490133) (lf 810742499382820908)))) (node (node (node (node (lf 1138821) (lf 963864884968865836) (lf 1138821) (lf 1138821)) (node (lf 11216124835161333661712) (lf 7453367388276404027404) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14564376728) (lf 3178857)) (node (node (lf 1187979) (lf 8486466144289054965814) (lf 1187979) (lf 1187979)) (node (lf 171528109326360) (lf 7674737338654227218470) (lf 171528109326360) (lf 171528109326360)) (lf 1621353597059760200) (lf 963870384875814966)) (node (node (lf 819738705199775878) (lf 8456536140) (lf 819738705199775878) (lf 819738705199775878)) (lf 98531217821732469624815622) (lf 1728691) (lf 94564442800156)) (node (node (lf 1324114368157466630) (lf 7674539163777948139528) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1712209) (lf 3260715) (lf 11274911816))) (node (node (node (lf 1409359877) (lf 8855301945472603127860) (lf 1409359877) (lf 1409359877)) (node (lf 8855301943827497320592) (lf 7453232285785140805654) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332690018385) (lf 3449251)) (node (node (lf 5436219409) (lf 1035930177333149754) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956063) (lf 7969876242132420296752) (lf 69823350956063) (lf 69823350956063)) (lf 925797) (lf 117656804573260)) (node (node (lf 14563877013) (lf 131949851967572) (lf 14563877013) (lf 14563877013)) (lf 57729796874311) (lf 16510681304) (lf 6711672860)) (node (node (lf 97318121824421) (lf 7969786148149640167432) (lf 97318121824421) (lf 97318121824421)) (lf 14430134467) (lf 3277119) (lf 11275075668))) (node (node (node (lf 1122439) (lf 1080962874132299828) (lf 1122439) (lf 1122439)) (node (lf 3557187605) (lf 7453367393773962166294) (lf 3557187605) (lf 3557187605)) (lf 61029942616103) (lf 1080947482513244184)) (node (node (lf 14161191059) (lf 105559827939392) (lf 14161191059) (lf 14161191059)) (node (lf 4362592305) (lf 8560289157077627813956) (lf 4362592305) (lf 4362592305)) (lf 13503584177088541540430) (lf 131950455947360)) (node (node (lf 6375858207) (lf 126450951569508) (lf 6375858207) (lf 6375858207)) (lf 99135754527523827993837576) (lf 3227913) (lf 94569275146284)) (node (node (lf 10994520700901422022666) (lf 7969903241739952013320) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 52232641372183) (lf 3162443) (lf 126455112319076))) (node (node (node (lf 106507) (lf 864791192469504054) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 7969849213937586257956) (lf 105015642742935) (lf 105015642742935)) (lf 131407143526567) (lf 126455112589414)) (node (node (lf 83572884127876) (lf 117654858416200) (lf 83572884127876) (lf 83572884127876)) (lf 8338874188302428700867) (lf 132507192074417) (lf 819738701776470040)) (node (node (lf 12013854883) (lf 7231790284410349322248) (lf 12013854883) (lf 12013854883)) (lf 5302214727) (lf 3195163) (lf 100066833203254)) (node (node (lf 95119165653132) (lf 7453151215494289850380) (lf 95119165653132) (lf 95119165653132)) (lf 135804116066455) (lf 3473751) (lf 819749696624312364))))) (node (node (node (node (node (lf 155653) (lf 94564711465004) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 8781316788803793485836) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061472918) (lf 3375457)) (node (node (lf 1269899) (lf 100061195894838) (lf 1269899) (lf 1269899)) (node (lf 1107989974220161174) (lf 7969786164642314584102) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 135805189808295) (lf 94567328743468)) (node (node (lf 47830836387863) (lf 8456536136) (lf 47830836387863) (lf 47830836387863)) (lf 97926681079912863791333380) (lf 132507124760752) (lf 83569595187224)) (node (node (lf 99517413499043) (lf 6272568599774962565128) (lf 99517413499043) (lf 99517413499043)) (lf 7449862223) (lf 3195173) (lf 100066833449014))) (node (node (node (lf 1335431) (lf 94565114347564) (lf 1335431) (lf 1335431)) (node (lf 132503030849705) (lf 7305793440084505690132) (lf 132503030849705) (lf 132503030849705)) (lf 14966939803) (lf 3244399)) (node (node (lf 1695883) (lf 1080963973644025910) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 8191291208715307974694) (lf 105015911276699) (lf 105015911276699)) (lf 15638257833) (lf 105562176553024)) (node (node (lf 1677910037) (lf 1080981565829988436) (lf 1677910037) (lf 1677910037)) (lf 127008023109831) (lf 8523800631) (lf 102261024309276)) (node (node (lf 127004935774371) (lf 7305658325498614562824) (lf 127004935774371) (lf 127004935774371)) (lf 53331750363153) (lf 3244337) (lf 126455112319048))) (node (node (node (lf 11074084997) (lf 98962757976116) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 7305703369191469744150) (lf 12282405043) (lf 12282405043)) (lf 7181492323) (lf 3383707)) (node (node (lf 14026940553) (lf 105559827775552) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719620923932702) (lf 7969885257028256448574) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 630829) (lf 9060483156)) (node (node (lf 85231410240267290920763402) (lf 1080981565830103126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933703852101) (lf 69826438225983) (lf 8456536092)) (node (node (lf 128104447402121) (lf 7305793433487435923464) (lf 128104447402121) (lf 128104447402121)) (lf 1531272257522516036) (lf 3178821) (lf 11275321428))) (node (node (node (lf 40133852209157) (lf 1035926877187637300) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148162708) (lf 8191246163922941165590) (lf 12148162708) (lf 12148162708)) (lf 108203214755541699262988326) (lf 126452897726492)) (node (node (lf 14161240211) (lf 105561572802624) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 8560262136579375169606) (lf 4765294659) (lf 4765294659)) (lf 1080995317645164718) (lf 9060728932)) (node (node (lf 12886147216) (lf 131949851967588) (lf 12886147216) (lf 12886147216)) (lf 113263322349706) (lf 3211535) (lf 963869287578779700)) (node (node (lf 837765199746654346) (lf 8781623031379431981064) (lf 837765199746654346) (lf 837765199746654346)) (lf 119311441748119) (lf 3211601) (lf 131952670539882)))) (node (node (node (node (lf 286731) (lf 94564711497772) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 7453160222693544607756) (lf 12819226791) (lf 12819226791)) (lf 48934106603593) (lf 3514795)) (node (node (lf 774698310208405636) (lf 963870381587464246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421721) (lf 7969849215037097885734) (lf 3691421721) (lf 3691421721)) (lf 9076843046387410583718) (lf 963869285364187188)) (node (node (lf 84023517546404981246148614) (lf 126450682986572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 13222035588) (lf 679987) (lf 1080947480969642008)) (node (node (lf 810742502202319010) (lf 7305586267904576503816) (lf 810742502202319010) (lf 810742502202319010)) (lf 16040730831) (lf 3227943) (lf 105564391145536))) (node (node (node (lf 1597579) (lf 1080958476085968940) (lf 1597579) (lf 1597579)) (node (lf 106114751766673) (lf 6125012669280108625942) (lf 106114751766673) (lf 106114751766673)) (lf 69825498701911) (lf 3342703)) (node (node (lf 927837190414745734) (lf 100064014663734) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 102816283967642) (lf 8781650069469870669862) (lf 102816283967642) (lf 102816283967642)) (lf 7181262891) (lf 117656804573256)) (node (node (lf 5972893705) (lf 131948912345172) (lf 5972893705) (lf 5972893705)) (lf 1035945575865442438) (lf 2023655) (lf 126450682920988)) (node (node (lf 127005875298467) (lf 8560036922513145774088) (lf 127005875298467) (lf 127005875298467)) (lf 16107839694) (lf 3391797) (lf 11274977356))) (node (node (node (lf 11074183301) (lf 1035926877187440692) (lf 11074183301) (lf 11074183301)) (node (lf 12550856883) (lf 7453340372176197894166) (lf 12550856883) (lf 12550856883)) (lf 15504007331) (lf 3506559)) (node (node (lf 1204243) (lf 1035933474257272896) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 8560181070686570725444) (lf 106115691372719) (lf 106115691372719)) (lf 62129856929871) (lf 117656804655190)) (node (node (lf 15944730714125) (lf 126450683117664) (lf 15944730714125) (lf 15944730714125)) (lf 48933166948361) (lf 3162371) (lf 819749701456150572)) (node (node (lf 128104984289417) (lf 8191237149027105013768) (lf 128104984289417) (lf 128104984289417)) (lf 1761367) (lf 3227975) (lf 117659019329622))) (node (node (node (lf 9740205143286557491204) (lf 8855473082258443518004) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228309031) (lf 8191291199919214952470) (lf 4228309031) (lf 4228309031)) (lf 128108608643239) (lf 105564391661632)) (node (node (lf 29139004497941) (lf 126450682921032) (lf 29139004497941) (lf 29139004497941)) (node (lf 13356277955) (lf 8191327260602071187536) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 92369177903128)) (node (node (lf 2886000675) (lf 6124949611188743929864) (lf 2886000675) (lf 2886000675)) (lf 42336231399437) (lf 3326223) (lf 98967321821236)) (node (node (lf 26941055131685) (lf 6051198665889813790732) (lf 26941055131685) (lf 26941055131685)) (lf 119311441649815) (lf 3391829) (lf 810742495758942252)))) (node (node (node (node (lf 548899) (lf 1035922479140995116) (lf 548899) (lf 548899)) (node (lf 1369129474381414416) (lf 7231889365801174908940) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 103971162662587912732344344) (lf 3408231)) (node (node (lf 253963) (lf 100064014532662) (lf 253963) (lf 253963)) (node (lf 1405158271735988248) (lf 7674728331454972461094) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 57731273498697) (lf 1080962875676033076)) (node (node (lf 118207768879251) (lf 126450683117644) (lf 118207768879251) (lf 118207768879251)) (lf 56630687899719) (lf 2023603) (lf 11275075612)) (node (node (lf 810742502202318980) (lf 8559964864919107715080) (lf 810742502202318980) (lf 810742502202318980)) (lf 14966972615) (lf 3162411) (lf 105564391374912))) (node (node (node (lf 7158066364012550996100) (lf 8855256909476329340980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607889) (lf 7010510428015306260502) (lf 132504104607889) (lf 132504104607889)) (lf 105785658228184424395685918) (lf 3473779)) (node (node (lf 5435957261) (lf 100064014712886) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244511) (lf 7969930282029413957674) (lf 35738356244511) (lf 35738356244511)) (lf 876645) (lf 9329000520)) (node (node (lf 14563877015) (lf 126452293746772) (lf 14563877015) (lf 14563877015)) (lf 57729259987013) (lf 16577781943) (lf 117654455762972)) (node (node (lf 8486322021408760414342) (lf 7969759126551875895304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16107839632) (lf 3309881) (lf 126455112319052))) (node (node (node (lf 188423) (lf 98962489638964) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 8560145016600784257046) (lf 12550824083) (lf 12550824083)) (lf 13134550210374361710628) (lf 83571944194072)) (node (node (lf 10134659219) (lf 963875880085143616) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550638) (lf 8560226106682844512324) (lf 105565935550638) (lf 105565935550638)) (lf 69826438324303) (lf 117656804900950)) (node (node (lf 6375596059) (lf 126452293746784) (lf 6375596059) (lf 6375596059)) (lf 57729796874249) (lf 3350935) (lf 963864889532268588)) (node (node (lf 1044931881915957384) (lf 8191246156226359771144) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 52232641470535) (lf 3408201) (lf 126455112319072))) (node (node (node (lf 756683911430455428) (lf 864791190456238134) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 34638307581975) (lf 7969849208440028119066) (lf 34638307581975) (lf 34638307581975)) (lf 135805324288167) (lf 11275395168)) (node (node (lf 46732801122309) (lf 7114227784) (lf 46732801122309) (lf 46732801122309)) (node (lf 13624729795) (lf 8781650096957661364312) (lf 13624729795) (lf 13624729795)) (lf 7584161873) (lf 8855211858086892765208)) (node (node (lf 12013838499) (lf 7674476113383164837896) (lf 12013838499) (lf 12013838499)) (lf 5436465223) (lf 3277079) (lf 100066833039414)) (node (node (lf 792728653582860428) (lf 7010429357724455305228) (lf 792728653582860428) (lf 792728653582860428)) (lf 135804653068487) (lf 3359063) (lf 819749695013699628)))) (node (node (node (node (lf 1204357) (lf 8486466138791496826924) (lf 1204357) (lf 1204357)) (node (lf 1369155863667154960) (lf 7674728317161321299980) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1827019) (lf 3228009)) (node (node (lf 1187975) (lf 963870382929657910) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 7969885243834116915238) (lf 1531963) (lf 1531963)) (lf 1621357445551800392) (lf 100064618610742)) (node (node (lf 963853893275631750) (lf 131948912394316) (lf 963853893275631750) (lf 963853893275631750)) (lf 98531217821735768226848774) (lf 135255098540210) (lf 98962489376796)) (node (node (lf 1324114369164140550) (lf 8781343808202534502408) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 53331750395977) (lf 3309867) (lf 11274977352))) (node (node (node (lf 2483101701) (lf 864790092957876276) (lf 2483101701) (lf 2483101701)) (node (lf 8855301943827497287824) (lf 7969741119849947774998) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1585320401457315920) (lf 3187075)) (node (node (lf 1187981) (lf 105558754000960) (lf 1187981) (lf 1187981)) (node (lf 34638576148511) (lf 7969885249331675054128) (lf 34638576148511) (lf 34638576148511)) (lf 925773) (lf 6711509003)) (node (node (lf 119307280490633) (lf 117654455844950) (lf 119307280490633) (lf 119307280490633)) (lf 44535120453641) (lf 2015464) (lf 126450683084828)) (node (node (lf 92919941079177) (lf 7231979435594699227144) (lf 92919941079177) (lf 92919941079177)) (lf 14430134419) (lf 3309887) (lf 11275108436))) (node (node (node (lf 1237127) (lf 963869283015376948) (lf 1237127) (lf 1237127)) (node (lf 3557072917) (lf 7674728322658879438870) (lf 3557072917) (lf 3557072917)) (lf 57731273252903) (lf 83571944439832)) (node (node (lf 10403111059) (lf 1035933474257371200) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 7969930297422576746566) (lf 175926223028272) (lf 175926223028272)) (lf 13503584176538450182222) (lf 9060728928)) (node (node (lf 12953264273) (lf 1080990361923141732) (lf 12953264273) (lf 12953264273)) (lf 99135754527527676485877768) (lf 3260681) (lf 819754099502661684)) (node (node (lf 10994736873683535806474) (lf 7969930263337716285448) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 103367511432038939215151174) (lf 3195211) (lf 11275157604))) (node (node (node (lf 221195) (lf 100062001168438) (lf 221195) (lf 221195)) (node (lf 135802505322663) (lf 7674728330355460833316) (lf 135802505322663) (lf 135802505322663)) (lf 127008828350631) (lf 126455112622182)) (node (node (lf 98966248267922) (lf 6711672904) (lf 98966248267922) (lf 98966248267922)) (lf 46734412161093) (lf 132507191877809) (lf 8855256894083166552088)) (node (node (lf 15235080355) (lf 7305577260705321746440) (lf 15235080355) (lf 15235080355)) (lf 6375989323) (lf 3244315) (lf 100066833236022)) (node (node (lf 96768634421388) (lf 7674512144379207122956) (lf 96768634421388) (lf 96768634421388)) (lf 9076798002144061571270) (lf 3490135) (lf 819749698637578284))))) (node (node (node (node (node (lf 286725) (lf 1035922479140896812) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 6124994649384040972300) (lf 11745452199) (lf 11745452199)) (lf 9076798001593970114710) (lf 3408225)) (node (node (lf 1400971) (lf 100062269636662) (lf 1400971) (lf 1400971)) (node (lf 1107986125593821334) (lf 7231979452087373643814) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9076870068535266394310) (lf 94567328940076)) (node (node (lf 47832447000599) (lf 126450951569480) (lf 47832447000599) (lf 47832447000599)) (lf 1614018) (lf 1085498367650955440) (lf 83569997840408)) (node (node (lf 99517413531813) (lf 6493929528659879837704) (lf 99517413531813) (lf 99517413531813)) (lf 14027448523) (lf 3309861) (lf 864793394311331898))) (node (node (node (lf 1597575) (lf 1080958476085919788) (lf 1597575) (lf 1597575)) (node (lf 132504104607919) (lf 7674728321559367811092) (lf 132504104607919) (lf 132504104607919)) (lf 122059885199514) (lf 3260783)) (node (node (lf 1433735) (lf 1035927976699265078) (lf 1433735) (lf 1433735)) (node (lf 105015911211163) (lf 8560226090190170095654) (lf 105015911211163) (lf 105015911211163)) (lf 16175145129) (lf 105562176749632)) (node (node (lf 1677910025) (lf 6711672916) (lf 1677910025) (lf 1677910025)) (lf 963883583311200390) (lf 7986798679) (lf 105559559241756)) (node (node (lf 127005338443943) (lf 7453232278088559411208) (lf 127005338443943) (lf 127005338443943)) (lf 101553310987325458780586000) (lf 3260721) (lf 11275157576))) (node (node (node (lf 13221568645) (lf 1035926877187407924) (lf 13221568645) (lf 13221568645)) (node (lf 12550840499) (lf 7969786155846221561878) (lf 12550840499) (lf 12550840499)) (lf 6913024067) (lf 3408255)) (node (node (lf 1450129) (lf 963875879145603136) (lf 1450129) (lf 1450129)) (node (lf 11732696719620923899934) (lf 7969930293024530235454) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 1957999) (lf 9328918612)) (node (node (lf 10404224882845061103626) (lf 117656200708182) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 57729796874309) (lf 1720444884563640414) (lf 126452293746716)) (node (node (lf 97318121808009) (lf 7453367386077380771848) (lf 97318121808009) (lf 97318121808009)) (lf 1531272257522515988) (lf 3195205) (lf 117659019247702))) (node (node (node (lf 9739988966106397196292) (lf 98963160858676) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517749035156) (lf 8560181045397803286550) (lf 99517749035156) (lf 99517749035156)) (lf 108203214782563847118569510) (lf 94569275416620)) (node (node (lf 7748434236364146507923) (lf 8855473088855513284672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 8781623065464292442182) (lf 5033730115) (lf 5033730115)) (lf 131957436039342) (lf 1080990363466727526)) (node (node (lf 1335331) (lf 1080990362862747750) (lf 1335331) (lf 1335331)) (lf 44535388921925) (lf 3244303) (lf 98967321575476)) (node (node (lf 837764100167843978) (lf 8560289124092278980616) (lf 837764100167843978) (lf 837764100167843978)) (lf 122610110881991) (lf 3244369) (lf 11275321450)))) (node (node (node (node (lf 548875) (lf 94565114150956) (lf 548875) (lf 548875)) (node (lf 16040452263) (lf 7674521151578461880332) (lf 16040452263) (lf 16040452263)) (lf 53332287348809) (lf 3391845)) (node (node (lf 79174300680324) (lf 100062001266742) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362526745) (lf 8191210143922015158310) (lf 4362526745) (lf 4362526745)) (lf 9076870068535266164902) (lf 98965106982964)) (node (node (lf 84023517546408279848181766) (lf 131948912214092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 13222035588) (lf 1666396739890462770) (lf 1080947480969691160)) (node (node (lf 774711505958748292) (lf 7453160220494521352200) (lf 774711505958748292) (lf 774711505958748292)) (lf 13893198023) (lf 3260711) (lf 105564391178304))) (node (node (node (lf 1335443) (lf 819754093865517108) (lf 1335443) (lf 1335443)) (node (lf 132504104607917) (lf 7010456384819777716246) (lf 132504104607917) (lf 132504104607917)) (lf 53332690001951) (lf 3482023)) (node (node (lf 1187857) (lf 8855473083357955145782) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 7969849217236121141290) (lf 855786745484361882) (lf 855786745484361882)) (lf 61030076604459) (lf 9060483144)) (node (node (lf 10268893333) (lf 8456536148) (lf 10268893333) (lf 10268893333)) (lf 8486466157489704943750) (lf 2023639) (lf 6443139100)) (node (node (lf 127005875364007) (lf 8781397851398063046664) (lf 127005875364007) (lf 127005875364007)) (lf 14027440272) (lf 3178809) (lf 117659019165772))) (node (node (node (lf 13221666949) (lf 98963160662068) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 7674701301061115166742) (lf 12282388643) (lf 12282388643)) (lf 6778806341) (lf 9060286475)) (node (node (lf 1543675923) (lf 105560230494272) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299327662) (lf 8781541999571487998020) (lf 864796144299327662) (lf 864796144299327662)) (lf 69826572574823) (lf 117656804687958)) (node (node (lf 156132597465100) (lf 131948912345184) (lf 156132597465100) (lf 156132597465100)) (lf 57729259970569) (lf 3187075) (lf 864785697729937452)) (node (node (lf 792726454291169416) (lf 8781532959386884407304) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232775721031) (lf 3260743) (lf 1080981569588297814))) (node (node (node (lf 9740205143287027277830) (lf 1080962875072053300) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228309015) (lf 8560226081394077073430) (lf 4228309015) (lf 4228309015)) (lf 131407277777095) (lf 11275395144)) (node (node (lf 46731190542357) (lf 7114162248) (lf 46731190542357) (lf 46731190542357)) (node (lf 13624713411) (lf 8560262142076933308496) (lf 13624713411) (lf 13624713411)) (lf 62129856913489) (lf 92369178099736)) (node (node (lf 6644129827) (lf 7231754255613330292744) (lf 6644129827) (lf 6644129827)) (lf 44535388872717) (lf 3162391) (lf 837769597523804214)) (node (node (lf 97318390292645) (lf 6124985642184786214924) (lf 97318390292645) (lf 97318390292645)) (lf 122609976631495) (lf 3424597) (lf 7896017206044386557996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085788716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369155863667154988) (lf 7969786150348663422988) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 12691792317210438467608) (lf 3457383)) (node (node (lf 647199) (lf 963870382258569270) (lf 647199) (lf 647199)) (node (lf 171527438237720) (lf 7969876236634862157862) (lf 171527438237720) (lf 171527438237720)) (lf 62129454243913) (lf 100064618414134)) (node (node (lf 118209782161559) (lf 7114358860) (lf 118209782161559) (lf 118209782161559)) (lf 98530627489893313900199942) (lf 1859795) (lf 11275108380)) (node (node (lf 1368103) (lf 8781325793804024987656) (lf 1368103) (lf 1368103)) (lf 16040714439) (lf 3195179) (lf 1035933478686605376))) (node (node (node (lf 1089541) (lf 864790091213045812) (lf 1089541) (lf 1089541)) (node (lf 7084346957107568115856) (lf 7231871356900223533078) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12913288357382309134366) (lf 3506547)) (node (node (lf 3288473609) (lf 1080963974583681078) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956091) (lf 7969849220534656024624) (lf 69823350956091) (lf 69823350956091)) (lf 876621) (lf 131950455947336)) (node (node (lf 119307280507017) (lf 131948912394324) (lf 119307280507017) (lf 119307280507017)) (lf 40136939708425) (lf 16577650871) (lf 1035945568885194780)) (node (node (lf 8486322024707362447494) (lf 8781415865796572561416) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5839167571) (lf 3162431) (lf 131952670539852))) (node (node (node (lf 319495) (lf 98962758074420) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 8781505945485701529622) (lf 1482805) (lf 1482805)) (lf 1892455) (lf 83571944226840)) (node (node (lf 10403094675) (lf 8486466149786613104704) (lf 10403094675) (lf 10403094675)) (node (lf 105015844192430) (lf 8560262135479863541828) (lf 105015844192430) (lf 105015844192430)) (lf 13503521126143666995278) (lf 9060515936)) (node (node (lf 4228112407) (lf 131948912394336) (lf 4228112407) (lf 4228112407)) (lf 57730333745161) (lf 3383707) (lf 94569275097132)) (node (node (lf 1044931881915941000) (lf 8781541966586139164680) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 52232641470487) (lf 3457353) (lf 11275157600))) (node (node (node (lf 756688309476966532) (lf 864791190724673590) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015642841255) (lf 8191210137324945391642) (lf 105015642841255) (lf 105015642841255)) (lf 128108608413863) (lf 11275395172)) (node (node (lf 99516071190675) (lf 117654455763016) (lf 99516071190675) (lf 99516071190675)) (node (lf 14161600707) (lf 8781695136252470034526) (lf 14161600707) (lf 14161600707)) (lf 62129454063665) (lf 810731500911099928)) (node (node (lf 15235063971) (lf 8781280757807751200776) (lf 15235063971) (lf 15235063971)) (lf 6376005711) (lf 3293463) (lf 100066833104950)) (node (node (lf 96768634470564) (lf 7231790286609372577804) (lf 96768634470564) (lf 96768634470564)) (lf 122609976533143) (lf 3408215) (lf 819749695819005996)))) (node (node (node (node (lf 1335429) (lf 94564711661612) (lf 1335429) (lf 1335429)) (node (lf 97318524526761) (lf 8781532961585907662860) (lf 97318524526761) (lf 97318524526761)) (lf 1826971) (lf 3309929)) (node (node (lf 1433745) (lf 8855401025763917086774) (lf 1433745) (lf 1433745)) (node (lf 34638576115755) (lf 8191246172719034187814) (lf 34638576115755) (lf 34638576115755)) (lf 1621357445551784008) (lf 100064618643510)) (node (node (lf 963870386017198214) (lf 117654455763028) (lf 963870386017198214) (lf 963870386017198214)) (lf 98531217821735768159698950) (lf 2023543) (lf 98962757812252)) (node (node (lf 10847144912192639614982) (lf 6272640657369000624136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 62127843418185) (lf 3326251) (lf 117659019165768))) (node (node (node (lf 4630585349) (lf 98961147363380) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 8191102048734865047574) (lf 1466419) (lf 1466419)) (lf 193520556818520) (lf 3219847)) (node (node (lf 11879456909) (lf 105559827742784) (lf 11879456909) (lf 11879456909)) (node (lf 69823216705591) (lf 8191246178216592326704) (lf 69823216705591) (lf 69823216705591)) (lf 925741) (lf 9328951372)) (node (node (lf 14563877001) (lf 117654858498134) (lf 14563877001) (lf 14563877001)) (lf 57730333745223) (lf 2015448) (lf 131948912312348)) (node (node (lf 128104447402149) (lf 7674701293364533772296) (lf 128104447402149) (lf 128104447402149)) (lf 1728707) (lf 3350935) (lf 126455112319060))) (node (node (node (lf 1368199) (lf 8486466143189543338036) (lf 1368199) (lf 1368199)) (node (lf 1387137825643986964) (lf 8191237156723686408214) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61029808136231) (lf 9060286492)) (node (node (lf 12013723795) (lf 1080969471202164800) (lf 12013723795) (lf 12013723795)) (node (lf 12953575601) (lf 8191291226307494019142) (lf 12953575601) (lf 12953575601)) (lf 132507192058031) (lf 126452897726564)) (node (node (lf 1245328) (lf 126452293746788) (lf 1245328) (lf 1245328)) (lf 12175202411205714526218) (lf 3293449) (lf 98967321378868)) (node (node (lf 10994736881380117200906) (lf 8191291192222633558024) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 103367511432038939215151126) (lf 3244363) (lf 131952670539876))) (node (node (node (lf 352267) (lf 100062269603894) (lf 352267) (lf 352267)) (node (lf 135801968320663) (lf 7010528451209908797478) (lf 135801968320663) (lf 135801968320663)) (lf 135805726941383) (lf 11275427946)) (node (node (lf 98966248267908) (lf 7114326088) (lf 98966248267908) (lf 98966248267908)) (lf 55530505183301) (lf 132506789224625) (lf 864774698050256920)) (node (node (lf 12013887651) (lf 7674512142180183867400) (lf 12013887651) (lf 12013887651)) (lf 7449731147) (lf 3277083) (lf 1035927981128466486)) (node (node (lf 11879702699) (lf 7969660049559096819724) (lf 11879702699) (lf 11879702699)) (lf 8191327264458147414166) (lf 3277145) (lf 864785691287486508))))) (node (node (node (node (node (lf 548869) (lf 94565114118188) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 7010438364923710062604) (lf 12819226795) (lf 12819226795)) (lf 1777753) (lf 3440993)) (node (node (lf 1663115) (lf 100062672289846) (lf 1663115) (lf 1663115)) (node (lf 1107989974220062870) (lf 7305766428382346068006) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 9076870068535266394278) (lf 98965106786356)) (node (node (lf 84022336846697872777953286) (lf 131948912394312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13222035588) (lf 132506722107568) (lf 83569595285528)) (node (node (lf 99517145063557) (lf 7010438362724686807048) (lf 99517145063557) (lf 99517145063557)) (lf 14027448519) (lf 3162407) (lf 102265856540730))) (node (node (node (lf 1204363) (lf 94566456524844) (lf 1204363) (lf 1204363)) (node (lf 106114751766697) (lf 7674755343157132083220) (lf 106114751766697) (lf 106114751766697)) (lf 1826911) (lf 3285391)) (node (node (lf 1695879) (lf 100062672486454) (lf 1695879) (lf 1695879)) (node (lf 104466155454634) (lf 8191327237512327004198) (lf 104466155454634) (lf 104466155454634)) (lf 131957033582760) (lf 1080969472745799744)) (node (node (lf 48929945346057) (lf 7114326100) (lf 48929945346057) (lf 48929945346057)) (lf 1035941177349128326) (lf 7986798647) (lf 6443040796)) (node (node (lf 127005875314855) (lf 7674593206973476683784) (lf 127005875314855) (lf 127005875314855)) (lf 101553901283135817486237712) (lf 3309873) (lf 131952670539848))) (node (node (node (lf 10000375941) (lf 98961684267060) (lf 10000375941) (lf 10000375941)) (node (lf 12148170915) (lf 7231979443291280621590) (lf 12148170915) (lf 12148170915)) (lf 6913024035) (lf 3441023)) (node (node (lf 1712273) (lf 105559559405632) (lf 1712273) (lf 1712273)) (node (lf 11732696719070832541726) (lf 7674737355146901635140) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 62129856929895) (lf 126452897726548)) (node (node (lf 12550627475) (lf 8855473100950141190230) (lf 12550627475) (lf 12550627475)) (lf 44535120437257) (lf 1720444884563640382) (lf 131949851967516)) (node (node (lf 128104984289445) (lf 7674728314962298044424) (lf 128104984289445) (lf 128104984289445)) (lf 1531270608053633044) (lf 3162439) (lf 117659019280470))) (node (node (node (lf 79791760533807327459983364) (lf 1080962874132430900) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148048020) (lf 7674755344256643710998) (lf 12148048020) (lf 12148048020)) (lf 108203214782563297027211302) (lf 98967321894964)) (node (node (lf 1220629) (lf 1035933475868033088) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 8560289158177139441734) (lf 5033746499) (lf 5033746499)) (lf 1080995317645164718) (lf 83569594826776)) (node (node (lf 2617548835) (lf 5460866824533992112136) (lf 2617548835) (lf 2617548835)) (lf 5436448843) (lf 3260687) (lf 98967321608244)) (node (node (lf 837765199679471754) (lf 5534689831825006821388) (lf 837765199679471754) (lf 837765199679471754)) (lf 122610110881943) (lf 3342673) (lf 131952670654576)))) (node (node (node (node (lf 286739) (lf 963864884029325356) (lf 286739) (lf 286739)) (node (lf 16040583343) (lf 6272586616372495335436) (lf 16040583343) (lf 16040583343)) (lf 53332287348761) (lf 3457381)) (node (node (lf 253969) (lf 100062269702198) (lf 253969) (lf 253969)) (node (lf 4362510361) (lf 8781505954281794551846) (lf 4362510361) (lf 4362510361)) (lf 9076870067985174806694) (lf 98965107015732)) (node (node (lf 84023517546408279781031942) (lf 8456405068) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1613956) (lf 2023651) (lf 100066832859164)) (node (node (lf 810740302977712260) (lf 7674521149379438624776) (lf 810740302977712260) (lf 810740302977712260)) (lf 14966972619) (lf 3309863) (lf 105564391243840))) (node (node (node (lf 1597587) (lf 7896026217641687826484) (lf 1597587) (lf 1597587)) (node (lf 106114751733905) (lf 8191048005539336503318) (lf 106114751733905) (lf 106114751733905)) (lf 69825498701855) (lf 3359091)) (node (node (lf 1140957193) (lf 1035927978309894198) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 7674728333653995716650) (lf 1564735) (lf 1564735)) (lf 58830516477995) (lf 9060515912)) (node (node (lf 119307280507029) (lf 126450951569492) (lf 119307280507029) (lf 119307280507029)) (lf 44535120453701) (lf 2023607) (lf 6711574556)) (node (node (lf 6715398561535624495238) (lf 7231889363602151653384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 131955422773392) (lf 3227961) (lf 11275075660))) (node (node (node (lf 13221798021) (lf 1080962874132234292) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 7969849206241004863510) (lf 12282388627) (lf 12282388627)) (lf 57731139018789) (lf 92369178386456)) (node (node (lf 1812111379) (lf 1080969471202066496) (lf 1812111379) (lf 1812111379)) (node (lf 105565935583414) (lf 7969930296323065118788) (lf 105565935583414) (lf 105565935583414)) (lf 69826572574799) (lf 1035945571099918422)) (node (node (lf 2080595991) (lf 8456536160) (lf 2080595991) (lf 2080595991)) (lf 57730333810761) (lf 3252619) (lf 94569274867756)) (node (node (lf 1044931881915957412) (lf 7674737322161552801800) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 52232775720983) (lf 3293511) (lf 117659019493462))) (node (node (node (lf 6198790635083801870468) (lf 8486340043499488362550) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691307031) (lf 8191327228716233981974) (lf 3691307031) (lf 3691307031)) (lf 131407277777063) (lf 11275395156)) (node (node (lf 46732801155093) (lf 131948912148552) (lf 46732801155093) (lf 46732801155093)) (node (lf 14161584323) (lf 8781623070961850581072) (lf 14161584323) (lf 14161584323)) (lf 62129856913457) (lf 92369178148888)) (node (node (lf 11208532131) (lf 7305541231908302716936) (lf 11208532131) (lf 11208532131)) (lf 1695823) (lf 3211543) (lf 864791195288076342)) (node (node (lf 95119232770189) (lf 6272559594774731063308) (lf 95119232770189) (lf 95119232770189)) (lf 122609976631447) (lf 3473749) (lf 810742497637990444)))) (node (node (node (node (lf 1106053) (lf 94566456393772) (lf 1106053) (lf 1106053)) (node (lf 1369155862660481040) (lf 7969849200743446724620) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 14564384921) (lf 3506535)) (node (node (lf 9961593097067841011718) (lf 963870382527004726) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 171528109342744) (lf 8191237165519779430438) (lf 171528109342744) (lf 171528109342744)) (lf 13282160193960349040712) (lf 100064618512438)) (node (node (lf 118209782145171) (lf 131948912345164) (lf 118209782145171) (lf 118209782145171)) (lf 98531217785703672605851654) (lf 1859763) (lf 11275321372)) (node (node (lf 1324087979878400006) (lf 6125012661583527231496) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 16040845519) (lf 3244331) (lf 105564391587904))) (node (node (node (lf 872488965) (lf 8486367063997741006900) (lf 872488965) (lf 872488965)) (node (lf 8855234388183685070992) (lf 7305658333195195957270) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14967029966) (lf 3252619)) (node (node (lf 5435957257) (lf 8486367067296275890234) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 7305793455477668479024) (lf 69823350956087) (lf 69823350956087)) (lf 876589) (lf 9060728904)) (node (node (lf 10268876937) (lf 8456585300) (lf 10268876937) (lf 10268876937)) (lf 48933703852103) (lf 16577798361) (lf 1080981565829988380)) (node (node (lf 8486322024707295297670) (lf 7305703361494888349704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1761491) (lf 3244351) (lf 117659019165780))) (node (node (node (lf 581639) (lf 1035926877187506228) (lf 581639) (lf 581639)) (node (lf 3557187621) (lf 7305793441184017317910) (lf 3557187621) (lf 3557187621)) (lf 61029942616135) (lf 1035911486239457304)) (node (node (lf 12013707411) (lf 963875880487796800) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 8781623064364780814404) (lf 1581121) (lf 1581121)) (lf 13503584177088541573198) (lf 126452897726560)) (node (node (lf 6375596055) (lf 131949851967584) (lf 6375596055) (lf 6375596055)) (lf 99135754527527676485877828) (lf 3178761) (lf 1035922483570327596)) (node (node (lf 1400875) (lf 7674755336560062316552) (lf 1400875) (lf 1400875)) (lf 65427317907527) (lf 3490121) (lf 131952670539872))) (node (node (node (lf 756688309946753158) (lf 8486367065097252634678) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 100617327796375) (lf 7969930273233320935450) (lf 100617327796375) (lf 100617327796375)) (lf 131407143526599) (lf 11275427940)) (node (node (lf 99516071190661) (lf 1035945568885194824) (lf 99516071190661) (lf 99516071190661)) (lf 15235342531) (lf 132507192074449) (lf 810731502521712664)) (node (node (lf 11476983971) (lf 6124985639985762959368) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 3326231) (lf 963870387090407478)) (node (node (lf 96768634470540) (lf 7305577262904345001996) (lf 96768634470540) (lf 96768634470540)) (lf 135804653068439) (lf 3424599) (lf 7896026213243641315372)))) (node (node (node (node (lf 1597573) (lf 1080958476085887020) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 7674737324360576057356) (lf 106114751783085) (lf 106114751783085)) (lf 1663131) (lf 3342697)) (node (node (lf 1695889) (lf 100062269800502) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 8560181054193896308774) (lf 34638576050203) (lf 34638576050203)) (lf 16175145191) (lf 1035927978913873974)) (node (node (lf 963870385950048390) (lf 1035945568885194836) (lf 963870385950048390) (lf 963870385950048390)) (lf 127007486173379) (lf 8523800679) (lf 100062269456412)) (node (node (lf 96218610196643) (lf 7010510420318724866056) (lf 96218610196643) (lf 96218610196643)) (lf 62128917192781) (lf 3178801) (lf 11275075656))) (node (node (node (lf 4630814725) (lf 98961684234292) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 8560036930209727168534) (lf 3691421747) (lf 3691421747)) (lf 193520556769360) (lf 3416479)) (node (node (lf 1187977) (lf 1035933474257174592) (lf 1187977) (lf 1187977)) (node (lf 69823216672799) (lf 8191327243009885143088) (lf 69823216672799) (lf 69823216672799)) (lf 827469) (lf 7114162187)) (node (node (lf 972861642219094152) (lf 1035945568885309526) (lf 972861642219094152) (lf 972861642219094152)) (lf 48933166964745) (lf 16510681304) (lf 8456503324)) (node (node (lf 97318121824393) (lf 7969849198544423469064) (lf 97318121824393) (lf 97318121824393)) (lf 1728659) (lf 3408193) (lf 11275157588))) (node (node (node (lf 1630343) (lf 8855401024664405458996) (lf 1630343) (lf 1630343)) (node (lf 99517816152213) (lf 7674737329858134196246) (lf 99517816152213) (lf 99517816152213)) (lf 108203214782563847118798918) (lf 4832067595)) (node (node (lf 14161207443) (lf 1035933474257403968) (lf 14161207443) (lf 14161207443)) (node (lf 12953567408) (lf 8560226107782356140102) (lf 12953567408) (lf 12953567408)) (lf 131957436235982) (lf 7114358795)) (node (node (lf 1573016) (lf 131948912394340) (lf 1573016) (lf 1573016)) (lf 99740291179273090748661770) (lf 3326217) (lf 98967321411636)) (node (node (lf 6862972516324592599178) (lf 8781587002582412951560) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103367511405016791359471638) (lf 3342667) (lf 11275321444))) (node (node (node (lf 614411) (lf 1035927976699035702) (lf 614411) (lf 614411)) (node (lf 855784546461073558) (lf 7231916401692590342182) (lf 855784546461073558) (lf 855784546461073558)) (lf 135805726941351) (lf 131952670728304)) (node (node (lf 1237015) (lf 7114358856) (lf 1237015) (lf 1237015)) (lf 55531042054213) (lf 132507124957392) (lf 8855301930079440338968)) (node (node (lf 15235113123) (lf 8781316786604770230280) (lf 15235113123) (lf 15235113123)) (lf 6375989319) (lf 3391773) (lf 100066833285174)) (node (node (lf 11879702695) (lf 8191020978444014092300) (lf 11879702695) (lf 11879702695)) (lf 9076798002144061571222) (lf 3277151) (lf 864785693166534700))))))
set_option maxRecDepth 524288 in
private def p22858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189c2d845c58c7a17122c1c63d0b05143631a850c8c5f18cc286454b8c5e143200ac54b0029309614f815105812dd602a8b74970f03440298b86817b0e1c05e4bb780ba2eda1d9c08507652bfe02f8afe9847031c58941af80ba06ba1b1c08706c506de02e81b6836701740d941b180ba06c20dac05d0369079e04281e683bf02140ef41e1810a07820f1c08503c52bf60428afc83cb02140f2432780be0c9a08cc05b0231047602d811c823f016c08f407780b201da08dc05b0235052604181488653017c194432b80be0caa192c05f064914e6295853896470bcc5914c2181862c3260fc04516312be602e8af8983b083c5d845938b26076a5dac05b1769306e31385b1052d30665bd8be380aa2f8a60bc0bb011b02040464c0780b6301a2bec021005e0c9a0f8c07b03e10cb602f832c83e305140ee81f10af90ebe06383ae8b7718042dd4bc7816a2f1a60ac125029e304e137858e947309ac1368a388bbf16f42ef41c580860712608c083180901ce02c8072981f07ac3ac4c0d82de0632605c04516012f9602a8be48acf02fc03840978ace025a5b3c05516cd302606483870155301e0988118980b0324601c389015530060e5807297ff13f42534bfd80a22dba5fdc4f1074d2fe61018be097ef03145f44bf58b8e155a5f9c05100fe15445eb40bd80ba02f25e6c2e71799161e2c3809697e317242edc63d0bb52fbe04281fd01552f96135819c8ac3014404b85610c76155c034800503252e46062815c886b150c21a45cb812e2e440844565812e15842b2863b0c6e155c2e58be506292fb658583a886cf0d9c1d34beb89e22e8a5f4c05d03fe02aa5f3c05117cb001c0344be384d62dd25f0c0c501552f7e139858e97bb09cc5d54bdb8676153a5e5c0b506f22f2a5ebc37100a20b9c5eb4bd980a22f5e19d831697a32f4404b45e18bc20e9a5eac4eb04352de65bc809697a702ec0554bd18aca1564034456b8ad6025a5e7c543058d2f36256836097970d042a7c0510a9d2f262b080968327064c0cc4bc7824a163a318c63f0c6214323b6c2b50ed92f1627e823a973b014401d806496ff15642d1458f80a215d4300858f032e003c0028b7e8aeb01442ae85751739161e2c3819a9787150c16245b98c4e16e25e0c1e904692d9e068814f00fa0a7c139814316ce2efe5c9857a8b3718042cd4bbd840613a25ddc05b07ce046a2e8c5bd0ba12ee627c823a8ac7158c04b4b6781a2041a2ccc05d16cd076603e81d883e3189c2cc40bd88ea0caa045c081017a07c40454bb783fe06ba5dac0d3025a04625b3c1ff16cd15a62b48096966317ec305864a8bd718fc2f545938b262cc41094bb38a4210ac2a44b6d81762db203ac13100e92ec61c580aa975f18ec2c94bad82d611740ce458b8c6e162a2acc6370ab12eae02980971722043a5cdc0c702c516562ca8b9b042d2e8e5b88216811701240454b8f80fa01540b58ba303b616245c5c63d0b29161e5c7858a8aa701545d145518ba2025c2a9856a8a9b161c2c7854d0aa2155c2e78b8a9753159404b454f812e15842b2854d0a9e155c2e58b8b971601a25d3c6370b952e962c786010b9d2e8e0b5819897430b9c1ec831c973f04945b7457180a602d409280970ac215942a6854f0aae15c45cec0650006041a586c04316192e6e31e85a09733010403a4b97810e2e561c280aa971b2e3404b4b938c6e15c25c8c571171f18dc2b24b8d8ace2cac08345a78aa2169a5c5c007062d2db60408b6c8adb18ec2b64b6f80ca025c5b785569713189c2be4b7b96f6161a5c3c14f020d01c602c8070970b18ec2c3406f80b201ba2bcc63d0af1171e31d85c6970708045c0c2dd05a12de65bc85688ae715cc313858c96ff041c0328b7d8ada2dee31d855696f3065c5bbc5510b1d064e2c780970aa215a20c5c18b003a064a5bac16b032d2dce1098b71812e167c5b7c63b0ac12db6023808a96d7027416a4b6980ba082c5b3c16f035d01d602c807496cb0174105816f03612d8e0bc817b0a352d86251853a96bf045414245ab8c7e16aa5aec52506260f6a5adc24304c51906297853c8aab19042aa860308792d2e5a5843c96b305cc0194b57887a0ed430385ed07892d5629684170a792d4e024818c96a3148c2a44b4f815210da5a6c24504c52d2e2f5863f0c092d261da83c48b0316042f6c6390bd92d1e1c480c701552d1624f8b438a5614ea29cc49f0a712d061ed8b3f8bd217ce32185f2846708cc11280aa881f14a4207810507b90ece10381de87570eac04f83b2967b102c59dc3b507852ce600d802f060d2cde15482ab010a05c410381e0966b0fd41f680e4838b016406081c500dd2cce10b8587166318ec2cf45b58c7616d2597c09f02b92c8602f8b20965b1734595c6270ae52ca61938b2788d211c428d4b25848a09820bac0a3014e00ca0b9c17302ea146a591c05f071a0c92590c52b0a5a0cb258bc059018e2c5a58fc39701552c76295853e963702fc098815c963302fc02c8b17827a01c258ac0d301f12c4e1c483b09623129c587c52b0a792c3602c81c900e52c2e2e3863b0bc1100e07a818300650ff6201851107f92c261c38b0780be0bac1934b05870e0ec2581c059018601ca580c059018601c257fc38706492bf60bb81de8c1b18fc3064afb8c86190257cc177040a06da57bc31306ad) (ReplayFast.packedGroup 6 0x1a5c34a805f004a005c34e830b05fe2b1a535caa304de29aa24cc5cf0c3a126268bc1cb00ed345600e81ae9a27156c2e6833b062a001c0334c13824a304a688c54d0331343e0f3824b0551343617183310629342e0b381989a13305c2f24d0782ea0c9a682c47519e1340e04f813302c5340604f809d09d133fe5b181ae98e30b6410d4bcf82b22f3a48bc14f01a2043a397c05302ae15a2096c12d02351c7606f83f1023d1b9e0aa810e81df12d4259891681db03b438e86e701de1cba38ec0eb01e21c1a076c6f70e3a03b442a4a8d80b6046c01380aa94ab01740d880290155160629a83fa878f05342c083c6948331c40344a0d94aa09ac5204a09951a28341b28a08951b0da41b58a5a8d0b29441378a8c8d071a143414cfd8146021c0418511086e109267dcafb0a8d1af628685f107851a1626186bc8d071a0c25f86848d7b130435e4c9386f2324a67cc081010a08b40fb4cf78b66157267ac20502ee06c217ec1ff02de06e40d8417f8f761eac17e879a82fb05f40bf851a99e701f42b44cf182de06f40d84bf186f20b9c18e8bf106c133be1be82e708ba0c72676c0d10b9533ae03f837b0c4133a60ac8ba8824f049c0864433887210ca673c2a50291339628f854699c70e541954ce189fa2c120efc1fd03da05c40ef4cdf817e010c0374cd780b6335a66ec30105f61aba66dc36906ca27d266cc9fd024e279a66bc05f07f9335606380bb13f5323e1b9833b191e0c6a669c4ad0b29334624081b6999f12b426b4ccd810a081c05540cd819a03444f4498d932a12b44c645cb80a6172a665c04f0065332622485330a35331e0b481eb03b533161c08457062d330e054809f036200740394cc189e2086a65fc0db023d32f61f28cbb87260caa187c38d061d0b36152820705990ece15283b2947709b451d4cb9876a10241e245ed876a17b25a5c3b5081210ac5a583c4996f10ac2aa8bb28c8f182432545ed88122ecc1e285ed0c8d03f6289826281f703f400d80fa996b081c169430f85e60c9a182c305003e0c3a659c52d0a7932c612282aa995f0ed42f583c2880b14d42024cad8a6a0a0a655c535022a0a0a654c5eb0856181421d4ca7840e0b42652c5c50bc5328e12282a6994308b42814c9f82e20782544c22705bd292e302843c9473292c51c826f1511327610382a505a9326e02a85cf174e2ddc5d4800b0331326603f837d0c412f4e0408bd288c3118464ac6150c5d29d614f82c6945f28bc0a78c94945f28bc516815714e928be0aa815102b228ba64bc0c702c132560a9815114a1324e173834119230c5c647cbf500d1323602983d90c5a2cb40874c8b807a02d41a680689913322455d834b156d322619a833f1571292e51c8a4a990f036c6034c85813e02742724c8384da041a640c235047213e40e84c7f81c209140a44c6d818201146364c7d81aa052263dc18b031a091c1314c79869e126a2cac1eb02d216525bcc55700d111f603d805502a22de223bc47708fa146a63bc0c518eb04840b142f585ee0bd428d4c738ba20c52638cb7b033131be1c3832698db072c0394c6b808a0c22634c395064d30fe61f819c98cf090c1304c6587ea04c46264bc581922f12631c55f0bce0ea2614c16b00fa01545d485690b16166c6144c61840613e411b4c5f80b602aa62ec0af006e019262dc0a907593166007814482870a7c0a8814298af08046024c5581f203f406b826098a7034c08f4307809e0c1a628c05b1839313e22a8326989b046c01783249897010c0394c49803601c2143c5a7050d311e1cb8c2c988b0bac1924c4384d2066a620c45909de135258fc20f163d30fe5d2831a987b16c42c64c3b89d6129a61cc3f5064930de1c383ac986b0bac1f28324986700c41844c3186a201b2599c45909de2ccc0cc4c2f87b2043a2f0c6210bc130b610784e698570bac1964c29832e0774134829b0599309e1e584550659305e2ac806898130b8c18b4c01809202325f9c20f17b30e5405545958b2a076a5e6c20f05a52f2e2fd850c97930a6c16b82cc8b2701f40f581690b25159e0218566975b0b5c0af4ba1818e05725becb7d00c90bc605d816085df0bc4177851a9653012460b4137817e04dc020806e8c87182421d463f818e0eb2143c21b097a084a13fc27f0a260a1a31ecba5062d064e02a81928b0f01542c3463b80be2ca231cc07f179518de1bc8bf28a9b015c2a6440381ee100a31ac07f179910d61c184348c67015c5d6462d86f62e82315c05f180118a602f8c088c4f0dcc5ec406980a201a2032c05100c901ae028806a80cf0144033406d80a201b20a1c07b0285065e02a819683b701f40ed414580f6051218cc05706310c5e02b831686bf01fc1af431580ae0c5218ec05706390c6e02b831a833b01540ce419980aa06620cdc0550335043e029810e8213014c084410b80a6042a086c0530219041e029810686bb01fc1ae41dd80fa07721b0c07f06c117de31c85f68aff18fc2bf461b8c6e186a2d7c6370b5d188631d8bc8802b18ec00a460b8c7618822ecc63b0bb1182630586088bf7182c2fd45f18c1617c22ebc60b0bad185631686148bab18b42ea460f8c5a183a2a5c6430a9516f62de862a8c3f16f430f45e78b7a179a300c6010c511876300861c8b6718042d945858c0216122ffc6270bfd17f631385fc8b63)) (q (ReplayFast.packedGroup 6 0x6e42cc46b785c60c62357c3910412138a354c5f91a211a9e092806a8d4b05ac0ce40ef81de1a9425d84b912291a96077895f097e246a077c4b101dd1a8e07885ec8d430c0417f87988d3f02540cb857302191a660b381968d27071c0f6869182e20632347c51b05de1a36225803286bb0b941b2835c8d1711b4634468984d6161a343c0bf00ed19fe0e0846f036900fe01f8345089e0c0a33cc0c502c513860b781b689bf137c05484e08ceb143c28a81c116c607fc0d8455180f6015c1e681530aa23432338c04500e119be0608d168cdb11740cc466380b6198c19a833b14b519ae0b381928cd307642cd8cf2859b09a4166466782ae0f64084466380b601644c4865d865e263a32dc4cd08bd196626682b719c9195e05a86210b96155c00180648cab05ac0c94651866226da327c011063918464eb836b12e512362e68ba716562ea400481088913176c2c4430d891a143c244428d801a0c72125c14f19d9023632c830d011a1954125864f0946129432886110cb60a3432b84170cc60e8432e4663804a005c185805f00ba016c36486e10dca1b4417f831314ae09bc54846118496023432c830d0c9e129432886cf0c22195c147869307421a3232dc6a10d35184632a8417061a193c25186590a6e101c02e805b050a199c11e86110d861b2c36a86d7076a198a308c655082e092c32c830d0c9e12942518491080e0e8436486e10dca1b7434382ff0882184412dc25b08a5194635283a10d4d193e04686510cb6193a333c655082e19641868537080e092c02e805b0d9e0a1434686890d1608f41d083b50d26127c34786910cc711045e5465b8242199c36786688ca30234328864f8cb20c3432a84070496193c339866f082e19fc33a86710cf20bfc1da8d1f16b91966186866d094a1aba328c28d0cd517e6009800519210c36046809b18ea0c340468655014e029402e805b1a460b4c35b86950d46194415b8417086e1a12186c24b0a761a7c34c408d8cc6092c0468d230a7614ac34f86990bf21ac434a8a6300ba009400b830d15b2116c54b45f98d321aa435886950bf2298c27583730cb202dc01e80670abe179c66e83a68cb3017402c865b1351023612586630cb2023409c86548d570ed45ae465d89721b52046c08d0496009400b865d061625da343c6d90dca1b441da8b5d167e32e232ec08d0cc6195420386510d5a1aa420b8b570d55023633182d70496023405b80390d0e1b4c033865d0ab616c414c46d38496017c02e833b068e1ad45484687807202dc02f805b004a005c032855b0b620a6414b826f0616197419d834714ad197635480f10cb919663278657894a1964328408d8cc6195432b86510d52105c32e80f10d0e1b3c1318c7f0da6026c02e8059002e265c0a5808d12d51b4e34a80a700b6016413786d28caf198c12589790cae19624bcc655082e25e40538059004a005c21b830b139525e612580a700be0164197843713a525de02f897706760d1c511497780be01644bd832f12f11b76304843c8da710dc4c8467f8946127c33f46a187421a82363c0f912ed1ad601280170615196e02d805913222794137865a8d33017c02c869915ce0d4c4e9469986760ce44f246978a5a14ea32cc6530742196232ac6550496017c02e805b00b21b1c4f08a6f154e2b84137833b0c821a5233fc66d074219fa32ac05f00b6195433986c707fa19c4206866c8cab092c363853d00b6017c1fe80a7014a14ac2978541094a139c34c86550d2e0d4435a86b1099a1ada34cc6990d560cdc53146cf8a5e346a34fc0a70a5a10da32ac05f00b601644f0899107a2274a125c24b0caa14f234bc05f00b62bcc57483d114e1195612586c700b6017c1fe80a7013614ac29785410d9e12941d886550d2e1a7a367c6710cda19a433c831314c51b1e0538cb3086d092e331824a8d3b06742b9810e8cc70484692465b88b61a7a2fcc0a7014a017c02e845509ce17e45548a9d08ae2aaa2fcc5f915ce116457445f988b6117457a424b8496198c20385f9082e194c32d851f0876180c57d8545099a196432bc4a50c9d17e6331824b014e10dc32a84a508aa124420385f88cab115405380a50136017c02e83b109ce2a8c56e845d15e1092e331824b0cae127c32a424b8cc614dc05380a50136017c02e805b00b2009400b8417086e1b1c36783b113ba2b7434e827f050a092c18582d115a20b5c01e8335052e33dc03546cf894a127c33c46c7814e026c02e805b004a005c34b83b1093e1ac436386dd06160bfc54b826f14b91a5e02e805b14d5198e6928417080e348c5a186630d2e1a7a331c0a7082e10dc53184070a76144c28e852b0d9e1b4c18986d70d8e10ec30285eb027232e4331826301e21a42369c4070d521ab421d86050bd604e465c865d04c603c434346cf814e10dc02e86d30d961b3c21d860315f6151422e84571551298e02f805d00b6298c1378a9c9a4f190c2a44d2581360572321c6430c95348e297853a9a4307b411a4d1f967e0f0a68dc05d00b6090c14246678c9e19ac14786668cab196425c86548d2f1a5434d86991a361a5a68ec2ff152117e633686790bf20c4c33845f98ce219bc33a83b505fe2d741ab85d50bf11abe35a84b90d5d2f2e2928bcb16b9346e1da8b5d087634662f986028d3b1a5434c869d06261a7c25186688d3b) (q (ReplayFast.packedGroup 6 0x1c4a1adc6150c91073e39c891b0e76147c22084b90e7a08c42528507039e14ec2a081d50732185c296840700c21c9c2eb87310db60c4c1ad41cf92361cec11884a5039e140429d8195098a14b4233872706261cc236dc49312361cea36cc04f05d91b5e04180c717291b5605c8bfa8d9701445e846c788ea2c1a361c16f035d00fe1b2803e8d6b09bc5ba46ad86e60f44686469b818601646014673810a0814055466386f20b9c18a465382ae30ba31ec5250d7918be2f585d289f702d403444058702059c31e43d5816e10fa11ec3b507b5048e1368a86804b09b41358a3c802f08f4046842700ba016401080170d5a0f5401286cb19ae105c3298123024a1b1a1eac23d00be017402d8059130228dc1a08d81147d009611e808d07b21b0c356805f00ba009400b86d50616347211ec08d084e19cc02f805d00b613ec331869b0a5e344469182850db212442518519047a1b5c36a86ad080a1104365852506260f5431786150cb61b6a331c26f09f7295c33986b51a461a6c02e805903a6029c052809b00be016c1358663076208c427d82d3061a283452984570dad295e33986b51a461a6c02e805903a6029402f805b14ca09ac52482d3123608c435686d7092a1b6235ac673014e026c02f805b00b2129435683b11b02297c4c583470d6a295a6c0c673094a029c04d83b10cc71ab401280170616198a6bfc22d0a0135f65ad818e95470dcc5514a7582a229d25e3c26f178d04b6069812c971b014c5c64c8184063202246c053091935ee13586989af315a46bbc5a718e12e9622e8cef174a066a31ec45d0c7a19b26bac347007a019a6b9c58d0ab601940028198849701ec1254d718456087c0554d6f809a2ce407c4d6d8492098a6b5c0c7176135a60c28b24977b2ef427f4d67822e0a126b2c5110a2603926b1c47f0a3534f629a8d3c9ac305bc5af4cc984863322176c08705d934ee0fe81e294b7296c69d4d5f8152027c11a41e582e20792176c2ed0065357625681da9ab7046c1424d59822a2d7c6568d57841606c26aac20f09d1353e1c98326955b0f64125479b8f3617b43cf47898a0e353c28047858f061e2415887968edb1e143b6876e94f32ad453c81eb1559354e06f851a96af14d45ab4d51848e09240194d4d849a35326a7c38b0759353612780329a970e241d64785856e0af43c24d41841a06c232bc0550cad21061cd843e8b0321046a088508503160429a85190501035e06b80d90a3531fe3b58c7f0f2d222e445885094b714c4243498994b6262419d8a569a9302741694d478a2614f25a9c2eb065115162908cfd0a891a360b88b52889311243464d459a5e00ca6a1c031031933f659883dc98eb17ac67e4b5f8a6a2d7a1dcc3b919912fae05c8bea92af106429f495398ea254c4ab45498aaa1522412c04b1819208e41184b1096e12cc41248f191e217b447a4bd980be2f62445c28911151e4614487909a83103441f4d3f8a520f7268ccd19087933f6302864519f933ee1578cfb0bd134f61dc851a967b10446548b3c9a6b14ec2a0852d083133f6290842b19f932d62158cc085570aac65a82a891ef147c47b4953898e254a2e1c38f06c50c0e0b88d34802b00542e1830284a309441534d3b864a0c3269cc39f074220f269bc09902c5094e1288253006534d60fe81e09a670bb41b14b1d872a0c92415c4a31639208e41584bd0972208a415c95f098220aa698c2b7176534be299844b0a3534b610381e086930d3c1a4833d158d1a3e299868e839f129411881ce99fb151467e843a9a570bb41834d2989a2147c2a24d1f8c3a173a68dc01d176d2bc621585448a9708fc293854a8887110c2688af09a2f08c416f4bbd977a141a5aec6090bf617c429083b508562d72689c5330509142e20b852d0a7d0976285825c9a2314bc4064cfd8732245626284fe901b129429d480b9016245426084bf1019245641184c31229202e25a84b3096e202a57ac38515e933de1c283629907127c6414ced8452141a674c2f319c30e341b14cdd8a56123a285c50b078933461c884e49983147c2668544997304e42a04c8f827214f2497c92f12693236064823a990714ac242492f899a24ba63fc2890f0531d626484d112a130d626484d112612f2e04f816096bb0f0c1ed832f08752d5e1dd851a96a3034c1424b3f8776045c2024afd8172178257ac3910a052bce263893295e30c4c22f4ae9885610f2573c0f119712b7617f8b3c95b312cc258894295a3104420488f895630a24456489b8512226a557c73909721cf2555c91d081a23c2490c40d12412106208840910812aa611682de954f05dc10281e68aa30dfc2a8465b8a3e196a551c0b71a252a7605c8cc0952f0154674443386ea10ca538c0b7191d29be0ab8c8c8c6f02dc31b4a6b82a60512531c0c919c129761008be094470554641463586f218d221ac159086918b602b862c8d27013c349435d86e20d72343c13d0d0d19fe0ff867e93cb14b467e49e1841a33424eec2b716a118ae060862a8ceb11ac33a49d3840a2bf24dbcab1155e0cd44d844a189420c9a4c8c133165d25ee22e86a892f30e5c10480aa92ef0e4c61a491b89462d0a372c1ff03691b86016801b031d1b760b781b28da7188400683148da309bc34c46cf8bf20672245c51709151b260cd8b7b00c91a5613786948b33) (ReplayFast.packedGroup 6 0xc5c18a845b07960f441e689ed13ce27fc1068131072e2a3220ac9e5017e01642e78b771b622e9c2f285cf16ee17342fe80bf0b860dcc054839713fe0f3421c8d9f13e2105409081c500de27ac0df89ed08b635ec0b38c3f1b6727cc13482dd05a5367e05c84f507512c2e2d48a0309ea170c05c8d9f072e0e444ff89f9079a119c58586629b3f16a450189e5017e01646cf85cf16ee36c60558209041a27bc4f6816b08b606626cfc2e3017e170c1b986ad1a1a0c5c4f383cb08b604c4546820d13d9170e19d8337065e36744b345a1880a367c4b3459d83d6085a183c33b0702189c5eb831b060e27e421685c313fd0866256807d198e07ac2ce8b8b0b7a16842b18ccf0572086268acd1500e536be22b89f5131a0ccc6628d1b9a3e125a605c1bf1a3601ca2eec45705ce12b431a8bf10bba0f641e68ba713ce27f46628333068227d44b381351815195603e86549a67066c2c38b85000234ca30ccc2114021864199833d1b3918666108a0109de11741c0849b0c32171c5c283171b5b004c3364dab8b52280463289671b5302fc5864c6581722e3e19d897a966707ac5c745e186f20dcc4fc89fb010e1a6a0f1c4c50922084459981e30a021782599c39309de116459989e9029e31944f34b33966627bc2a985910b7a13542568da5884627e230fc08f08b2154c2c885bd0c3e33a62568ce913f12cce02f8393017e333230fc9e518820e041bb838313ee27ec4ff805f0c3e05ac4f78207168d187e2778459166606642c8861f1b49078e27784591a5a01f403d800b13de27a459982a5040e07a40f14d2d80aa064c5d1816502d607a469689ee97d705640a889ff084627a220dc41b13fd2906000800b1481188e22a839300be120423689ed140227943118b47015627ec05f896706a6369c5f589f89b4f01fc1b8856097d70e4c02f846d1402279431180ab017e259c24089ed16460fd45e3cbc713cd188e2368a01090227b422a820f041213744f989ef0aa6162c2d18c2313f613d463845e18172308c4fd45d793ce33645ef45c3871e021c02e85c3084600bc4f48151029e27cc4f3820b04f202ac169815b02310c1e17389f905c627d40088007001a0b8427880b906e6015c2b580970ad217842f385bd1712166c25a84d508ba27b42eb89ff084627a4183814513d60a6c66389ef13a607a45f545d7817213c41d4843913fa307c36589668b5313c405c85a9042e115c1b98da70c46175a6d3c4f1017216a410b84570672186c6d2c4c1092d16a622b833909e202e41b985a30b3e16a45d3860b0bce331418d84d907520b84173842b13f2170c4ff4da393e213c405c833b1b3e28046d18be78b9e15745f38cc49b47115c6d0c61d0935367e05c833b12f627b42788373037a27ac01d80690aba157c2d385e7042e130c36a4405838607244f689eb080a0cbc19b8d9d93ea307c4fe4d9b9b36047408c83e7003627f419b833f13f62c044b34d9b9b3604c44b34d9b867e366609989fc8c4b0ddc192832707960fd41f5845513fe27f42a1815909b210cc2ff86249b2f117417183810639128625083b093b70ddc05b84f118c601b24e4c9db13920cec56749db865e0cd44ed48b984c22d6c45bc04b01f122be45b88b9056222ba437c8b7056e0ad44374d9587d20f8428d4d9387da0fcc5b14d91836a13840ea4a2787f2146a1b5cd8f144e0dac4fd4d8f86da0d944fc4d09816e342423345e386ca119c25685e30bb60d7a233c36508cd363602280729b1733d417e81f88d0b172c24680110629009601286849b1303840a447fd89821ff247bc52111ed31d61da8c750785361e1a28ada8103020404281f89b0b144c28b84849b0714bc29f49e58922279429d448b8a26122a07ec0fd0a7526364f5844f13e9260e4c68982933b267425689ac996302140418cb0928b12e44a24d81913e12e445147e989821fa26b0c4b910d9356625c88308def33e434146f58dee12fc37a4d5182ce067239fc1cf0e7d34ce2ab806497eb2fd40354d1d823200b40db4a538172294a67ec48f19fa09d428d4d17835e05e41304cff87ca2c8a67ec20b19fd30ce00e8c3299af02fc0ae4bf9872e2fe264ac05100a6015c4c54c3d816a13d410d4a8f951e2e72617c3b50a422ecc215840919f9300e59d8b41876a2d02357c4f90d5d2fee135819a97a302141048d6a916f239c45b82bd10ed25ee1c0897a972b08240f34b7f870e0caa5b8c4a50a811ace25686b280cf00ec0334a43841e13924c2ca45130a0cfc5214aaf8b4e084a547cb7f042529f625e84b91005295e1c28d32941f01f403d8a0e94a72dc454e4a3f93e227ac2c989ee947b01f40f58b72940b09ac502473994fa12b4547412384de048a396cc070e4f006c03a472582ee08140d74723818207fc11d471b81b6046a38cc38d05e60cb20c5c18b181a1b6e121804b04c5198622d849989320c5a324cc9b062e185e00680130325175e25e84b709a9136e1c184da88cf0dc41d3445f9aa200cc07a82628523090c6b08d58848309ac6bd8c3d0521073e38981cf04821c6c0c286170e71090639287130bae1c8c12084670e7a08c448d84a50e7614ec280851f0a5a131439887270e5a0c4c1da873908821b6c64a845e8c2f130438c45d78e4a198400b8aaf0462129468b85070a020b246b5446789721ce20e7c725039e)))) (q (q (ReplayFast.packedGroup 6 0x176c1ae467193d6059c0ca80bf0ce204c420d89e7032e2ddc397469d841e1a2c1ca802b015518964f2845b08b227dc5f98a02883709a405f89ed04de279c60381311891100650184f106ee02e422a80a9079610044f3805302aa187c4f6820513de33cc30084d509b212b42a1841b13f1187e0aa805304e614e45d48bab0b16003c0ce45398012002c34e4401864218920f1c4f115f9049e501809d06ee0e041c189fb13ee27fc1f28539162502964f3815713fe053c4f4809508aa0f2c0b589fd024e27cc10089f1041e280c29880a9014a02842008321084627e42568b3313d605cc01980e10c7628040f1861f06aa259a093c09d02aa09cc0ce858d16560434093812100e2259a033c45513fa0114027896713d6336405b835100ce155c5c28cab13de081468589ec995727ac22a81d7179227b40ff81a513e207cc0f5874e994b279c643c27913e530fe13c811f01ba354a5e4c16903312dee5bd8068951f07ac5478bc903b1119e1e583d908cd30860ab815313ce27a46438b578bc2259a59fc20b005a038459f851b16ae14c40db4b3f805e00b4041820b00ba11e40db8c69167e340458f4c1b93ce302e092810c96370d045004b0b892214fa580c3f513fd2a8e60989ec8f331a1c4fa8cdb13fa0d0c3cc46d187962c0455184591402308436889ea96031634595826f02192a8e137819a8023004400981090ae60662398c5cd0b9e2cac5bb8109001e06622fec47519860c9a209c45508b6139c27c8a008183016406080aa85d30ba44ff43c786763352174c1150d92171c0908cd502660cec4fe8439079a1cc45518d0d062a17f417483c708252a361068177083e343a47ac07d17511c9e16c869f1836156a364c13112ce02441b78115024209a436489fb06e60dc41bb89f713f2280c622871913ea11542408d7513da155c5c2819a8d9304c44b3809106de045409086c913ee0dfc38dc43713fd1b261348c4516fe0c944fa84550a660bd401e82770d9227b2356c13317750bbe1778cca8d3f01745ce806513d600d40b7803d00660bbc4fa469b824204ac5dd89fc8cdf04f466b466184f227b2227c16701720e5c1c889ff089e27e209ac13513f9113e03f837300ae170c22785cf174e2ddc5d4819702ae054c13489e7190e27a2227c2e7089e0c5c22d8a008bc3170c02b89f1017200ec03485570b8e2e142f089ed02ce31940cb8a0304d20e5c1c889ff13f233ac331815702a60f2c4f38cbf13d117862e189f1017200ec034855f0bce15742d385570b8e0dbc2f084550c9e280c1cb839113fe27e403f866307960f641e689e713fa04cc68e871b04f227a44f981510d95193e4f880b91b4613c467a821703d627ba2f0c36f01722f5c4fc8391140613c4183c3070751168605f8cd512ce170c01d85c4893300ec6494467823e279a202c16f037606c21fec37f0bc227fa0dac06f13da02fc3438d8d13fa27d4094826f036a27ac61089fb0d5a17342e78b2b16ee042c0078196836b09bc09481670d321a7c2c885d11a1901be10880cd140602fc02c8311041a11bc0e18cf5036206d4678868713de0074014824d13d607cc4fe806f00ea07ac4f383d10ea60ff458f8caa819b101458d89e708ce27c424c81210b4227b40e184051636279c23389f1093204842d089ed027a27f41c080bf1b1a27d41988d0d0b9a2e9c59585e5019a09a413689f304163452066c05902160434066815502ae020c4f989ff04161a6c05589fb071e363c36a45a187021174137819b0b1a164459585d10c9e042a233c405070231b40e589f50d0e27f41988d0d0b9a173c5d38b2b16ee1794337812108ce27b422e826f033a003c085446798da27d40e580bf08ce09a46054467817e245c08689e9011e05540ab808317d227cc4ff82dd071e0e2439189f913f613ac2334499817e19c44fa82e309322c0403785a113f5126605f867113ea101402189eb093227b40e180768933365c22e85cf16ee342a202c0bf079612644f38131080a19c417189f4880b02fc098811b00362c04037840513f5113e17383790cc60c5c1e581c5140611744f681c30d0e27f41e889e702621c9c08d41c58796071424c844f13cd126605f83d113fa04f40ae444f817e04c408d871b023a2a3400d89e904d2080c1078209041a2c044f889f313de27b44fd80b902d611f20e2c3cb072e27fc1e683d913fa279c09e811b00362c6201fc2e30b860dcc4f28415038a113c4f880b909ea126422d89ed041a19841c889f908ce329401f4661817e016405545c5816e01a224ccd1b062d071620a819313fa307c4fa82e3027a02fc2e18373038a263433089ed037e01bc00e8d4108aa126220ac19313fa307c4fa82e3027a280c2d484ed13e207146d74193817e01640c989f505c62c2c61f89f10086105450184ed1b5d10564c689eb13ea0b8c188840713ca170c1b9820317f227fc1e683150b92171401f89f90722317c1fe88f48327279405f8059008a30fc006801305ce27e46c184150722064c22d89ed041a02aa0c9c0bf0b8601641b9831b07960f441e689e713fe04c438d8a8d17f22c7c4f4820d13e227cc0a889ed0172064a6c1c4070922170c1b98a0308ae36c418d83cb07a2279c0988d83023936c627684571b6130fe2e18c3f1406115c66284ed1b63173c30e8c78987f02fc2e18373082a) (q (ReplayFast.packedGroup 6 0x27bc500807d09da15a430084d5095a33844fc40238e4600a4011872d00fa01fc4f789f903fa0e345f0498d970a155c5ce472d80a60ddc26781651752162c137819c8e4700a4011815702aa27fc4f9839314b9198602980550cc2279a368c37707020df44fd89f713f2021c31446cf838228044f28bf7072a02e44fb46ad86ee2ea223ec05502d601f4267826b08fa2dd44f4858b152e23d44ff815513ce036c356869b186227f235bc9ef183227ca34cc45508ba27b40e08cf48d0f133c1cc89f906d60dc41d2467f93ca2802338c203176119be2c88b850ba2155c18b800700d518960998b9a8b2f072c0df830c838b0cec26783810b2e05640ab815313e6279c4f4820105ba020c06681c508aa18944bd89ed038206e430dca01017227aa0e2c0c504020cec26783810c3618944bd89ed038209e450081c5036d189606284cf0cf208ec09984eb13fa0f3421c8bed0635186e22b845d140227b40e082790dc9165e19d84cf0702015c03e86210aae186c312845d13da0bf42cb462580fa0e042678bda8c37133c19d84550a9d16960ff81c1046e0e3c0ed89f917ae17242ed85a50bfb18d44f745a5871e27e45eb85d10abe0cec26781ed0b2f27ac01d80688b0727bc0b28d5c83b7133c22a803f12ce0cec2c189ed03fe070417e8cf514aa06c411b89eb13de0e5c1c7816503d200ec50189f9095a076c60b85968b07115422e8a03072e080c271457780fa07ac5d1448d891a0c52279c3cb064913661f589e6899f02dc21744a1940627e4179868a893b05f40f3449b816a10be01f896688370cac4fb441588ea06c2209c12512cd10162ff85cc87fb04944f343a787020e0c1be89f713fe33fc4fc436787b20c6a1aec1ed046d0d3e277821a868b31144fa433d80be27940558ccd041608044f789ed13e205ac31281990b2216f46748c4085030dbc1c98387071a13644ff89fb13f20d4c05b8da7085e0ea20e2c02d13ca082c0bd817902de09e462f89eb023e04641b7803b079604840dd89f70e3a289a0ddc45706822fd418d41b5872e10da0c9c34108b61b3a066c0c518bd02e61b9803b06a617142af85e70aba187405b80b9140613b422b83a7097e125a05cc37300760d4c2e2855f0bce02dc1c889f909e60d9a03ac20d038607040de846f12ce27ac03a89f70bc201de10684e680eb11bc106839509c501be0df81c313e216a450040598b621692022c26d13cd010e1e58436807f010c01f84070a81010e33789fc807f01144fb80cd007e280c4f9804313e2072c63682030d0e27d44fe833100de27b413580590e5a279c1e881550ce215dc2e886b71a1a0dbc209405980b209fc09880750032006c5fc8281023501be320867e808b02fc02289ed038617f400f8072808b02fc58689eb06ba27cc02281cb13e209ac6bd82d90b1a16c403b8a030d16007c0388b19026227f403789e680ef02fc58689eb008a0d744f98d7b0b1a16c40e589f105b209ac03b89e7099e01bc4fe4077817e2c344f5804506ba27cc6bd858b0b46072c4f882d9153a27ec1c3813100e2007c250406f82520a5a022c35d13e6065405f86871b1a01dc03989fd13ea0484098801f13ce09fc345827302aa280c3b8834313f61b4457f4043819a01bc50189ed008627f42c1804506fe0dcc4ff89fb09ee308a022c0bf1b1a27d403789ed019a280c0e28d0d036a173c4f38b770089010e2c18686807f0334501803f13da010c0e481cb13d627c420d838b089e27ea021c0cd1406083c1fe81c5007e27b405f86871b1a27f44fa8d0d0b9e2ddc02189f1036a279c022c72d026209a466f869913d5010e10782dd177100fe05f804300e6010c10580bf00b206ec0df81c313d627c450089e5017202ac4fb8045071627ec01f81931b3901164f280591406105422b84ef13f62d1c58b838513fe27f44fc833d079a198c68f849a8087082c02c8019008601144f589f5068a06fc0e189f1140202e44fb82e3007e27ec6b58a0309de36ba1a2c01d041606c41a28a0108ea11bc4fb80cd14050d1602289f5008602e44c689f706661e8205cc059017e279410580ab070e27ec1ca8a0309da0e344fc839313fe0dbc248872313e2141405c834f13fa307c4fa8cdb068a23ba1a7c34f08720ea42f2861b093a31e422a8405131a0bac635472380b202fc4f2820b01560e541c3849105ba06fc27f872286bb0d7420d4afd93e6274e16e86788f330c3c4fc474f869a1a7619382eb13e915d61f28436899f055416c866f12ce02d4609812513da15d42dd85a7058a0b04109821b053607a427589d313de01f42b8836f099e280c106848109cd19c61e881290219160e05f8b0d13d635ec2c585a30b122e2c0e589f105b20334501858313de082404280bf00b22f444fd844f0155160e05f8b0d13d607ac66384b10429106e05f8b0d00b233342c181cb03e6106c4fb80cd1406083c34180aa8837016405f8ccd13de2c344f58583039627c40b381950836065c2c48b8b198e1a7450184ad13f2128c187458380b202fc66689ef161a27ac0b380771b1a01cc09889f5003200d44f38a5d04de27c40f9819703d616243a7858303020bfc3a8435d86ba27b40e1847519850d761c689f9070e27ec1c9836f06ba27c463681cb0f310d7605f8b0d13d6059c0ca89f900fe27fc4fd80b90ce227d420d81970b12) (ReplayFast.packedGroup 6 0x2ddc06689f3026a036c4f4807b018602a40178c3909a50336054809d040e27bc0b5866d019a27da09ac0c30152027406d89e901be03740178021004e02540a9815113fe27cc58f803f14ba082c501896713e227b406689f718ca04466a589fa819b0cf41fa8a01164e0cb2061c0db13d200bc088830913ee030c0a98c3913fd030e0138021022202ac66a8135140603344f884f106ee02b40eb89f3018627b406d89e900f610cc696447787ea2bfa219c30913ee04440178c4e861304d450180270042044405580c313da02b401f8cd50553170c4bd8966826b04440eb89f301be03740178d5508aa11dc4fb813506c627e209ac0270042044405580ad018627b41bc803f19aa170c35489668223030c4f682a9022227bc1b7805501b627a403d813513ee0e4c1c6839513fe27e45018153095a15ac2ef8308826b10cc4fd80c313da0aa408889ef06de015406d89e900f604d45018397072227fc4fc815305ce15ac2ef84ab06c104d60b5836f01b627a400d866d08ba164432a85d102a604d44ff82e7071e27e2219c2a9022227bc1b7809f03ae27cc06189ed01b627a4013838718a20e244fb8a0313fe11740a986548553036c06f84cf0bb904461b780c313da036c4f4811102a627fc1cb8393071200fc50189f713f6259c22e85c30d5104461b780c313da015406d89e900f6006c04b856917522e245bb8ba70552280c088838d070a27dc4fd845d1b5a04d61b7809f062e189c19b8967026a01c2088c0db13d201ec1b780c313da015404b8b890552280c5d48ba7013e032c00d802d13f2079c14d8a6b13fe0e4c1c489f713f611741738bd7062e259c6cd811100e10c261b7802f00360d84172830913e90aa6065802d072e14c44ff41d783ae2e2406d89e9055e037401682a902a2032c14f814483af075c20280db13d2054406189ed00aa01ec06f80dd005e025c21989ff08f60dcc1b889f713f20fd423b871888f7075c06d89e902a201ec06189ed00aa101404b802700420dbc254443386fe27dc23b8c68880b008401380ad099e02ac1c589fa83af030c4f68021004e280c0eb80ad099e02ac4fd838707120e144fb89ff13f210141e6899113f90aa615489ee880b33bc202843483af280c06d89e902a2030c4f6805500f611ec24c8569012e2ea45bb85ff174e075c1e5843313ee117418e801317c910ce1e580db13d2054401783f507d627fc4fe8543086631bc4fd41d781b627a403d8151018627b402a84990ad22ddc01781d708ba0ca44fb41d7855e030c4f680dd01b600b415489ef0d4a09a40eb44d393ee1174344449981ba036c1c1838106fa27fc4fb89f9166a1c620ebc0db13d20abc06189ed01ba00b415489ef04d6075a23dc4551406036c4f48151055e030c4f680dd005a0aa44f7865501ba036c017838306ee0e044ff89fb13ee2cd457f42a98552079a0ebc151055e015403d81d7053e1a9415688710b1a162c2dc8ba909a629d2061c0db13d201ec06f80dd018609a4088827913e6054423d89f700ae12640d3847914061c8c553838113de0a7c51385690b76309416b82d90cf227c2513caa713de008401380ad099e02ac4fd838513f212b43c3449981b6037c0108027093202b426780ab0bbb27ec1c283890849126601681b108f627dc02b80db13d2030c13c89f302a209a403d8499140617744fd83730ad216ec51382d913e20bf40df85c313d6259c01d86ca944f05440168c25058227bc14d8b948bbb036c4f480c304f227cc23d89f7005a06c424c8a0309ab00840138d6a8933015c0a8807b0042009c1c0856b0bbe01bc24c84a999aa02aa24cc9fb07020e144fc82e709520d82037c38100de259c6d1833b0382153c22b8a0088f7036c06180dd01be09f428d8117005e11ec38c832d07261092061c0df01ba00b40db80c313ee120e23d84830a35030e06f80dd005a06dc23c8a0308aa06bc06d89e90622030c01f89670bba13540a989ff071e0e244fc89fb0932368a2eec381019600b426780b513f627c41c28389038227e44ff8a0105ce0d0418b85dd0b9227bc2bc853194d60a6c0f344d588f200fc4b38a030702015c22a807b09aa289a061c0df01ba00b40db8479140606bc0108027015614c44b3806f018627ea298c0df01ba00b40db8479140614c40d74a278a9e2dbc1a0803b140206f44f54531804e00840558cd517c2368a26ac47914060e0422a807b02420474298851b08d628041a0854f02a627fc1f384d48b2f194c087804313fd12664fb81b7035e166422a8597038227ac4b384991401263601d8b7d020d1cb60878b2d0cc51c8e12780db04f20aa238eca6f13cd18ae06289f088f311e46b144d5825627f2140c121023505ee1408d9313fe05e40bd8d9513fa05dc018801d064e280c4f7809f071a27e4256844b12ce070c039444b88720d4447e428180620ca2126c459033216442f385bd050106762628165006200b400e845508961354134824d1a5e14cc0d583f1090e27b408d862b033a04844b38b850aae2bfc4fd84cf1aea30cc4fa44d5889613140168023023e1c744fd83230a6203245b1848702fb13f41d84023889611542628031005a0074267802313ce047c08c871d064614c4090817d02e62d8c52d89ef13d627b43158967131a2f22011c377099e115401880530e46008c4f6817708ea))) (q (ReplayFast.packedGroup 6 0xc2413780e4861301544f380df13da09bc089414197ae27e2089c07113ee0e0402a89e7029e01ec06f89ed08ba161a072c07113ee01544f380cb0042009c05684cf015627ec1c4838513fe29bc4fc40df80e227dc02a89e701960084013802d01be039405684cf093627ec4f881ff17d219c460281b703620e1450189ff04d207044fc8a0108ae29ba072c14101be044c02a89e701ca081410589ef13e609b418440e580aa050406f802d01c9044e03889f700aa00b41c08a03041a039607281b681bf050402a802d0226082c06f81af01cb093c1df80e4858301544f3814f00f615c421740df8282044c10582c100aa279c0a7807b00e227dc02984851406037c01f8381037a259c31089eb0aae04945ce4485890a27ec089820b09a912160d3848513e20504089820b058201544f3814f00f601c44fb805306e601bc2b48a030b4e11bc50084f504360b5c5e644858282044c10582c100aa279c0a7807b00e227dc016848513f612645db859900de06fc4f58a030d9e259a24cc07b00aa279c0a781410226082c160807113ee12144fd8373019609a45c6812113a512160a08113041601c402a8021004e032433880df03820b745e242c188aa01c44fb805513ce032c0108027005a02b4267849b080a02ac4fd89f101be0e241c281c1176e27fc4fc826914dd044e02a81411aca00b40898a010582126c4f881c1176e093c14142c193e6044c500846f1406011403889f707020c244f782c105362a9a160c05513ce01ec0a780cb171a048402985690b762eb4160430980aa279c03d814f01962e3409080530ad216ec5d68c24822727cc0a0807113ee015401080270922037c106811304a70dbc1b984a88227015403881410922037c106840513ce053c03d89f700a6032c04b8b2b008a194c4ff83970b2d037e6b28d85090a1454072407180e2037c02289f281bf044c18489ed01be06940388269005e006c010802705aa094c1df848288f70e1c4fd42b180aa09bc4f340df80e201544f380df02150426100820713e227bc24d865481bf0424089807104d201544f38053005a120423a8bb70e4a06bc5018a0113e227bc10584ef093627cc0aa80df19e60ac42d3821a861301544f3826f00e10426217805513ce049423d8091012a0dbc089845500aa279c065802f00da0c941e58109165635cc4f6848108ea280c50083a7061111ee017836f0196025402a89e70aae15b4279810888ef01544f38021004e11da089c02f02260c9a23bcc57019227cc5f4827313d9104e27584f1188e280a1ffc03d1a123692125c2a513dd044e038826900aa279c01680a9036e042e13789ec80e3042c1c989ff00aa279c1b78157070e27ec26780cb071a27e403f8b8d0242027c00d80710825042e217811313e200bc19283bb07960c9c02a89e70196042c1f289ff02ae043c59581250936115402a89e71ae627b4241848101c2280c4f483830495042e08989f1093600bc1938455064a0eec590805513fa0ffc66c810b1656156c6b989ed08ea28041aa806c8867126c03644318d8e2802163c2c700d10cf627d82c7800a065a085c05513ce032c1e583e519b2042a0ebca410b0d044e02a89e7019600bc08981ff040207f44f689f313de0c9419383cb08aa1b9c08ec5730d49044e010802717c1011602a804481bf01544f3815500fa014c065802f023a27e406f89ed04e6075c08985b717520b041b882d7192e27ea0ebc36f07260e5467989ff058e280a06fc0df13d2038c070805513ce0554029802d0906075c054836f07260e540db8cf313fe280c13482c78b762f3a0ebc0df13d2038407184830af9047606f89e901c60384017838d023a27b409ac483064d04761c680df13d201544f3815500fa014c065802f04e6044c2db8ba9058e108c5ba89ff0b1a10c459586e682272e4c2c5810f184e1a9206fc05513ce0554065814500aa279c0aa807d00a600bc2bd8b891726025c1b780db13da037c193820d06de00bc093832481bf0dbc02a89e7005e0084013802d015603742408a0306ee335206ec1b7065a09a41e5891681b715ec2c5816b018709cc0cb405581860154501820d13da083c4f9820913de2f8c06180551406036c4f4820f13e608244f7829f026a032c066c0cd0b110156061805513e208040fe81ff13e627bc4f680dd0b12037c22a826b0d49037e06e8589018601544f881ff13da08044f981fd13de037c4fb826b0c65037e06180a90af9037606d89e9018601544f8820113e607f44f7829f026a032c066c5790289015606180a901be0374017802d00aa27b406689f70226120c19681170365044e06689f700aa27b406180a9005e069419340cd8196036c4f480c300aa27b410589f3040a27bc14f8135093601ec01f896700a20e0404b8b890289015624d8135018602a406d89e900f600bc06689ff070601544b3811313ee313c24d865513de081c34489f28227126c22e866b13d636ac30c89fa80ab04d402a80db13d201ec5d48ba70ad22ddc08989f708ba19b42c38013000a09a418e8b6f0796048408e4113826a036c4f4807b018602a406f80dd005e044c0eb863b189a28041f5830986aa27f20ebc5610d9611540a8c03d0d39044e01781130649033601780cd06ee0e044fd847713ed033602a849b026a030c06d89e900f6037c06e802f0ad2) (q (ReplayFast.packedGroup 6 0x4261a085cd0ba22cac2af8667000601aa080c4cf13f602b462d40e58042046c1e583f5086a27fa06fc9670922037c0e889ed04d6279424d89f1099e27ec04880ad00b619c4501845917f616342c88b850b6217442ab80e3043a088431289fd02560d5403582950cde00d401e825513ee27d40c8819d1611038e05684cf13f6279424d89f10ce2280c31480ab13ee0e1403782e713f1037e4f2849b13e2133c4fd80ad00ba07fc0dc81bf17d219c4602862913d6259c1c28a0313fe27dc01d89f90a860d0422b82e700de173c2e886010abe136c03586a7095a04ac4f389ef13fa05dc0f082270c4903060288af909c227bc4f5807d00762dba038cbaf098a082c06089ef095a01c44fb84751a0a27ac66389f1038206c4014817b0c5227ea060c37d010a037c4f881c1018233d206fc177010a082c03f8211093603046788af904f219844f38621029e27a4065c1fb07650306105805d0b8e115423a846b08e627dc173831d062e0f2c61f89e70c5a27fc2e180e480e3176431a40558bb217f4173837d0b8e0c5c22e89ed08aa015c03f869919ea27c46d1849b13f60154310406f8682331202ac39919aa176402e815913fe0e2433985fc808b017433989ef0aba169c2ab860b00a227940558be9041a082c4f88a0313e6126c277837d19320d3c15c8cce808703243384027804200a400c802b010e27944fc8a0106f227dc2368d06804301c44fb80c113d200841bf83791b4a27fa010c021004e01144ff806f0196280c1cb80ab19aa01bc0658a03021201144ff80df01c6010c4f6807113ee01544f380530042009c01f8bf90b86259c4f88565021e173c2e88b770abe0cf4080806c821f01c44fb85c3008a27fc07180c113d2198c6d240cb80de01144ff8021018227a406589f1182227ec03889f7008627b406f803f0551032e03889f7008627b402289ff00de0084013803f168e259c63289fa80df038c02189ed008a27fc06089e900aa279c065842313f201fc037810f1406083c4f9815517b9043e03780c113d201144ff842313f2038c02189ed00e227dc02a89e708ba187c5f889f3095a081c4f7406f8152038c02289ff00aa279c065808f099e126c4fd89f108ee080c0fe810f140627bc2b785db00dd038e02189ed008a27fc03889f701c6133c24d80df13f627c40548477040607f450189ef08ba1a94244806e81c701c44fb83cb008627b402289ff0042009c01f81b512ce280c5a78b4713f6170c4bd40e1836a280a021c04513fe01544f380530086081410581ff041a27bc4f989f1140601f40aa849b0ad6177c037c0c113d201c44fb84230c6a27e2021c04513fe03044f480e301c201544f380cb005a037c021806f140611e40848397036e09a45d5815513e62cfc21b406f8086051402289ff01be01c44fb803f12ce0cec0378455063617442af807113ee0cec02a89e7024a01b2037c03f12ce01c44fb8021004e00b40d88da305fa070430d8be08087051402289ff01be03044f4807113ee01544f3802d0086040c0a38a03007e259c21189f900fe18dc03784550361051e02a89e70086040c082804513fe037c03889f700a6032c0848397012e2cac2cb4043885e01c44fb805513ce0f2c0a2804513fe037c06089e9019600bc00d8021004e00b412981e702aa27cc0da8a030086027c0a38b8102ba17846d1845f0dc227aa129c04513fe03044f4807f1b49079e0298b8d0ad62ff413485d1000e06dc22a8626828b01144ff8021004e03965a389fa81bf008401380ad099e02ac1c489fa808b03044f480e301c201c44fb805513ce00b41ec80df13da011410580e504d206dc0d784791406051424d89f10b3207040df89eb1402259c01d81250375051606089e9008a0394134802d01be27b410581b701c6038423c8c9d13de01f45018455035e01544f3815700e227dc02980210ad601bc2e889fb0c5a1b5c4fc40e581be27b4022820b00aa279c0ab807113ee0f6406089e9019603945d5807d13de0a9455340e580e227dc016849b080a03944f881e71405011606f89ed00e227dc0108027005a27cc0228145015a133c24d89fb13e219c40ff8a0301ca079e22b8455140207040d8414593e601c44fb80cb00aa279c02286531726037c4f6815707b2014c5d588f513de0814084411d88aa0a3206fc2b101be27c403889f7028a280c22e811d00aa279c0ab83d90196039429c8baa823b01c44fb805513ce032c0fe820113de27cc139811d0ca5051606f89f100aa279c0ab807113ee0f640658203080a04242e58bab024209cc57e4109818227a4016807d021227ba06fc0df085d044e22e80da81bf126c06f4109828e079a06fc05513ce055c60940db9936185c18e40c18182036a066c37319a903060668a0301be27b402a89e7029e009c101840502120304609896682130334501805513ce053c03d807113ee014c1b78391072e0e2c2b589f913fe27ec2e882e707b2170c18a40db80aa279c06f89ed04de036c03889f70042009c12982c113e1036e0668a0301be27b402a89e7029e032c107820913e627bc14f80db0289033606f89ed00aa279c0a7807113ee11741c08309019a27c424d811304e604244f940cd861201c44fb80df13da01544f3814f019607f410089ef13e60a7c13980cd0c650c2603889f701be27b422e805513ce) (ReplayFast.packedGroup 6 0x27e44ff807f05ba27cc2a18159012e15ac2dc85bd0586333c14d8d3b13dd02e60088455094e2802048c167007617140c085850ab9010e02f8043015501be22a8191140611744fb83870c52010e0158326804711540088a010382008c5ff89fa804711540088a01038233d44f78023140607fc52a806f13ee00fc4b3833b038a27fc1c789f9095a07043d240238382362c6304011807e259c4f2801108aa008c4f6805d17ee0bf44f5806f13ee115c5018043017101be0ff803f12ce043423d40238022279422c845b140627dc1018bd88023004401f896700be27dc1a086b10022017c02e805b0922122c689802280d7354401d8b7a8047004402f805d007e259c4fb834113da016c34a89e68023064c50189e5092200fc4b38091002227b418680e317de02ac4f78101040201f42a989f30b1a162c5c285ff0aae008c036812101ca279c66c815504e60e9c0eb4023807e259c1a6835513ea27f44bb83a7152e27fa008c0910326280c4f28491007e259c0108be906de008c4fb8d850682037c4fd8385071227e44ff82e700de17442af81090b3227ac01d815300d600440908118821300fc4b382e700de17442af85cd0b7201fc1a089e504d214cc0dc82970a9e01ac008812104f2042433c40df807e259c1a089e50042133c0a989eb0b3205bc29982ef13ea079c01e85d10abe1712011c1ff13ca0084314831f13f6037c01a81750356008a06fc03f12ce07fc4f2862913f60d4c27685c51b421572048c9e5007e259c0a889ed17ee07fc17e89eb0122054c4fb8629021a27ea048c03f12ce008400880910242347408d812b04f214d44fe89f307c6037c0efcb630361054e01f89670076324c4fc8385017302e44fd41518326280c4f2803f12ce038c5f780ab13de04042a98b850aae05444fb83810539054601f89670e9e00fc4b3815100d1038e4f2803f12ce02a41b780e3053a27dc3148393071a27ec4ff89f909da0d4c6d3824d02a605640b589e913e627bc15281df02ce27aa14ec3410d51038e01f89670042004407180910b9e04845bb8c430231064e4f2803f12ce010c10189fb0156133c1b7839507220e5c4fb89f913fe2f5c03f85cf174e2ddc14e8c93007627ac17e819313d90a764f2804313f600fc4b3839113f20e544fb8bd70ba2157c2e78b77174e01fc1cb89ff06de0d4c2678203032627b423f8069052f00fc4b38021000600f401d89f513d616640b782ef04d209dc38e4193807e259c54b8db303250a5658089e6851b0fac08d41e786e60cbc604405793ee27b402b89eb051a280c632842e80af015c267836f013e00846d58a0307220e5c4fc89ff00fe0b9c2e181e70c9215a43108ba908b62ddc2ab8ba714020c542338269058e2c344b341e78042055c4f3803f011e259c33185cf0ba22ddc2af806d058e04840f3428d842202a42278b5684a70844501839113f20e5c4ff85c305ce01fc0b28057099e0dbc010819502de05dc4f589ef03d6094c2bb8569175219a427a859b174e331c18a8317095e119c1eb83d307b211844f3829d190d094e05481b91841078e4f884f509360e541c68a0313f2078c0b7817713d6334c4f741e3871a27e41c989ff072a280c24d8021036e06e4217814586a605120dcc15702b232920a2c05100fe0dbc0f186cb19b600d41758174821b03744ff8375099e0bf44f5803b021a0e541c68a0313f20514500835309da01a468485570abe27d42b685e705d60ea421c89fd06520f2c1f583e107d2279c5b18157036e09a46054145838205ec20a40dd872603740ff810d818a2fdc0a2867e81bb32f44fe83510726017402889f103720cb41e583f51b26279c66c84330aae15642b68253036e037413489e9021a020c0aa80ab13e601842098a0107fe1b1c4fa4253899e082c102820d13e627bc501815500fa1ab20dcc2eb13ea00f417989f9197a27f41a88393099e01a468484f1140608340dc421d82ca2a3c4f7406193e208742ad85b109220184203809d02563644134829705b227cc13d853e843b02b4095806c80ef0cfc04e8a0119e227ac14685570b8e0cfc04e8a0119e227ac146855d0b4e02b404f8099052a087412989f313e201dc16c8bd4852b0cfc0c889fb06e6198c18a89f905c2027c1b1428d807602b4034428782f209dc0db4253841a01741e689ff072e2f8210ec02107960f444f38279023d07ee24d80210ab2162c036833d024233640f3c26902310786175849b1b3e0ea450084f10d16280a0e8ca0108da280a0dfc9f5007a0d442098d090f3106ee4f381550bad06e62af85e706e22c1c4fa8cdb007a342436a84eb09c6280a0dac20d08de29520c8ca01073233540c8419d850e15720c8c4f707160ec20a3cbc712cd05160e08a54821f09a427e81c104f23234084c9f305ae2f0a048c05b093627c426789fb012202b44f281010ce218a460280e3140627dc4ff85cf08ae2ddc04781bb006a001401d819913d627b40b781b91afa1662047c02107960f346cc811a8023279424d89f1099e27ec080862913ee0d0404889e707fa00441ec89ff180a01744f6845b04de19bc0cd401187fa279c4f2849b13e2133c4fd81010c5227dc1a08091011e04244ff8c0500ba27b422d80110e620c5a084c3fd13ce279424d89f1099e27ec080862913ee0d04048810901c60d9c02e845b13d9))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc4ff89f904d206e403f807513ce09e46bc89f280eb0f643968663000617442af8096808700fc4b38a0106a6004427a839909360844010804313ee12041c9838d0646280c28289ff13f21e9c0d381a3023e028c0a2404388aa00fc4b383530022126c2d48a03072227e45eb85cf0ba2169c2af806d0242058c16b8c3c80470044108803f12ce008c4fb804308aa11bc501806b9b4613c4035849b007e259c04b8035000e00ec31389eb0b9e05bc2d3818d03d2085a035c4f106e600fc4b3833b0936155c2af85c70bce0c1a021c02313ee0044108803f12ce33c44f5803b012e15742d3864f008606c41298a548087008c4fb8011042233c44f5803f12ce00ec04b855d0b4e193c501849b00ea13ac2ce89ef00ba0044108803f12ce178433940238022126c01f896700a2008423a8d0501ba27ac4ff803b06ea008c501817b09e206dc0728269037227f418789f900fe15c40a88b6e804711d41ca8042802300fc4b389f100222804035808f13f6008c4f681ff08ea0432051c15713cd008e04789fb13e201ac02f8023007e259c05189eb014e27bc2a98589170a2e2c2ab80e3017227e404380ab0406080450189f306ee11f205cc0a313d6029c4f789f10046154c2c48b8b170a155c07180b9011e27ec035805f0022280401f896706e211f44f98201015619ec2368a03095a19f2071c16b0172023c4fd89f100d600fc4b380a906de0e341ca847d13f2280c4f98d5d05ba2f02053c0b9011e27ec4f8806b00be0044500803f12ce2fbc0538693071a13ac4fa89f9007a0d1c68440a3811e27ec4f8806b0046028a05cc08f13f627c40358023002228040e381c113d627b4051c0a30aae2e1468540a3807e259c01d84cf004217145ce83510242049408489fc811f27c40088a0109fa2c14035c0111402023c0be808f13ee008c0088a01007e259c4fd84cf067602e44fc810113de02145f78be913da038c051806a81c7016c4f3803f12ce18dc0aa80e2820302e44fc89f7007e259c4fd833b011e0044500810113da07040da8be90d66280a080c023007e259c5eb85cf16ee154a05cc0b913f501ae011803f12ce07f45f7823900b607b44f389eb04de01aa05cc08f010e2fa44f689f700460dcc01f89670676133c35440a783fa0d72051c4f90282280a048c1fd1a41023e4fb8023002228040548091011e028c05c8bc50476280c4fd814113da19d46418d8a8147008c008810113da0b5c05480a701460b744f9826b17f616342c885b90ba2043c501814113f630144ff854302b20b120a0c03f12ce133c5c7410f807e259c0c88391028227ea080c08f0022008c0488d8b002228042378a03011e08b40f48023012204044fd810f01c504061b780a9014e028c602838513fe04044fc410f8022008c048836f140200fc4b384cf067616944ff854302b21a042a7408f8022008c048836f0152280401f896718c208dc50184fd13f6133c19d854d0bf219b44f6810f13d600ec53880970aae171c5eb89f9071e023c4ff410f83161662080c2e7007e259c047831d0b9217345c58b2b0b72043c13481b90202306a087cbb70e4a160a080c1b9021d023e1ec808e812302a405380a3140200fc4b381c7038227ac4f6803b0122280c6858591170a17442ab809713f630141c289ff13f218b4677808f811e279a04bc33b0b89024601f8967007600840c8839713f627fc2678a710676119c134806a80df0e641a3836b1a120b942e284c70aae17641af40238022280404b81c713d6008c4f684550122088403789fb020227dc02184cf06de0e4c1c689ff13f201fc16e89f3152e162c6bd41018022008c4f68097044201bc4fd803f12ce28040e389eb00760cec2e28557170a35ec071c2dd13e5024601f89670022280404b81c713d600ec01189ed01c602a41b7806f13f6054c11c81e9020227dc22e833b1406171404883910aae27e42ec82e709660d82080c9fb099e0dbc01f896700760e4c4ff819313fa04040c08c1313cd064e01d835101ca12e40484181871a27e403f839313fe0dbc01f896700a2008408083eb05022dba0a9c4cf06de00fc4b381c713d600ec22a8051004213ac27c8a0308ba27dc187839313f227fc03f80e513fa04045b78c1302a30484084c28d13cd038e04b802313da11540088a0101c613e41118a03008611744fb40e381c627ec01f89670022280404b81c713d600ec01189ed08aa04244fb805f160e2fbc4fa81f9068e08e42e282010d6d042607189fb007e259c0088a01012e071c4f5803b004627b422a845d0676076c50185c513fe32042ab81f90b8e2fbc357805b13f2279c1ec866281c700440be8a00812f008c4f680111402025c05c8a0308ba27dc0718a6313f5038e0088a01012e02e4501802313da11744fb8455061e27e41be807f00be00fc4b38051099e038c0fe8bef046a08ec1c981ed09d627fc4f5803b01ca27f40808c7716dd04060ab8d0313cd03961a8843918c61712071c4cf0022280404b80b91406008c4f6845d13ee115418789f906fa01fc01f896713de05ac25680df13ea0bac58383291a9e357c4ff81e91aba112c2cd89fd0e5e136206fc37d068e0b9461d85e2817313e4101823a812f008c4f684550022280405c84eb09f213f4112822d140627ec22e89f7099e1b4416b803f12ce0144021830f0726) (q (ReplayFast.packedGroup 6 0xc9c4fc8a03015212b42788a5303ba135c16b82b5185227ca02ac03d068e1712022c02b186e27da021c03f0256259a013c02b13ee010c4fd802700b6280c1be8798808701544ff8011004627b424d803f12ce010c02281bb13e600ac4fb805f06ee0dc450189f9010e2c7a02dc02b13ee017c0138a0306fa27e45cb81271645009e02a89ff0022008c4f6849b007e259c0218045037627cc01589f700be009c58f40558022008c4f6849b007e259c0218045037627cc01589f700be0dd41c1837b13f6280c4fc820f172d01161b7802b13ee017c1d38a03008a27fc1ba837b13f627e45cb830f09ba0ec2022c3a71406025401589f70022126c1f2862319c5010e01589f700be00fc4b38011004627b401080430232046c13483f107d60fd44fe89ff06ea0e0c1bd89fb140627e40c8802705e62e5c1aa820913de2dd45c2855709f6322c01a89f51a9a1a3c5844043805627dc02f803f12ce004401189ed0936008409086c9023e0fac1fa89fd13fe0dd41c1837b13f6280c4fc8191004e2e5c1aa806d18a2082435b402b804200ac04a804500aa0f2c08d86c9023d00ae01189ed005627ec02b8011007e259c24d80210d520cfc4fe804304d201d402180230215010e02d802b13f600fc4b380110936008c4f68057053a064450186a9066a27d40388043174a023a021c12100420f2c081804280e3008c4f6802b13f6015c01f89670022066c5c285570b22174402d849b0d520cfc4fe802100ca001c18e83cb00ba279c0ab89ff071210da02ec1330235016e01189ed005627ec02b8011007e259c24d8021008a01541e5811f023609a40908d3280af117402b405580b60dfc02a89fe80b700ac4fd8011004627b424d80db0226015e22d8191140501560158110808b004401189ed007e051a015c3110022008c4f6803f12ce126c632805706760dcc501802b13de021410480ab00b6279c022864d00a218845d486cb0aca155c2c5800500da04140cb402b804627b401f896700220dcc24d833b0d5211546328a030622015c0158d5513e501160a7815713d210744ff402b804627b40b5807d06e600fc4b3833b0022126c0288021005618845d485650aae162c1e5806d032e048413980438236279a015c373007e259c19d8011004627b424d802102aa279c01581970b222e142ab84fb00da001c090811b079631ca015c02304d627b2011c01100460834501802b13f6010c4fb804508aa0172022c03f12ce004424d8023041a280c10289ef041627cc01589fb008627dc19d804513d608446d1805513ea00f4035c03f00d6259a021c02b13f6008c10589f3040a27bc1068a030152004424d803f12ce010c363847513ea0c3c01e834713f201c406f4043804608345018011005627ec278820b13e608144f7849b042200fc4b38a010a0a0d4c3d38045034a27ac187804280d7025c2ae82d90b4e2a7202ec211007e01ac4b3404580fa014401d81eb02d201a42ab855d175e169c66381d90b3a084c15984cb0c4100ae011820513de08345018011093600fc4b3802b140213bc02289eb0b2a167425685a313f2156452b8c8b13e901160088023041a280c0158a0109de082c4f98043007e259c24d8a5713ea322c6bb855c808705bc008803f12ce008c10289ef041a280c05480a100ba00844fc84ad008a322c4fa804f00660bac4fb834108ae1e940d289048057008c10289ef00fa082c4f9820d1406004401f8967005627dc23a80bd18de0c3c17b89f906fa12b402181bd0dba09a469e827713ce05542b8404393de126c4f582d90b2500ae021802b011f295c4fc402b8046082c4f9820513de0834501801109360844256802b037a0b6451f402b804608144f7820d1406010c0158381041627cc0548011093600fc4b3805100aa27ac10c84eb076101560b7804f1afa1b72021c023041a280c10589f30022126c01f896713ea00f419a804313f201545bc4071893600fc4b381bd00d227ac2ae82d903d62aba021c03f12ce27d419a803d004608345018381040a27bc03e820b13e6004424d803f12ce2fac365402b804608345018381040a082c4f980a100ba004424d803f12ce115423981a5035a06a401589f914ae27d401e82e3066a3242015ca03070227bc03e8211007e259c256877f0f4a0cd44fa802b13d607cc607402b893600fc4b380510042013c177818f031a09140f4878705b20aec5b9402380ba008c4fd8b9713f200ac02189f68057008c4fd805d070e02ac01589e5140211d46374043804627ec02e8011008627fc1c48673015627bc4f28191140612b458989e5140227bc24d84eb0b2a27ac0de867c8087008c4fd8011007e259c010804306820cfc500819113fa280c03881b902ae01d64f38133023101c6173837900fe126c01f896700a200845d48569174e16ec038862d063a279c233827904d227cc16c8bc280e3126c01f896700a232642cf855708aa33c44f58b9d02422e6c16b821b09d60eaa021c37900fe008c4fd805d0022126c01f8967008628040c88a0300e2153c3658455007633c44f54071807e259c01081b902b2055c4f989e700e204642ab812100d9010e008849b007e259c4f280ab0716280c22b84ef1b422f9a011c05d0022126c108803f12ce01440118a0113ca13d41a980ab06de010c0f189f70b52280c12983970722) (ReplayFast.packedGroup 6 0x2c04d803f12ce008403e807f001227bc4fc802313d605c436c89f50056155c2b68125144500ae005803f12ce015466a402393e600fc4b3800713ce049401f89670012001c4f38155001602b4136898c802327cc005801113da00ac02289f519aa008403e89ef02ee01fc4fc800b01361b644f5807b13d200240008269000e279c04f80230aae15b437383cb188a27dc329842313fd008e01f8967001602b404f80690b42008a022c02b0012001c4f3815500163354134800713ce00fc4b380450ada04940834045807e259c2ab805480873354005402b800e279c0aa803f12ce09a4013857113e1008e4fb83530861004e0b782ee8023001c0ca827e800f002c0628011000e27dc1f589fd007e259c005801306a23352009c011000e27dc1fa89ff07d627f401f896713e2008c4f6800b015a07ec2f2801313f60dd421c83a5075207846cf8cdb09e212845004013818e002a003c02313da00441e580070aae171c5c2802b0086015c0cc80130631010e00883cb000e155c2e3802b004627b401f8967001602b44bd8a03170a00844fd8373062a004c0cb82690232056c1358bcd13e500ae0038557004627b400883cb007e259c19d833f13f627f402b83e7008a27fa003c03f12ce002c0568021000e046409083c700d9001e01f896713e2008c4f680110796002c0568269000e27fc1f389fd067e010c0364007807e259c005837f19aa170c04b833d000e31cc2c8402380220f2c00580ad013200fc4b380510042008c08c853504ee00ac4fb805b0aae1a7c34d89ff06fe06e466a85c30aca000404b405b805627dc01f896713e20084011811900220f2c00580ad00a2171c02d8a010682017403089fd177627fc1bf81b90da501760108119002214d41e58455008a2c2c5dd89fe80b7008408c8277002214d41e5805b08aa11ac022851b07de27fa02dc4910b6a00fc4b38021023209e44f982d904d2002c056809d00a233c44f5805b13fa2eec4ff837f037228f467582c513de27e42a18a8d1405016e01f89670076002c03b8a0300d63352015c0210046046413b80110a6a002c04f83f105ea04d2011c9f10022002c056809d0136026401f89670042045401189f707d60fc41fc83f513fa2d8c4ff81b713c20c8423a8a03006628041c1803509de039466a402380220454090800b015a027401f89670046155c5ce89eb02de06bc0de8b1b00d9008e2e38011022a04841e5802313fe00fc4b389f1175e002c056809d005627cc02284551b2233c457c81b7043a27aa022c37f0b8e002c01f8967078e0c6a015c37f0b8e002c056809d007e259c02881590c420474060402380220f2c005809d07de0fdc5b18cd50b8606dc1b984550635004600580ad013200fc4b38021023e046c1348121004e27c400889ed04f209f413b872713e5004600889f70042047c08d8121001602b404f803f12ce008c02b89fb067601b42ab843705d1008e01f8967002227dc010811f02361b2400580ad078e1aa2008c02100ba002c66a800b0c56008c501803f12ce27f41a88021023e046c3648121001602b404f806d0abe179c0088d9f03c228044fa846d0e321a1a011c9fd004e008c4f84027818a002a011c03f12ce0d44010811b0242002c04f89db002310e438d400b807e259c0108011005627dc02289fb0016008c1c9839513fe280c0ab89e7004e016c02e89fd06a210e44ed405b801600ac4fb8023072627fc0ab89e7064601c2013c00b005627dc011839313fe055c4f3803f12ce0084090812b02360fac4fe4023805627dc01189ed0016009c4f3815513e6017c66689ef00ce155c5c286b4804f016c02289fb004e00ac4fb805f004627b401f89670042047c13480670aae2e145ba8197033627bc0028455010a1c6461580ab13f227d4104806f1405019e02d804513f600ac4fb803f12ce01541a2405b808a27ec01589f700be00fc4b38011004627b424d805b13e633344f7807508aa154c5c2855700ce0fac4fe812b1861019e01f8967004627b402289fb005627dc02f805b13e633344f7807508aa154c5c2855700aa27d400589e7029e055c4f489ff01060fb41f280ab00ce029203ac05b13e6002c02289fb005627dc01f8967002201c44f3815713fe0f944fe8b07037d01c602289fb004e00ac4fb802313da004424d803f12ce0fac1fa89fd13fe0d4421c830f03f627e42f283a503c2336a02dc00b005627dc0aa81590529002e02289fb004e00ac4fb805f0022008c4f6803f12ce126c02d89ef00e227d401e834700aa1b2c2ab807f00162e144fc8197071a333413589f280e3016c4f78085008a27ec013802b13ee017c008803f12ce126c02882eb00e22ea403f89f9071a333405589f3041201d42008b2280eb00ac4fb807f13f20e34583407180b627bc042804513f600ac4fb805f002201c41938ccd01560c944f98209080101c62c5803f12ce0144008849b004e008c4f6802b13ee0e344fc807f0ac615e41c989ff19d6167c02289fb072a280c278821b05ae02a402d89ef00e227cc1698ca704d20a6c152819718b227a2038c011093600fc4b38051005627dc1c689f9072627fc675859f008a27ec1ca8a0309e231c202dc04513f6009c01589f70022008c4f6803f12ce126c028807d02d619546798ba908aa166c300855900aa27d4175830f18d2))) (q (ReplayFast.packedGroup 6 0x144c28c82f919a2123a0d6c2ff11050676264895c80f3067403c41ab90de22ba0d4c23103aa074c270820b05bd032e0658c7d04c5069e1308263002622da0aac24702a9024e28082df0126141a0d2c19d03e9035606a82aa82a7054c24341a382860b7a06bc0d701f1067660081f6802335fc00880931551066617e82de832b130440241938062007c0c64007800e077a0c8c4b30eb1061e6578644830312f4410417f885615220bec2af0a9105ee1218b5b028209820b9c24504c2061c59b8b4d01aa03e20b7cb6b02b905ae259887c8227041c0894169860a0be20b3c09d02c1058e3d084b90f4d00ae0158125008b0114308836506da25c20acc4b30f4905560168264810b0a243f94017802e0212041c0170105037e00b80de80e3005c0384093802e024a005c0170015054e00b84488043005c0104151802e35c20a7c0170dad051e00b8ccc828b005c5e94143802e08ca0a0c017080502ae00b80aa8067005c0194135897e1c02083c4b30972241a02fc05f020d049e252850a824713043f5405f8982017a08ec13901b5045e08b84b90982202208bca7d120104561578a8882272404088c4b111fd034e069811a808b01144b64017802e3492087c24505a9023619a8a92802f023400b810f08561b8c25f86c0821f2d5436684bf0d7100361ec800c821b048c524410b876a1af2084c123149209ac51b4015888a0052027c04f18f5041e47f84b7100502561038094820b02a416a410389722162041c083015500fe01f885505f62122080c543158903961998d8681c72b54571832f15d90036342800d091901ee1e883cf157901d603d807481c3090c14140df877e0ef4019402b941200ac505836d14cd023e047864b196903764a689430856258a06dc18504cd03364a98954810b02144bc40cb85463622061c8eb12160bfc48940c190f622841898894817b180c21d40b98972223a053c0bf1895025e04b8792814b15544ee40a3915212cc458409b81361c2c259870c813712e425887088133070455381f2812f1d9c14786ec812b144c28c849c8127031c60e408f88162d7202ac4a500a9021e2908af080ff07bc346407d872615d203cc22d03e901de03c8a0e80eb0dfc556407180962d62002c00513920cfc19b8331138d0016002807106960d0c4e74071958e0d444e14005800a2b22037c42b1a4d00562208447002901b643284bf109900160028ada80a302bc01b807900a2055c1bf8b6e80d7288c5df814280d30d6c32d406785060a1410581de80c70734030c20b036d017e259880680bb351c130405b8522319a02bcb5b18ce03dc606405584521402022c9c706d22712015ca0914b1009e013802b0f61010e17a8324805b007401680f8807f210c01dc83d060220fa015c17f004e0bec3d040278d4205fa011c4a31a4500861218cc91a89006e17a8328802700b400d818c802308b4283400f8db6319a005c24304c232b40c48117006500261218b5e800f144428c8282800b27241a389d08007227c26087f88003001c4f3800b015a00fc4b38001012a3354551800313ee00fc4b3837506ee27fc501848101b9000e066800a8003001c4f3803f12ce049400180230aba169c2ab85c7000e279c0ab89ff029e27a4004800113da009c4f8800b19aa001413a827b001e27dc00889eb002627bc0bb80ca8027002c056859d09d613c46428a028023002c66a809d0136026401f8967004205bc00989f5068e079c1718455062a06c41e58da301c1003e0058cd5000e279c0ab89ff029e27a401f896701ba108424140058016335400180230aba18742d38557175e001c4f3814f13d2002400089ed004e27c4056809d007e259c0108ce713de00144f58b6909c206f422a8a0109ea0d4c24b84c1042d00160b48a8e800700044f68005004e27c400389e7001602b401f896700a22dbc01a8003007a00ec5c689f513d609a4022400580fe01ec4fc841f13d1000600389e7000227ac0b380050aae2e141378196800b00044f5803f12ce00ec00389e7001602b40928064800300fc4b3800713ce049400580ad004e27c400782d7033a002c056803f12ce019401180010009003e01389f10012001c4f3800b013a00fc4b3800f000a053c4f48cd50046155c5c2801113ee31945018bcd04d20b445ba824a8023002c00389e719aa055c4ff814f13d2002404f809b013200fc4b380210842004401589f507fe13d427881d1082500ae02782eb006605940b9819907e6115461540118016001c4f38cd502ae27fc01f8967068e0d4400889f48047002c00389e719aa055c4ff80ad007e259c6ba806d13ea170c1a889f7002325dc4fe4005804e27c400389e7001602b404f803f12ce01443108ba916de195c2ab858b000a0f2c03681990626115420d400f800e279c00580ad007e259c03e807b012627bc4f482cd0b1d0026005862b001602b401f896700a2001c4f389f302aa00245d4858b172618842ab809f005627d400889ed04e62f7c2c3833d0186010c22a8063001e025c37389f7079630aa008c011000e279c4f98155007e259c028800b015a00243108557005627d40118035007627ac022c16f0016027404d8099007e259c01081b7035e115401982ed05d627e40de89f70c722802011c00713ce27cc0aa803f12ce014400580ad173e00264f9800713ce) (q (ReplayFast.packedGroup 6 0x8bc5aa8b2f015501260068b550a5a2d144068049048603440ea83bb00cd01260068b55009208b43418b2f028501265a2800d0a5a20345aa820500f601240d3407b821e0b7a03ccbb51ada046203bc4691b2901d603a839b07421ed203ac7d7073a1eba035c24502dd01960628c6080a326240f7805080b30164374406389661c0a02fcb6503310166015877280a319744c5404f91da00ac3824049845a01160ae80c71a02140a021c91b00c500de66e8cfd176e0b7a00bc1ad11090036006804500b900360068567002e00dc00680430a762d0c69185130352069a01bc0170022010a00bc045001a010c01b8b71002d00de0218189030a011401b800d093e14f416f8513055e098c07380f9005e0ca41858ba1000a07ea022c00d083100f609a8702806f00340218231045a106400b4035965e020c0464017835e14f2006c00d01fa003465c401199f20042006c00d1b52079a006c043094a07fc01a800d002e0b7c157803718f6007c5ad82630a322d340658094806f039c3df87cb0faa17b43f24035801a074c021807900fd005e0068043093e0b5c12a822d09f213f404582fd044a004c64f8017169a098c5ad8c7b17061bdc289804f003e00d40d1853d065204cc0a4805f0242011c035838f007a01940228886802f010c116800d093e039c025818d031600c4194801711f20784479401789fa04e4002400d8086127c01b84070c8214f4107851304c6039c025800d05be04b41578017031a062c3488b6d0062059419481fb080e048427582d704aa001427b8cf70092014414c85ad0b5e2e142d18197043609bc05a80b112d101462038c890ca207ca00bc2df055e101c29e851304c604b40ad80e70c82127c09084eb05ae09540f48cf9028202dc57a81a50186328467180170966014448188f111f501460288059080e261403d826f112d014602889a7066e268a028c33f06a22a62006c4070a7a144c131804b01ce1904107849f024208b427c84fd01160b740c6818b0d2204b437b81a3194600c463e8329000a05ac006826b03f50036203800506de014451c838f145e009403a800d04da28145158a35146e02bc2a840518e7209b450684ad146100de021849f006e190429e820f0a26098c073804b00fe06340c58691025a00c4194814705be0abc0fd86410a7a144c131812d093e0ca40a382df16da048427582d704aa001427b8077166e0b240a7841d00a101de09681d9020a0d8c028c05100ee07e20a3c4fd05ba00140b580db81b609bc1358a4e81b728ec545407f8a7a144c131849f024213ac16b825503d208b467c8aa90282056c09680b715ea069403f80c31942338c00b805100b3016410a40519372291455d8abf00a22852061c50f0a2230dc0b440b7845a051c0d240378a6e01e4009817502722d341318c7b0a32007c01b82df029202560ec8105011b0d8c212404983ee012403bc0b50436016602c8298809329fc19a8a80806f010c24f8079027231ec00f83290092013c5a681e50a6e05d437b820f00260b5c12a84f909fa2e0c0d18133029200dc02f403d84de09ac0138a46801b28445198a87015e003201bc121008e01ac1c7803703e60774022808d00ee030c05b82ff09a2224a01bc065006e00f4101408d93060114137888480f3010c1168aa902b604e4131809500f1010e06d80431a69011e04681d68087010c06d80471045036e02181e301b601720f1c1fd008507864848b4b11f9010e0218b110a8106be28981a68087106402181e28317350c1854043860a07ac021882282eb2d6c121818b025e0a12021c04300fb04e45a64043894e08241078189030605d4234846d0086098c1248519029201f2021c25f01ea010a0bac52b0272098c28b8249091e078416f821f09ca06bc0ba420f8b322da416f420982722d6a103c02f003e03e2102c09d02b9080e5098a19095a28720f6c1ed060507f60c28822808711c417a81750085076e0ed80a703cd075e0eb89a680cb009c0fe806483ff099c09c805c83fb04944c441e1820a290a03ec52b091e2c8c03e842483af268419789a2816712c40eb4077938225fc4ba89b5132a26b44cd814b16cd01ae035807700c90236046834706762a42046c08d153101de01c8037000101ae5178c9500ee01d40fe806b016e02cc14985ad0b6618840f0837713a902de05b826b04de0cbc524406b936e263c4cc89bd12fa052c03541fd92da25cc197896e80eb25ac4d380b300e907ee3d4879b0f3907e64d989e3095a276203ac981132e268c03a89a883ef26744d241f3935e273425689c4816f262413689ba80cb0a642d8855b00ca317405b8a1f066a286a0f7c347066a297a031c06305bd05ce023817283d714ec289813904c5079e02e813b04cd078e09c826683c30cbc1b989890e5e272a0b9c173038e077e0b782de83bb277c4eb84ad1361076e5cc8cdf04cd0766082843683af12cc3ee41d584c2098c0258b1483a72d540e988f911e6102447e41d383a62b44205893c83a7248449340db823a208a026c04d04cd011e11380db1ad206140238c5483a313043fa41cd8972233a0e2c7db09721f8a0e0c39b109d02561508094837f02d45fe40d1848622e2035c0d100d506ee05181b9897212c4453404d809a315204cc4b91155011e0238041013207320dacacf157213c456b41af8a2e) (ReplayFast.packedGroup 6 0x402f88250115004e04b801300fe14cc64740978002017c009853300fe032c4ab408b98ce000203fcb5b0001004e000801300fe017c5ad808b18cd01fe00080130a5e017c5ad80d918cd004e02f852f00250116006800181de006408d8001012e14bc5a28b550a7a1e843e384070f761f443ef80d300fd000608d800101ba08b45a28b550089037608d800115520abc07780190c82101c3e887c7196e1f7a069c0810e29032629a8134815710342a4408f8856023a050c4b11281001e21583a1000d023e2908d2906b6110a044c51f0a910006000808880471044011408980321d5426187b080ff21a442a8863004710ac03f400f8856001e21d8647198100060008b551a22010468881171a2200640038023001e256c4a1896301ba24ac03fc6ab0bee181c574400f803212f441388111042023c40c400788222aaa000c0190002001c00c8d11012d001e03f800f051e001a040c0f11695001e3f784bd10cd00060008b551046344432080190266001c1578080800f344400340019046344400c80a1059603ec0768019165e0514044800081432e4416f40218e86008443440818fbe1d9c38a87d10f8e1a8c3dd4029899a2582010c0f112590066077852f004200a400c80a101560204121811b168a14f40d88285025e35f4132408181de008426080810cc902ae0108151001a34da009c24300262d6c069818318cd022e2978b450a7a04bc06440218a5e14f4055808b02aa319c0bd803116b603dc07a852f01de04bc01080c881b3032409784a70a7d035e20487c28193090c06b80e08117055429780ef01162d1429d8b55092203243dc87d30f8a1d943cf84410a4a0ed456e82ff01c90326297808b0a76124429e840702aa2d545a280ef028603e43ae87a90f3a1e8c47b81050882032422880d881f305540458b4516aa14bc29e84070a7612440a1812101de09a417f810f0ec61dac07c8768821f0bfc06c85d30bea184c08787cf0fc20ed41898525047a110457b835907be118c21683a30b1d050e077814e821f056c068c4b30f95022e0aa8b5501de050c077808b028e058c25c80d1021e1f320b1c40908221e72045c0ef0115056e21582ff01b2292a0aac0ef02a202ac0ad81551a46127c005415d89661f920aac15101de14bc0aa415b96b6319c0c182430a5e106406980cb0a7d055629d8b5b0196129a0a8c15101de055407784bf0dd60a3c3c64151815614bc08d80ef028205440aac4bf0ebd05460ac8aa9055e14f429d849f0922101c0a782ff01b21814322843f10820e6465084c509661f9467287b2829f12fc3d5414789721f9a08dc0ef003d00b63c782ff0f15004e121802d04ca004c6ad8b6502360a0a0a1c4b90fad00b601680d381a6355c5a88d5a81a7034c1414007968a068c0548006828312cc3ea40ab81de02aa003c52f000e09fa077cd1101dd04d61278d66825b12fc17f884682570bfc07c412985fe102c07e411d874201ba08cc187010d043e59d85eb020b181457440fd876a18f207cc4110a3e0c4c2158c0281cb17bc2f8860f08a6095c28640e387362cf206fc4b30ddd015e02f805681b318342f583c30792142412d40d18f4e0bfc3e040cb8a66090c06881d501b2344c141846f08ea11ac67e408181960202005c535048609840c18b5b040e075400580d796ca0a12065c0290032063a064c5eb0b561834229825d04b20f0431840c589821fc2061c4410a9502de259806c816713043f640b189762122037c52100dd016e02f805a815713040c8402181be0082044c7150eaa02243d8403381ea03dc01940a781061dea04ac88f011b12e4448408b89721f02041c4bf0ee501de06483ac808301dc4a684bd1039003e007804080ff01fc25e84c111c101fe40084b90ffd01ee16982a680f302a40db4077898212e440f400f801e12e4378407581520b4a035c06b186a24ba035c93915e624da032c7fd1179018e032834900c62b4c19b8aca80cb01940714067910612fc447406581ca2b3c19c8ac880c70d0c1988ade80bf202c0c2805d101604740264059897224ea028c0d501f1013e0278a4f024a26fa027c1290256261a026c00d02bd012620c852d1019011e263819c80831bcc007c4bd09821c2a006c00f0082029c0078041001a072434b4041801e003413382610082144c28b8b5501ad010e1d08888806f1bec25c86f8806b24a425c8924805712e444f401f81660712007c00d003e319c5ad800f048614d45aa8d2301ae075414281bd08d6017a00fc049001a14b429d802b003e129c0068cb307ca0f84296853b16aa01dc1908245040a05bc16f80c50069007e024802b003e0034296853b16aa246c0e382df165e0c9c03582f4803f0034296853b16aa2c941338c55003e2cbc193891b08ea077c0068b55009a0b5c12a82dd02c60eac0138075158229ec1208a92805700345aa8049075600dc021820f00ca0b7c597820500f2051416a8b4d009635bc07c802f06c6011c0278063005612c44774047808e0144137805880cb00345aa806504560572032c00d0a5a14ec253820f0a5a14ec5aa81a70a2e01942474043806e0034296853b16aa05ca01bc00d0a5a14ec0248043094e098428b851916aa0554592852d006e077c1338b5518aa00640338b2f02a1019e29680650a75010e5aa826718aa00640aa80430442)))) (q (q (ReplayFast.packedGroup 6 0x1fc090807901f6016c69a8001012212946c080eb00860eac1828a25001e005a048c001014d01fe0908d3500fe1294089407980f2048469a84a5000206ea044c0af115501e6000870e80b700043ad81211a6a129402ccd590169005629285290ef9003e25d8124800f32cc2a0800f000e129400687630a82001c00684a5001e0054248876b01da0034036808f020d001e0068cb3000e003c02d8058800f01e40898059002a003c00380e480f3003c43484b900b300340078021816e219a007ccb300b2003c0108023928612fc4884021801e01642a08093002a124401180210069008e00a800f00b2024c03c823f0112258c011894c81131104094407980b2003c32080a280b315042528015092232cc03c80f50fbe1f1c02c87d080f3150425280190a7a150400a84a501ee14746598141094a124426080790156034203cc753011e1d6202cc08f0fb500be136826f1586018454d400f8c82003c04c84eb022600bc320800f002a001c015402f801e32cc3208090801f13ac00a8cb3001e00bc089800709722b644a0402f801e00545878cb30c82251427581130742103418983ab15b60ca403c802f1542047c1378a68801f13ac00a800f0a7a14746598113017600d402c83130112102c5a440bb8972253a03cc329065600c403c4015961e038c5b8801512ba12e44b2401599662c3c29e851d01c62dc405d8015023612e4410893f01ea2a2415781188237251c4148093085610340be8a888233103408e4015802a252a05dc4c10175038e58780e309821f62071c53d0a3a2c3c65987d30fc21d5c3e4801f015710ac55480f7055e02aa05dc4bd12b5005625c8950801f003c29e851301ce098c5878015016e218a00ac00f161e04640078b0f002a242c05d84bb126102ee00a8b0f001e150425287bc802b00540078b0f01e21ca405d80e30e5504663a280f1126502ee05d873a802b003c5878cb3123e14f428980e704c632cc587800f10ba03c439a400f8a8232cc0078015023212943db411999660054007892301ff12e448e40f390b212e442a4021804224e4074c4b1126d0086003808f1269005600a8b71001e00d40898021000e020e49684bf121d008648684bf1255005600785410f8603dc01a8491011e1efa007c01501e2003c2a08021094a1c5a010c01501e2003c29e851301ce098c3a384b900410056007853d0a26039c131876b16e221b425c8868801f14f428980e704c632cc00780150ec632cc5b8806790be016e25c885a802b003c65980f1002a2dc439984b90e6d0056078800f19661c42007c00f002a03c402d80f7002a03c416b8023039d016e5b880930e7a04ac3a04015876a019c29e851301ce098c07684090856005437a8d19081d00562158409076a019c29e80e70a3a2c3c2a08641002a014e68c83dc802b03fc09f8549055e09cc51d81c30dca0b7a007c53d0a26039c131800f00b603b2007c0670a7a147407880e901e608fc16b873f099a0ed4204842b196a001c08c800f0a8a19141cf80530c62197c00a406780ce1904041812f01e21c8429e851301ce098c25c811a825f019c3208094824b12d445840838c8214f428980e704c6019c41986410a7a144c1318d5880cf14f428980e704c6150432084a50eb619040338541094a190407880830e3d016e266805a823720c4078871e822300043bc410f894a33b2003c40d000d041e25980f481bf037c3764105801a1bd2071c2fb01c503e60008c7e81ef056407ac0f701ea210a07bc05f0f4103d6000887d02260a2c1448703117a1e84077cb45011503b605b886081cb12e443040e180021de43c88764817703c401a40b58f02017c41940af89821fea021c39b008502b6417805f0eed024625c8896811317a457d85ef0c2a1254266854704d6119203fc0010ee10176000888e809f022403f8045026e2ed4027807f0112011402e8137137d017603f805d0112011454580ad01222ad2056c089008a039c03f805d04222ed463e80db149e29cc3b7870f170e0b6c59585bf0ab615fc62e814c812302d45da8c7d149e3054539408980fe328c59281ed169a01fc02e8089156a2a0c135876f0f060ae409b8bb513722914092858f015e0bc450a408980fe01740b08091015a2d3416c8a8b026e2ed405d89bf01b6293c0278a1718261e0c62e81570aae1de45c28089033502465a6807f00ba1dbc06d8cb318a5004e048801281bb1da43ca82890ef901fe0b382d280bb017410582d280bb01fc02e807f01ba1c940708a7903ea0392070c04501c21c9412840e58e921d2c144874c81c32c3c0d940dd961e1b9203fcb0f0db900d601a87b901ba231c362807e81bb0004446828910a6017c3dc40d985121d82069c05f03b5004e1228012819710ac32180868193067c0bc807a813b32d4325860915d1025e25c81108127041c480408b96e2129409e81a880231294008407f8462129404940718ec60a243bb405b881210ac2aa808680af110423140458eda1e12016c05f0e4a01ec1058ca2803305743ef401380f60804651400b805a1e4a004c09d18b5000600080190236344433b400180260004121800b07720114004817b00ad0116022815e8017004c000805b002614d4000805f00fe14f404b800b002614d40008243050a0f8c064805f0116064c03840978002004c02f807f0016) (q (ReplayFast.packedGroup 6 0x5c0038407007625344518951078a030c2f44039808a12e401c404596aa12e40504039809e006c0068007080e00e44a58045022a32da01cc3b5009e2d5400680270036001c203809d099a00ec01c83c519f62a22027c00716aa101c0278053128a014407a80651231014659d80510bdd014e00684b912b901462ea84b900ee045c4a7404f800e00b45aa8001001a005c20388b512ca258c4a4804b847e149c0328441021501160068007080e02740c040418082205c260892c8083010425e880e808300340038407013a12f44094039808200b600080ef0037002405a8b55003603443e3401b809600e43e1801f003600b201cc04b007217a42f985ef0c2a0ed402580450a5200340038407009a1f8409183df04de1f7c01e8056809b17cc57d842b027d012e022800d002e001c20387d3007600d41da83c50bd2030c3e84045822201140068017000e101c00087750f061df438780150856048c5a08ae68073005c0038407007101165aa80010eed00fe2158096801b246c006403b802e0b5c01a80f10e7d00e659d8ae700ca1c52016c75109821eea013c51f0a4202c2012c009001e026a00bc0170012009401c802700ce002401280ed0072009c053891b000e101c016803b109e211c09b884a80770024076802d0072246c00384070976216443585250246300c215886c807300243af84bf0ecd00b6004803b007d009e68880ee804b0024016401b800e101c55482af196d005e004800f0131004e00780098002017c004802716aa037a004c0170012047c6298d6c801b2d1400f4009801200340b3801a8013009402f8013001a002401c8bcb0f5a18fc0728a4c8073017c009800d004e00245198025008a28840a080df0f2e1e0c3e787c304e210241da8a4f027a261c01c8053085a10a402d82db0b8218241ea80ae808b0094004801300be009c06f800d02722f2c027843714a2011406b87ce808b017c21581630f6d0096004805f004e037c00687c5006a009409c80eb009d00960098b4d04c62884133824900be1c4c0a48b290265002602f8013004a0114012805f004e037c006801301b609bc09e899f02722f2c004826704c610dc28c8249029210946958b23150a0494086402580be012c0068bcb086e00941e787b702361f12025c7770ef210243ba40458ef21ddc65b8782804f0034090815e8037017c0554017801a0024167401380120034000805f0089002601380090a160132004c009004e00045a6804d00a2004c09d854080272d340738013004e00340008017009601b403c801b14ca022c5364079954a022c54f406d969a039c013800d0002005c4d5801b1325012e5a680e7001a000400b804b00da04ac4d3801b131d01b65a680e70026003400080171346006c4c5404b969a039c009800d0002005c03680851532297c00dc26f0159002601383ab168a01e43c4809f0011004e0138697048a09845a6804b004e003400080171962017c00d852b0656338c5bf809f0026141408c401b85ea006c58e80d502a500ce24f8cb30655009e02f807b004e00ca03dc00100a32ed45a64033860a2d34000800d00fa013c12282610096039c00b805f00662c0c586809f1a9214f4006800100be14b429580ad086e0cac0128109079a04a40898ac080672d346588051048a0984000800d00fa059c03d817100660c145e58161018e0ef400282f5164e14b41954079848a0984006800100fe01e203ec07d00a102b6000805f04aa1e0c056877916961dd20a0c521023a05fa09fc047176504de59d862f00ed025e09183da80ef048c04b801080132ef4004807709d2140209ac7670ef60a243c94133940e052c516412f8856047421e401186ae0042096c32f002104ae19c801082530cdc0084125866a0042091c31300210476206801082371044008404f80be013a064c177019101fe02f807e8233017c00f40c98342032208bc3a10021044e05d87cf056e1dda031c0630021041e40680b4820b0adc037403d89260042014c029007903ee434805f0fbd03de42a805f0f7503d617d801081d7102c00840e587360042071caf70021001600280108177234c25988d6812f1254008409386860042045c33b002102161a9801080db0d04008406585fe0042023c26d1a7d00a601484d1098e258a01ec959008e256a014c02912bd00460008093007a21fc00888bf007a0a2407b805f1089004607a803d022603dc0088194807b00f403280f70022044a032c0f500ca12cc071806c80cb000407a84b311020a24460403d81ee03d4032803d0176045c688808480cb017c091403d80ca03dc0068113001e00f422a8d110115024e04b8b450125038e02f80f68177130407a40b5801e037a058c7c9016a235402f80b110b902d605a881b098224fa05ac7c90022251c25c893e816300041448898811f23240e688c9006a2d14465878f101a14b446888c51176124c04788cc80b7016c0df40af80b62ff2055c6c31a2d029e0898d390381028e25c88d881332d540824091958a09ac550407f859e3524009403b825a00ea03ccb2503da328a028cb25169a012c1228001001a014202dc05b0d7612cc35f405b896a12fc36f402d801e1bd200bc2450059003e090800f002e00860248b70801f003c1458021001e0a2c021c4b90161005e007828b0ece003c14580b6801f) (ReplayFast.packedGroup 6 0x218c42d8123085634c4598823c801b004c003800d0a5a203400d800900261bd4003800d0a5a20341448036801b1064001400b801622ac25988b28017002c1448009016e21a2005c0070016017c296880d0006105c009801a801700640018407001200e40058049001a08fc220805d00ca03f200dc01b00a500761da8003080e0024220806509722cec027854b0bd100662958b61000d00566548b3a800f000c2038009016a01a40108007082e019401d8b3b076a17a42f9801f168a00640368015007d000e0008cb3003a000c0048b0f00ce008c2a0803300da00ec0918069023a10ac21b8ae08047000c00f4021805a017200ec0030031006e25c8054802f00240184005808a045c030400380ce00845aa8b71075e006c0048b71105600840008017000a0cac00e802514c200bc5b8882b0002006c00180170656008a012c1230061008e21b8023113a22d4451812308562b82011c1170055006e00b80010a8212444158b71001202c400d802300ca0ed41d78003167617a40128029051212e4456402981da045c4354005865604c408f8b39075e001200dc035008d005e00080210a8212444158b71001200a4001801701d6008a00bc1210082045c08d801700350106076804100c612e402b4063851200aa020c8a305120102011c023010500c601884b900be225c144885a8063017c03a889c803b00c4193801c80532dc41d7401d986601c400e800500e600140318003038612940e580d309be00a403581b515ae2b2454a845d115a0114144886a80d7137c0948ab7159a13c4035811b019901d6144885e8053137c096809300522b92038c031013e01c4659832480e3031c05f8c33000900ee01d805e80df0a2444a405b80ba019407a805a800f001c09a406d800e0372034c00701c1019e0038bca80c3001c46d405f800e02ea02ec007011d016e00388c280b3001c4704057800e236202ac0070df9014e00386fe80a3001c41b404f800e20e2026c00710690126003883a808f001c46f4045800e2392021c00710e5010600388dc8073001c43c400d800e238a005c00711cd000e004800b000600e41448083056e003402080ec801b002c00180390512002400680f2808321442c0806e807300040018041017222440878038808300240058003005900ee0008070800700845aa80070016000c004828900761dac15b876301d601bc070403b8016000c14480090076246c021886710d600f4022885f01d60102022c0070002008401d80090016000c144804310ce01940228523056e246c296841701da046c6938ac5159e109c1db8075160e0fea021c00b00060a240048042808b002c001828901f6002401d800b00060a246b0403b8016000c1448009001a12942a0810f080e03b401d80c501f500ee15b806f0166216a001c0010012000c3ad803b021e1fa4418403b8012000402c8003800600040dc40038002000c01d801f001a1dda01dc001000600ec006810f112e13043fb403b800200840018b551139000e07583b5000200ec0228003116a228c2908b4b0856096421d86050bd618c459d844d1151000e000810f000603ac00084ff098a032c0444045800e002400f80f901c22454065403b81d61244022801f168a1dec01d877c808b124407584a5094622b401d88a88083219c435885f007701940918b3b0c5e0042016c001005900d600088a50512218a005c007007600840058417006a02ea01dc0070042002c0478417080e0024295803b16c2038201dc00701760004020852b076a002401d8b6101f10106003852b16c21dba005cb0f000e023c659800700920114020800b0002002405d804d15b6048c41b8877047e013c0238aef09ce30b41068090808f001c000887711ca02ec1da84c9008e2b140288aa104de30bc46d4051800e0b3c0648060808f009c0008543057e09b413582bd008e29a455085f5197e314c57c863114ee28a4559816d019e07c2027c007000202a403a8ac5035609b41358a69154232fc1438af9055901360038ce319760cac5778aeb00ea0402024c007001623a425c88e2808b002c00f4041800e002c047811b01462372005c00700122d1400680bb006a2dc4005811d01c1002e00380bb0f2a048c56d8b5300162b3a01ac0070002101c04783b5006a21d447188d90077013421580bc806b0ed40328b3b0bde17a42ea8025007a038a012c0070002239c46d804d10ed008600480b500420092014c02900ca01aa007c00f000200d4041803b000e10ac047811d014a0024416403b800e00d40478289025e180c57d8087098a1dd404a805500730744447402d81b21dd2011c007011e0254144885910ae21540918659088201a2007c023001e0172011c007001e023c14480f6803724ac48e87bb024e1c1a007c009001e005e000808d000e023c1448102801f001c04780010012222c006c0090a5a2d540834007802e006c006800700920024011800f0e15008e00d8007001a012400b84b300261c3200bc4b9001a12c40098708801b2d54006801701fe003401a801716aa010400d800d006a001c2038017022e2a24157806f01d1005e00d802d001a00d45aa8007080e248c49c892b196e13041578a89102900360168b550072008c01c804f005a005c0038407076a0034215843d0c0a17ac59d8ae700ca1d02006c001001a))) (q (ReplayFast.packedGroup 3 0xc203800900ca005408b8ab10051001600184070022004c002804700ca0052009c42b013a048c00980588023018402b801d0085001e00780190016000c0068417004e001c203801100be006c00f806100ae012c021401f80b6129463a401b8006101c00480ed00a2013421581230027019460140118012004c05b8003001a003c0098065000e105c00c8407003601bc59d85ef0982175414487f911420304087803d0732004200dc0130006003400780650016105c2038007094a31d4259889a8027003c0058003001a105c0048013112e227c41880810e3d004e00780190016000c0068417004e101c004828901da) (q (ReplayFast.packedGroup 1 0x105c0138009000a004407682891b0100460028003080e10ac008809d0246300c11e80650bf622a43258d308023000c203801112b6229408b81048023) (ReplayFast.packedGroup 0 0x4001800d082e001c00b800b000e003c00c8003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22858 : (runProg 6 (evenMask 217) (s22858,get4 s22858 0) p22858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h46 h54 h64 h79 h80 h94 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s22858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5244,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1163 71),Z6899,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2239,Z3756⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5450 u100 100) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1389 u92 92),Z7581,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2658,(R (R Z4187 u20 20) u127 127)⟩,⟨⟨Z499,(R (R Z5695 u100 100) u114 114),Z499,Z499⟩,Z1729,(R (R Z2926 u118 118) u128 128),(R (R Z4838 u100 100) u102 102)⟩,⟨⟨(R Z887 u20 20),Z6751,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1996 7),Z3454,(R Z5099 u20 20)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5298 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1213,Z7044,Z1213,Z1213⟩,(R u109 Z2334 109),Z3818⟩,⟨⟨(R u71 Z325 71),(R Z5489 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1484,Z7623,Z1484,Z1484⟩,Z2699,Z4358⟩,⟨⟨Z546,(R (R Z5757 u106 106) u117 117),Z546,Z546⟩,Z1805,(R u57 Z3030 57),(R Z4963 u78 78)⟩,⟨⟨Z945,Z6810,Z945,Z945⟩,Z2047,Z3546,(R (R (R Z5132 u20 20) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5354 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1242 57),Z7226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2509 57),Z3880⟩,⟨⟨(R u71 Z366 71),(R (R Z5594 u100 100) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u23 23),Z7771,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4550 u102 102) u127 127)⟩,⟨⟨Z599,(R (R Z5803 u114 114) u117 117),Z599,Z599⟩,Z1828,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R Z5044 u78 78) u114 114)⟩,⟨⟨Z1003,Z6855,Z1003,Z1003⟩,Z2145,Z3618,(R (R Z5154 u20 20) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5397 u112 112) u114 114),Z141,Z141⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7274,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2635,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u65 Z430 65),(R Z5640 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z7827,Z1659,Z1659⟩,(R (R Z2873 u117 117) u127 127),(R Z4682 u114 114)⟩,⟨⟨(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z808 u78 78) u79 79) 80) u112 112)⟩,(R Z1897 u45 45),Z3382,(R (R Z5078 u20 20) u106 106)⟩,⟨⟨(R Z1072 u117 117),Z6878,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2217,Z3689,(R (R Z5186 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5255 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1171 71),Z6909,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2243,Z3762⟩,⟨⟨Z267,(R Z5461 u102 102),Z267,Z267⟩,⟨(R u28 Z1395 28),Z7599,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2662,(R Z4274 u106 106)⟩,⟨⟨Z515,(R (R (R Z5704 u100 100) u117 117) u127 127),Z515,Z515⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R u57 Z2945 57),(R (R Z4890 u114 114) u117 117)⟩,⟨⟨Z907,Z6756,Z907,Z907⟩,(R u71 Z2012 71),Z3500,(R (R Z5114 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5304,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1221,Z7163,Z1221,Z1221⟩,Z2406,Z3824⟩,⟨⟨(R u71 Z332 71),(R Z5496 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7630,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u54 Z2722 54),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u28 Z556 28),(R (R Z5771 u106 106) u112 112),(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z1815 u100 100),(R u57 Z3034 57),(R (R Z4997 u78 78) u100 100)⟩,⟨⟨Z956,Z6815,Z956,Z956⟩,Z2055,Z3551,(R (R (R Z5137 u20 20) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5367 u102 102) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1271 121),Z7258,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2547 121),Z3884⟩,⟨⟨(R u71 Z370 71),(R (R Z5611 u106 106) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1581,Z7799,Z1581,Z1581⟩,Z2827,(R Z4578 u106 106)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5815 u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1832,(R (R Z3234 u61 61) u64 64),(R Z5057 u20 20)⟩,⟨⟨Z1012,Z6859,Z1012,Z1012⟩,(R (R Z2162 u46 46) u58 58),Z3644,(R Z5160 u20 20)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5407 u114 114) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,Z7283,Z1341,Z1341⟩,Z2642,(R Z4130 u20 20)⟩,⟨⟨Z450,(R Z5651 u127 127),Z450,Z450⟩,⟨(R u1 Z1674 1),Z7831,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2877 u117 117) u127 127),(R Z4753 u20 20)⟩,⟨⟨(R u1 Z817 1),Z6714,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1928,Z3388,(R Z5083 u20 20)⟩,⟨⟨Z1076,Z6885,Z1076,Z1076⟩,Z2223,Z3707,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5271 u106 106) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,Z6962,Z1182,Z1182⟩,Z2253,Z3782⟩,⟨⟨(R u7 Z306 7),(R Z5470 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),Z7605,(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,Z2666,Z4294⟩,⟨⟨Z522,(R Z5722 u102 102),Z522,Z522⟩,Z1765,(R u121 Z2956 121),(R (R Z4912 u20 20) u78 78)⟩,⟨⟨(R Z915 u114 114),Z6761,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u71 Z2019 71),Z3506,(R (R Z5120 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5321 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1226,Z7215,Z1226,Z1226⟩,Z2418,Z3835⟩,⟨⟨(R u7 Z337 7),(R Z5503 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,Z7668,Z1554,Z1554⟩,(R u62 (R u54 Z2774 54) 62),(R Z4494 u100 100)⟩,⟨⟨(R u80 Z577 80),(R Z5780 u106 106),(R u80 Z577 80),(R u80 Z577 80)⟩,Z1820,(R u121 Z3058 121),(R (R Z5022 u78 78) u112 112)⟩,⟨⟨Z966,Z6824,Z966,Z966⟩,(R (R Z2081 u100 100) u112 112),Z3585,(R (R (R Z5142 u20 20) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5373 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),Z7262,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u54 Z2579 54),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5616 u106 106) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u79 79) u127 127),Z7809,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,Z2836,Z4610⟩,⟨⟨(R u7 Z719 7),(R Z5844 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1836,Z3326,(R (R Z5063 u20 20) u106 106)⟩,⟨⟨(R Z1020 u92 92),Z6865,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2198,Z3651,(R (R (R Z5172 u20 20) u112 112) u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5427 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z1350 28),Z7291,(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2647,(R Z4154 u20 20)⟩,⟨⟨Z459,(R (R (R Z5666 u100 100) u106 106) u114 114),Z459,Z459⟩,⟨(R u65 Z1695 65),Z7847,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2888,(R Z4778 u114 114)⟩,⟨⟨(R u65 Z843 65),Z6725,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1981 7),Z3425,(R (R Z5090 u20 20) u100 100)⟩,⟨⟨Z1114,Z6890,Z1114,Z1114⟩,Z2230,Z3713,(R Z5207 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5279 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1206 u23 23),Z7010,(R Z1206 u23 23),(R Z1206 u23 23)⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3793⟩,⟨⟨(R u71 Z318 71),Z5476,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),Z7613,(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,(R (R Z2690 u20 20) u60 60),Z4334⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5742 u102 102) u114 114) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,Z1789,(R u121 Z2963 121),(R (R Z4930 u78 78) u112 112)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6774,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z2030,Z3522,(R (R (R Z5127 u20 20) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5349,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1232,Z7221,Z1232,Z1232⟩,Z2459,Z3861⟩,⟨⟨(R u7 Z344 7),(R Z5580 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1563,Z7708,Z1563,Z1563⟩,(R u62 (R u54 Z2783 54) 62),(R Z4518 u102 102)⟩,⟨⟨(R u80 Z585 80),(R (R Z5787 u106 106) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,Z1824,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R (R Z5036 u78 78) u112 112) u114 114)⟩,⟨⟨Z997,Z6835,Z997,Z997⟩,(R u121 Z2123 121),Z3610,(R (R (R Z5150 u20 20) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5379 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1291 28),Z7266,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2620,Z4038⟩,⟨⟨(R u65 Z422 65),(R (R Z5632 u112 112) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1611 28),Z7815,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2850 u23 23),(R Z4662 u112 112)⟩,⟨⟨(R u7 Z725 7),(R (R Z5853 u114 114) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1842,Z3353,(R (R Z5069 u20 20) u117 117)⟩,⟨⟨(R Z1044 u23 23),Z6870,(R Z1044 u23 23),(R Z1044 u23 23)⟩,Z2207,Z3661,(R (R Z5178 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5442 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,Z7535,Z1384,Z1384⟩,Z2652,(R Z4170 u20 20)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5676 u100 100) u117 117),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1706,Z2911,(R Z4807 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6740,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1990 7),Z3443,(R (R Z5095 u20 20) u112 112)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6895,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2235,Z3721,(R Z5215 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5252 u100 100) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),Z6900,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2240,Z3758⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5454 u102 102) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1390 u92 92),Z7584,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2659,(R Z4212 u102 102)⟩,⟨⟨Z500,(R (R (R Z5697 u100 100) u114 114) u127 127),Z500,Z500⟩,Z1735,(R (R Z2928 u118 118) u128 128),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z895,Z6752,Z895,Z895⟩,(R u7 Z1997 7),Z3489,(R (R Z5101 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5299 u114 114) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1215,Z7145,Z1215,Z1215⟩,(R u109 Z2336 109),Z3821⟩,⟨⟨(R u71 Z326 71),(R Z5491 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,Z7624,Z1485,Z1485⟩,(R u124 Z2701 124),(R Z4422 u100 100)⟩,⟨⟨(R u28 Z549 28),(R Z5758 u106 106),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1808,(R u57 Z3031 57),(R (R Z4972 u78 78) u112 112)⟩,⟨⟨Z947,Z6811,Z947,Z947⟩,Z2048,Z3547,(R (R Z5133 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5357 u100 100) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1265 121),Z7241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u71 Z367 71),(R (R Z5602 u102 102) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1577 u23 23),Z7778,(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z620,(R Z5804 u114 114),Z620,Z620⟩,Z1829,Z3231,(R (R (R Z5046 u78 78) u114 114) u127 127)⟩,⟨⟨Z1006,Z6856,Z1006,Z1006⟩,(R (R Z2157 u46 46) u58 58),Z3632,(R (R (R Z5156 u20 20) u106 106) u127 127)⟩⟩,⟨⟨⟨Z156,(R Z5403 u114 114),Z156,Z156⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7275,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2637,(R Z4102 u78 78)⟩,⟨⟨(R u65 Z431 65),(R (R Z5642 u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z7828,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2874 u117 117),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u112 112),(R (R Z5861 u114 114) u127 127),(R (R u80 (R Z809 u79 79) 80) u112 112),(R (R u80 (R Z809 u79 79) 80) u112 112)⟩,(R (R Z1920 u102 102) u117 117),Z3384,(R Z5079 u20 20)⟩,⟨⟨(R Z1073 u117 117),Z6880,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2219,Z3690,(R (R Z5187 u20 20) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5262 u102 102) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1172 71),Z6911,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2244,Z3763⟩,⟨⟨(R Z294 u78 78),(R Z5464 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1397 28),Z7601,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2663,Z4278⟩,⟨⟨Z517,(R (R Z5712 u102 102) u106 106),Z517,Z517⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u57 Z2947 57),(R Z4891 u114 114)⟩,⟨⟨(R Z912 u114 114),Z6757,(R Z912 u114 114),(R Z912 u114 114)⟩,(R u71 Z2013 71),Z3501,(R (R Z5115 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5307 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1222,Z7175,Z1222,Z1222⟩,Z2407,Z3825⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5498 u114 114) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7631,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u54 Z2729 54),(R Z4478 u100 100)⟩,⟨⟨(R u28 Z566 28),(R (R Z5776 u106 106) u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,(R Z1816 u100 100),(R u124 (R u121 Z3046 121) 124),(R (R Z5007 u78 78) u102 102)⟩,⟨⟨Z958,Z6816,Z958,Z958⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3564,(R (R (R Z5138 u20 20) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5368 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1274 121),Z7259,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2548 121),Z3885⟩,⟨⟨Z387,(R Z5612 u106 106),Z387,Z387⟩,⟨Z1584,Z7801,Z1584,Z1584⟩,Z2828,(R Z4594 u112 112)⟩,⟨⟨Z657,(R (R Z5838 u112 112) u114 114),Z657,Z657⟩,Z1833,Z3317,(R Z5058 u20 20)⟩,⟨⟨Z1015,Z6860,Z1015,Z1015⟩,Z2189,Z3645,(R (R Z5161 u20 20) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5409,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u28 Z1346 28),Z7284,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2643,(R Z4138 u20 20)⟩,⟨⟨Z452,(R (R Z5658 u100 100) u102 102),Z452,Z452⟩,⟨(R u65 Z1689 65),Z7843,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,(R (R Z4757 u20 20) u102 102)⟩,⟨⟨(R u1 Z823 1),Z6718,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1931,Z3390,(R (R Z5087 u20 20) u127 127)⟩,⟨⟨Z1077,Z6887,Z1077,Z1077⟩,Z2224,Z3708,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5272 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1203 u20 20) u23 23),Z6974,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,Z2264,Z3786⟩,⟨⟨(R u7 Z308 7),(R (R Z5472 u106 106) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u28 Z1417 28) u60 60),Z7607,(R (R u28 Z1417 28) u60 60),(R (R u28 Z1417 28) u60 60)⟩,Z2669,Z4302⟩,⟨⟨Z523,(R (R Z5738 u102 102) u114 114),Z523,Z523⟩,Z1773,(R u121 Z2957 121),(R (R (R Z4914 u20 20) u78 78) u112 112)⟩,⟨⟨(R Z916 u114 114),Z6762,(R Z916 u114 114),(R Z916 u114 114)⟩,(R u71 Z2021 71),Z3517,(R (R Z5121 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5324,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1228,Z7218,Z1228,Z1228⟩,Z2426,Z3839⟩,⟨⟨(R u7 Z338 7),(R (R Z5505 u117 117) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1556,Z7678,Z1556,Z1556⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u80 Z579 80),(R (R Z5782 u106 106) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,Z1821,(R u121 Z3059 121),(R (R Z5023 u78 78) u114 114)⟩,⟨⟨Z967,Z6825,Z967,Z967⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3586,(R (R Z5143 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5375 u106 106) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),Z7263,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2584 u58 58),(R Z4022 u112 112)⟩,⟨⟨(R u65 Z415 65),(R Z5619 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1604 u79 79) u127 127),Z7810,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2839,(R Z4618 u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5846 u112 112) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1837,Z3328,(R Z5064 u20 20)⟩,⟨⟨(R Z1021 u92 92),Z6866,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2200,Z3653,(R (R Z5173 u20 20) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5436 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1358,Z7366,Z1358,Z1358⟩,Z2648,(R (R Z4162 u20 20) u112 112)⟩,⟨⟨Z460,(R (R (R Z5668 u100 100) u106 106) u117 117),Z460,Z460⟩,⟨(R u65 Z1698 65),Z7850,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u54 Z2890 54),Z4781⟩,⟨⟨(R u65 Z845 65),Z6726,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1984 7),Z3427,(R (R Z5091 u20 20) u102 102)⟩,⟨⟨(R Z1123 u94 94),Z6892,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2232,Z3716,(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1207 u20 20) u23 23),Z7011,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R u110 (R u109 Z2323 109) 110),Z3795⟩,⟨⟨(R u71 Z319 71),(R Z5477 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,Z7614,Z1447,Z1447⟩,(R (R Z2691 u20 20) u60 60),(R Z4342 u112 112)⟩,⟨⟨(R Z541 u79 79),(R (R Z5747 u102 102) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1790,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4945 u78 78) u112 112)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6778,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,Z2041,Z3524,(R (R (R Z5128 u20 20) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5351 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1233,Z7223,Z1233,Z1233⟩,(R (R Z2475 u46 46) u64 64),Z3866⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5588 u100 100) u106 106),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1565,Z7714,Z1565,Z1565⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z587,(R (R Z5796 u112 112) u114 114),Z587,Z587⟩,Z1825,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R Z5037 u78 78) u112 112)⟩,⟨⟨Z999,Z6848,Z999,Z999⟩,(R u121 Z2125 121),Z3611,(R (R (R Z5151 u20 20) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5384 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z1302 28),Z7267,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2623,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z5633 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7823,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R Z2851 u23 23),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u80 Z801 80),(R Z5854 u114 114),(R u80 Z801 80),(R u80 Z801 80)⟩,Z1843,Z3355,(R Z5073 u20 20)⟩,⟨⟨(R Z1046 u23 23),Z6874,(R Z1046 u23 23),(R Z1046 u23 23)⟩,Z2210,Z3663,(R (R (R Z5179 u20 20) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5447 u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1385,Z7541,Z1385,Z1385⟩,Z2655,(R Z4172 u20 20)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,Z1723,Z2914,Z4810⟩,⟨⟨(R u65 Z853 65),Z6741,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1992 7),Z3445,(R (R Z5096 u20 20) u114 114)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z6896,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2236,Z3722,(R Z5221 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5253 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),Z6904,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2241,Z3759⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5458 u102 102) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1391 u92 92),Z7597,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2660,(R Z4232 u114 114)⟩,⟨⟨Z503,(R (R Z5698 u100 100) u117 117),Z503,Z503⟩,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R Z2929 u128 128),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨Z901,Z6753,Z901,Z901⟩,(R u71 Z2007 71),Z3495,(R Z5102 u20 20)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5300 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1217,Z7147,Z1217,Z1217⟩,(R (R u109 Z2347 109) u125 125),Z3822⟩,⟨⟨(R u71 Z328 71),(R Z5494 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1487,Z7625,Z1487,Z1487⟩,(R u124 Z2710 124),(R Z4442 u112 112)⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1813 u100 100),(R u57 Z3032 57),(R (R Z4984 u78 78) u112 112)⟩,⟨⟨Z950,Z6812,Z950,Z950⟩,Z2052,Z3548,(R (R (R Z5134 u20 20) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5358 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1268 121),Z7244,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2521 57),Z3882⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5608 u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1578 u23 23),Z7787,(R Z1578 u23 23),(R Z1578 u23 23)⟩,Z2825,(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R Z625 u45 45),(R (R Z5806 u114 114) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,Z1830,(R (R Z3232 u61 61) u64 64),(R (R Z5050 u78 78) u127 127)⟩,⟨⟨Z1008,Z6857,Z1008,Z1008⟩,(R (R Z2159 u46 46) u58 58),Z3633,(R (R Z5158 u20 20) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5404 u114 114) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7276,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2638,(R Z4124 u20 20)⟩,⟨⟨Z436,Z5644,Z436,Z436⟩,⟨(R u1 Z1666 1),Z7829,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2875 u117 117) u127 127),Z4698⟩,⟨⟨Z811,(R Z5867 u127 127),Z811,Z811⟩,Z1925,Z3385,(R (R Z5081 u20 20) u112 112)⟩,⟨⟨(R Z1074 u117 117),Z6881,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2220,Z3691,(R (R (R Z5189 u20 20) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5264 u102 102) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1174 71),Z6912,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2247,Z3776⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5466 u106 106) u112 112),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u28 Z1400 28),Z7602,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2664,(R Z4286 u112 112)⟩,⟨⟨Z518,(R (R Z5714 u102 102) u106 106),Z518,Z518⟩,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4898 u117 117)⟩,⟨⟨(R Z913 u114 114),Z6758,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u71 Z2016 71),Z3503,(R (R Z5116 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5317 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1223,Z7179,Z1223,Z1223⟩,Z2408,Z3830⟩,⟨⟨Z334,Z5500,Z334,Z334⟩,⟨(R Z1499 u125 125),Z7656,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2735,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,Z1817,(R u124 (R u121 Z3047 121) 124),(R (R (R Z5014 u78 78) u106 106) u112 112)⟩,⟨⟨Z961,Z6817,Z961,Z961⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3581,(R (R Z5139 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5369 u102 102) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),Z7260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u54 Z2566 54),(R Z3927 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R Z5613 u106 106) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u79 79),Z7802,(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2830,(R Z4598 u114 114)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5840 u112 112) u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z1834,Z3318,(R Z5060 u20 20)⟩,⟨⟨(R Z1017 u92 92),Z6862,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2194,Z3647,(R Z5162 u20 20)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5416 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 Z1347 28),Z7285,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2645,(R (R Z4142 u20 20) u100 100)⟩,⟨⟨Z453,(R (R (R Z5659 u100 100) u102 102) u117 117),Z453,Z453⟩,⟨(R u65 Z1692 65),Z7844,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2884,(R (R Z4762 u20 20) u114 114)⟩,⟨⟨(R u1 Z830 1),Z6723,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1937,Z3422,(R Z5088 u20 20)⟩,⟨⟨Z1103,Z6888,Z1103,Z1103⟩,Z2226,Z3710,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5274 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1204 u20 20) u23 23),Z6988,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,(R Z2267 u60 60),Z3789⟩,⟨⟨(R u7 Z315 7),(R Z5474 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),Z7608,(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,Z2672,(R Z4322 u100 100)⟩,⟨⟨Z529,(R (R (R Z5739 u102 102) u114 114) u117 117),Z529,Z529⟩,Z1787,(R u121 Z2961 121),(R (R (R Z4915 u20 20) u78 78) u114 114)⟩,⟨⟨Z917,Z6763,Z917,Z917⟩,(R u71 Z2022 71),Z3519,(R Z5122 u20 20)⟩⟩,⟨⟨⟨Z35,(R Z5346 u114 114),Z35,Z35⟩,⟨Z1229,Z7219,Z1229,Z1229⟩,(R Z2427 u45 45),Z3840⟩,⟨⟨(R u7 Z340 7),(R Z5507 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1557,Z7701,Z1557,Z1557⟩,(R u62 (R u54 Z2780 54) 62),(R Z4502 u100 100)⟩,⟨⟨Z581,(R (R Z5783 u106 106) u117 117),Z581,Z581⟩,Z1822,(R u121 Z3060 121),(R Z5024 u78 78)⟩,⟨⟨Z968,Z6828,Z968,Z968⟩,(R u57 Z2086 57),Z3606,(R (R Z5145 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5376 u106 106) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1288,Z7264,Z1288,Z1288⟩,Z2613,(R Z4026 u114 114)⟩,⟨⟨(R u65 Z418 65),Z5620,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u79 79) u127 127),Z7813,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R Z2848 u23 23),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u7 Z722 7),(R (R Z5847 u112 112) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1838,Z3341,(R (R Z5067 u20 20) u114 114)⟩,⟨⟨(R Z1022 u92 92),Z6868,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2202,Z3656,(R (R (R Z5174 u20 20) u112 112) u117 117)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5437 u114 114),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1378,Z7367,Z1378,Z1378⟩,Z2649,(R (R Z4166 u20 20) u114 114)⟩,⟨⟨Z469,(R (R Z5674 u100 100) u114 114),Z469,Z469⟩,⟨(R u65 Z1700 65),Z7852,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2897,(R Z4788 u102 102)⟩,⟨⟨(R u65 Z847 65),Z6730,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1986 7),Z3428,(R (R Z5092 u20 20) u106 106)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z6893,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2233,Z3718,(R Z5212 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5292 u112 112) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1209,Z7015,Z1209,Z1209⟩,(R u110 (R u109 Z2325 109) 110),Z3799⟩,⟨⟨(R u71 Z321 71),Z5478,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1458,Z7615,Z1458,Z1458⟩,(R (R Z2692 u20 20) u60 60),(R Z4346 u114 114)⟩,⟨⟨(R Z544 u79 79),(R (R Z5755 u106 106) u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,Z1791,Z3018,(R (R Z4946 u78 78) u114 114)⟩,⟨⟨(R Z943 u23 23),Z6806,(R Z943 u23 23),(R Z943 u23 23)⟩,Z2042,Z3525,(R (R Z5129 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5352 u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z7224,Z1235,Z1235⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3868⟩,⟨⟨(R u71 Z363 71),(R (R Z5592 u100 100) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1566,Z7715,Z1566,Z1566⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4532 u102 102) u114 114)⟩,⟨⟨(R u80 Z590 80),(R (R Z5798 u112 112) u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,Z1826,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R Z5039 u78 78) u112 112)⟩,⟨⟨Z1000,Z6851,Z1000,Z1000⟩,(R u121 (R u109 Z2126 109) 121),Z3613,(R (R Z5152 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5385,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7269,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2632,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u65 Z427 65),(R Z5635 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1640 80),Z7824,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2858,(R Z4674 u114 114)⟩,⟨⟨(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112),(R (R Z5856 u114 114) u127 127),(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z806 u78 78) u79 79) 80) u112 112)⟩,(R Z1893 u45 45),Z3357,(R (R Z5076 u20 20) u100 100)⟩,⟨⟨(R Z1049 u23 23),Z6875,(R Z1049 u23 23),(R Z1049 u23 23)⟩,Z2212,Z3665,(R (R Z5180 u20 20) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5448 u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1387,Z7569,Z1387,Z1387⟩,Z2656,(R (R Z4176 u20 20) u117 117)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1724,Z2923,(R Z4832 u114 114)⟩,⟨⟨(R u65 Z854 65),Z6743,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1993 7),Z3446,(R Z5097 u20 20)⟩,⟨⟨(R u71 Z1158 71),Z6897,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2237,Z3729,(R Z5235 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5254 u100 100) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),Z6908,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2242,Z3760⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5460 u102 102) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1392 u92 92),Z7598,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2661,(R Z4266 u100 100)⟩,⟨⟨Z514,(R (R Z5702 u100 100) u117 117),Z514,Z514⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z2930 u118 118) u128 128),(R (R Z4862 u106 106) u114 114)⟩,⟨⟨Z904,Z6755,Z904,Z904⟩,(R u71 Z2010 71),Z3498,(R (R Z5111 u20 20) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5302 u114 114) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1219,Z7158,Z1219,Z1219⟩,Z2401,Z3823⟩,⟨⟨(R u71 Z329 71),(R (R Z5495 u114 114) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7627,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2715 u100 100) u114 114),Z4458⟩,⟨⟨Z555,(R (R (R Z5770 u106 106) u112 112) u117 117),Z555,Z555⟩,(R Z1814 u100 100),(R u57 Z3033 57),(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨Z952,Z6813,Z952,Z952⟩,Z2053,Z3550,(R (R Z5135 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5363 u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1270 121),Z7257,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2522 57),Z3883⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5610 u106 106) u112 112),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1579 u23 23),Z7798,(R Z1579 u23 23),(R Z1579 u23 23)⟩,Z2826,(R Z4570 u106 106)⟩,⟨⟨(R u109 Z644 109),Z5808,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1831,(R (R Z3233 u61 61) u64 64),(R (R Z5055 u78 78) u127 127)⟩,⟨⟨Z1009,Z6858,Z1009,Z1009⟩,(R (R Z2161 u46 46) u58 58),Z3642,(R (R Z5159 u20 20) u114 114)⟩⟩,⟨⟨⟨Z163,(R Z5405 u114 114),Z163,Z163⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7278,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2639,(R Z4126 u20 20)⟩,⟨⟨Z440,(R Z5646 u127 127),Z440,Z440⟩,⟨(R u1 Z1672 1),Z7830,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2876 u127 127),(R (R Z4745 u78 78) u114 114)⟩,⟨⟨(R u1 Z814 1),Z6713,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u54 Z1927 54),Z3386,(R (R Z5082 u20 20) u114 114)⟩,⟨⟨(R Z1075 u117 117),Z6884,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2222,Z3696,(R (R Z5191 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5268 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1175 71),Z6920,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2249,Z3780⟩,⟨⟨(R u7 Z304 7),(R (R Z5467 u106 106) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1406 28),Z7604,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2665,(R Z4290 u114 114)⟩,⟨⟨Z519,(R (R (R Z5716 u102 102) u106 106) u127 127),Z519,Z519⟩,(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R u121 Z2955 121),(R (R Z4906 u20 20) u78 78)⟩,⟨⟨(R Z914 u114 114),Z6759,(R Z914 u114 114),(R Z914 u114 114)⟩,(R u71 Z2018 71),Z3505,(R (R Z5117 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1225,Z7185,Z1225,Z1225⟩,Z2411,Z3833⟩,⟨⟨(R u7 Z335 7),(R Z5502 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,Z7662,Z1553,Z1553⟩,Z2738,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z576,(R (R Z5779 u106 106) u117 117),Z576,Z576⟩,Z1819,(R u124 (R u121 Z3048 121) 124),(R (R (R Z5015 u78 78) u106 106) u114 114)⟩,⟨⟨Z964,Z6821,Z964,Z964⟩,(R (R Z2079 u100 100) u102 102),Z3583,(R (R (R Z5141 u20 20) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5370 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),Z7261,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2576,(R Z3978 u20 20)⟩,⟨⟨(R u1 Z392 1),(R Z5614 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u79 79) u127 127),Z7808,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2833,Z4602⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1835,Z3322,(R (R Z5061 u20 20) u100 100)⟩,⟨⟨(R Z1018 u92 92),Z6864,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2196,Z3649,(R (R Z5164 u20 20) u127 127)⟩⟩,⟨⟨⟨Z188,Z5426,Z188,Z188⟩,⟨(R u28 Z1349 28),Z7287,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2646,(R (R Z4150 u20 20) u106 106)⟩,⟨⟨Z456,(R (R Z5660 u100 100) u102 102),Z456,Z456⟩,⟨(R u65 Z1694 65),Z7845,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2885,(R (R Z4764 u20 20) u117 117)⟩,⟨⟨(R u65 Z840 65),Z6724,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1977,Z3424,(R Z5089 u20 20)⟩,⟨⟨Z1108,Z6889,Z1108,Z1108⟩,Z2228,Z3712,(R Z5202 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5276 u106 106) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1205 u20 20) u23 23),Z7005,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u124 Z2278 124),Z3791⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5475 u114 114),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),Z7609,(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,(R Z2689 u20 20),(R Z4330 u106 106)⟩,⟨⟨Z535,(R (R Z5740 u102 102) u114 114),Z535,Z535⟩,Z1788,(R u121 Z2962 121),(R (R (R Z4920 u20 20) u78 78) u127 127)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6766,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,(R u71 Z2023 71),Z3521,(R (R Z5126 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5347,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1231,Z7220,Z1231,Z1231⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3854⟩,⟨⟨(R u7 Z341 7),Z5516,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,Z7705,Z1560,Z1560⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,Z1823,(R u124 Z3105 124),(R Z5026 u78 78)⟩,⟨⟨Z969,Z6832,Z969,Z969⟩,(R u121 (R u109 Z2121 109) 121),Z3609,(R (R Z5148 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5377 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1290 28),Z7265,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2619,Z4030⟩,⟨⟨(R u65 Z421 65),(R Z5621 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z7814,Z1606,Z1606⟩,(R Z2849 u23 23),(R Z4654 u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5851 u112 112) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1839,Z3351,(R Z5068 u20 20)⟩,⟨⟨Z1023,Z6869,Z1023,Z1023⟩,Z2206,Z3658,(R (R Z5175 u20 20) u112 112)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5438,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1381,Z7388,Z1381,Z1381⟩,Z2651,(R (R Z4168 u20 20) u114 114)⟩,⟨⟨Z480,(R Z5675 u100 100),Z480,Z480⟩,(R u65 Z1701 65),Z2910,(R Z4793 u114 114)⟩,⟨⟨(R u65 Z849 65),Z6735,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1987 7),Z3430,(R Z5093 u20 20)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z6894,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2234,Z3719,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5295 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,Z7017,Z1210,Z1210⟩,(R u110 (R u109 Z2330 109) 110),Z3800⟩,⟨⟨(R u71 Z322 71),(R (R Z5488 u112 112) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,Z7616,Z1461,Z1461⟩,(R u124 Z2697 124),Z4350⟩,⟨⟨(R Z545 u79 79),(R Z5756 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1803,(R u57 Z3029 57),(R (R Z4960 u78 78) u114 114)⟩,⟨⟨Z944,Z6809,Z944,Z944⟩,Z2044,Z3545,(R (R (R Z5131 u20 20) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5353 u100 100) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),Z7225,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3875⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5593 u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1572,Z7727,Z1572,Z1572⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4539 u102 102) u117 117)⟩,⟨⟨(R Z596 u92 92),(R Z5802 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1827,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R (R Z5041 u78 78) u112 112) u127 127)⟩,⟨⟨Z1002,Z6852,Z1002,Z1002⟩,(R u121 (R u109 Z2128 109) 121),Z3615,(R (R (R Z5153 u20 20) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5387,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1322,Z7273,Z1322,Z1322⟩,Z2634,(R (R Z4075 u78 78) u100 100)⟩,⟨⟨(R u65 Z428 65),(R Z5638 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7825,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4679 u114 114) u117 117)⟩,⟨⟨(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112),(R (R Z5857 u114 114) u117 117),(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112),(R (R u80 (R (R Z807 u78 78) u79 79) 80) u112 112)⟩,Z1894,Z3359,(R (R Z5077 u20 20) u102 102)⟩,⟨⟨Z1070,Z6877,Z1070,Z1070⟩,Z2213,Z3670,(R (R (R Z5182 u20 20) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5449 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1388 u92 92),Z7580,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2657,(R Z4178 u20 20)⟩,⟨⟨Z493,(R (R (R Z5694 u100 100) u114 114) u117 117),Z493,Z493⟩,Z1726,(R (R Z2925 u118 118) u128 128),Z4835⟩,⟨⟨(R u65 Z856 65),Z6747,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1995 7),Z3452,(R (R Z5098 u20 20) u117 117)⟩,⟨⟨(R u71 Z1161 71),Z6898,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2238,Z3754,(R Z5241 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22858 ok22858)
