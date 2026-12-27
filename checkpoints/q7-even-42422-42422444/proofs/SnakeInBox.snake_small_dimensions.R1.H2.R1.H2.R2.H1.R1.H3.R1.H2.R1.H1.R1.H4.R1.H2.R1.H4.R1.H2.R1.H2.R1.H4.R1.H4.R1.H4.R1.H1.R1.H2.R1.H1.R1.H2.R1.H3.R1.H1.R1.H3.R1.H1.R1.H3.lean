import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39094 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839886428602432) (lf 6494019610548032061466) (lf 90117)) (node (lf 55528894308389) (lf 125351037190184) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 8855392024062220468288) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 1130514567479771162) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 131950724382810) (lf 7969885249331675054128) (lf 1138699)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 963882476483821644) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 1130512369932877872) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 1026920781068402716) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8412724202890844700724) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 8456585306) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244369) (lf 7453232278088559411208) (lf 3244369) (lf 3244369))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 123157516992608) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 1130507969470382092) (lf 16577781959) (lf 16577781959)) (node (lf 1116978478823964700) (lf 7674755338759085572108) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1597573) (lf 112155286896647) (lf 882809985133166624) (lf 1597573)) (node (lf 10846892702916925472774) (lf 1117024657037197352) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 1008911876761583680) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 138002668584992) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049477) (lf 1117018061242564708) (lf 8191291226307494019142) (lf 95118293049477)) (node (lf 35737416622121) (lf 1080963978207559732) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 1117004865827848268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326247) (lf 1130517868833275972) (lf 3326247) (lf 3326247))) (node (node (lf 10537312403) (lf 85767947354140) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998078634) (lf 102266796064826) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001951) (lf 1080990361923174502) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 8191291192222633558024) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 131953610063912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 864793390150582330) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1103472078591655956) (lf 7181262891) (lf 7181262891)) (node (lf 7113867271) (lf 7010555462912068419604) (lf 7113867271) (lf 7113867271)))) (node (node (node (lf 1409392645) (lf 1008918476045942860) (lf 8191102056431446442020) (lf 1409392645)) (node (lf 3288670245) (lf 7084387488397454164012) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1080976068271767624) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1103496268921569316) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 100066027438108) (lf 647199) (lf 647199)) (node (lf 131954281685136) (lf 963869282075738164) (lf 131954281685136) (lf 131954281685136)) (node (lf 8191327264458147414166) (lf 9150611997831264501844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178809) (lf 1130522267685158992) (lf 3178809) (lf 3178809))) (node (node (lf 1237015) (lf 1008892084881145884) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 117659958689864) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338081) (lf 1103473177297993736) (lf 6510338081) (lf 6510338081)) (node (lf 3482023) (lf 675616912067182604) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 1035933474257109032) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 102261695660090) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523702375) (lf 134700240994326) (lf 8523702375) (lf 8523702375)) (node (lf 98965106933812) (lf 891795194289324054) (lf 98965106933812) (lf 98965106933812)))) (node (node (node (lf 188423) (lf 117656804606038) (lf 7231916403891613597738) (lf 188423)) (node (lf 1417261) (lf 918828889097732140) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8456454216) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260685) (lf 1103503965637296166) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 7527082315773431414812) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 954862084163272756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691792317210438565960) (lf 1117010363788755030) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162439) (lf 7305586267904576503816) (lf 3162439) (lf 3162439))) (node (node (lf 14563860629) (lf 810742494416699432) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 1117009268035223636) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130522262853320712) (lf 15369789603) (lf 15369789603)) (node (lf 3441023) (lf 972854491231813644) (lf 3441023) (lf 3441023))) (node (node (lf 1335331) (lf 963886874261880872) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 963875879145504832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506990543024) (lf 1103496267982045206) (lf 132506990543024) (lf 132506990543024)) (node (lf 117659959091286) (lf 7453367393773962166294) (lf 117659959091286) (lf 117659959091286))))) (node (node (node (node (lf 286727) (lf 1008911876090232839) (lf 7969876230037792391194) (lf 286727)) (node (lf 125905692565667) (lf 136347495645224) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 8265105220901695832128) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 134701180551200) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 9329164378) (lf 8191327243009885143088) (lf 614411)) (node (lf 1062946280693858444) (lf 94566456573996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 1035940071327088716) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 1130525564072607792) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 7527109337371195686940) (lf 10403094675) (lf 10403094675)) (node (lf 8120705077) (lf 1008905281033994292) (lf 8120705077) (lf 8120705077)) (node (lf 745549) (lf 9150612004428334268512) (lf 745549) (lf 745549)) (node (lf 3391829) (lf 7231916385199915925512) (lf 3391829) (lf 3391829))) (node (node (lf 102815008792731) (lf 1116991671687872552) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311491) (lf 1117018064128245860) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1130512367516958732) (lf 135805189808295) (lf 135805189808295)) (node (lf 12214919208) (lf 7231799298206673846292) (lf 12214919208) (lf 12214919208)))) (node (node (node (lf 1204363) (lf 9328869448) (lf 891820483057057824) (lf 1204363)) (node (lf 10847144907794593103878) (lf 7822230229749414133804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 1103473179177041956) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 126452897923174) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446953) (lf 7527136372163099492404) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748119) (lf 9150548947436481200212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260715) (lf 1130514570432561222) (lf 3260715) (lf 3260715))) (node (node (lf 117110136283283) (lf 7822338307344378200092) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227823600260169882) (lf 918839889314283584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424664121374) (lf 1103458883646619656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457381) (lf 666609712812425228) (lf 3457381) (lf 3457381))) (node (node (lf 10537353356) (lf 963872580610506792) (lf 10537353356) (lf 10537353356)) (node (lf 98531217821732469624815622) (lf 954865381221662778) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 1130500273425743892) (lf 16175177901) (lf 16175177901)) (node (lf 9329164328) (lf 7969786154746709934100) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 4630683653) (lf 963886877818667092) (lf 7305793448880598712356) (lf 4630683653)) (node (lf 1400875) (lf 864785692495446060) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 116554273030216) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 1130525563267301412) (lf 3318163) (lf 3318163))) (node (node (lf 1187975) (lf 963856087935942684) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 1080962874132201524) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1008923970718351446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359035) (lf 1130525566756962392) (lf 3359035) (lf 3359035))) (node (node (lf 1252047977422446598) (lf 1116978477548650524) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 105015844192414) (lf 136351656640584) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510223393) (lf 1130500272620437512) (lf 6510223393) (lf 6510223393)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 105561572507688) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1008908578226700346) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523669583) (lf 1103473178237517846) (lf 8523669583) (lf 8523669583)) (node (lf 1035926879402246196) (lf 8191102048734865047574) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1237127) (lf 1008923973604081750) (lf 7674737340853250474026) (lf 1237127)) (node (lf 26941055082509) (lf 8412670155297269645356) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670224) (lf 126450951569480) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211535) (lf 1103489672254357546) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 8412526031313100505116) (lf 5435957257) (lf 5435957257)) (node (lf 1098977826827436180) (lf 963869282344288308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384981) (lf 1080987063388209242) (lf 14564384981) (lf 14564384981)) (node (lf 3293511) (lf 891787497707929608) (lf 3293511) (lf 3293511))) (node (node (lf 118757323341960) (lf 1008900880973791272) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 117659958853718) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 1130484879725854732) (lf 195719848542276) (lf 195719848542276)) (node (lf 85771235426332) (lf 7305676342096147333132) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 11208532131) (lf 1035944469373550632) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 1080969471201968192) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 134700509429786) (lf 679987) (lf 679987)) (node (lf 125356540485732) (lf 7453376400973216923670) (lf 125356540485732) (lf 125356540485732))))) (node (node (node (node (lf 286739) (lf 1026926277485690944) (lf 7969930273233320935450) (lf 286739)) (node (lf 125906229436549) (lf 123152416636968) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323533) (lf 963875881829974080) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 138000118136864) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 1035951066443415563) (lf 7969930293024530235454) (lf 1663115)) (node (lf 401455) (lf 100067638313012) (lf 401455) (lf 401455)) (node (lf 9002984002601856041108) (lf 112158642487372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 1130517868430622782) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 7822284264148849655836) (lf 12013723795) (lf 12013723795)) (node (lf 171531867521064) (lf 1080962874132480052) (lf 171531867521064) (lf 171531867521064)) (node (lf 794653) (lf 1035951068054077536) (lf 794653) (lf 794653)) (node (lf 3473751) (lf 7305793433487435923464) (lf 3473751) (lf 3473751))) (node (node (lf 837756402579759242) (lf 112162400469032) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840311429) (lf 136351656640618) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 1130517865075179532) (lf 16712081639) (lf 16712081639)) (node (lf 9060286504) (lf 6272586620770541846548) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 1597587) (lf 126452897726536) (lf 936857579513495584) (lf 1597587)) (node (lf 126456052375686) (lf 810742499382820908) (lf 126456052375686) (lf 126456052375686)) (node (lf 778319) (lf 1116998268758081600) (lf 778319) (lf 778319)) (node (lf 136905708437720) (lf 1130500274499485732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046286980775231620) (lf 9329164394) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491159056) (lf 8265006135112823734324) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 1080980466318393428) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457325) (lf 1130522267014070342) (lf 3457325) (lf 3457325))) (node (node (lf 12147925125) (lf 9150503880653881835548) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705567) (lf 1008911881861857344) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160269340878) (lf 1103464381204840456) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391851) (lf 6493920523659648335884) (lf 3391851) (lf 3391851))) (node (node (lf 2214846491) (lf 1080966172666970152) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 102263037689914) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080994217999302828) (lf 1130512368053829652) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 954857688062918700) (lf 7969885233938512265236) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 13221568645) (lf 1026937272333533268) (lf 8191147093527231856678) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 864785694911365164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 117653784674376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 1103489671985922086) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 1080949679992406044) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 918833286070501428) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 1117010363385856086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522875) (lf 7231754255613330292744) (lf 3522875) (lf 3522875))) (node (node (lf 14429642899) (lf 1008892085552283676) (lf 14429642899) (lf 14429642899)) (node (lf 35738356162593) (lf 1035940076695896140) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313240) (lf 1130511267736879112) (lf 15101313240) (lf 15101313240)) (node (lf 3449251) (lf 6272586616372495335436) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 123151745351720) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852041) (lf 1035930175990972474) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584173789402480686) (lf 1103478675795738646) (lf 13503584173789402480686) (lf 13503584173789402480686)) (node (lf 1080962875676033076) (lf 7231916392896497319958) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 40134925950981) (lf 117656804900950) (lf 7305766433879904206896) (lf 40134925950981)) (node (lf 97318390292645) (lf 963864886713696300) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 954875277229064268) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 1130514568553513002) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 837769596718497820) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9150548929844295155764) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 1080989262411497562) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195211) (lf 6493992579054663139336) (lf 3195211) (lf 3195211))) (node (node (lf 14496727176) (lf 100067638149160) (lf 14496727176) (lf 14496727176)) (node (lf 14161600707) (lf 125356540199002) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 134699569905676) (lf 125909316706469) (lf 125909316706469)) (node (lf 85771235688476) (lf 7305703363693911605260) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 12013854883) (lf 117653784674344) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532298) (lf 918839883140268096) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007267) (lf 1130494776270176282) (lf 2007267) (lf 2007267)) (node (lf 136351656763512) (lf 7674755344256643710998) (lf 136351656763512) (lf 136351656763512))))) (node (node (node (node (lf 1106053) (lf 1080969472745799744) (lf 855780690384781344) (lf 1106053)) (node (lf 1026919682161262724) (lf 1117018059967332392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 1080969471202115648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 138001863180320) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 123154363039840) (lf 8191291225207982391364) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 100067638460468) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 8855446073854818779212) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 1103490773510832196) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 864776897476165660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629402) (lf 1116991672091082804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 9150666047623862812768) (lf 1826911) (lf 1826911)) (node (lf 3473755) (lf 7674737322161552801800) (lf 3473755) (lf 3473755))) (node (node (lf 18143888236565) (lf 123157516910632) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 136351656689784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16108011748) (lf 1130485979774369812) (lf 16108011748) (lf 16108011748)) (node (lf 125353386082344) (lf 891794094777696276) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 872488965) (lf 131950455947336) (lf 999913472794427424) (lf 872488965)) (node (lf 22542605918217) (lf 100067101589548) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 1116998269160849472) (lf 13893198023) (lf 13893198023)) (node (lf 16779215084) (lf 1103490771363348516) (lf 16779215084) (lf 16779215084))) (node (node (lf 647185) (lf 136348502573176) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 8855301945472603127860) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653068487) (lf 1008922871877861460) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309873) (lf 1103500669518282826) (lf 3309873) (lf 3309873))) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719070832476190) (lf 1080969475899916352) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1008928926440472734) (lf 134699301470216) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309935) (lf 7453151215494289850380) (lf 3309935) (lf 3309935))) (node (node (lf 2080595991) (lf 963875879145439272) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575395639430) (lf 8265096210403906191418) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584178223) (lf 1103500665894404116) (lf 7584178223) (lf 7584178223)) (node (lf 864790093561856052) (lf 7010456384819777716246) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 11074183301) (lf 1080980467862077524) (lf 8191246172719034187814) (lf 11074183301)) (node (lf 94569476931722) (lf 7896125292435443646508) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353743) (lf 123151745499208) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326217) (lf 1130514568285077542) (lf 3326217) (lf 3326217))) (node (node (lf 927828394321723526) (lf 7084324429206577840156) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 9150593984532266614870) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309887) (lf 666607513789169672) (lf 3309887) (lf 3309887))) (node (node (lf 100615985488019) (lf 1035913683316555804) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581246) (lf 116560447094868) (lf 1581246) (lf 1581246)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 792710503452639244) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884652048) (lf 954875276826345512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829040083011) (lf 102263037968442) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177937) (lf 1130511268676403222) (lf 16175177937) (lf 16175177937)) (node (lf 105565330604043) (lf 7231979443291280621590) (lf 105565330604043) (lf 105565330604043)))) (node (node (node (lf 79791760605864921497911300) (lf 126450683035659) (lf 7674728336952530599984) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 1080958476085837868) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 954875278302806092) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 1130522265135022122) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 954863187030343708) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 98963160776756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 1117019159478976602) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3342667) (lf 6272640657369000624136) (lf 3342667) (lf 3342667))) (node (node (lf 50029725442067) (lf 954862082686615592) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 136351656640602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1103473177566429196) (lf 1892455) (lf 1892455)) (node (lf 1035913683047514123) (lf 7674728317161321299980) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 8338730055520019054755) (lf 1080981565829988392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 954868680159297600) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 1130507970409906202) (lf 2023651) (lf 2023651)) (node (lf 102263910252602) (lf 765696601867157530) (lf 102263910252602) (lf 102263910252602)))))) (node (node (node (node (node (lf 155653) (lf 954868683179196480) (lf 7305676349792728727578) (lf 155653)) (node (lf 55528894341157) (lf 126450683035688) (lf 55528894341157) (lf 55528894341157)) (node (lf 12248998395249496195084) (lf 9150539929242110165056) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056371) (lf 1130517866014703642) (lf 2056371) (lf 2056371))) (node (node (lf 106507) (lf 136348502523994) (lf 8191246178216592326704) (lf 106507)) (node (lf 1062946280693907620) (lf 1008900882987483180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 1130514568956166192) (lf 3162395) (lf 3162395))) (node (node (lf 1812111379) (lf 100066027978780) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1008905279691817012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287405265141786) (lf 1117024657037197402) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260753) (lf 7674593206973476683784) (lf 3260753) (lf 3260753))) (node (node (lf 85232590831888008332066826) (lf 1035926877187244072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1080987068085960800) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 1103489670241091596) (lf 16577781927) (lf 16577781927)) (node (lf 85770967695388) (lf 7969930265536739541004) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 1204359) (lf 112159514787912) (lf 891817184522125344) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 131949851967528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 8855446067257749012544) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 134704670638112) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 126450951569419) (lf 8191327255104513048646) (lf 112710479093893)) (node (lf 35737416605737) (lf 1116992775226589236) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162411) (lf 1103500669115629636) (lf 3162411) (lf 3162411))) (node (node (lf 12147925139) (lf 1008892084880998428) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078618) (lf 1080966177365033018) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451415) (lf 9150666050922397696102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375461) (lf 8191327221019652587528) (lf 3375461) (lf 3375461))) (node (node (lf 86322065875085) (lf 136351656640552) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 8855301948771138011194) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 1130493676355878932) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 9329000488) (lf 7231916391796985692180) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 2483134469) (lf 1035940071326973963) (lf 7231916400593078714404) (lf 2483134469)) (node (lf 26940786647049) (lf 837764095804915756) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 1117004865827602504) (lf 53331750412361) (lf 53331750412361)) (node (lf 3219847) (lf 1130517866685792292) (lf 3219847) (lf 3219847))) (node (node (lf 647215) (lf 864776894657396764) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 98962086887476) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1117009263874359380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227961) (lf 1103503968455868496) (lf 3227961) (lf 3227961))) (node (node (lf 1252017190627065862) (lf 1026906483659063324) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105565935583414) (lf 12214550600) (lf 105565935583414) (lf 105565935583414)) (node (lf 53332690018385) (lf 1130494775062216712) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359091) (lf 6493929530858903093260) (lf 3359091) (lf 3359091))) (node (node (lf 6375858207) (lf 105560230330408) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1080966172667232314) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181492303) (lf 137998775877654) (lf 7181492303) (lf 7181492303)) (node (lf 1008905281637974068) (lf 936831191234117654) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 319495) (lf 117657073041494) (lf 7305703380186586021930) (lf 319495)) (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670284) (lf 1117015860944044104) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293453) (lf 1130525563401519142) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 7822230220953321111580) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 8855392017465150701620) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987498056) (lf 1026943867054456922) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211591) (lf 8191029983444245594120) (lf 3211591) (lf 3211591))) (node (node (lf 14563860617) (lf 864785690750451752) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 116560447389780) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103503963624030216) (lf 15504007363) (lf 15504007363)) (node (lf 3506559) (lf 999876089398689804) (lf 3506559) (lf 3506559))) (node (node (lf 2617548835) (lf 116554273030184) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 105559156654144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1130517865746268182) (lf 974947) (lf 974947)) (node (lf 12214952026) (lf 7674728322658879438870) (lf 12214952026) (lf 12214952026))))) (node (node (node (node (lf 155659) (lf 1008911878707740736) (lf 7453376403172240179226) (lf 155659)) (node (lf 125906229436579) (lf 8456454184) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 963875880487796800) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 137999715434528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 1026943869403299936) (lf 7305793463174249873470) (lf 1155211)) (node (lf 3288719403) (lf 9150666019036560490540) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 112157300310092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 1130511271360757822) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 837755298638151708) (lf 12013707411) (lf 12013707411)) (node (lf 8120606761) (lf 9150611980239078457396) (lf 8120606761) (lf 8120606761)) (node (lf 745501) (lf 1035951066711900256) (lf 745501) (lf 745501)) (node (lf 3473749) (lf 7305703361494888349704) (lf 3473749) (lf 3473749))) (node (node (lf 102814874558611) (lf 98964502642728) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 126456051875942) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 1103492968776024076) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 102263909990440) (lf 7305586274501646270484) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1335435) (lf 123154362794056) (lf 936856480001851424) (lf 1335435)) (node (lf 127005875298467) (lf 810742496966901804) (lf 127005875298467) (lf 127005875298467)) (node (lf 647243) (lf 1035933474525855808) (lf 647243) (lf 647243)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 126452293746699) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 7822284277342989189172) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 1008922871206723668) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309867) (lf 1103496271203270726) (lf 3309867) (lf 3309867))) (node (node (lf 10537312389) (lf 918820091930968092) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 954868686333313088) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1130480481410842632) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506533) (lf 6051198665889813790732) (lf 3506533) (lf 3506533))) (node (node (lf 86321998758028) (lf 102260621656104) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 102260621770810) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 1130507970007253012) (lf 15906676941) (lf 15906676941)) (node (lf 864785690750451719) (lf 7305793440084505690132) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 9463472261) (lf 116557561413716) (lf 8191237164420267802660) (lf 9463472261)) (node (lf 58827831877675) (lf 8265006130714777223212) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 1008922871206674504) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 1130496976098770982) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 85767947091996) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 1116991671688036404) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1035945568885227606) (lf 1777753) (lf 1777753)) (node (lf 3391803) (lf 5460866824533992112136) (lf 3391803) (lf 3391803))) (node (node (lf 10256777031044682629126) (lf 85770363420700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 954875283403079756) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 1103486371437723656) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375481) (lf 7674521151578461880332) (lf 3375481) (lf 3375481))) (node (node (lf 12819095703) (lf 112155286896680) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 1008908579568877626) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521123394619293742) (lf 1130494776001740822) (lf 13503521123394619293742) (lf 13503521123394619293742)) (node (lf 1035926877187244043) (lf 6494019608349008805910) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 1368199) (lf 1035945568885194763) (lf 7969885246033140170794) (lf 1368199)) (node (lf 1351106279510458404) (lf 9150539918246993887276) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898653840) (lf 126452293746760) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244303) (lf 1130511270018580522) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 810733701947621404) (lf 3288604689) (lf 3288604689)) (node (lf 134152566636692) (lf 8265105214304626065460) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 1117015860944044122) (lf 136904298930391) (lf 136904298930391)) (node (lf 3342663) (lf 936823494652723208) (lf 3342663) (lf 3342663))) (node (node (lf 14496743572) (lf 94565113888808) (lf 14496743572) (lf 14496743572)) (node (lf 14161584323) (lf 1117010367546851414) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 1130485979237498892) (lf 195719848542244) (lf 195719848542244)) (node (lf 100066028216348) (lf 7453250294686092181516) (lf 100066028216348) (lf 100066028216348))) (node (node (lf 11476967587) (lf 1080980466318344232) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532354) (lf 1116998268757803072) (lf 113263389532354) (lf 113263389532354)) (node (lf 1666396739890462770) (lf 137999044313114) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126456052113510) (lf 7674737329858134196246) (lf 126456052113510) (lf 126456052113510))))) (node (node (node (node (lf 548883) (lf 1035933476472012864) (lf 936838887815544864) (lf 548883)) (node (lf 810742502000967812) (lf 1080987063388209192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062963875027697860) (lf 1008911876090445888) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007221) (lf 138000520839200) (lf 2007221) (lf 2007221))) (node (node (lf 1155085) (lf 1080987064931844192) (lf 7674737355146901635140) (lf 1155085)) (node (lf 3154468903) (lf 918834391621926964) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 8412724216084984234060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293473) (lf 1103500668712976446) (lf 3293473) (lf 3293473))) (node (node (lf 14161207443) (lf 864776896402423836) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1116991671688314932) (lf 1531963) (lf 1531963)) (node (lf 696397) (lf 1080987063388291168) (lf 696397) (lf 696397)) (node (lf 3490135) (lf 7674728314962298044424) (lf 3490135) (lf 3490135))) (node (node (lf 837755303000948874) (lf 116560447045672) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377182341) (lf 12214845546) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081637) (lf 1103500665357533196) (lf 16712081637) (lf 16712081637)) (node (lf 116557292929064) (lf 747678904554356756) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1597603) (lf 126450682888203) (lf 972886377069330464) (lf 1597603)) (node (lf 1035927981061849222) (lf 837769597792239660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 105561572851776) (lf 14027448523) (lf 14027448523)) (node (lf 2056379) (lf 1130507971080994852) (lf 2056379) (lf 2056379))) (node (node (lf 139271) (lf 1117024658043895920) (lf 139271) (lf 139271)) (node (lf 106114751766673) (lf 8412580087702768582708) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441649815) (lf 1117009263874228308) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522861) (lf 1130525565549002822) (lf 3522861) (lf 3522861))) (node (node (lf 14295408773) (lf 918820094346887196) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 1026926280371372096) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3441003) (lf 7010429357724455305228) (lf 3441003) (lf 3441003))) (node (node (lf 2214846487) (lf 105557948629032) (lf 2214846487) (lf 2214846487)) (node (lf 127008023109831) (lf 8486421110491804434490) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584178279) (lf 1103492969312894996) (lf 7584178279) (lf 7584178279)) (node (lf 1035922479140667403) (lf 7674755343157132083220) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 10000375941) (lf 1026937272601968724) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 954857684640268332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 1008923970718318664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 1130511269750145062) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 1116978477548240924) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 117656200626262) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162431) (lf 7305541231908302716936) (lf 3162431) (lf 3162431))) (node (node (lf 12282224791) (lf 9150593952646429409308) (lf 12282224791) (lf 12282224791)) (node (lf 4362477601) (lf 112162400714828) (lf 4362477601) (lf 4362477601)) (node (lf 15101313232) (lf 1103490769484300296) (lf 15101313232) (lf 15101313232)) (node (lf 3473785) (lf 7674539165976971395084) (lf 3473785) (lf 3473785))) (node (node (lf 53328528777233) (lf 7114129448) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101460473106039095364) (lf 8855473085556978401338) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974385) (lf 1130500273559961622) (lf 1974385) (lf 1974385)) (node (lf 1080962874132037643) (lf 7305703369191469744150) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 40134926016521) (lf 117656200593419) (lf 7674701315354766327856) (lf 40134926016521)) (node (lf 97318390292621) (lf 1008900880974168108) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 8265096220299510841420) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 1103496269324222506) (lf 3178773) (lf 3178773))) (node (node (lf 11879456909) (lf 864791194482769948) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 963869284760207412) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 125352782102618) (lf 15101272277) (lf 15101272277)) (node (lf 3244363) (lf 7305649318299359805448) (lf 3244363) (lf 3244363))) (node (node (lf 1269787) (lf 864790088797028392) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 126456051843162) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 137998104789004) (lf 15906676901) (lf 15906676901)) (node (lf 918820095219302428) (lf 7674638245168773726220) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 15235080355) (lf 1008923970718318632) (lf 15235080355) (lf 15235080355)) (node (lf 112163810721930) (lf 8265060184905422045248) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007251) (lf 1103475377529241626) (lf 2007251) (lf 2007251)) (node (lf 12214919294) (lf 7969930271034297679894) (lf 12214919294) (lf 12214919294))))) (node (node (node (node (lf 1138821) (lf 1116998270033264704) (lf 882802288551657504) (lf 1138821)) (node (lf 8412526040113556504708) (lf 125352782102568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062963875027648652) (lf 1116998268757950528) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800663) (lf 138001997414432) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000834017446539126980612) (lf 123154631475296) (lf 8191327254005001420868) (lf 81000834017446539126980612)) (node (lf 385063) (lf 1008906384169500724) (lf 385063) (lf 385063)) (node (lf 52232775720983) (lf 9150593979034708475980) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 1130512371275055172) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 9150449837458353291292) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 864793395250855994) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1080987064327864416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277151) (lf 7969885227341442498568) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 125356540198952) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 7896071256936496496698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644882660) (lf 1130488178797658132) (lf 16644882660) (lf 16644882660)) (node (lf 125353654517800) (lf 936830091722489876) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1409359877) (lf 9060728904) (lf 6272640672762163413028) (lf 1409359877)) (node (lf 3288670247) (lf 1008906383632629804) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 954875276826345544) (lf 14966972619) (lf 14966972619)) (node (lf 8523604031) (lf 1130512369127571492) (lf 8523604031) (lf 8523604031))) (node (node (lf 253963) (lf 136348771008632) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 9150449850652492824628) (lf 105564995944592) (lf 105564995944592)) (node (lf 122609976533143) (lf 8855446078252865290324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375413) (lf 1130522267282505802) (lf 3375413) (lf 3375413))) (node (node (lf 117110136348821) (lf 954848890023739420) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405495) (lf 1116998272918945856) (lf 106115691405495) (lf 106115691405495)) (node (lf 122609909481630) (lf 137997836353544) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342703) (lf 7674512144379207122956) (lf 3342703) (lf 3342703))) (node (node (lf 4228112411) (lf 105559156588584) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865442438) (lf 8265105217603160948794) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8523751527) (lf 1130525562193559572) (lf 8523751527) (lf 8523751527)) (node (lf 864790093830291508) (lf 792716001010778134) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 13221666949) (lf 1117009264881107028) (lf 8191291208715307974694) (lf 13221666949)) (node (lf 102266125508746) (lf 918828888023990316) (lf 102266125508746) (lf 102266125508746)) (node (lf 132506252353741) (lf 7114276936) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178765) (lf 1103496269055787046) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 8412490002516081475612) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 954862083089530932) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1035945570495938646) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 5682272789415183171592) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 1035913684658733084) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953567408) (lf 1008922876978135124) (lf 12953567408) (lf 12953567408)) (node (lf 7181475939) (lf 1103496267042521096) (lf 7181475939) (lf 7181475939)) (node (lf 3359103) (lf 882782497342226444) (lf 3359103) (lf 3359103))) (node (node (lf 10625756967207516225564) (lf 112156226453544) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 58829979623499) (lf 1080966173606936634) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177905) (lf 1103490770423824406) (lf 16175177905) (lf 16175177905)) (node (lf 105565331218496) (lf 7674701301061115166742) (lf 105565331218496) (lf 105565331218496)))) (node (node (node (lf 9740205152082650513412) (lf 126453166162010) (lf 7969876242132420296752) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 1116987273641672748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 8855392030659290234956) (lf 14430134467) (lf 14430134467)) (node (lf 3227927) (lf 1130525563669954602) (lf 3227927) (lf 3227927))) (node (node (lf 14027202705) (lf 963870386285101084) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 1080962874132348980) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087627) (lf 126452293746778) (lf 6376087627) (lf 6376087627)) (node (lf 3375437) (lf 6494001586253917896712) (lf 3375437) (lf 3375437))) (node (node (lf 50031738724379) (lf 963869282075574312) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 12214845530) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130494775330652172) (lf 6912794663) (lf 6912794663)) (node (lf 1035913685531148316) (lf 7969876222341210996748) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 1351717) (lf 1117010363385823272) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 8265096213702441074752) (lf 5436448843) (lf 5436448843)) (node (lf 2023635) (lf 1103489671180615706) (lf 2023635) (lf 2023635)) (node (lf 102261695397895) (lf 855768595756744730) (lf 102261695397895) (lf 102261695397895)))))) (node (node (node (node (node (lf 286725) (lf 963875882433953856) (lf 7305703371390492999706) (lf 286725)) (node (lf 88253503491431971867082756) (lf 7114276904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 954868682575216704) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 1130522264061280282) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 136348770959450) (lf 7969903263730184568880) (lf 221195)) (node (lf 1062946280693907596) (lf 9150611975841031946284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704818709) (lf 1008918473160212556) (lf 5704818709) (lf 5704818709)) (node (lf 3195163) (lf 1130517867491098672) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 1116992773615976476) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 8855446060660679245876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 131949851967578) (lf 794715) (lf 794715)) (node (lf 3342673) (lf 7969741112153366380552) (lf 3342673) (lf 3342673))) (node (node (lf 85232590957989897477251082) (lf 98963160465448) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1117015865104990304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1130511268005314572) (lf 15503777959) (lf 15503777959)) (node (lf 94567328481320) (lf 8191291194421656813580) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1335431) (lf 116557292929096) (lf 936853181466918944) (lf 1335431)) (node (lf 10847144904496058220550) (lf 136347898544168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 663631) (lf 9150593972437638709312) (lf 663631) (lf 663631)) (node (lf 16577781975) (lf 134705073340448) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552835717) (lf 1080990361923141643) (lf 8191291228506517274698) (lf 112711552835717)) (node (lf 62125695672361) (lf 100067638755380) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 963886874530332756) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195179) (lf 1130522266879852612) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 85769021095964) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998013082) (lf 102266796228666) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451359) (lf 1117024657037197418) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391845) (lf 5534689831825006821388) (lf 3391845) (lf 3391845))) (node (node (lf 86321998758028) (lf 12214845480) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 9150449853951027707962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 1130494775867523092) (lf 16175177957) (lf 16175177957)) (node (lf 131948911853579) (lf 7305703368091958116372) (lf 131948911853579) (lf 131948911853579)))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 2751766537) (lf 837764097147093036) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 112158642372680) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 1103500666968145956) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 918820090991149084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1008905279020531764) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 9150666041026793046100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277113) (lf 1130525566220091472) (lf 3277113) (lf 3277113))) (node (node (lf 10256777031044682629126) (lf 1035913683048022044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935583390) (lf 123157516910664) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018337) (lf 1103475376321282056) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391859) (lf 7231799293808627335180) (lf 3391859) (lf 3391859))) (node (node (lf 10671579287) (lf 1080969471201902632) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 102263037837370) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523702351) (lf 1103472078725873686) (lf 8523702351) (lf 8523702351)) (node (lf 1026919680147488820) (lf 972859988789952534) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 581639) (lf 1008923973335646294) (lf 7674638261661448142890) (lf 581639)) (node (lf 26941055131661) (lf 954857685043019820) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 123153758814280) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 1130500274902138922) (lf 3326221) (lf 3326221))) (node (node (lf 2214731785) (lf 810733700873879580) (lf 2214731785) (lf 2214731785)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 123709622509781) (lf 1035951066443415642) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227975) (lf 693629111553441800) (lf 3227975) (lf 3227975))) (node (node (lf 14563844233) (lf 954857684640038952) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 117659958722646) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331)) (node (lf 3539327) (lf 6272631652368769122316) (lf 3539327) (lf 3539327))) (node (node (lf 2885984291) (lf 1008922871206674472) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1008911876090298432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 1130522263792844822) (lf 811091) (lf 811091)) (node (lf 123157517230176) (lf 7969876227838769135638) (lf 123157517230176) (lf 123157517230176))))) (node (node (node (node (lf 286731) (lf 1008911876090232843) (lf 7674737332057157451802) (lf 286731)) (node (lf 125906229502117) (lf 1026943867054456872) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323589) (lf 8855401031261475225664) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040053) (lf 137999849668640) (lf 2040053) (lf 2040053))) (node (node (lf 1269899) (lf 1026943869671735392) (lf 7674737351848366751806) (lf 1269899)) (node (lf 3288719399) (lf 1116987274044571692) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 1080976068271882316) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211553) (lf 1130512370872401982) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 837755299711893532) (lf 14161191059) (lf 14161191059)) (node (lf 8120705065) (lf 1026919679543509044) (lf 8120705065) (lf 8120705065)) (node (lf 794709) (lf 8855473106447699329120) (lf 794709) (lf 794709)) (node (lf 3490133) (lf 7674638242969750470664) (lf 3490133) (lf 3490133))) (node (node (lf 6862900449933387776138) (lf 105565330604072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377247941) (lf 1080990366620844134) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175128805) (lf 1130514566540247052) (lf 16175128805) (lf 16175128805)) (node (lf 105557411561483) (lf 7674521155976508391444) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1597579) (lf 123151745351691) (lf 972885277557686304) (lf 1597579)) (node (lf 100066766635142) (lf 8264952087519248678956) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989319) (lf 8855473088855513284672) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 1103475378200330276) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046280383705464964) (lf 136348502524010) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 7896071253637961613364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 1026937269984641108) (lf 135804653084887) (lf 135804653084887)) (node (lf 3391789) (lf 1130517868967493702) (lf 3391789) (lf 3391789))) (node (node (lf 12147990677) (lf 8486421093999130017820) (lf 12147990677) (lf 12147990677)) (node (lf 35738356244527) (lf 963875885588070464) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658223678075989245982) (lf 1103463281693196296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3539301) (lf 6124985642184786214924) (lf 3539301) (lf 3539301))) (node (node (lf 10537304204) (lf 1008908577555300392) (lf 10537304204) (lf 10537304204)) (node (lf 98531217821735768159698950) (lf 1008908577555415098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 1103489670777962516) (lf 15906676909) (lf 15906676909)) (node (lf 864785695783780396) (lf 8191237155624174780436) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 8191291207615796346916) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 116555346772040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 1130500274633703462) (lf 3482023) (lf 3482023))) (node (node (lf 1695889) (lf 1008892084880736284) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 98964502806580) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 117654858448982) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440955) (lf 5682227753418909384712) (lf 3440955) (lf 3440955))) (node (node (lf 10671546515) (lf 8412724189696705167388) (lf 10671546515) (lf 10671546515)) (node (lf 4362592305) (lf 112162400583756) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 1130507969201946632) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408249) (lf 7969669056758351577100) (lf 3408249) (lf 3408249))) (node (node (lf 14966579351) (lf 116553870278696) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 9150611983537613340730) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584177088205799470) (lf 1103475377260806166) (lf 13503584177088205799470) (lf 13503584177088205799470)) (node (lf 98965107064884) (lf 7305676347593705472022) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 1630343) (lf 1117010364392734806) (lf 7674755355251759988778) (lf 1630343)) (node (lf 1351104630041640972) (lf 963864884297777196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728595) (lf 8456585288) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 1103490771766001706) (lf 3260687) (lf 3260687))) (node (node (lf 5436088337) (lf 9150395794262824747036) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841255) (lf 963869283418030132) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 123153758814298) (lf 15101272279) (lf 15101272279)) (node (lf 3457353) (lf 6125057697579801018376) (lf 3457353) (lf 3457353))) (node (node (lf 118757323341960) (lf 1116987273641295912) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235326147) (lf 117659959017558) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1103466580496564236) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 100066028249116) (lf 7010555458514021908492) (lf 100066028249116) (lf 100066028249116))) (node (node (lf 12013838499) (lf 1117009263874179112) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 105561572573248) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 1103472078994309146) (lf 2023669) (lf 2023669)) (node (lf 12214919274) (lf 7969885235038023893014) (lf 12214919274) (lf 12214919274))))) (node (node (node (node (lf 548899) (lf 105562176831552) (lf 999889283538255904) (lf 548899)) (node (lf 1026919682631049378) (lf 1117015860944044072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 936861435992506508) (lf 1035933474257322048) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 138001460477984) (lf 8523817079) (lf 8523817079))) (node (node (lf 42334217805837) (lf 1117015861950873696) (lf 7969885260326791331908) (lf 42334217805837)) (node (lf 4228243499) (lf 954863188640956468) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 8486511192379956658252) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195173) (lf 1130522266477199422) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 8265006121918684200988) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 98964503085108) (lf 34638576050203) (lf 34638576050203)) (node (lf 696349) (lf 1117015860944126048) (lf 696349) (lf 696349)) (node (lf 3277145) (lf 7969876220142187741192) (lf 3277145) (lf 3277145))) (node (node (lf 837756402512576650) (lf 117659958689832) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276964839618) (lf 1117024661198012528) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355549855972) (lf 1103503963892465676) (lf 136355549855972) (lf 136355549855972)) (node (lf 117656804573224) (lf 765693303332274196) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 7158066364012550996100) (lf 9329000520) (lf 999907975236206624) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 864791195556511788) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 9150666030031676768320) (lf 14027448519) (lf 14027448519)) (node (lf 2056429) (lf 1103489671851704356) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 1117024657037197323) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 8486367063997741006900) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 116556688998484) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178801) (lf 1103496271471706186) (lf 3178801) (lf 3178801))) (node (node (lf 14295670933) (lf 954848888949997596) (lf 14295670933) (lf 14295670933)) (node (lf 96114251527134608856825886) (lf 1035933479626129472) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160269340830) (lf 1103466580228128776) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162479) (lf 7231790286609372577804) (lf 3162479) (lf 3162479))) (node (node (lf 4228128799) (lf 918839882200645672) (lf 4228128799) (lf 4228128799)) (node (lf 963883583311200390) (lf 918836585679126586) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523751531) (lf 1130514567077117972) (lf 8523751531) (lf 8523751531)) (node (lf 1116987274916986924) (lf 7969930269934786052116) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 11074117765) (lf 1035944471588290644) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 102815948431523) (lf 1008900880974020652) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 1117010363385823304) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 1130512369261789222) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 85770363011100) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 918833287144243252) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1008923971389489238) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244351) (lf 7674476113383164837896) (lf 3244351) (lf 3244351))) (node (node (lf 14429708439) (lf 1008892086894460956) (lf 14429708439) (lf 14429708439)) (node (lf 12953567408) (lf 1117004869988712524) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 1130512367248523272) (lf 123709958062288) (lf 123709958062288)) (node (lf 3187075) (lf 747674506507845644) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 136347495497768) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1035930177333149754) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 1130507970141470742) (lf 7583965233) (lf 7583965233)) (node (lf 1116991672963498036) (lf 7674638250666331865110) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 9740061023700435124228) (lf 123154631229530) (lf 7969849220534656024624) (lf 9740061023700435124228)) (node (lf 130304007577771) (lf 1035922479141044268) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 8412670172889455689804) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 1130517867088445482) (lf 3195157) (lf 3195157))) (node (node (lf 14026940557) (lf 100066027700252) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 1008905279020679220) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 126450951569498) (lf 16711885013) (lf 16711885013)) (node (lf 3260747) (lf 7453223270889304653832) (lf 3260747) (lf 3260747))) (node (node (lf 50029859676187) (lf 98960878764072) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161633475) (lf 12214681690) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 1103472078054785036) (lf 15369543845) (lf 15369543845)) (node (lf 85771235835932) (lf 7969786150348663422988) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 12013887651) (lf 1035945568885194792) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 9150503900445091135552) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007219) (lf 1130496975293464602) (lf 2007219) (lf 2007219)) (node (lf 864793392365174842) (lf 8191291199919214952470) (lf 864793392365174842) (lf 864793392365174842))))) (node (node (node (node (lf 1204357) (lf 105562176995392) (lf 891809487940616224) (lf 1204357)) (node (lf 1026919682631049348) (lf 136347495776296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1695823) (lf 105561572720704) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 138002265882656) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479126669) (lf 1035953267681312868) (lf 7674755370644922777670) (lf 112710479126669)) (node (lf 516143) (lf 1026920782679015476) (lf 516143) (lf 516143)) (node (lf 48934106488855) (lf 1008918475173527628) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 1103492972534120516) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 918820090991411228) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 102266795933754) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1117015861346893920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 8191246156226359771144) (lf 3318163) (lf 3318163))) (node (node (lf 2214830107) (lf 126456051843112) (lf 2214830107) (lf 2214830107)) (node (lf 8412670172895966150788) (lf 864793389076840506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16644964582) (lf 134700106776596) (lf 16644964582) (lf 16644964582)) (node (lf 126452897726504) (lf 6494019607249497178132) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 2483101701) (lf 954875280517398604) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 26940786663433) (lf 100067101720620) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 963882476215304264) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563509310) (lf 1103492970386636836) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 385035) (lf 774704900767809564) (lf 385035) (lf 385035)) (node (lf 131954281685164) (lf 864790092957876276) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804116066455) (lf 9150593983432754987092) (lf 135804116066455) (lf 135804116066455)) (node (lf 3391797) (lf 1130525565817438282) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283269) (lf 9150539909450900865052) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405471) (lf 105565331112000) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1103472077786349576) (lf 1843297) (lf 1843297)) (node (lf 3408241) (lf 7969660049559096819724) (lf 3408241) (lf 3408241))) (node (node (lf 6375596059) (lf 1008911876090232872) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 963872583295090746) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751503) (lf 1103466581167652886) (lf 8523751503) (lf 8523751503)) (node (lf 954862086109429812) (lf 855766396733489174) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 837764100167843978) (lf 8265060173910305767468) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556881) (lf 131948912263240) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 1130517866820010022) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 774704904928591900) (lf 1140957193) (lf 1140957193)) (node (lf 3557187621) (lf 8265096207105371308084) (lf 3557187621) (lf 3557187621)) (node (lf 66526426865737) (lf 117656200757334) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 675614713043927048) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 1116978477548781596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581232) (lf 1026937275487649876) (lf 1581232) (lf 1581232)) (node (lf 15504023779) (lf 1130517864806744072) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 891789696731185164) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516225552) (lf 1008918473160097832) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 918839882200711232) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057660081) (lf 1130512368188047382) (lf 132507057660081) (lf 132507057660081)) (node (lf 12214919240) (lf 7969849206241004863510) (lf 12214919240) (lf 12214919240)))) (node (node (node (lf 9740205152083120300038) (lf 7114276871) (lf 7453376415266868084784) (lf 9740205152083120300038)) (node (lf 130304007577765) (lf 94566456442924) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 1130507971886301232) (lf 3277079) (lf 3277079))) (node (node (lf 936845489248239752) (lf 100066027847708) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107989974220161190) (lf 1116991671688183860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087579) (lf 131948912394330) (lf 6376087579) (lf 6376087579)) (node (lf 3178833) (lf 7231871349203642138632) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 98962086723624) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 1026943872557416544) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 1130496974353940492) (lf 15504007367) (lf 15504007367)) (node (lf 85771235967004) (lf 7674737324360576057356) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 29140078370853) (lf 117656200593448) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 8412670166292385923136) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 1130511268944838682) (lf 2023603) (lf 2023603)) (node (lf 102263910383674) (lf 891797393312579610) (lf 102263910383674) (lf 102263910383674)))))) (node (node (node (node (node (lf 548869) (lf 105562445135936) (lf 7969786158045244817434) (lf 548869)) (node (lf 88255274378863047984037892) (lf 131948912263208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724082829) (lf 963875879414054976) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 1130525562596212762) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 9060728922) (lf 7969930285327948841008) (lf 352267)) (node (lf 1062944631225090188) (lf 1116987273641803820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544182333624451366932) (lf 1026932871938129996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244315) (lf 1130522265537675312) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 100066028142620) (lf 10134659219) (lf 10134659219)) (node (lf 4362510377) (lf 9150593965840568942644) (lf 4362510377) (lf 4362510377)) (node (lf 745557) (lf 136347898544218) (lf 745557) (lf 745557)) (node (lf 3375445) (lf 8191102041038283653128) (lf 3375445) (lf 3375445))) (node (node (lf 85232590957989897410068490) (lf 1080962874132037672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 123157517156448) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1103490769752735756) (lf 127008828350631) (lf 127008828350631)) (node (lf 98965375057960) (lf 6493929535256949604372) (lf 98965375057960) (lf 98965375057960)))) (node (node (node (lf 1597575) (lf 117656804573256) (lf 972881979022753824) (lf 1597575)) (node (lf 10847144907794660253702) (lf 7084360466799689891884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 1008911878103760960) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 138003608223776) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 1117019159478976523) (lf 8191327260602071187536) (lf 112711552966797)) (node (lf 62126769446957) (lf 864790089333997620) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 8265105231896812109908) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244331) (lf 1130525565414785092) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626131) (lf 1116978477548503068) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 105565330669632) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105784551419033653416149022) (lf 1117024657439916144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424613) (lf 5682263784414951669772) (lf 3424613) (lf 3424613))) (node (node (lf 10537353364) (lf 954865381221548072) (lf 10537353364) (lf 10537353364)) (node (lf 98531217785703672605851654) (lf 864793391492759610) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 1130496974890811412) (lf 16175177933) (lf 16175177933)) (node (lf 136348770959400) (lf 7674638249566820237332) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 2483200005) (lf 963886877550231636) (lf 8191147092427720228900) (lf 2483200005)) (node (lf 3288670217) (lf 7822284272944942678060) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418185) (lf 963886874261880904) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293443) (lf 1103503965503078436) (lf 3293443) (lf 3293443))) (node (node (lf 1187979) (lf 954848888546983964) (lf 1187979) (lf 1187979)) (node (lf 3959840787) (lf 98963160629300) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 1117009264277127252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309881) (lf 1103503968992739416) (lf 3309881) (lf 3309881))) (node (node (lf 1252047976952643590) (lf 85769021243420) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105565935550622) (lf 12214681672) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 1130496974085505032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506547) (lf 7305586270103599759372) (lf 3506547) (lf 3506547))) (node (node (lf 12819095707) (lf 1116998268757737512) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 8412724206189379584058) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523702319) (lf 1130493676490096662) (lf 8523702319) (lf 8523702319)) (node (lf 1026919680415924276) (lf 7231862349700968775702) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 1122439) (lf 1008923970718318603) (lf 7969786166841337839658) (lf 1122439)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360118928) (lf 1117018059967332424) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 1130507971483648042) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 8264952078723155656732) (lf 3288473609) (lf 3288473609)) (node (lf 134152566751380) (lf 954862085505450036) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 123152416637018) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260743) (lf 882780298318970888) (lf 3260743) (lf 3260743))) (node (node (lf 10067542152) (lf 94564040146984) (lf 10067542152) (lf 10067542152)) (node (lf 13356277955) (lf 1008923976489762902) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 85770966990876) (lf 6494019602851450667020) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 2886000675) (lf 1026937269984591912) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 105560230395968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1130525562327777302) (lf 811059) (lf 811059)) (node (lf 123157517262944) (lf 8191237156723686408214) (lf 123157517262944) (lf 123157517262944))))) (node (node (node (node (lf 548875) (lf 1026926277217255488) (lf 7969885237237047148570) (lf 548875)) (node (lf 125905692565637) (lf 1035951066443415592) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 9150548936441364922432) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 134701583253536) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 1035951068658057312) (lf 7969885257028256448574) (lf 1400971)) (node (lf 4228259887) (lf 864791196093382708) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 1117004865827717196) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244321) (lf 1130514569895690302) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 7527136358968959959068) (lf 10403111059) (lf 10403111059)) (node (lf 171528109326376) (lf 1035926877456089140) (lf 171528109326376) (lf 171528109326376)) (node (lf 794701) (lf 9150621011627589025888) (lf 794701) (lf 794701)) (node (lf 3359063) (lf 7969786148149640167432) (lf 3359063) (lf 3359063))) (node (node (lf 711654513434574986) (lf 12214403112) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 126456052039782) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 1103496267310956556) (lf 16711999717) (lf 16711999717)) (node (lf 105562444922920) (lf 6125012668180596998164) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 1335443) (lf 125353654517832) (lf 999906875724562464) (lf 1335443)) (node (lf 126455045701766) (lf 9150395803058917769260) (lf 126455045701766) (lf 126455045701766)) (node (lf 647239) (lf 1080969471202246720) (lf 647239) (lf 647239)) (node (lf 16712130777) (lf 1130496975964553252) (lf 16712130777) (lf 16712130777))) (node (node (lf 7527046286980976582794) (lf 136348770959466) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 864790090541957172) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881943) (lf 116555346821204) (lf 122610110881943) (lf 122610110881943)) (node (lf 3440941) (lf 1103500669249847366) (lf 3440941) (lf 3440941))) (node (node (lf 14295474325) (lf 918820093004709916) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956091) (lf 105565330817088) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 1130484879457419272) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359083) (lf 6272559594774731063308) (lf 3359083) (lf 3359083))) (node (node (lf 1302559) (lf 102261695397928) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 102261695512634) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906480301) (lf 1103490770289606676) (lf 15906480301) (lf 15906480301)) (node (lf 94567328710700) (lf 7674737328758622568468) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 11074084997) (lf 1008922874092453972) (lf 7969786164642314584102) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 1117009263874179144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 1130507971215212582) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 1026906483658653724) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1080981565830021206) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473723) (lf 630578716770140168) (lf 3473723) (lf 3473723))) (node (node (lf 12282159251) (lf 8486511165991677591580) (lf 12282159251) (lf 12282159251)) (node (lf 4362592289) (lf 1008918478931624012) (lf 4362592289) (lf 4362592289)) (node (lf 123709958062288) (lf 1103489669972656136) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424633) (lf 6125012663782550487052) (lf 3424633) (lf 3424633))) (node (node (lf 14966841503) (lf 117653516124200) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 1026922978078392378) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177087937364014) (lf 1130496975025029142) (lf 13503584177087937364014) (lf 13503584177087937364014)) (node (lf 98965375500340) (lf 7010555464011580047382) (lf 98965375500340) (lf 98965375500340)))) (node (node (node (lf 1122313) (lf 1117010364661170262) (lf 8191327239711350259754) (lf 1122313)) (node (lf 1351106279510409228) (lf 8265105209906579554348) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839167571) (lf 1117024657037197384) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 1130512369530224682) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 810733703289798684) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 8855401024664405458996) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 125351439925338) (lf 16711885015) (lf 16711885015)) (node (lf 3162443) (lf 6272631650169745866760) (lf 3162443) (lf 3162443))) (node (node (lf 14496743560) (lf 94566456066088) (lf 14496743560) (lf 14496743560)) (node (lf 13624729795) (lf 123157516910682) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 1130488178260787212) (lf 195719848296484) (lf 195719848296484)) (node (lf 864776899690758172) (lf 7231916387398939181068) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 11476983971) (lf 116556688949288) (lf 11476983971) (lf 11476983971)) (node (lf 927853687049044106) (lf 7822338327135587500096) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1130493676758532122) (lf 2056437) (lf 2056437)) (node (lf 131953610252400) (lf 8191246163922941165590) (lf 131953610252400) (lf 131953610252400))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562445267008) (lf 792726996127137824) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 123153758814248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963875027697804) (lf 105560230543424) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147495) (lf 134703328296992) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 1117015862219309152) (lf 7969930296323065118788) (lf 80999653353768227677749252)) (node (lf 385067) (lf 963870387895713844) (lf 385067) (lf 385067)) (node (lf 1761367) (lf 1008918473831350348) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 1130525565012131902) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 8412580074508629049372) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629418) (lf 9150666023434607001652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 630813) (lf 123153758896224) (lf 630813) (lf 630813)) (node (lf 3342681) (lf 8191237149027105013768) (lf 3342681) (lf 3342681))) (node (node (lf 1286173) (lf 12214550568) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 131953610178672) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549855972) (lf 1130525561656688652) (lf 136355549855972) (lf 136355549855972)) (node (lf 123154362794024) (lf 882786895388737556) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1089541) (lf 131948912115719) (lf 972891874627551264) (lf 1089541)) (node (lf 2751782949) (lf 954863188104085548) (lf 2751782949) (lf 2751782949)) (node (lf 14966989007) (lf 1080969472141819968) (lf 14966989007) (lf 14966989007)) (node (lf 2007277) (lf 1130511269615927332) (lf 2007277) (lf 2007277))) (node (node (lf 385041) (lf 1117024658312331376) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 864790091615698996) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 8412724220483030745172) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244337) (lf 1130517869235929162) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 8265096193911231774748) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732696719620923834398) (lf 105565330948160) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123160269275294) (lf 1130488177992351752) (lf 123160269275294) (lf 123160269275294)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 954868679756480552) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 918836587021303866) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584178255) (lf 1103496267847827476) (lf 7584178255) (lf 7584178255)) (node (lf 100067638829108) (lf 693636808134836246) (lf 100067638829108) (lf 100067638829108)))) (node (node (node (lf 13221601413) (lf 1035944469373550603) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 837764100167843978) (lf 7822338316140471222316) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178595533) (lf 117656200593480) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293449) (lf 1103492970520854566) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 6641602571436743295004) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 9150503893848021368884) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 8855446079352376918102) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 5682263782215928414216) (lf 3277119) (lf 3277119))) (node (node (lf 14429905047) (lf 9150611967044938924060) (lf 14429905047) (lf 14429905047)) (node (lf 12953567408) (lf 112162400878668) (lf 12953567408) (lf 12953567408)) (node (lf 15101264080) (lf 1103492968507588616) (lf 15101264080) (lf 15101264080)) (node (lf 3219847) (lf 765688905285763084) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976808796176) (lf 8456306728) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 50032947060803) (lf 1080966172667363386) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723467824) (lf 1103489670912180246) (lf 202317723467824) (lf 202317723467824)) (node (lf 105565331185728) (lf 7969786155846221561878) (lf 105565331185728) (lf 105565331185728)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726554) (lf 7305793455477668479024) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 94565114265644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8486457149184428113996) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 1103500667370799146) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 918834390011314204) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 1035926877187555380) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 1080990361923141722) (lf 16711950553) (lf 16711950553)) (node (lf 3293515) (lf 8191093033839028895752) (lf 3293515) (lf 3293515))) (node (node (lf 32437539397651) (lf 918833285130780712) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 131953610063962) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1130493675819008012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1008892087498440732) (lf 7305793435686459179020) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 15235113123) (lf 117654858416168) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 1130500273828397082) (lf 2056439) (lf 2056439)) (node (lf 102263910105146) (lf 747682203089240090) (lf 102263910105146) (lf 102263910105146))))) (node (node (node (node (lf 1335429) (lf 105561572507659) (lf 972874282441244704) (lf 1335429)) (node (lf 1368103) (lf 8456585256) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 134704133701664) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 1035953265466703883) (lf 7969930297422576746566) (lf 112711552868493)) (node (lf 1450033) (lf 100067638591540) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 9150611993433217990732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 1103496271069052996) (lf 3309863) (lf 3309863))) (node (node (lf 10182836931262867980292) (lf 954848888547246108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 1035930181091246138) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1117018059967381604) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342687) (lf 7969930263337716285448) (lf 3342687) (lf 3342687))) (node (node (lf 15944730714125) (lf 12214681640) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839556) (lf 8265006138411358617658) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16644964580) (lf 137998641659924) (lf 16644964580) (lf 16644964580)) (node (lf 126453166161960) (lf 7305676346494193844244) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 4630585349) (lf 112159514902604) (lf 7453232293481722200100) (lf 4630585349)) (node (lf 2751782921) (lf 100067101884460) (lf 2751782921) (lf 2751782921)) (node (lf 999913480378728646) (lf 112156226453576) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3187075) (lf 1130514568150859812) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 810733698323644444) (lf 385055) (lf 385055)) (node (lf 131953275011216) (lf 954862082686779444) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798002144061571270) (lf 1008922873220038740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473717) (lf 1103500669920936016) (lf 3473717) (lf 3473717))) (node (node (lf 7822230220957683957892) (lf 954848891365916700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372703) (lf 116560447045704) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 1130493675550572552) (lf 6510338129) (lf 6510338129)) (node (lf 3457393) (lf 8191020978444014092300) (lf 3457393) (lf 3457393))) (node (node (lf 4228112407) (lf 1026926274868150312) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1035930175722438714) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523751471) (lf 1130488178931875862) (lf 8523751471) (lf 8523751471)) (node (lf 963869285364187188) (lf 882787994900365334) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 73735) (lf 116557293273172) (lf 7010555475006696325162) (lf 73735)) (node (lf 102266058326154) (lf 8412634126500250615852) (lf 102266058326154) (lf 102266058326154)) (node (lf 132505178579089) (lf 136347495645256) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 1130522264866586662) (lf 3244301) (lf 3244301))) (node (node (lf 2214731789) (lf 819754098697338908) (lf 2214731789) (lf 2214731789)) (node (lf 3557072917) (lf 8412670159695316156468) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 1080981566769725526) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178821) (lf 7231799291609604079624) (lf 3178821) (lf 3178821))) (node (node (lf 10134659209) (lf 85770363551772) (lf 10134659209) (lf 10134659209)) (node (lf 1597507) (lf 116560447225940) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103500665089097736) (lf 15369789635) (lf 15369789635)) (node (lf 3408255) (lf 936825693675978764) (lf 3408255) (lf 3408255))) (node (node (lf 10625756967207516209168) (lf 1117004865827602472) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 58829979607107) (lf 954868679756546112) (lf 58829979607107) (lf 58829979607107)) (node (lf 16174948529) (lf 1130514567211335702) (lf 16174948529) (lf 16174948529)) (node (lf 116560447463508) (lf 7305793441184017317910) (lf 116560447463508) (lf 116560447463508)))) (node (node (node (lf 79174032212100) (lf 9329000538) (lf 7674737344151785357360) (lf 79174032212100)) (node (lf 130303739076749) (lf 8412724198492798189612) (lf 130303739076749) (lf 130303739076749)) (node (lf 963886882651390098) (lf 954875279644983372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293463) (lf 1130511270421233712) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 1008906382558887964) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 98964502954036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6107521051) (lf 136347495776346) (lf 6107521051) (lf 6107521051)) (node (lf 3211601) (lf 7305658325498614562824) (lf 3211601) (lf 3211601))) (node (node (lf 50031738707987) (lf 1008905279020367912) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505183301) (lf 1035951071812173920) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 1130500272888872972) (lf 15504007335) (lf 15504007335)) (node (lf 1116978478555529244) (lf 7969885229540465754124) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 55528357437477) (lf 123151745499176) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 954868681233039424) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1130512368456482842) (lf 2056419) (lf 2056419)) (node (lf 1116994971498381370) (lf 936833390257373210) (lf 1116994971498381370) (lf 1116994971498381370)))))))
set_option maxRecDepth 524288 in
private def p39094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471e00491c71afd476608291aea3a3024421980d8a38f0a5c043863306ba384c1a1834501be0bcc0d781cf038e374c7448df7016710c40cd9166801302cc8d3918f035e073c0e581c7001145f68e580c4985b1d2433d49f1986e30bc2e08c2c801345f41ae808b234646e40f4805500d618042fb822f238e0a442c284c923a2163410b8261001201844f88e271d66475e21791d493e310c40308291237247546f58e1b093e13f44f851d581d60d4c8a240099b86379c0758353086200228e8c6010bee13248e791d123a6475424f83531b8547561a98e1aa3a70d4c71351d193ee27f42da89f8a39f270c4e485b513894736035807ea39719ec8dfc7490cd545f61ae808b234607a402a806b045e471c2c2807f0c0217dc2648633237e01841238d3b1a6e35546a38d6506a610bc24f8b9b180e05ec8be51c98b02050a8e3d1b91c2637dc7328dd31d120a5c03081050862050c33d86450cd60314072807f1a91471606285d5238719bc8e0c2af0d73192435c51bf848e34ca8dec007074d002614882ab228a1ad4004806100ca18fc6e78ddd0d4643bc12791bb8b42377a8dcc085010e37d2897c0ef01ce3572059c633016644ba8d9c30f02861b048d4c7550cf102ce31a808b23460a0c03580cb035e073c0e581c72366021c14b91b9016645c48d451b99c62371c6f78e0b1c9203ac21891671b47022c0cb81990152014c6d140b38116468c8d98297010e071c0e581cf035e032c31a82830166384c6fb8dd31d1210c48db8d49009602b4054819722ce03b474284071d0616842808a04a2cf01848b351b780c200f4072914180ea03143d5d1410c9d02ce04591a3236607940e381cb039e06bc06b86350506098c059835d0f5502ce04580b301d603bc3218e2122ae38723d5c297010e1eac6f58dc31c4e041403084310c86031470e866b21de191470d867b236b127c0a547ab852e021c8da86b50c7e199c351824f06a61eac52885c5018946d614b9192a367071c0e581cf035e39946fa8dcf1cf63844148808523630414030843101d646be06291ad8cd619148d5c67b02851a2639b86888c870a5c043842b0b4229dc12786a50c8619a406280eb1bd6140471351a9848209146a451a78c66032c8974e379c6e34fc1e18e3aa34b0d741a151a38c6607bc12f51a18696075a8cfd0eb05554676062866b0c8a1a6c8a4519b80c6454e8a980c4a33304140a1515da2ba1a5a8cbc1b90285465601d8074a3270d4c15551918eaa1a5a8c7c633225d46363ab8684a31718d43199189850a0a248c2c08f2309461e144918583d6097a8c1c7550dc14606062868522ff1d5c334517d810e0a2c1a980eb22f1454e8a9866ea26318cc898517b8c660d1406c834b083a45e60eb9177818a45d68a0868aa2e7057c0d35171809601fa8b7c63322db02340c8516b8c660d228b4c6030bee01a403583012279459e08280c50cce19a4335863f0c86191434586850cf607640c1851b028945960e39122a2c719f439b869ca2c3050c03a915f8cf245763aa864e8ceb1d5c33a47438eba1d0a8adc63322b3023c12d5157880e0fc286fc09121bd45560308142a2a708848a8c6490d3d453e21985528e631d64398514d8d3e0314324866ea28f18cc8a3421d8c66096a10ac215003e08728a5c08d228d45260f38220a28f043c0ca51458556450e06286b522831d54333513f80a602a289ec63301a60d22896d12d00fd44ee31980cb069144e6035913783d208b2899c06722651cfe03581e9045d1936326873ea26b14642a951338c6601fc065913181ee44be1ae8344a25b18d42ff85ef009e01442bb512b80a201fa85cd0b90c5944a601080330425449e02890c8a24b03c403f51238c6644860468194a23f10f429d511d83e207cc305511b89ea43fa88cc6110c71445e0ab83008c2f185c31651158c2a18f235ec7590d79444e096910f8c26443a888c61d07461282887c2c905cd44360e78344a217188c87f51098c4218342778630a20f04b430682cb05cd441609781a6a207184423a84e9025e123a880c611059604d417350ff8c1a18c287ec2e700b2085a87dc7070e1f1d7438743258c660c8c19282d704b143e615c80d8a1ef02740d4446b8bfe17c431c446388c6033423550f5803a00c41cb41ed83da07ac19350f3811e07ac12c50f1897612d408c43ed86de0fb2877c09108720dbc1fa50ed8c260b92875c6970eaa1ad2193c633064d1b4e3aa86d2a1d31b9c2c0c7370cf915f61db857d0b02182a873c2cb05c9439606880d50069438e0368439076943860488d6521bf10ec1fa50dd8bf2181426150db886e11a286cc06721af03dc03f50d580ce01fa869c6e1098f1d5437e43ed812210e41f644c1898e17ec26050d1886e11a40658536a19f35642808d64a18f02441b490c6a19b10d429ac06d06ce0eda298c53501ae14c2865c43508d1432603380f900fd431e202843307d9431621a83b4a1870844105803484af07bc12b50c18e9a1c963ac8724a17f18042f990bd8b5e18e285dc6090bf607140e382fea1731d2c85bc75d0eb542d608b818ea16711dc23c8034a1630a9c2eb50af83de08ca604cc0909aa135c5f24c0997c2137c6044b41a15e2d0426f8b66a15f135426b8b44a15b42b4186899909aa2652856cb2d09aa2cc2855c30d134142a6223844b1935) (ReplayFast.packedGroup 6 0x46c30185ef05ce18048d98b132172123c7028ae109ba2b1a85cc2c723662c4c1868ab7162a2be493e84cb0c2a0d6419590b9222949f628e8523160613b457651b395f22c542f785f70c6213bc27b8aed0a62148c703464b8c961c1266ac5ef0c060b9a323c6ab002e1c743234b938c8607245b4c63b1bcd1eae06287ab00ed27de00e804b035a064a3f6c49b0a8a3352368c6d11512293419583588da318cc3688b208ecb032c8d982ba8da327dc3f682c70bde180c2fb86330c021b4454f82e505ce499489b8df1047e34dc1a4816502be073c70284c31b7e381c24d8b688da30b1c16283190da21b743b2830b17222e4c2f785f70c6213bc27b8b69250e2e024fbc9f724f946ce13d81ac943f141458149f793ee0b1a508cc2d0d4d27de319834b068617bc2fb830d17222e4c5ba863109de13dc5b485310a463a5a3a7c7510e9d1e8633780c48d9737e43218dd4858f18cc4d78a1f058e0cac1979294858f18cc4d785ef0c064a441638deb24ca4a5c173875f130a1d6416286cb06310b1e94887a1058e18cc4d785ef0c064a5c8b5875f0eb21b2c4fb811b05ce4a4c4c249f78f42281450f91b30c86055c6cd89f702c2148c2828e0714224a6e29d84370aad46ce6df92651b311d8e38987210ec51c263ac8708858f4a4431982c706960d143d0ca05143e071c0e7929b1c0d0b1e0d992970ebe1d643658633135e1e8418c82c7058a46ca94bca05143e4a5c50e91150a324a6e28e8523142227dc94cc4ed0aa14a5e50f85ef0bee18c427784f713ee4a1c508529586b2270a949c2c506314a466fc86430c0617dc17f899ea51f0fd4747528d8c66097a944c25f1ccd2a261a5863325122c82526c6332519290e3198a4315120cbc526528da5122e82945c0630c66452411091f91be94a265c9832f166d4a1e30d851f0c794a162158e8e843b023410e52838c664a060e38348a4ff078412e527d86b22cda321c1c50c8549e6046863324f149ee0468633007200ec6c08dab24f304240d18192a4ef024c0d64b0f8b762c3a3adc75d0eb6445293acdf50b423802898c0cb226149ce11d8e58a4e308ec6f8526fa19e34da936c105248549ae145828d1c9549a614f91eca48b10b42149244a4cf090c715520f81e2483a932c10922c944fe06580cf227d498e93192651ad206646b752658342066c6cd52639b3e37ac0cf8d72a4c338740d98ddea46b48d46df81b11b8548ce0d78e11036206cc6fa86431b9d47268e485c980c619b434e80c50b9208a28bfc24f018a45fc35246a38eaa1a8a134c269246635f292fc42f0856109420e8067080e363492ec04b2249496e73890ef1cdd49661f8840707ee495e01c8098a4ab079c2bd8228a4a7018c8a482270af639ba928c7490d35493e0a18dce84d309a41328e2ea49b1a3c925c7490ca5479e6ac90ef1aa94656031823d232902063198081010a021c6f88e4b038e479a924c5a11cb1491e215842f248b39648778e54a4870184920c0c52396052a91cc0ff020a48e291fc497093e14ec731523d8d6a0ac2364c75d0d9148ee1b4841aa47345946f84407812243bc1f88d89080e3ab291bc0eb01ce34ea615cc2b13e216ec6195235836606e46f5523384c635da918ce590af63aa2917c7570cb948b68a182aca45737c4700857b21de37fa914d0b70e45489e75692171d891d0e2b585eb0e861c8a912c5bb0b663402911c05501514886043806303ce47dc127921f8d3248763ab86a4a43710d406c51bfa37e1a6a90cc06323ed485e21e91d2a42b16d467d52138362066c06280992423199c3aa865aa41f022c02580a8a41b18cc5ea85b517a1482e025804d035548261e281631cf118fe01c91bd00f2088c32780150c7e1b841d351578866455a8fac42b085e3aa2324d20923ee1a7c8de86491ab21ba48fa52098c6637c472c85a106ca2f4467a83a702fa481e375864b818a192c33851bd8d2e1a7c31f86490c9e1ba48de52058cd60312897d12f052218cc8dc8df51cde39d46a3842f0baa33dc5e9817d0c8b0314333866b0c7e191432786e5237b46f403c520386c2480606283a70cd647fe3a486e4a3fb1a7c38e86e8a3f7018c0328e549a43021c148863323f610942ea8d2119ee2f4c12582ad0d6a18fc3338697018a47dc0be8df0a3f7397475691f7085e1a7c32486e9074e0eac1b284971d6e10ec29d51f983c2097a8fbc1e7044547b68f681cb231d47d61b283a6a3e7039470951578116455a8f8d1c90d3947be34e8105239147b600491a58c66180c2fb8301234947ae1b2849f075947a62bd83a6a3cf448c8f2c02f04bd478e0318633044245240f0825f1cc9474e25d853aa38f10ac217918b9d0643bc74051478b420d9428083e68c8702348a340b3a1de3aca004c0092316456c32180b31af946c603091ae91b303fc08291651be902ce73280e101060a44319835d1c220d0c1a282f3035e073c0e38dcf1cf602cc6fa46438012462c3198087052e471c1ae8343068a0bcc0d781cf038e06a48d8826523a610c407082650c86370c6df835311b1474e7138e0723a623660cd88d88c87018414b8087018a19ac322867b0286190c0828e068c8701840a181490022041424f864323c337fc8778e00a36335cc6b58d97236235ba8efc07523bb000c0a151db809e43528e2c0ef084a47128e1d1c30189)) (q (ReplayFast.packedGroup 6 0x371c9568dcf03ce0f640c98197012e092c31d8b24a5ab033c3199149044247e46e74b938c86071c8f88dd50532370c07286030bee087c182817321ae017c1ad8dd3047a0d443ec8b92a3e301bc8f892d525b3039491b8e12a5ab47c432181c70c0617dc10f830502e6435c0e481af00be4b5411e82391cfa3a247098e3125921cdc33e869125ce2c748d052d5835e4b6414c9160a3bf033c3199149044247e4708516180be477c38e869f044200440029160a3e307240d780cf00be18cc96a92d9053247c497291df0e3a1a7c8a4822123f239ea8efc05f0cae19fc8ef51f1a5aa4b6414c81af00be039406e8d7324f24b046cf8e11020247c48a452e5a5aa4b6432181c70c0617dc10f83050c76269296fd1bf044d4b6e31d8b7aa5b3190c0e386030bee087c18281c9035e033c02f863324f6385474b80e500ea193c32986550eaa1d2439b86790d1e4b9c0a1814916f603fc28f92e4a5ab05cc86b81c704724b6496d92d51c654b6e06592d9058208e496f8643038e180c2fb821f060a05cc86b81c9035e017c96d808703ce4b2439b85a125de4bac93e8e48963b18cc5bd832f16394bbe02f823925be05cc86b80d7035e072432181c70c0617dc10f830501964b6416092db25921cdc0f38087019e18d42d092eb1d7a0fc41fa85df24754bae14c8643038e180c2fb821f060a06bc02f84310c7603145bd866b0e921a6c114857b25ce4ba670e90ef1c354b9e348867d035e033c02f86330286052407f851b25cb064c0cb81d8a5b74b8496d92ad25d639ea96dce490bbe4ba472152d984724b7c32181c70c0617dc10f8305039206bc02f834b25b20a6496d92e125ce38bc72492c125ca35da976c63b066d4b9e0e492ad1cf64b9c975c5df1cea4ba62a9863b0a8e2e1a973d2ad035e032c15f827b1afa4b96218863b0106031419b866d25c71cdc36b52e19c224ab470552df8196039406e80e91c1635cc710827b25bb177c15f52db853205cc86b81c9035e017c96487370cfa1a4436b8337234218ec71351a1835e033c02f863323414b660b990d7038e06bc067805f0c66385471980e5255a399c96487370cfa1a448d0c14303ae03fc8d052d78a8e45d6062917503b94b569568e6701ae032c0678635058249f42ef85a11d1e4b4e1f8923b07e92e4e3218dc3038e37541a881c91bce4b2c0d78633228a098410e8dcf04962e4c5d352d18696366613082ba87b3190c6e180d7019e00c407f810907ea005c6cc8ddf07b2068404c47658c8607246f392cb038e375414c8dc301ca06bc02f92cf018a199c3aa868b0c9e49e46cc803b00ea08e46e3876524454b3e04380831b9e4b369608d6aa59710a42168ddf21de37728d0c19703251d960cb8643035e371c6e191a10ec94b2614981e7010e19b434e92c7818a170c11452c5820a06e40438315258706048c2d199185a1a1a355c71d0d5538c63198e31230a3992956c1eb25591bae36d86eaa583022c319827304b54afe90880c4a57b015413b81eb04254aee33480c4898f031422984c70ccd4ae60728e0ca56f040c0808df10c86372a95ac1af22de48d2959ce65062a39f2958c08f23454abe07982baa55b18cc047827104b94aae92681d6a54b017c7068d7b01ca075c01c92a50d214aa60f48212a54f0c540c052a380be037495152a580ee1cdc32a52a3812e01dc950d24b0cbd4a7e18a824ca53b18cc24d5297810e09320c8c08d0c660aec06580f303224a5689181090359435e36882c71b3701bc66ec6430c0617dc0b3926505fd246602f80e50366075c0a187ed985a1a3a24dc1c706890b1e3f68df71232366c36882c71bd6337486b8d3702ca057c938835d1b7e0d4c24d8c0aa1af0b1c3f682471bed33760ab8df70c0617dc938800905fd1fb648c8d9b0fda2f26033804d21ad1fb636882c70bee180469b805f0fda0d2c5e4833f22d237ac122823f01ca37bc6f881e905e608bc6df92350af216146ff842f02de4a5470384c9093e052466686790eaa1a2c66e851d03b94a5602f9295092e13b40a485370cfa10dc39b8e030dce0f1c1d5529581ca017c298853b0a7a153421d81dd1c06380434783c706ca1d24702c6e5074d2f261ac87ed8fda38145e451b38c0617dc17e50b98e0a1b6c3324e059c0a017c3198deb068a4a5407281af0396073c6df8e0700ee193c3aa86790dde05240a1849f0016004c6ff90ef1c0210a41f3852318d938163f686d1058e18cc5e4834501a6032c0e582c10c0617dc18082451bde07a42ef822f1c0616141e38dfe979324646cd86d10c0617dc0b082fe8fdb38143f68df921722f248d982c08fdb38142fb86330c0237ac1a281cb039e36fc70384c30aa21fb285cce051bf22f2402f929521724a5c03b4bc99c0a18cc07d8e031bd6155c2a58bc91a2e0cbc61052978ca61d2438082c10ba6177c701842508a6152c6f550b981b603a485c82c0a52b00e401e8d6f252337bc93ec0f304f60aea24dc06b1c0a125c24d849d1c0e37fc21e8585077546ce1e890b98bbe380a48cc11b058e42e4183830b2366069c93e835d1862246427a811d17fd49f608d82c721720c2c8d981a705be37bc93e84ef09ee14c4703922324c6257c4a3851d12a1488e0459222a4fb069c457895d24c6488e079827b244546ce08d85ef0bee18042478631198604740d3895ca173) (q (ReplayFast.packedGroup 6 0x466448c867d0cf6065c39b874907ba19b436a835b056a0314199817b16ea16dc5bb46618282087c0e882a101ca06bc02f8df11c9e04148cc8661123219ec6bd819703321d246d286d5227e49ac725829525130c54199526b84c2017c96082771c9a38ac1478243007a0aac03a9257a4961ada330c21f1be2021415080e5035e033c02f86330336075c8f88691062a1cdc725866104b6098401c8096a3e304140428a89030146ae067863303c2079c9444d9f8282087c0e891ab1d22367c74583c3079e3a3474a84ab0a9a14c28d5c3c707a246ac74684ab1d29367e10f8df9020a02140a081d101ca06bc06b80cb00be367c0a286790eaa196c34591f103b214f423283f7081e495c6c051f18196033c0cc819b1b563604029840f0155367e06b80d3092e14c42a68e95093a367c74651ab81ae034c1e383cd1d1a3a2c6cfc36707692a2634386850e921d5c33d868d028a257e0ec832d892e14f429842a18696039410f81af00be0cb41ee8df1010a466433c867d0eaa1cdc32d864f0cda491c06282a11c56172601e824500e90a8607280cb019e017c1508075006e00e46bd92230152393413b926a8543087c6f880850696039406582a11c9a488c15d8d7b04c2170e01c85c887bb087c0d780d70196033c31a8a890d520f746fb90d70b8637bc95682c10bbe4b4c93a45c381ca06bc11c8d9e87bb06bc3548a8901ca017c04291990cf219f43aa87370c9e19b42e18d7f07ba00e411c80748d53039411e828d22c1170e02f81af233219f439b86790eaa196c54486a901ca032c02f82bb04c2257c14d85c292bf0214067863303c2001412f8d7d0b93066c04b45c38cda02140d780c50d3a18cc11485c30b9234045ec817b12bd1aa602f81af233219f439b86a9010a039406581e705260aec13092c9049d2a2607281af0196017c5448085233219f439b866d0d3a1aa471b823d04720f7496082bb24fa098471781e705264b1c12743dd835e38c414991c701890cb61a5821f03520cb45448085043e06a402f81af1512466471b8239047a19ec3a48687020a065c1ee8183030214048d58e311d1209240e792b2a3574b0493e8e491c5e073c9628e329513039410f81af1512458414682931bee4b046fa4a89843e08f411c91aa87bb065c072821f035e017c1ee87370cfa1a448cc814903b2380424b853d21de14c46ff849f1c0d0f7610f81a9032e03940a081af00be19545448075047a08e48d583dd020a4b0a8d5d2911bed2a26336821f035203940d780d7019e017c319803f151243bc1f891570816029c74d8ea104b61084735829301892a2601e8e3f1c6e08f45444e3781ca06bc6cfc29b22c10f7610f81a900be01bc03a8077047a08e41ee8e3f151349f474143dd81ae033c31990ef07e2102c71b80a724fa096c8d292b2865b087c0d4819701ca05040d780d7019e017c6f88085020a466433c867d0cf61d5439b87490c9e19b4343818103060cb472c90ef07e2455c2058e551cba394c1e3803f00ed0cb604281af0c0617dc2808e63039e0c147278a89065a0f74062421f835e035c06786030bee18cc32181c70392087c8f88d9f060a4ae47278e631c1a4bc49778e4b043a097c130802f0066064c1fa81971cb202248d58351163a393497392c10e6e35ec3308096a3574bc495c81d712321a4495b87371b4a198493c80971af5367e8f881c90c864ac497b91a10862367a8d0c5f70c02021c04180891c2235f4738925b21de455c24f84c90aa639d42a388669b3f4ac48f881c7035e017c96c8e671c22039414e80c50cd6367c3a480032355367e8f892b11c2203940e38e6725ee06bc06580cf00be18cc333866b0eaa1d2432d868b0cf6050c8d080ff06960d440c98e65032e0aec6cf8261012d4b6697d91f1038e06bc02f92d9000649ec0a1829522f94b6697d91f1035e033c02f863325b2064c07f814325fb19f439b866d25f14bee06e9300a5b301bc97e92d9038e4bf4981819725ee47c40b990d7035e017c06286670cd619b46cf87550e921cdc97d868b0cf61b5c132824b0292384c73e81d90a3e0ce2981c295051639f297ec19725ee06bc02f92fd26024be46cfd1f1038e190c0d7805f0c0617dc333866b0cda1d543a487370d1619ec0a181490202367c97381d90a3e0bfc5bd4d9f9ae649e46cf530182e6435c07280e91c4235cc8ab92ff8b42387297ec197038e4bec130835903214bee06e81af00be025c32e87570cd24be614b80c4a5ef4ac48f881c9038e06bc02f8e971c4e39ec0728087052a4bdc06286670cd61d543a4868b0cf60d3c8d052f783924bd62158ebd21de10bc75952f38b423af2977c21f248a071c72792b902e6435c0d7805f010e0a54062866b0e921b949779248a5e300e401d8d7b24f23692977c21f248a47c406b80cf00be43bc1fa8e5506be0da424f83a50786394a975c35105614b9606b80cf00be01bc71f90ef07ea38ec1af8369093e38dc1d252cf87860e9a8f8c6430392379c96581c71baa087c6e592b11b9e0a546e180e5035e017c04380c50cda1cdc36b863b069e0cda5c9c579045d1d962a3845287b30d2c160421f82e6435c0e481c70c8606bc067805f0c0617dc319821f060a47c46e18dd51bce039414c92cb17264b3c3b280c51ad6199c334866b00721d543ab87490cb6190434d92d50472) (ReplayFast.packedGroup 6 0x170e18a8547173d0a868dc8df503ce4532040c429085a4782038c081039601c40cec29b053a393a038d2c50102072c36a821f00e2398c74b8e07033a39ec18a92f5054102ce0598ebc8543067473d81e7043e381c04281af01ae033c02f80c50cd219ac3ab87490d4a1b9412985a11d7a43bc1fa8eb306be0da42bd92cf1d4d067610f8e07010a06bc06b80d3019e017c319825f006607840f583f51c923af411c842b229a15e42bd83b71d6501c69628081039606bc02f84310b860d6c03882a1010a031433587490dca067440f8e0d1c9e3964726863b24b14b361a88c1c903f4b3440f823d047238c2966c1cb06b6033c31981e103c646ac12f8e310c763844738925986a2140460e481f886206bc02f808522a50a8604081cb06b610c410f81af019e18cc6f88df91bd637dc6fa863b047a0d4412f881f03c20a82038c0810396170c1ad8431043e06bc04380711be237e46f58df703ce08f41a882a08b8710c4962821f035e035c067805f0b86435c6f89259237237d493a80c50b4243bc1fa866b245637fc1af83690e9237f437292cea4b3087c0d780d701a6033c02f863304be4b04956803303c235bc6f78083047245342bc857b076e37fa2e1c431258a06bc02f8085018a199c3aa864f00e2170c7068da525c1170e21892c5035e017c04280c50cd61d243728071033a19b439b871b0cce1d54327865b0102072c10f80cf0c66496496a863b259a1404738825b258209842e18d8ca5ab021406786331cce096c96082610b863602966d2c5035e035c06585290a7a151c9668e7525a7177c23452cd843e4b0495681a91296066c6d28d76a4b3393c72c8e4b0c76140496081a91af6066c4a551e98c7614042a085289ca7399c738863b0a0233ea0cec0d7019e017c31983d507ea00cc1af836904be39ac72592cd24b501c621892c5035e017c04280c50cd61d2434d86e50cd21d5c37886850cce1d5432d80810396035c06785ff0bee067487783f107ea162c1fb835f23d20da4220915725a6394c0388d8903364962729c0851ca635ec01f819b013101c6042805f0af647dc1d380710786484c6c252d380be383470d8e19259b15ec96751e9819e035c04081cb086206bc02f8085018a19a43ab86850de206741fa835f21de19ac3a486e5259a38347108e1b078e47a2966c6d50102154c06780d7039610c40d7805f010a031433487570d0a1bc433687370dae06741f883f721de199c3aa86fd0cb618cc966863b062a0cd45ea8bcb03aa151c92c857b1cb94b367488e8d0a8e0f1c226419d810a10c40d792c325963a3c28085a103394b2e319863b062a13f45e252c38c664b0c70a52c98b422f02962c08103961b5410f863301ca039c06e80e91bd638547138e131ae6388496091571c224b0e70e83150b4214045e040818daa020410f81af019e017c3198dbf1b96379c04292c325964b146e7825f006607ac6e3823905364b248a680e701ba4b346e952c981ae034c2bc857b076e37728a6d14d04454b160408dcb05261b546f392cb043e36fc04281af00be4b146ef85010b42370c07280c50cd21d5c34286f1033b0f9c009819d03054b1696180d7019e017c87783f51bba0d7c1b4857b1bb20f0c1d386e90e3a1a7c702c23f04451b56040821f0c0617dc31981cf039a0c146ea8dbf1b961b5411e82391ba6371c9568dcf062a381459285c11641381604081cd1b961b5411e8dd3043e36fc0e78dd50472371c9568dcf062a4b0c04282991b8603940d7805f0c664b249628e0517a94b262ff85f70c66094c5e886a50b161d5c87786691bbe4b1e21580c49c0b07340408dcb0daa08f46e9821f1b7e073c6ea82391b8e4ab46e78315010a0a646e180e5035e035c067805f0c664b142d085b50b8a2f4c6ef80c50bbe43bc1fa866b1bc637741af8749078e3812962c5ff0bee162c2d090ef1bbd1b5604081cd039e37546e1834f0da94b0e067863303c2079c12f8dce8dab017c04081cd039e375410f8dbf1b96370c0728085053206bc06b80cf0c664b5434f869b0e3a1d2433786d5018a0ccc18a8dcf04be00cc1fa92b98856377a95bc42b085e4ba28f7c26104b530ae2d08e6685430a6c02f80e7018a199c33587550e921ad434d82b10446174c2d9857918550206040821f054237aa8efc1cf1c290a86150823f23bd1d163ac87450bd5477e15080810536017c0d791ef23bd4a460739160a48b079c18a923984c209328d2c5df058119863a483dd8cf64662150ce0d0103469415083dd0cc2073c73192452472020410f8df101ca06bc02f9199123219f40cd87371af619b496080c5052e392a8d2c3dd02824692935c2931c6f08fc8b04da580be08e401e80748cc308fc71b43dd8542039410f81af00be198435483dd1bf239f40829199123219e40cb819b0eaa367c6c0864f00ee488c01e8e3287bb06bc33086a905420394067805f0c660a648b082391b4a096c93581052332246433d819703361d241ee86d506b60ccc18a8d7d244638ba935c21f019e18cc12d91b9035e032c02f90d71bee37d415f81e70bbe380c21285a1018a48ac33592510451369633081af01ca0a648b082390d52050430185f7060a0a8410f85ff1b4a435c6fb8def255a09ec6fa81a907ba0ad493a85a121de48ac2c58b8f0b6a2e326d2c1af01ca0a6402f8085020a)))) (q (q (ReplayFast.packedGroup 6 0x6bc02f92f5018a16d49878bc3260204142ef8bab078e378a2dbc177228e0f640d7805f0b6e30dc0e791df23e2375261bd147085e087c03892b1237206bc02f8c37018a0a5c98481051b9d16de8a3842f02f216dc0e79309236d05de0bb914707b210bc10f8071256246e40d7805f1bb24c3c062930d25eb0e842fb860109924bd2987d14707b20f7410f8071256246e40d780d70196199c33487550eae1a2c3428183020a37546e181cf1bce076429e854725a6378a6ecc177228e0f64217821f00e24ac48dc81af00be05fc6ec80c526124c360e7930b852e399a984c071256206bc06b80cf00be0a5c6e78e7b093e14046c28e710cfa0fd439b835f06d21b9c1d283c31cd537661ec81af0cce19ac3aa87490d1619ec61b8519039e257e8ef86b712be361261bc66b0e9219ec0d7805f2332451c217807101ae034c0678de70a02377c1fa8c3706d237628a3c3d9085e087c03892b1237206bc02f814103961adc7338297018a19a43ab86f1260e451c7475307843e01c495891b9085e06bc02f83d91cce0a5c06280d701a6033c982c3f5186e0da4745417782f605dc980c5b7039e16dc0e583a100e24ac42fb8601099246dc97ac2971b9e39ec24f8ccd0b8e334a8dbc5b703960f74038819707b210bc10f92b1237206bc02f80c50cce19ac3aa87490c9e19ec97a819b0b92361424f8d97244639246b5c245236d172602f8d6b244617246e352f5835e017c36a91b51b8516de0cb83d9085e0f7410f8071256246e40d7805f1cce385414b8199033603146d58d810cd2488c89f87571c66098432086a50b6d0f66217821f00e24ac48dc81af00be0a7406283d925b12da68dc863325ea2f140c3810516d14bd618a8dcf1cf618ec24f852ca5cb087c03892b12372093412881e51c92168497252d9885e01c410f80d701a6033c96783f5186e0da46fe43d987b2087c03892b1237210bc0d7805f053a031433687370e3619ac3a4867b25b239d4708930121fa39ec31d85470a514b6697a821f00e24ac48dc842f035e017c14e80c50cd21d5c3528685062a4b640c0530187b2087c03892b1237210bc0d7805f053a031433587490cf6199c3aa86fd01ae033c73a8e11078e43f473d85010a8e39c422692fb87ee0fc297bce110332369a97ac50b043e01c495891b9085e06bc02f829d018a19a43ab86a50d0a4bd418a818725b30044126826125b14bd60cb83d9043e01c495891b9085e06bc02f829d018a199c3aa864f07ba39d470883c7033635f4977d2231c5e4ba601e8076a5cf0f1c03b523987ee11328e7c1e52471361602f814487b3087c03892b1237210bc0d7805f053a031433687370e3619ac3a4867b1b0a4b3c1ec8e71239e38421eccd85259e0c5410f8071256246e421781af00be0a74062866d0e6e1b5c1ee80cb053a177c1ec8332a5b3087c03892b1237210bc0d7805f053a031433687370dae0f7406592d585760d2c19952d1849a4b4419952cf80e24ac410f928fa4ea435a8f4c5a107cd473e87e91e91cf543f610f8071256237d40d7805f039a368e8cc8dce929718ec280894a9b0b10bc10f8071256246e40d780d701a6033c02f83f107ea10148ab83f71b0a39ac14e8c3701893616217821f00e24ac48dc81af01a6017c14a80c5186e37f46c280392426386261bc66b0e921b941af803300be0f0c5c983a6986737f401f83c300ed2ef624b8a51820a0512263c547098d1b568ef8e2687bb01c41ee86d5001239f236ac3dd238e1b52521c5a109fe2f021efc295062a004c00a818707be094a36ac21f00e24ac48dc83dd1cca0a540d7805f018a19b439b86d70cd61d2433d821f07ba37dc03881af00be384c36a8e89039a46646e946d5a562399414a83150c760d3c19a4653893e18ec5de464580be19121eec3dd00e2002470a86d500e24ac4004881f07ba087c8dc81af00be18cc95b80c50cd637ac708835b0e920c545d38ba10dca168432946d580e20f74004834d1c29194e95b80d7019e017c2e08e1d21de0fd470d835f06d20e9c1e18e188b7b43bc75e45b780e24ac4733821f2372035c067805f007a079400b824f06be168494743dd86a60f74038800906b6194c36a92b1103e087c03892b1237206bc02f85b7048e45122dbc5b70b7a30ca36ac2a5054e473a329c07107ba00241ad92b1043e18cc3298353186e30645d18c2f049637d4733863b02fe05ec73d81cd1232373a329c07125620f74004881f06b6087c0d7805f06a646e48e18c370b8a30ba1eec21f00e24ac48dc81af01a6017c31a85d30daa00242f0835b103e194c1308283050a07a48ab822f0b0a47d406291c30cd60d443a48df907ba1ade74b81cd1ba9194e2e9821f00e24ac48dc81af00be194c87e8da3039a024c01c81a90d6e09945218df91baa367c0cd92a294870d4452191c30b8a294235bc21f039a01c49588df51cce373c0cd8351020a2462329c05f007a090c03a86530e921adc15692eb04c6399a6d1c0712562087c0d780cb00be43f40e692cf1b8e38cc6f78d771b4638bc18a91f0a59f01c406986030bee4b160f4925985fe08b287ec0d321fa39228f0c667018929061a8831514811b5621885d3043e01c495891b9035e017c004881f048e1b5287ec5ef0c0607a4117858d21fa085240fd303051e399a36ac0c50cce1d5435a83530561) (q (ReplayFast.packedGroup 6 0x2f2a961c05f0c66023c8d1825f1cb2009401981e103d60a6c71f8239229a15e41db9230a54f13f427f8ebca39f08f415890eb2291461620f805f06ca46128d3c05f230b0f1c1d3417780be18cc8d1825f1cc607ac14c81771c91454e37e844ea1fb08f48a64e0ba2d243e246cc633011e097c01288d89483363414282651481236631a8633011e096c12f80d903d623625c9c05f03c200540f383a7172639626ecc02701b12a260f3823f22a5281607991a691b303d4144421f812203620bbc0c5047200f4335924b00f101c610f817701ba03a40388d6f1c06455c9674653892e0512323c6010bee0e842648e671b9e39ec24f863b19a517266cb91571d890f763198652830b39ec6be8e750a02455c738407182ee03a406e80e500e24ac47088d731c42455c70e85a1030a0cac36a850118b601cc502418582ee039406e8d7301d238848ab8e1d00e24ac470885a10c6638540c2831506c62f0470c83d7081e2ed20c2c17701ca03746b980e91c42455c70e8071256238442d080b7043e46e406986030bee385496183151c4e07346e18105030a4b14705418580be00f40f2864704a505de10f8177030a37fc87792ce866b0c540c34185866a087c03892b1237206bc02f86330b92073c0e691b707ba2a2487788d9030a1a143ab8669018a4a146cfc315178a17145e041858306061408283151ba923660388177039e46dc10f92b1237206bc02f914721fa03121eec5c9039a073c19a8177043e01c495891b9035e035c02f88d907ba30dc87792b9250a041418a9185030d30de70d91f5084a066c20343dd832e236403881770b92073c8db81cd066a0f7410f92b1237206bc02f80c50cce19a43aa87570c9e1a1435286f1186e43bc6b58105030e0c5470a8e8f1b3e47a46d1c00700ed35ae6ea8ddf07be47a261bce8d062a368a46cc07102ee17240e791b7039a4ac48a38c368b930cd410f8071256246e40d7805f0b9246dc0e582971b9e23646b59185030535ae03892b10b9246dc14b8e110396373c1ee81af00be065c0cd8d7d244638bc01e824500ea193c3aa86792331172603883dd02ee376419a821f256246e40d7805f018a19a43ab86850de2473c0e585c90306004c0828ddd1b9e43bc6b545c9843e01c495891b9035e017c06286690eae1bc419a83dd254e4b6487785c9002604146b5d1e91bbd172696c90ef07ba4a9c10f8071256246e40d7805f018a19ac3a4867b0cd21d5c37883350b92370c70e91e9028a125c97245c9a1de065c10f8071256246e40d7805f018a19ac3a4867b0cd21d5c37886670eaa193c19a83dd033617246c2849725ca47a46c692231ad638fa972c0d701a60d7c1da52d9832e05dc1ee821f00e24ac48dc81af1c3637740cd8d89244635ac71d52a7832e087c03892b1237206bc7088dcf033635f49118d6b1c5d473e33687370e3619a43ab86f10d4a1a148dc81af01ae032c8e781850306004c8f883151d1a43bc8f48e8ea3e319b439b871b0cd21d5c3788e6724b6384473d83e10c760fdc294853d0a8e119473a51cf835e032c067819703aa473c7468e1521de06640cd8e8f1b5636042d0805307ca0fdc05551cf8c660c546d18bc5178243bc8ddc63b25e507567338e111cf618ec29481d506b230728b3c6710189257e6f385011bbd0cd60bb8071035e0cd40e781cd0a1646dc4af91bb151243bc942831525724adc02f91f0951307340e78177043e01c495891b9035e017c70d8ddd22ce041454451bba562451a8dbc29725620a74733495f8a160cd40e681cf02ee087c03892b1237206bc02f80c50cd21d5c34286a522ce43bc87e895f0302004408291bb04a5257e19a850b21fa19ac3a4867b0cce1d5434581cf0a3206bc0bf831512bd43f633587490cf643f28b3cddd1cde3a3408292a6a28f10ac92d4db1853a4c2a6d1c1971c3606640cd8db11b12488c89f91cf1c7530de10f8071256246e40d7805f018a19ac3a4867b1b450cd60bb821f00e24ac48dc81af00be0f646ec8335052e031433587490cf630dc6ddd1991bcd30de61b8071256205dc1ec821f066a0a5c6ec91b9035e14046dd90ef1c3a459c6ef4dbb82ee087c03892b1237206bc70d91671bb930de10f8071256246e40bb8dd9035e017c1ec8297018a19a43ab86a5032e05ec6dd817b032e087c03892b123720f740bb8dd9035e017c1ec8335052e031433587490cf61b9433487570d4a140461b90ef1c3a377c0cc819b1b6a3634911913f04c24b9261bc50102f205ec0d780d70c66386c6ee8ea91b0a066c203851b0a4611042a98bca866b01c40bb8dd925620f6410f91b9035e017c0e585b7062a0a540628c370cd21d5c34286a503020044126825304c20cd475990ef25e50cd610f8071256246e40d7805f018a19b439b86d707ba032c31d833506960aea6ecc4311d6610ac2de4c37832e01c4958817707b2072c2db8295062a087c8dc81af00be0314334866d0eae1cdc35286d7186e36ee7598e2721de06640cd8ebd1b76365c2d0913f04c2094261bc5b7052a0c5431d8335069e386c87792c28b6f3a3474b90ef0a023a3a1ecd25b0a0239ea0bbc21f00e24ac48dc81af00be10bc0bb8df525b24be20bbc3d900e24ac431981770b6e2f0461b81cf1cce4c1c2d08e8e986f05dc31985b717822f148a3842f07ba087c03892b12372) (ReplayFast.packedGroup 6 0x26bc18a8d73011613f47528d91080e387470d9217060a4b662d08b209d4b10dc21e8eac89fb060407280dd01d235cc04580e71c2626bc18a80db00e213f46c88a4522ae38826c8c06b01b113f60c2843b09f929161d085ff0bee18cc2c58e1d1c1a168498849af9c224b046b946879b224b0473a44fd830203a406e80e7030a18cc21b8eb71d0a36449608e75062a16845d7863300e626ba0c0c18500e218d431984fd04920c540c090ef08761a1c75286a91d0210942039323012609942e2828514893a962178686977b0f241e18ea48d0f06140388181087614dc29e853b092e02441fa836906be0fc41fb90ef09fa0a540dd808500be0314333866b0eaa1d2432d86fd0dca1a1c74d803f0d523a045de840704ca026a5dec3cd08991aa604883f506d2009c1f8863525e64b6406c468780be0cb41d283c907863a942a68ea0830313f418a81bb030a0214038805f0d52107429d8537092e14f45de93251d5201b490b8ddf020a051433c867b0eaa1d243458687030238740ee819b06a23634741808b26314c9621586a8a6470cac3198e811c360d6c96ac35117412ef61d091f48d5313f414a81bb030a0214038805f018a19ac3a4867b0d5213fc7549217087a2ef46ef4b938376021493646a989fa0a5404281bb00be031433587490dca19a43ab8315030a01c427f86a90a7614dc24b8ebb17260e9275dc3c9078e3aec2a68eb697271a1404280130a160602354c4fd052a02140dd805f018a19a43ab86a509fe1aa4035866b0e921b9433387550dfa0c540c284371d6e0f1c5c9824d04c24b5474185d50a12113a96ac0cd010a06ec02f80c50cda1cdc36b92d4a573017c6d152478a7a114a354c3a109fa0a5404281bb00be13fc72c923103ce08fc8a6432d80be0f1c1d2832d089913f60dd8185010a18cc354809108760fd401984fd04be0f54217925a89fb10ec04883f5006618cc12f843b01220fd41af83d500be496c27e86e50e923a9e335829d01891aa60dd818500e23a9c21791f50856451c0369217011e468c95c92471c3a1aa498c8e829d4f0a740dd8185010a01c402f80c50cce19ac33687550e921cdc37e86e50cf61b5c75392b11ce24c6c7379217087a2ef46e7531ba562017c1b284fd086e4c6c73a8e650baa0f1c990c453065a0e9227ec07100be14ec29b8497074a0f241e384fca6370d94958829d00be033421b8e75078e46141d284970a6214f422985d30b760b041a583369d4f0a7404281bb030a01c498a8179263613fc7549217087a3a9c6ef531f80e2017c72a9217087a372c5decbbd0a754c7602f81491ba54c6e14e80850376017c062866b0e921a6c33387550c9e0e841eb8e5924623a0c11e8223000a01d21ebc08500be03141eb90fd1c99397e72f854d1cb943f604786670eaa193c02f863304be07ac715803d048601d21ebc365011e017c062866b0e921b9403886330af646141d684970a7610dc12f8e8503c243f20bcc08f010a017c062818500e218cc95692c104b6097c130802503c205e498c83d71d514c6621e853b0a6e03642558d7781f6155a1ebc6690eae190433387550cb6021402f8e3b1b1200f41eb4179810a017c06286690eae190433387550cb635dc01e93171cb235ec1b28178a62f017c2bd8239229935de33487570c82199c3aa865b010a017c71f8d7706ca00e40bcc179012d4c5614e80850376017c062866b0e921b940388e711c964a9c7379217087a3a9c6e752a780e2017c1b2857b075a461424b8e7522c310dc29d4ea78a76041424b92429cf310dc2a685369c9308f48b045c9851e0a6472644fd9cea153473c418589fa4a9c8778eb3030a17245d88e97260e2f6e14b842f010a01c402f8633018a19ac3a4867b17b6398c1a482f31b752f6e14b842f15112ec62e4808503760c545d845c981ba03a42e44bb1852e4c548778eb3085e024402f80c50cce19ac3aa87490cb6193c372931717623a247248bd71d8a455c21992cf1b2d2f5e31a8633088217542f08bdb0b822f5a724c05f018a19ac3a486e50cd21d5c3528645074e090c00a83611c92093475381e90aea01741308216976343bc98a8eb3085e0a5c02f80c50cce1d54327866b0e921b9498b806b0cda1cdc36b86690eae1a9437e807125e63b145d891a70af208bc0f082530b820ce25d8c29701220d7c00a83f304a60fdc5d885b5089d4c5e759842f00be398c2bd8da3074d061627e92a721de3acc2178e7b261e06149535315a1de3acc1e183c71d4e431c76253139cc617fc2fb86331d66162c988c57b17a12a26042805f1c4e06c4544530f810a017c319808f2346398c12f829b03c207ac724823904421a7c38e866f018a4c1e0d88e2687af4b1404b83d702f305e400b52cf84ca4c1a2e6d2cf0baa4c2c2e6530da332378a985c09100be0f1c91c85b3261548e61e3809100be48e2985c453089e146c1fb83a506be0fca984c5b318d948e68d383ab06be146c91c83f2a60f4bec9625301a5e6388297ac0710c66393c1a2834b03ae3832979c0911bb14b961b492d981e6106a6ecc43301f637641fa52cf80be0f1c04885230a3a0e94226835f07ee0fca5d8c6331761061604880710c66036c07380dd01d2061412f802501b210cc74292c11b214b1601c809a97ab17fc2fb86330b1648c45ea4bcb9d6e18cc2a98e1d0a8e))) (q (ReplayFast.packedGroup 6 0x2eda0bacea102f200240bc8ea1256205d40c08e8d1cfa43bc40f92850ce105e6750920d02ea061403881790a6e14ec0378633254e0d2417992f50a9a05ba97ad1bf1d594a9e0bc8ea100e21aa40c09285254d3a86750818500e205e429d86030bee18cc88b83489d4305d40c08e8d1d4243bc942518f80e2463a906c18102f20614038853b0a6e05d490684252562110424b80850c664bd41a482f3225e4c962ab84ab1cde3774991c29724d94bd69068425254f46dc338524789da1312906c441030a01c40bc842511623a828dfc4ab0aad3a860ce8670916314dc29d86030bee18cc1a48557095e0c02338c175030a01c40bc853b092e0604042805f02ff3a3490b8dd5020a06e49204175830a01c40bc853b092e14dc0c0808500be05d40bf88b1001210bc73e86711c2a0a441e481b1018a199c33587550e92193c3728bd380ee001c1d248b182fe05d40bc8181030a021402f842f07d62ecc37287490cd603140d891ed1c2919c6748854d1d2905fe0ba818500e205e429b853d0a76125c0c0808500be10841e3817f256200247338e7d052e175422987010e0a1d2436d86e50ce20eac062817d17ad05d61d0818500e205e429b853b0302021402f85f70c6618040ba86a9116247d46908297225e03147508e8f17a63ada750c5a11d4144be0b98633036248d470a90d385e60d22750c36500d6125c038805f0cd219ac3ab87490de21b941f183a5075a0fdc1e18579045e007c01580331b2203ec2ab8ea109ca0e5a690d2b10a6e14ec2fb86330c0239d47338bd38a9a0d2417984c4975f13b42ab48b182ea01c40c281790d524ac429d849703020214319842111623a3c7388349052e387417981b124da377a458c05f02f20614038853b092e14dc29e8175078e1084042863306ca0e9437086e50eaa1d2437e866b08a611341fe83db116203140be8bae91634ac414b85bf1afa22c40798d90948b15e45e9417582f20614042807100be10bc0bf8d2107d61b943a4866b018a06c40ba93011c3905d60bc842f010a01c40bf8d2100be06141f586e50e9219ac062817502fa06c437087550cb605cc31983d5148a26bc049803901320f6c0d4890c87d710bc1d080710a76125c29b805f07d60d7c1b28e5f24623aec1d54e5f81220fd2690c297053606747258e5d011e03ec5dbd16901b10fae21780710a76125c29b805f074a0eb41e4857b1cbd05fe0bc842f030a01c429b853d0a76125c042805f078e05fc1f58bb70af6434c14b80c5036238325dbc05f02f20614038853b092e14dc29e818107420f1c0bf83eb085e17dc2ff858b010a0eac69086e102fa05ec3aa80c50d162eda869c3a10c6648c42bd809107ea392c019825e9a4310bc9068bd38756434c22943eb885e0e84333866b0eaa1d2437e86e5089a0e941d583f706be0fac918417f878e06041d08179085e17dc2ff858b030a01c429b853d0a76125c042805f06ca0e9437086e50eaa1d2434586fd0cd6114c22683db02fe05f40bd80c5176f0a6c97a417f8ba618cc5ec85bb176905e60c08185087a05fc74691ed00e218cc0c08185087a05fc7468349083a021402f8e1b036205e495882f31cde2f4c6ee4179830a10f40bf8e1b036210ec20e808500be395414d823f02f203148df925282ff06040c2843702fe3a448f680710c6606040c2843702fe3a441a4841d010a017c71081b1176e4ac41798e751bc62f4e14b91d8976f05fc0c284371c4206c421d841d010a017c72e829b0af608fc0bc914d03ce39d2324c07100be3a0c72c9231047a348227ec66b0e921b9433387550dfa0f1c02f8365230a0e942bd84971c9a14c42ea924682ff06040c284fd052e10ec20e808502e601c402f86330c9205fc747834905e648d48ec8dde82ff05fc27e83c717a505fe324818508760604038863302f605fc5db8e8f06920d14179834b1c3a24646ef4bb7883a02140c284fd052e017c0be80c50cd61d2437286670eaa1bf41e38365230a0e9424b85310a7a114c2dd93088c93061427e8297078e10ec21e841d010a05cc02f806f0bfe17dc2c58bb717a63964918823f0c912f4e31985a1175d2ede0c084fd052e1074042805f02fa05ec06286670cd61d543a4868b0d36495497a44fd830213f45db92b10012399a5dbc185086e18d427e85e1078e10ec21e841d01a205cc2ff85f70c66162c32e825b04c20f5c0be8bb50af62f5c7264bb58c6648345e943d79766021402f83d71d06396411e85d524592ece148829b1c99197602f806f1cca392c11e857b225d13f60c2843b083a0334068818100e2017c31984fd256239c4733836506920d14179834b1c2248cc6e781051232050c0cb819b25ee19e433e8d7d00a61d5439b80ab0dfa1b9c1fb832c89fb06040c2843b087a10dc20e80d1010a01c402f85ff0bee162c27e8bb5176619749608e4b05364a9c91992068cbb19740d88d72976718d404983fd082e2eca5dac6331ce248c4747825b241a0d1415a8bd2976718cc5da8bb70b822eca27ec181030a107406680d501a20214038805f02fa05ec99184fd0cba4b047338e4b053645ec708465d830a10ec20e8d7d0cba35ea991c185087610747388e590cbb0a6c0bc44fd80720d941fe80990cbe19743a487570dca1bfc1964181830a01c430185f70c660cac0c080db01ca039c06e80e91c26) (q (ReplayFast.packedGroup 6 0x19ac3a486e507d6199c3aa868b0c9e14dc29e853b092e180c2fb8b93182a485c1828dc3163a077260ace1b03b236940cb819b1c76488c6c44a0b82ea17fc2fb863301a210dc21e843b1d4a397475b858b0af633d45df8cfb0b420cbc2da9315182a33dc0c0c2b504b505fe0bb817500e205fc0c08e631cba18ec07d88870d0f222406c418182ee05fc0ba8633030243bc3438315178246ec5e24687a1de0e8403681bb010a01c44a586872586496a4a5cec51cf61b8607d8b688d0f01b40ba80710c76222406c817301f603cc3438e210352066c4a5418182ea01c42ff85f70c66162c998857b10ee33d45df8cfb062a18ec2da8e7b265a33da0bfc1bb02ee05d4042805f0c66067406286670eaa193c0bf8a0b086a3b1472e863b178a0c5473a92ad1b4a390a0bfc1bb010a017c062866d0e6e1c6c0ba85ff0bee0e842c5817f1cc618ec9228cfb074631820bfc1bb010a017c062866b0e921a6c06881750c6615ec5df8cfb062a18ec73d91f9045105e624b818082ef10940bc8e4f02ee05d4042807100be371c29d8537092e14f40ce817f0bfe17dc1d083c7065a15ec2c586e119f633d43aa8e058b6a1bf42294dc782ea021421e843b1d1a3a3c2bd8365230a4bdc37183df8eae1bc20bcc42502ee110403881790a7614dc0ce91bf07bd2da604780d887bf01c429d8497010a06ec02f80c50cd61d24372832d0cd21d5c37886a50d0a199c3aa86fd0c9e14dc29e8e55172637742578eb107a211341fb83df1d520f9e04883f087bf05d404283df07fa47a46c492c11cdd0cb602f83c716d105e60dd817702ea021402f843d0876067406286670cd219ac3aa87570e921bf437886e502f2395472c83651b8e0cb20bcc0850376017c06286690eae1bc435286670eaa196c21d843d01a205d43198179078e3aa41f383e507c216840038ea082f302140dd805f018a19a43ab86f10d4a1a1433387550c9e10f421d817502f23aa41f383df07c105e604281bb00be031433487570d0a199c3aa864f02ea05e418a8645830e000c03b4179810a06ec02f80c50cd61d2437293150af64ab43229185047238fa0bbc44102ea021402f817902ee48347648e971c9e3a340de806d21de3a3c0ce80c50cce19a433587550eae1d2432786850de219ec97b835f002638141e883b51d2a125c25981451ba94836211841f01653b260dd817702f205d4042807100be0674062866d0e6e1c6c99892f521de02140dd805f018a19a43ab86f102ea18cc764920d265219b439b871b0cd21d5c37881bb02ea0214993520d80da02140dd805f018a19ac3a4869b06be00541db857904513b2633487570d0a199c3aa864f037605d4042805f244a3b2418a818700064832764d0ef0cd21d5c3788175010a4a9c76453318bfe17dc3198eb30b1618ec67d8bc51a02221c2d983151a0a4cb4737532f80be031433387550c9e01e4002914ca65b18cc047825b26570adc06c417782f205d4042805f01a210740bb8e971d1a06f48778e8f033a031433386690eaa1d5c32d86f125ee001c9958e6707f716841fd83e4a65718cc960825b1b0209841fe809aa5ef47a41f08e6707fa4b046c04e05a1de3a3c0ba808500be18d41af800700260d8c03c81831d1608e40cb8e330aea01749118417073105de20e817902ea021402f86330376067406286690cda1d5c39b86f10e36282c87792f702ee38149939329862a47a45e2863b1d794c9e22086351d9218ec294844507c2324492d92c1082d3b2675e8e7b07c24b041fe8d969c0b05e402f8175083a02140dd819d018a282c03886690eae1a1433687370e364bdc0bb83d10cd61d2434d80d506be00547648497077215e47024ec9837610745c992451bce3b242598180a5ef06ec20e92f59cc618ec29485471c1905de87786690eae1bc40ba922502ee4a9e31d8c6082ef06ec20e80d102ea02140bb8ebd23d239ea922c63b0a59489633387550c9e017c003920d847e01e2505c1750c663acc72a863b178a0c5473792ad1c7608e45054ea19cde4b0412d8d8904c2026a1f3c299019a034404283f707f20ff474d8d892582015c737924501590f7e0dd808500be001c1ef80791cde08e49568e3a82f305d4042805f0bfe17dc1d08421078e05e40ce858b07ce3a5c72781bd0af6031467d8cf50cce19ac2da87550e921bf437284530a3e2da21f3c179033a1084042805f03760f9c0624dc7a3d20ff45e9ce4b258235ea5dbc63b19f50f9e21083c70cd61d2437286690eae1bc433387550dfa193c0ba83e701220fc41fa83f706be113c91291a687cf0f1c21083a102ea021495c91a7246215ec1f38e631c1a16cc3b24b6987420e941d5835f06ca397c9184179878e10841d08175010a017c2ff85f702f23a5c72781bd033a162c2bd80c519f633d4333866b0b6a1d543a486fd0dca114c28f83aa8ce336049608e6682f30f1c210808500be06ec0ce80c50cd21d5c3428671092e2da406a817500e205e25b4c0850376017c062866d0e6e1c6c33487570d0a03440ba81730c662da40bb92ad04be127c6e381e1262e372a338c66b0e921b9433387550c9e0f1c210818580be2f4a0c0c0d502f3180c2fb817905fa05720bcc1bb01a20214319802f01fe041c12f818703060c5497b417580e206140c0817501b6039406e80e91c2a35cc0458e21086e) (ReplayFast.packedGroup 6 0x5dc9588175010a47e45d8843708764b0c75b4bdb82fe05dc9588175010a01c402f8db1018a19a43ab86f117b633267338e9125e64b0c7474bdb810a017c1fdc0c502ea18cc1fd85bd862a18ec5e243fb8cda1cdc38d86690eae1bc40bf8177256205d404280711cea18ec97985291ce20d9428783e082ff05dc038920d199211040bb92b1010a01c431983fb06920bcc5ed817f0b7a14ec29b8497264916f6042805f1cf64bf42de4bdb87f601c46648175010a017c1e392a502fe2f6c14b8537018a14f4333875518b63814630417f87f605dc038863306920bcc1a2834b256205fa1fdccc902ee01ac0ba808500e2017c71591b7018a19ac3a4867b07f61fe474b8e8d21de4c6460a8e8e8ff34ac4035817500e218cc6dd853b0d52294418a8bc10ff2168498c8ea894a3125c02f8e6f097629446e74dbb8c663acc73d90ef062a4b2475e43fb810a017c0bb8e2b236e031433487570de24ac40ba8dbb07f538ae6648177256205d4042807100be0f1c7158db1018a19a43ab86f1066a399c96186a91d1d0cd633587490dca19a43ab86f10d0a05dc9588175010a01c402f8bb10a76125c35483a52376004c19a4bb182ea021473d8bb125863af2715ccc902ee4ac40358175010a017c6d880c50cd21d5c3788dbb1cce4b0c7478091260936ee33687370e3605dc9588175244933260bb92b1010a01c402f86331c560cac1a28349225e0d2c1798cc902fe491414b80c50cd61d2433d85bd087a19868cc8ddc8b7b017c6dd417f810a017c2de8297018a199c33587550e921a2c33d919902fd16f602f85bd1b9e198434747ed8fda0772664ce2b02ee01c4319834905e60d141a5832b225e4ac40ba808500be0f1c66490c708764a9414b80c50cce19a433587550eae1d2434586f10dca19ec95384970a6214f496181dd1c394b0e1b291e8a54f0e9400983650296377a952c17700e218cc1a482f3068a0d2c195912f2562017c7088dcf020a466448c8679032e066c3aa8d7d0c9e4bba863cbdb1cf533261e383a102ea021402f85f70c02146466484c9052e0314333866b0eaa1d2434586e5218e127c0bfc17f1b85332630085f70742132422085531c22373c2a3849f199138ae71592a503762a2421e8e8ca54b38ac0bb92b11b6205d4042805f018a19a43ab86f1254a0fee7338e8d21de0fec74752a582ee4ac46d8808500be031433687370e3638ac0ba8633244e491418a8bc1178a16842e08bbf0b0a3acc21d8ea8a48b39ec21e8e6ea44f4ac4912c6330c762f1429483150a8e3842715c17700e238ac906c1bb225d38ae0bb92b11b6205d4042805f018a38ac33487570de2483474b843b1d1e0d9497b520d82ee4ac46d8808500be031433687370dae19a43ab86a50d0a38ac066817523f20c540c3801125a147e69588e7b087646ee33687370dae19ac3a486e50cce1d5437e92b1263639c2715c3c702ee01ac042805f018a199c3aa864f1c5646ec2bc822f03d24ba471951bb80be368e062866b0e921b9433387550c9e0f1c6d191a6a18f33341d585c119a538ae042805f018a19b439b871b02ea18ec705c53f0a512a260dd81bd1d2d21ee02f807c82ef01c430185f70c6605dc1a4830110f622c64588431085e10ac91392f323ea485c75e48b1883a110421088b1241921ee0bb807122d205d47158a8910f6397407d92f301b23964047887f0b42392a43dca891c5605dc319807122d217dc3018349060205d42ff922503623a6c710853b097603ec70d858b01b215ec43d4a899c5618cc0bb8071068a05d422088b10aa62a247068e630a8e33b467388751c163b262da8ce895133a6c5444e2b9d9238ac0d88e9b086e3882715cec9010a38ac8fc8e5d086a3952758c05f237538ae764807102ea05cc7588e5d1c1a4bcc72c8365218e0a5c72592ad258238ac6bd81a9048a066c4654ec981a205dc03891691d9249140d88e9b2632386a922cec9088205dc2fb86030c6601c41a2834906020d2c0ba808500be489472a8e0d242e154c731854719da339c0ee85c722ed489604291f980be0a6c06286670cd61d543a4864f0d3646ee11f8075000a0882544c29b010a017c062866b0e921a6c8df80710c660d141a591bb15124c3c73d51bf80be08fc110914903c64b828ddc08500be0a6c96b4ec980be0f1c76480bf036238342bd823f237a089a764c5f70bfe0e842c583c702ee18cc0388345069605d47588e0d1d9210ec72c8365218e0a5c72592c11af6066c95250c782ee383403880cd01a245a40ba808500be03148bd866903361d5c6bd86f1258247a47254ec99c1a11042a98e630a8e33b46738ce58b823392758c08500be0a6c2bd823f1d434b7c0624e9b837a4c1a71dc293229116f6708817f8a8e07720bbc17702fe3a4407d817500e216f45058e8d00da43bc6e3ce8f186f036460ac08f185621fa505ce4f0bfe17dc1d0857b0b1621dc43d80d88b7b05dc0bf8e911c9e05d42ff85f7086a3a342c5857b19ea33ec2da85df19ed05fe0bb817500e2180c2fb817f0b7a10bc4909217060a2dec2e28b7492431074038853702ea05cc8fa8ead22ae431c2a681a91d3630dc75883cf124116f620e8431085e10ac2de933082ff06ec0bb808500be05fc505819d018a19ac3a486e50cf60fac98f817f02ee282c0dd808500be01c40ba819d018a))))) (q (q (q (ReplayFast.packedGroup 6 0x394a196c5f70bfe0e842c586351cba17842bd832d19ed13f60dd81b11c290fae0f08e0487af05dc8f6817f02ee3a14042805f1cfa06ec14e80c50cd61d2433d83eb1d0210d473e81bb02ea01c46e38e8907ae236473243eb82ee39f40dd808500be0a74062866b0e921b9433487570de205fc742817500e20fac9588e650c8a0f5c1e48bb11cf23a1a1f5ce85176a10dc1f5417f884a05dc8f6844102ee18d42f0817f02ea0214038805f0c66197452284fd256236c443f81bb018a19ac3a4867b0baa22045e18dbb062a294429d44fd948a197422081770c6a17840ba80710d5234840dd81b909fa2a22690c19d0cba11040bb86350bc205fc0ba808500be18cc7158e4f10fe1754690823d011e15e4916914d04c249fa715c19d010a017c062866b0e9219ec33387550d6a197422081770c6a17840bf81750c6617544408d0517860cbc158823d263e398a522c65d088205dc31a85e102fe05d452292b11b6221fc0dd8e2a90ff3a3473385d521de21fa715c08500be031433687370e364ac422081770c6a17840bf81751c5610f49138dba9c5718cc73785d5062a2f0a522c65d088205dc31a85e102ea1aa421e8a8902ea11040bb86350bc2197435490ef033a0344042805f0c6629147278e8f0baa08f467e922d0b42098412d8e66948b05d422081770c6a1784354843d01a218cc522825f03c238144408e629c0b021402f80c50cd61d2434d823d0441291622081770c6a17840bf81751b7622062ea863b1a091aa62ff85f70b16348232ec44102ee18d42f0817f02ea021402f8e7d1d0219740dd829d018a19ac3a4867b1102371c744863b0d5229126e3c0710a7612ec24b931c948b06ec042805f053a0314337871d0e7219b439b871b02ea18ec29485cf08963182440c177011e468c7268249053a06ec0ba808500be18cc21e825f1c623a240f082390c764534354cd010b66341227ed1d31ba905fe220817702ea17fc2fb8635074217840bf80090b16348427e8e4d0af60cb690a8cf482ff11040bb86350bc205fc1e3817500e2017c19692b10cba1aa4544853b0a6e175469084970a7a2912354c32d256236c40ba8177088218d42f0865d02fe0f1c042805f018a199c33487550eae1bf437886a91cce17549618881089e4bec74746a9865a4ac46d8808500be031433487570d4a1a1433387550dfa193c0ba8177088218d42f0865d02fe0f1c0388dc7062a1aa26e3c5d51a0a114c31d853d0a6e39ea196c44102ee18d42f0817f074205d4042805f0bfe17dc0ce858b065a03140dd8d211cf90cb61d085f70bfe162c22086350bc201c433587490dca0cb424b853b176a34862ea84fc976b0e842fb85ff0b1639f47268e890ff318ec2bd8cfa8c8b021402f81772606031433487570d0a199c3aa864f049205d4959864482ff11040bb81750c6a05fc95880090bc219743fc81bb1512399c21d85d510ff3a3c2d08cfc8ff305d40bb817f2562002422086350bc219746d883c7010a017c06286670eaa1bf42ea84530a1e113a354c175010a017c31981871786000c0088079054a093232ec63325662f045e286498b6a2f0a19ace89093e374a0bfc3c7074211040bb817502e617fc2fb86350bc2162c5d98335037a13f42ea8e4d1d1205fc2bd843b19ea168432444fd9a0a33f42e08cf682ff017c7268e3102fe15ec11c91bc866b05dc8f6817717660cd4124808500be03141d085f70bfe162c22086350bc20f1c0ba86a90ff219747318e4f08760c5427e923117691fe61d085f70bfe162c3198e4d256615ec5df46a982ee2ecc0ba83d70cba16f4727465d810a08f42bd932e87af16f473e433582ee0344319817308820f1c32e825b04be098401983a1010a017c06286670eaa1bf419a86a907ae10fa354c3c707e60fdc343c5d5089d19761d085f70bfe162c31a85e10cb90cd67268e3103c64c5a0bfc0d11c9a38c411c91e282ef05d4038817700d605fc20e842508560cd407d80d91112171443f4661884a10741d08427066a4bcc8fa43358d523ada0bfc17700e248340bf8177256201ac0ba808502e601c402f8633066a1a1c1a2834906960bcc3308d21052e031433587490cf61fe407d92f301b2022c43f81a90b421dd470e819b1b1934860388e751c22373c07d810501b22464045819b1af91986042805f07f60a5c062866b0e9219ec3fc84350cc11fe602f930c8d0f0cd40bf8177256201ac0ba808500e2017c66691b7018a19ac3a4867b1a421fe42de86869a433a4407d92f31b8d1a1e7338e750c7603ec3434ccd9d4a0fec66485bd1b75332674884351d1916f631985bc87f739d421a8e6e866b05fc0bb92b102ea0214038863307420cd4195834905e63324666810507f6431c29d8d21092e0a5c9214cc9866a05dc038863306920bcc0bf92b102ea021402f8ccd07f6431c21b843b1cea3adc14b8cc897b72f6c06243fb874217dc300851909920fea666c33502ee01c4319834905e605fc9588175010a017c6f18dcf25e60a5c6ef8cc9818a4b0c5edc3df0cd10fee0428105093e333466985c724850cd60bf8177256205d4042807100be2f6c6d880c50cd21d5c3788cc907f60cd45d885370d5246ec9618eba87f7021402f8177256236c41fd4bdb82fe05dc958808500be2f6c6d880c51c0a3a4421b8e969c0b19a43ab86f102fe) (ReplayFast.packedGroup 6 0x1c4319819d11b226ac3218195005e03fc12f83fb0b4226bc87792f31d5926be1268877086a3aa24d5ce03086a37fa4a5c0d100e6435c0388633086e10ec7018eb7032a1684017825f1ce923662fb85ff0742162c27e807300e2180446c92f31c063974762857b0c8618ec6f184c9093e336a46cc073016e067406890d700e2180c2fb863311b2190c0ca8305005e03fc12f824d01ca4bfc2fb85ff0742162c73d8a451355236620e80d100e6435c3198df11c0249d404492ad2582097c6f78d6f03c2037498b44fd883a0354068807300e2017c31980e9129613f405b8bb125620a744d78643032a00bc07f88d9175611042c2843e976301cc4a584fd016e06745d844fd81aa034403990d700e24c6421d84fd0b423aa25d8c0e9083a0344038805f0c6626bc3218195005e03fc12f824d17570f54877925b1bba021c8d7424d883a01cc86b805f049a021c062866b0e9219ec2d081431bbd093620e80d100be093404480c52396493a4d7c0e9083a034403990d700be18cc6ff90ef24ea380495692c104b602246f78d6f04c2031401e83fd2422026a4a5c6030bee252c321864701aa18cc0688071032a00bc92c46478c6603440388195005e097c07f864300e6435c30185f7060a191c21d89af163b06fc6ef8a518b42373a4d7c29d00e6435c4d78a450af649224d7c3a10bee17fc2c580e9083a034402f80af1cb209346ef81e7010e2942323c6430c0617dc18283a10bfe162c31980d100e20654017825f053a03fc01883c701d2110420e807321ae017c30080b7087e13241f983f7163a26bc3238087018a199c3aa86fd089e11342d98cfb0a3e332a58ec073016e0e842fb85ff0b160a7402f8e7b1cc6379c043857b03ce29468e48b8e935f0a74074807321ae017c4d78a45010e0314333866b0eaa1d2437e86e5261529162bd8e4a935f0e842fb85ff0b1626ae31d8b8e929703a420e807321ae017c14e894b256246e493a843b016e381c062863b0cce19ac33687550e921cdc37e86e50e364c2c705494b80e60a741e383a101d2107486b85ff0bee162c6f8857b0c7e49d421d8e0712422eda31fc07300be4ab49608def1ade08e431f492180e637c42bd83a10bee17fc2c5829d01d2110420e805f016e10fc703863b11560314333866b0eaa1d2437e86e52471236630185f705fe08ca43fc2991c951aa6046916f032a008c08486a901b121de07280e91c411aa607981ac8cbb0e94324d1830c9d05d603980710c6637e4733808d02e913f603980710c6637fc0ba8e6e849b01cc03886331c0239c40bad1e5032902de0df81c31bce190c70340af80be0224903918480e701cc8f68073015e03a406e80e5017202d405b80db02ea0214038805f0c664c041a48e211c3a35cc04592c122d2036470884351c364b0c37987490cf61a6c8df8e0d05e646646e14073815e01cc0728e1480e7093418a81750c6601ca203ce4f0bfe17dc2c58e8d07d715ec67a424d815e039c8f980af01ba03944d7417f8bfe17dc1d0857b0b1621dc67d863b129501ce4d580af02ea18cc0398baa82ef017c8e740af82ee463c05781750c6609346cf80af086205fc9428e9721de10bc49043d7a3660d5c196cb1d165d0936057817f02ee05d403886030bee10c48e3842f0856451c04791a3016624841ad92b721de485c1828e8f06a22cba057c17723da0f5c0bf817702ea0214038805f09fa0cb4958881f018a19a43ab86850d4a1bc41f58649049a3a4474690ef1d1e30542d091e907ca004c00a83f70306093c0cb826104ca360407a80ae849b333440f84fd010a18cc18a8bc1030e0044082824d04ca101c6b585bd0b4236ec90b8ea88c930fac0bf84fd010a017c1eb8177065a4ac440f80c50cd21d5c37886670eaa196c0ba86491d224b0c747809122ae10cc9678d808c930fac27e808500be0f5c0bb832d2562207c062866b0e921b9433487570de21a140ba80710c660c545e08bc5030e004c324865d0b7a17045d883ad092e14ea32ec63302ea0c545e284370c762ec2324c633178a2f0431a85e10c910fae27e808500be0f5c0bb832d2562207c06286670eaa1ad40ba8e67103e0d5c1a68247182e30742da82b0865b05fc27e83d702ea021402f819d018a199c334866b0eaa1d5c3a4864f0d0a1a94378869b065a0fac32e8e911d1a393c877823d1d1e47dc8f4857906c64334745465d82ea05fc1248ccd033a13f40428633062a2f040c38011049a0994203924909fa02140ba8315030e000c02f823d00e90fae196817f02ee01c41f58e911992236473343eb865a05fc0bb807107d639547258e5d086a23621f5c4fd033a0fac19683d702ee05d492d83d5262a36ec31d835b259a38421f5c08f07ae18cc1f5432d89fa021402f819d018a19ac3a4869b07ae0e84196865d062a393c11e857b23ed19762fb85ff0b1605d43198bc1178a17045df432d8bee17fc1d0858b033a13f41eb8175010a017c319832d1c9e399c11e808f0af633d48a68cfb03c216d4322c25d04c248b2196c4fd010a017c0ce80c507ae0cb487e8e4a865b05d40bb817f065a13f4042805f033a031433587490d360f5c038823d0c8a23641d092528c8b05d40bb817f065a17dc2ff83a10b1613f4042805f033a031433487570de20f5c31980d1086e10cc32283eb87d6097a322cbb10af6)) (q (ReplayFast.packedGroup 6 0x193c3aa86790cce0a3404480ff00be03140a2841d0852125c29d8e96816f0fc4039824d016e4ac43d582a1036a26ac3218dea854343bc04883d500e601c402f85f70c6a18cc30082a1231637fc92d80e70c860654043803107ea0fcc20e843308760fdc0628ead0bc202cc26486670baa220431d875519be1bf428d8450854343bc048807100be17dc319860109fa0a848b78195115200c407f810907ea0fcc20e843308760fdc264833507ba03140438dcf234239ea1eec05f0cce19ac3aa87490dfa19ec1ee8de3236a3b121eec3c70d0d0cd60cb807321ae3a246e983351b523994742863b07ba00ec04383c704964a8c53880a71afd0a86039807100be37dc6df91b901ce10bc06286670cd619bc3aa87490e3a1bf437287390542397c1af83691bfa0f0c1d28497093e14ec70344fd80e6017c3218df72372039c21780c50cce19ac33787550e921c7432786fd0dca1ce41508e5f06d230ca150c073085e37dc0738635086610ec70185e11c0e173444040b7849a43bc1f8807300e2017c15080b5018202dc21d853b1cbe26ac24b835f06d2190c2578dfd1bee37fc6f88bbd007e08f432e807885430fc42e4824d21de0f5403982a1231637fc72a80e70c862ed2150c3f1049a43bc04880710c0617dc31986010542190c0ca830500620fd432384330876378c76284c90c76127c5b642a18b920f54039805f1bee37c4915842f01ce08f415084fd1cbe0da46fe83c3265e46f4006822289fb01cc21783d5245637c487785f70bfe162c219843b176e380c4908878849b01cc86b84fd256223643218b1d09fa4ac446c8633011a01c40ca810901fe0fc44548643053a093402f806f0c8a3aa46ef8e71010e207c062841d0862194c75e481f80be46b2322c4fd25622364319808d00e2065407f83f11152190c14e805f0112191496346538a7612ac0b4464580e6435c958805f0cd61d2433d85a1249d13f612683f1033a13f432189ab07e209340ce84fd1152190c3228a23231519160ce83f1049a13f45d8842b043a09840448633011a01c40ca80ff22de065c454864300be0314333866b0eaa1d2432d864f0cf6191432992f1012e35ec03a827724cd194e044805f018a19ac3a4869b0cce1d5435a826100e6435c11e82ad0b66089a322c05f0286374a27ec07300e223646fb8e011bfe37c4044842b09fa06fc05b92171b7d13f611e80e7011e01cc86b805f0c66031433587490d363a8411085b303c21912126c3f100e6435c12692b111b2190c4548b1d11b218cc0468071032a042414e83a123ea017c40f84fd1ce236d4043803b018a199c3aa864f00ee0f1c75d894b0a6d13f6319808d00e2065407f8643053a01cc86b805f01122944062866b0e9219ec27e86530a7513f614e805f0112031433387550c9e01cc86b8633011a01c40ca8109086e168427e481f91b218cc0468071032a03fc32183a123ea01cc86b805f103e0224062866b0e9219ec52885a100be46d473d481f80be39c46ef8ebd010e127c920424d87e206745e1864313560fc40ce8bc30c660234038819501fe00bc2fb864311520e84300824d103e06741f88bc3011a190c454863300e2065401780ff049a0e848fa805f1996031433587490cf621dc1f8819d1786190c6658633011a01c40ca80ff11520e848fa8cc91829332e30085f7074213242ff858b0112377c75e9231093e21aa664c23d00be15ec7504c159d06374c19a8bc58112490a126c63304be09325e1c3a123ea01cc7008df1178606d46f54bc38af602240398df7047a039c5dfc05f1d412ede047807300be18cc12f81e1229a088c05b91bd078e252a5dace491bb9288e72c8e491bbd26ae0df81b51b8522a607280e71c2521de6e5923f0289207e29d92470a6d1eae981881f1cc913f643b805f1b4e39d401d92e687e301cc86b807100be18cc1f88df90d9602340ca927b006213f404382970b423a3c87783f51d1a1074219843b10ee3a4474b83c703821eaa27ec17507e301c431a84fd11524ac435489ab11b2110404883f107ea4b946c848a989fa01cc03886331152288c04890ef07ea37fc0188194944722a40ce84fd00e21aa45114bb18c660234038819501fe190c03990d700be022421585a11b9e050c33e87370cda03140728e10944701cc86b807100be37fc6f88e0111b201b4044842b011e4ab4960932d263237bc6b780b71c0e078c11c80dd0c7645342d98a229153067427e807300e2017c31988a90a76125c5d883d501220fd4019803106be448c6f8922b085e0eb4374871d0d3e097c039805f24aa37d25d8c4fd00e222a429d84970a6e0e840ce85f70c022eac321924697570e848fa807300be37c470088d90af60d9495683ad1bde1ba40f182390e3a1a7c11148a98bee17fc1d0858b033a13f4039807100be02dc45483d501220fd4018835f06d2448c6fe8e0724560f0c217863b074e22ac37287490cd6031406e887722ae35ba454c4fd00e22eac35485f70bfe0e842c5807300e2380c6f88e0711b203ec31d857b011e22a406c4bab80e602dc0ce84fd00e21aa407483a123ea01cc6f88e010af602ba354c6330d512366039928e89fb13f446c80d5256226ac321863301a201c40ca802f0c0617dc92c49af9b9e246470849ab80e6435c0388e0325e649d246cc07309fa252c05b80d121ae) (q (ReplayFast.packedGroup 6 0x2c7c5c58b8f062a0cbc2da8e71166a06045c6407380e218cc039808f04be02cc1268d36816718cc039808f04be01c4059824d1a9902ce042863300e6023c12f802504b6098496092ad0376052c0ba80b3049b03dc0d5c025003e01fa059c071016635620bac0fb243502ce038842b1a86018c059414b837602143198073011e097c01292c10c0617fc2fb86350b16052c18281750a5a105c0d5923116e614245a841ab8c6a4b0420b85f70bfe162c960824903560f645e9824d1cb906ae0d58b7287b315ec7568d89049b0ff45a985c116ad06ae5c583db16a105d63198073011e097c01292ad2582096c1308085037605d407b85f70bfe162c12680d882eb47d48fd80711ab202cc29683d8829717dc8fa91fb0c6601cc047825f004a096c13092c1255a180c0a5852d02ea0bf40af81ab06b2498c2e6c633120e23c419788f28a5b03ec27ec43701b1052e3198073011e097c0a583d98bee17fc2c580711a86355493787f91ac90a8624f8c8082eb01c40598d58829700bc01286030bee180417e817502b902ce0388d431aba34fc695829900860ff4071807da57e026a039c5ff0bee18cc03983fb037606e45448e8f1c9e399c6ea92170b42162c74684070af605f45e8407380e2180c2fb807d060a0fec05982a100e6353474780f70b42052a0bfc0711a9a0e8403685b700fe0134025920b24c6251a0a5c0711a9a01b43198b2116ea05ec481920b00fd01ce30185f7060a01cc319831502fe39646ef806303ce04145928b210c76170475e8229087a14ec34f84970e3a19fc0a5417f8c0617dc0bf42a18166180c2fb807d060a17fc2c582a11d1e393c746857b0b422e2a150c5f70bfe162c05983fb0c0601f41828633062a0a849188b1e854302cc1fd86030bee01f40bfc305062a18cc96c40b387f6180c2fb807d060a01cc0388d471cce39c46e7806701ee10ac05983a102fe10f429d84971726075670880df22e235f20bfce7b07b24b6a059c5ff0bee39bc2c58a4509fe2dca03ec07d07f60a840ea9217074205fc07b806901663a3c2db8c3687eb151c67340b3a42e0e841fd83f1259602ca0eac5f70bfe162c0bf80f70c6607547478e4f1d1a282c2bd85a107e907562fb85ff0b1618cc18a81d51cb23aa45ea857b0c763af429d8157163d07562fb85ff0b1603dc03484fd0a6e14ec25781d50aad13f618a86330b422f6431d931287f749d416342a180fa05fc20e806900e646e41509217086e47ec1fd8e591d5205e425fc0c50cd61d2434d925487f717dc2ff806900fa05fc15092170b1618cc1f88e4f1d1a15ec2d0840707eb2f440bd917312b10fc631983dd862a290a150c2a1074210d41ee8e8f1d7a0c5431d8bca87bb154c1ee8e9709fe36ea1eec501199a16f470a85470b42339a150c0cd0bfe17dc2c5824d887e07562ef912d0b3105fe03885ff0bee18cc6a18d4d1ab20c542d08bc124de485c2c593111aa905e675b80ed1c3905d60b184be816f01c469d80ed1ab901f6738842b1c96018c0388d4701ee37d403480732372384403e80b7018a037c6be808b01b102de2158e4b00c619ac3a486e5016e485c29d8e6f092e0d9452283ac816f19b439b871b0cd21d5c3428e11085601c46a380f71c96399c73d863b0a0214a40ea8547030605fc00991f080fb3844738842b1c96018c03985ff0bee01f406280ed1cea0fec21b8435148a39ec2c58e5280fb10ac725806300e2351c33587490dca01f473d9245086e0d945228e7524120e9a03ec66d0e6e1c6c33487570d0a10ac733863b0a0205e4296407380e60a541498e4e80e721fc73340718c6601c405b817500fa0d141a4834b05e601cc1269235054210ec3544073816e01f4038863306920bcc958817500e6435c91985a124c101f605b807d231d0a86319808d00e2065407f916f032e190c0ba82a11232070471342a19b8606dc6f3407d82ea030405a80bf016e01cc03886030bee18cc03e83490602190c6f88deb036e381c90b8dff11b22eac2bd863f092e0f1c4a5853a82eb02dc0ba83f107ba002405b817507e20f74038863306920bcc1a2834b256202441fa916f032a0a840cb80ff052e26ba1fac07102ea02dc1f883dd25e618cc1a482f3256243bc039805f1bfe46e46fa8dbf1c0619841e392f900be199c33587550e92193c33d91dd00ed0fc603880e501d24c0445443dd82ea093403ed0ef012202dc039807100be180c2fb863306924bcc18086431be237fc701823f078e01f432787550d2e0a6c945417582ea4ac431988d900e202dc6cd8348854318cc0468071032a03fc8b78197016e0d24179834506964ac4035805f0d5226bc066841d010e45ec062881f1b8505d605b86030bee05d415083358c860c0494142a181ca01cc6f54175816e01c430185f70c6605d41a482a10c860c02150c073053637c20bac175049b463c05b4175816e01cc038805f0c0617dc31983490602190c7008df1011205d445880c482eb199c33587550e92193c34d8eb0816f01cc038805f0c660fc405b8df91cfa1b2c0468643032a22a4017803101fe093474790ef07ea0fcc746841d086610ec1fb817504be36c474b808703820f74062424d80e602dc86b824d1c9e4ac4615424d80e602dc365824d03663852126c3f1016e39f403986cb1bf218cc0468071032a04246d588a9232a) (ReplayFast.packedGroup 6 0x18c42a884c3215a15145c2426982e6190c30185f7060a30ac3684073802e190c30185f7060a01cc86c81d5809a023431989f682ff013c86c417980c2018c6e5407382e61b4404680710c66350c6ac8d3b00c60a6404481b5085616846a3821d255a4b0412f82611a7e34ac01780df008601f489183db03922dec31d8d64802f005c958807307f502ce5158a7b06122922040c12d19a901ce00b92b100d601c431a808100e635347478e7d1cce168405980f900fe0134027804b24160a0c134926311b902ce0398e8f002e4ac473380810b42385473e835b0c6a178474885d506a630ba039c08106b6005c958806b00e201cc6ac8e1d24ba0cb2039c01701020d6c0bc807301660c540bf81d484b7053c08c41d581f247320a5c1e9042d02ce07c835b256201ac7328e1106a245c470881a90c7e35f2039c01701020d6c0bc92b101660c540bf807300d601fc06580cd029502ce31a85e11cca384473a83510baa13fc60c407380e602cc18a8e891c4e0d441ec417f8c6a18cc026804b241601449318419121624341ed890882f34ac403885b71a91020603880811a9a0f740408e8f002e4ac473385a100e2353407b8e1500d645c4203408180e205fc6ac83dd010205fc1f880711ab203dc00b92b11ce206ec6d891b91d6e05e421280c503aa096a1f8c06100ca377c3208ea884b703dc334866d0eae1cdc35286d7253e16f46cc41d5a56239c40388d5900d6079471f804f00fd05fe00b825b02fe0fc407b92b100d607520bfc01704b605fc1eec5df07b905fe00b92b12372020412d80f7037636c4035817f062a17242e6843d00fe161401083b68b9b18cc8fa80c50b421fea2e4c31501ee19a433687570e6e1a9436b85bd057609842d082508b7b06ec1a5928882ff4ac46d8806b1cea10ac0bf8e6f049a1614117417f81ee01941b280c50cce19ac3aa87490dfa1b941ee85d326424ac403583bf02fd0f7607b83590581096e95880710c660f746a3417fa25639aa040c017256246e40358071151202046a68e8f1cce385474b80f7085214046d885a110fa05fc74692c30de21d5c33480c501be45c46c04081802e4ac431980811c3a3af473883150c760d641a78ba68103005c95883590102389c73d8315069e0f62040c5010b7a384431d834f1839005e12d8df100c6380404480171bf217246fb82c70c660d6c6f581b506a203ac04083fb011e10ac06286670eaa1ad432285cd228a4bac13085b304ba07848a646459bee180c2ff85f70c6a178470185d513e22ce42c583050c83073490b4081802e096c6fb8deb01d637e41a881b506b637c40318e010112172430185f71c0e0204062866b0e921a6c17e92710fb64a2a2e6c0711a6e03e411a91db1bdd096e12d8e4f002e39f41468063010a38540d880eb250a031433387550d161ad42e6835304760ac42e985d51d22190486845cd9c2a06c40428e7d01d6393c031828d250a031433387550d6a0d6c74780711a9a3a5c280864501f2476c2e68e3303c60d4c8a682b10b66305a322ce971c2a39f431a85e11d22154c2a385d519d117360388d4d00ce08d403f804f1c650f5e21e858a84b7005c2e481bb010a180c2fb863306b6096c06783d71cb23a0c70e806306a203ac3228ebd039a0c145268b1b167a0c542e285b51ce247bc8e143d98c6616845d0425b802e0d6c2e481bb010a01c41eb8d591cb23a0c70e806306a203ac1ec86451d7a1734049825b0a6e190434887370cda497c062425b883a096a322ce1d0376021431984310c76031460e8ba70cce05ec3aa868b03ad0f667418e1d06a201c46ac806706b618d43198e71065a0c5404580f117422e9c1ec80d90b6a10dc2f08ba284b7018c0478633086e096c1308277238a451411a8e428c8314f40ee43d7802e13fc1eb463f833613fc489422980c608a22e6c08f0c6a18cc8c3825a8b6f01c43198d471a76168418a92d487b318cc5ce8ba71d7a148c28e8b9b25322e7a196ce711d0618d43198a40830319b4062414b8a6e2ebc29d40738aa639947088e7b1cea0d4428085471825005e3198073019e06bc00b8df91c0237c4044806305320fec95692c104b6097c2158def1ade098400f8043029601f406f8dea829701c469b83fd2192380a00bc073019e01c4319814b1a9a005c1ec8e66802f052c0398e8f00e2353400b83a10196034c30185f70b420604182832d23be45c46c081a90336240a203ce911d1e18d46c0841703520ff40cd892e865b16dc5ba4181819607340bf414b80e6033c03886030bee18cc0ce814b1ab20604182832d1ce20f66126825e865b39640318085035e18cc18a81e7164a2c842e285b50b822c8c114869f0bbe1c740bc87a08303052c03981cd2366387475e863b03020c5473892c11b1a06a40cd83590b9906063198b24816714042de4017810a01cc0d791fb23ea06740598e8f1c9e3a348d583650af606046ea8105065a16847338671255a38cc02180170c821d5c33486e3018a47ac06f86d4865b060430185f7060a393c746857b0bfe162c5c541819c9e3a342bd85f70bfe162c0a086b71c2a140420385a11cce19c4960819b03522512059c5f700e617fc2c580cf0c0618cc0a59231016648c42fb85ff0b16073475e863b17aa33ec18a817b1ce2256c96081a8829717dc30182fd06b213fc19640b3860a)))) (q (q (ReplayFast.packedGroup 6 0x18c8a6472180c63a8238fc0df242515f6036857c815f109c0574177851a05da38ec06523791c6e043929e8e2f108c3b24715853e2f5a389c28f25d51c3604491e88e0b022496146f980ca4952378c42923d51bbe04192a2828706cc0a1407f80da01fa0bac06d02e91bb60d98d848dcb10848d346dd81064b1236dc29324411b66038926e8daf01c4867407980be01e203ac05f00e901ee02f807a80ef017c03b422180c6088204dc0830135093e043824e830702140c14187810a061a1d4c06507510e9e03283a6812f020c04b43e381120f8a1d2c06507490eb603283ac875701941d5422580c60892111c0630445089e0318226828b01840a2414780c2051a0a4c06102910f8604483e087cb02241f2409981060262129c08704a5094604382508dab1d4439346ad8eb21ab2361c7490d8519de3a486768da31d548f046cb8eaa1cd2363c7550ddd1ace36e86b28d8b1c8438946b78e421c32358c7410dd91aa63a087288d4b1d74397469f8db61cea34dc6db0e3d1a5e36d87168d2b1b6c38246918e3a1ce2342c71d0d8d1a0e39b871a8cfb1cdc38a467b8e6e1b1233cc7370d2119c63ab86948bd71d1c2f542e581ca017c172466f80c638ea336c10500c2465a335c06d218919a607c90ca8163022c05840ad811602b2174c61305d108b6035822c87df02441f743f381220fca119c06b046508be035822e846301ac118425f811e097a12cc08f04b1095e047825684bb023c12e43238c660c8a247c611091d0ede03683b682bb01a40ae40ab811602aa054c08b015115de3078576892b184424a44918c221242246c6110919124e308849285cf184c17342eb8c260baa194c63306510c8631983208ccf023485a418f811a063a0c6c08d0319064e0468192877301b41dc43bb80da0eea1dac06d076901ce1ea80728cc3023c946465d80e2479a329c61321cd191e1b790e28c8b03e48ed463f80d642ba318c0711ac917be0388d608b9b01c46ae45c980e235622dec0711aa916de0388d5089ff01c46a444fb80e2351a25fc0711a85101e0388d3e87eb01c469d43f180e234ca1f5c0711a5d0f660388d2a877b01c469b433580e23532172d2ab00e90b1e3a086b0843b16bc14141d58376018c8cc419580da0ef20c8c23d2521031638e86d880e7005c30185f7066a005c0c8913b227a18cc1a4807322b6033c946801f011206bc0e581cf255a4b04130807f00e203146994073832201cc5ba8073058e005c31981910692072c0bc81cf035e01c42f785f724de257c2808e631cf60a4c8cc8b210cfa05ec39b89030d3a069c096914902ca2a7c318830b172101ce00b819100e60654025913d227601fa0cac3fb0322005c0d4819500e644ec2d0821d1c21065600b86330692073c28083d8832317bc30185f7060206440ea808f255a4b0494681a9003e057c0ca926302c618c417283f1058d0b9630185ef05ca0fac1ed88e112620c2c46243eb91ca232c185894883ab06442fb860306020fac0ea82c70352057c93183f189fe251a1f5c01722d203dc8b841d5802e17dc3018301039645a42ff86350352075490b858b07f616847258e111afa39bc0cd857b0ef6251429683db082e24b20eac3fb032217dc301830103aa06a41ec85010eea057c93141d583aa168470843578db61be20eac017032217dc3018301039645a40ea819101ee06a42d0821d9c9635f40cd88cb046e476c71741d581ee3a6c04485011cc639ec6cb80630526066c06f917a832318cc00b85f70c060c040e5834522d201c469b8d3b1a86075495692c122b634fc0d48d2b03220ad411b819b11aa16d446841d580e2350c0318d37002e34ec0d885f70c060c040e591690112351c14980730322022c07980d9083a07542969319016e12fc6aa41d580e2350c2ff85f724de07540ba8d550b160faa0eac0711aca34ec6ae855307e906460388d3b1a6e18d40d48d2b0322066c937877d0a5a357420b83fd125d06460388d3b058e06a4695819b128d03160388d371a7649bc69f8d2b020a010c0cd80df012e060c32d87550d0501ce03883f0802f01c430185f70c6a18cc00b81730c8601cc1ab82ff0da203146ac8e8f1d06019c1a68b1b03aa4ac4738824b0322497414241d5818a387406280731d0649cc72c83570c0617dc00b864305fe377c747834d167a18cc58d87d9037e018414781730da203ac0ea8e71043a09842e291d483ab4524125919e832318cc51a8a33065e28fa062c01700e6031400b81d500ce0644065807e832b18d486484168323005c0ea8067011a18cc8b78195021244940d640c58c0617dc32182ff06ae02340388d4d1a920a3c1a680c5131a468c11d8d42818b022432180711a9248dc6998d3b00c206fc1a881911a5e040406281c91aca10a48d740c580e2190c6998061011245bc0cb81d70d1e1a443a487370cf619b40a280c5092e1074214853b1ac906460388d471a9218d493c81091a560a1489182651492072427d8d64828704040a1407380e64ac403580170c8605cc30185f70c6a0d6417f81910da244dc1168287080e007c079807e880f01cc95880711ab20fc62d08d4687b3168473d432d80620e72134c08d039214b2039c01700e63a3c0388d4d1c2a190c30185f7060a02342f786330c0209a4960825f005e448c0c981c9035a3a5c1ac81651d2a) (q (ReplayFast.packedGroup 6 0x43941db4dcb8b0a1cfa6e3c1ef04ea09626e1c1b5069e45e26dfd11d04591bde1f185cb0d221bda6ddc501030d36d614982289b6307bc12c4dab835206b408491209b5301ac117802b01b1369e3a687250ad1367e31986389b3711dc1cc4d97870236362ad85689b1306a40d38053015936162d780a705090cb600e832c9b0307fc151826e9aff16b431c4d7d8116023c2d6820d050d35ee38784a28ff70244045802d00361fec20a4d73910a351c28587809137226c7a583f91e89226e1fe83ff1fc5222644d88750a3e222244dc51b0a46226a6b7c4f721fd13ae27586209ac3169c6b04d6b8a2e142c41f4d558116023c15a8d549acb139461b4d618122022c22d84169abb156c2b546858496023c3428d5d0336067c7ca4d5d8d0a022c0478f2f03323d5a6acc03900e935562d482848d0b022c047808d1ea23fe40d08f908caf1a1432b4d5185d635360bf835c8fc71f8c6a3850b0ed9352601c807725421b726a3c08b011a06a26a1c08b011a06922f2c1ef045d178e2d286388943178c2f284a083ef055c23a848d0986131421e853483eb07d40fb860a9a7f182c0fb83269a7715ec1d54d37811210a43684d338a8614aa697cd2f0a86152c8174d2fa136151c8164d2b81e609cc0564d21838e0c7c0c64409881218e23adc75b0e9533ee2ad856c99ef0ff41fc8f3499bf19343a94a5194a20e92619c3c707552f662d083e297ab04040828f26978304548904bb780ba00d2453c563114b189c30540b18aee16ac2d680b09147033444fc1ab045d22462ea82b090f30714087815c90d712ac21e83ba873f10e41cf4857836645f40a4484386760b441904833814e06b23e5c35d1206155a3d9c04d21a91de62ac856a8e8715643a1473389ee154238cc12d05cd1bee09a82e68d4b17f4173426d84da21e4352850511211a963bc88a710f213c466f439f86de0eda136c39f04da1eca281c5570aa20d74201c90306b10e7e2018779114e18341cf889f0b5a18e45e08601091a215a1cfc8330ef2229c306808901061ccc31c85af0b52210c45288a306fe0e7a136c83308061bec44f873310d6020c043848d0c12140c38c82c70d4a1f2c1364733880620cc3008733091a0e0442b486b90d6215a201c4031782215c1c6889f06f61cce451855b173a15a436a87328d4b020c043826d03f643b2201cbb710850e7e2238b9d0d4a100a1cac39500420e7a5e1c40b073d03d607a80ac9757015c2058369072d2e86303857690d7144c4218bab174216ac4518733113e156c36a83810ad1188631090fe8ef31de45ea88571786132c24784751066135c4354bd597aa2f0e5e1874d18652f0e37d889f0e622f625d5c8790a0e2eaa455c2cb064d140e4558085011211b423a887910d6148c28146fb8ef22edc4218bc30df62ec25e1cbc310f20e3466f46fb9156169437d88a4978718042498bc299bf141c42b4cdb85960ba266ac157199b18a42644ccb85922f5a664c62905fd32062ff8638986f11d42474c33915630be30a862c98570b2417447798ef221e260ac38d0aed2f665ce88a28ef3142c283877897af18a40ab82fe97ab137441947798ef2215a5e9c6130c711bee2da88a28d4b1a9437d4bd18c52055c27484c28ef304bc3bc41398272124a5e5c5610abe00d25e1c8571783141c43c4bbd825e123a367c2c70d9d2ede2848878976b0ad41ae4bb18c1e18e25d5d11910ad2e9e165832097470ad42f04ba18b56228c44f8b9d8112021c5ce4b9f82760baa5cec55b0b451f2e10187ca97370c7c9404b9380c61ba48ff9151240a00341114b8f811210ac3684b8da1ee036404581a8812f075c34680969717015c0554339862a0ce25abc3e72476397a5a9d22f0dc519261d3864900f12d46148829d1ed92cd6030849f0de243a40a24b258082018406f8b1f02862c8e8d4865a963f068404b4b1d8c26183c10c4b1b81c20ffc022809a951303841ff804500f929c601f83c3074e29463248076949b16bc20c4a45812e1a340ec4a4381ee290602890d4947f06fc8aa4a3382ba12bc0b84a23842a085c16682e69417038c0228401013527de2f6863886e70dcc1b8860a93e307548b18220935f0db41cb49ab886a0eda4afc4750919256e1a782e492b3078c6d2915d0441252e16490ec808f040c023494781f646924a2c5db0c7121fe034887e9243006c86a49198526079c043919a921b177c23345dd8bba18e2485c345068e0b441934909867a0362481c1cf0a5923c62a5844c91bb0d841d248d98b4e18e246ac10702b922c60ec80990d1b48bc3464047808e0b7c08f48a986da0e6a440c36707690bde17b82ef0c1521f621e887c8cef025c08f86770cbd21fe0e580d890fb12ec1dd4877887a0ed23a8c7510cdd0c5e1628316903f100404c47fb873616ac20b47f98a9607622ecc5d90c711f6e1b384ab07691f6601983988efb0f4443d477b8c1a18e2339d1a90ce51d9624f81448ebb1b448a9475987ee113a3abd24b00f11d561b083a68ea31a7433d830e8d8b1bf422645eb8d8a17aa3a4c0f121a91d1e08281b10cbe30b48aa434186260d2c1a04741a49621ea39dd24b00e91ce607a840f01591cde1b3839a86db0db41b5860a8e6b01d48af866c84ff09fc31c472fa2a2195c03a43038476088217dc2fb0bfa0c0a394d1fd074d01f6041807c8e4f) (ReplayFast.packedGroup 6 0x1c603890e084db02140448e0121de37fc0438df5256237c42ff85f704d920663198193006245b406b8e5f038e005a3e8c633004a097c01180d3224646e4034806707e20ef4082806d0b7a009c06a8e5f0b92109c3e8806b097e0a3440c86310a76125c0dc9237248539ae0e488da9c1b15fc706474980961d22733c1c90ccd39962bd8de684db15ec2c5826c8fb710f43ed4e6385a20bf272ec02f003a086272cc64904491cbe39782269cab457c03b4e538c120c02727c04f2551235646a81709bcf19246f34e4b83c608dc1104e49839e14da6dac1e71b6931ae02c813e9257141c28a8513125531a6634930918d531a62dd85b518d1390e07b82c09c7f12d488f4e3b84e215d40f582169c67038c212807c9c630d9c33543e186c60fe41f048e9864e0d2246dc1172241235e0728074917f10ec29b48bd917a22fc46b820111b522fe0fe81ff11d122f645e88cf040622fa717c2bb0fd20b024adc1b512b538ae048806905f20bc488e860b06ee00d2713c1e9046538362fc85f10bfe181488e822e9c0f19c434c4e0580ae02a2701c021076929c62bd822490a3010442849598a9a14ca458c1a1012f037c04b4859a1d20eb2260c06900da130406a80d30a6d1d960e0876490ab068406f809890a3068445848478c0a124a413cee71dd60efc77448198a320354069806d00d2019c01380230c0217dc1f88e5f2246132424f86d910c1203e325845090173aac402c3cd1d31200e0f387268fdf0a4c90c47eb847225620fbc62903ed1fa62d486388fa3019c3e884fe8fbb06cc0ee47d181aa01ac03380271cbe01ce03985c88f9340a41e3902a8f8b1b9c8ff8581240a002c0a247bf8c0a17e426247b98b3e16742ae85768f6303242ed859f0b5a0afa38fc0850e3d1e7600783ac8e170a6442b46a98b5e029c20d45eb837249b2250c4a11db23b2c0cd8ed689431284767819f1dc912860d081991d990f4e101856e80f71aa41e984a100f601b40138019004a13d42778e070bd6202c3eb8803100a112c38888190b2616441cd880f04321ee44098381074641222f5c3d309de13d4354807b00da01ac033802700320c1c2f587e50fbe1f8422587ef0b22164c3f587e907360e8c1c08a711e2117ae1e984ef09ea1aa431784cb00f601ac034871106021f0c3de87bf0586112c23787d10b2616443e287c90ab217aa354ce2707a5192600a80050c9112861e984f5094115a61fb839c8943383425085930b1e20c408d83d300f613bc3548569109a112c42c456987a6132c03d8e03089615a2354c3d300f613bc1e68826894320c408d84a10d521c2c2c8850d10b11c2e418811b09421aa4385850d10a11c2e418811b09421aa43ee883107a613bc08d807b09421aa40138019073601b403380250a1a2154423885907462ed43c982170f6207fc82483cd1de51c1e23791108d530f4c265882b109a222c44984ef070216442b4c865111e11bc88890fb090d128603d83d31062046c2658e051056213444584ef0702219423784870e161c1c354870f0ad212841e3879c9c0b112c3ee4e038a1a224a538c23f20a520c6034806702cd1e7606a80d300da01ac0338027003214e478e8f071e2e0e6c2c785751dee08dc2bd879c904f01ec06a80d300da019c1df85391e391f7628688248caf35fc10c43d38cae01ec036806707a63c8c85183c722161f7232bc06d00d2195c3cb83d309821e5426987908e23188c70a465780f601b4035806907a6130432b883120b21c447e4465780d201b42608067047e3c7432b83c5104d22761b08a708f731ee4100880e906301b40358067078a0f4477f478980da01a423a84c48caf01b403480671e463b8c24e8f1c80f701ec036806900ce0f4c26086571e463b8c78e849d22161f8232bc07b0cae43fa388c49d104d195e03d83d30c461e2406a80c900d608fc123905b25a641421e9c0d501a6188429c43118452458c0a2407b89de01ec06a80d300da01ac033853906220f4c82d8f0720b2177c82882470e210f4e03d80d301aa14e418885930af2132c32b85df09ea0f4a32bc06d00ce3c84850823f0e210c4606a80c900da01ac234905b0af6428203dc62f0c56035406980c900da01ac0348067004e006427a84ef0a7220c42348f2120b64284701823f05f60c0470282d107360d1484c834b007e0f0c188865700f520c60138019004a16442c9879d0fd620c442a889d073638541c082190f9208048254e2789ea38325d0cba121d938762d58bd29c2b01ac03482c90601384628687de8e231e541d187908d6301ac3588247048a40f2358c06b00ce3bec1208eec87a7009c00c839b00ce38441e98855113a1e741c0823b047e3c221e9c57b1c2a1e543c9879908de0e0488883d30d621c4270ac06d00ce08ec11f8f0a9c2301b40338791106208ec11f857b1e153836412850d1055382e28688468bd718742f591109c0f1e5c28687929c0b163c3ce4e0380ce009c00c87dd0fc21f7c7018e0507461fac2c787890fd20e6c11f83811e25381603680671e3208fc3c44e038fba01b40358067004e006482b8f0307460f0c3f590550b1e0e6a6fecb1d050d37e600f822c830b195437383c7030937be1a6823b056137ae14687269bcf1c741114ddf86c20f041d24ddd83c608923abc7570e0137560108027005a00cc85984909b9f))) (q (ReplayFast.packedGroup 6 0x80c100896886ef027c1bb912321890dde1bb9197191f323c28485051935323e675850f191d179e2f382e0a34f435c19045658c4e1594305519b8a46147466c50cba19633ac2858952a1971414288894895a72b4c2848af486ef465c1f3809f2196027c1bb919707e60dd41b491ad1d29466630285fb2335463e186897aa2d32bfc2828b089923096419348e79922239c2858af49923141428888e486ef027c8d5919507ce10cc2a9919507e60da41ba91ad06ed24b68d385050a1e32421bbd19507ce10cc8c783f3006609641bb803101ae43bc0c790c7064e17f48b4892c92ab0c2c4cd492d92aa466449651ad825e124a8d5d19707ce027c865919706122fca8d3cc9d0a1233b25f9d1a517e6142460951a58a0a143c5f851a397c6468626f856b233f430431649678406259a48ac9130a0a24528cdc22b0b154666285851116dd465e04f91958c22253e2d38d9e925b24b428785c1129d24b62e0892c8a0713cc28151478a221dfa867c1330069432e21990c589e6153a4aad0c5193a145c4aa50c58a1e14444994e959d2a2b4c28b88e69d2b143c28888e097473a54570409fa28e027c5d18caf21c2141465c4c778b4a43125d1d147013e0fcc1bb837518ee027c8a38ba315c20fcc0198259219d2e8e8a3809f07e60ddc1ba83e708662b842d48ba317fe0c2463bccc322b62d7a04fcc770b4e432c04f4c77813e0fcc1ba837722b616448a3919516b214242e08c76a32b32d48c9c50918fd456e306863305a2188c305433d8b4a0f9c1f984331746431204fd15b2326169c04f90e1228e367c2f690e304ff2d642828b5a813f169c19e809f04fd0cf62d3833ca327456c8a383e707e610cc019918f04b2210c5a5850916b1463e2d48ba2926f463c282850b126d463e6558511126945ee5fc850517f52fbe2848beea2b7456c8bd51878a1231f28bdd14722f6461c601914723170c2c4db5187861245f66598505197945ee8a38ae5228e3b6676c8aaaa2f3141c67f4a3d840628f28b9c5a70ef545c62d48d9e88bf169422f516f840608044b149418a2a25028a7c5070a26321a8a3d1470b4e45bc8a783e6a2df451c2d38c84a2d308b42c5515f8a0e143467349418a0e14344a05147a196451c8adc553224710cc89151538a0e454a8a3d1472276141c2868d9f0bda438c5b751538a262b428a3c51522760ad47fc83e70a0e143419e8940a27744ec8a3914d8a1a141c675514998360c1c50451478a1a141c1848c12a27b144c647513b8a0e143457a5137861a25f2642c5070a261434642512f8a0e1434676512d8a0e341a895c309184d4496186898aa247116c1f3511f861226fa498c513126124be289892e92df08044b7511985a2210c19d86231b620bf2821c5db208544461848904a1fb144456e4abf89be2afa87dc627060143de2868952a1cf143447350e390860cec86b50e188b6154a86cd0f906b9416682c8abca1af36c473150d38a2e2b3a868c513121d433e1848bff10862d7a525c3091495431601980212189432e3068d9ea18f0b4419d8322a18b0ddc1b482130aed42d649e851718f942be5f78517122142665b08ecf9d9e2a5282dc30b13793e561848f94a0b3170455a50518c3230424e1c3091385277e18389de936b0c2c4da504b861a25da7fcc4330bc13f2631982d1114d3e561838a1488af0c1c469427f8c660ad4141828508ae09fc72f85f500620c9c19081c7031d3e4621984689edb187c2c54f218c22367a4d0c30b13413c763168c2f0c322db278bc30b133d3bce72f843308353bae06b8346943b28746184139871e04e2748c7b71d221f5a774cc35060e2882773c4dd15993b66186897893770c2c4dd4ed786120c2c4e44ecf86122caa766c30918393b1e1848b32976305cc0d4433d856a0cf422b80271cbd117e3198bb0867b029c04882b51746115c202845f067a062406c4ec586122fe275ec1c5021e063a75dc50515f93ade265910a9d6703ec1604eb1860e2692756c0e300f934362da85c11a19311e26a84df188d3aa62a3880e9d4b11f43054ea182a2132274dd0b7250d3a5e077875c943b0c1c1848a1c9d2b0c245ff409f81220ad422b8e5f004e0da474a809f067b18cc31c841b0bea117c4848322813f0ad422b86330122027c06c8639067a17d41914e95863e0d6a22bc4570bc1235646a816e9d230c243f84e8f985e18b430c8af29d1b39c45754e8b8282128a744c4cb21fd3a1e1848c0a9d070e4473dc20f0aed261e1868986984334541848c2090af018442b492789b2136c49349c38616270a73cd0d502cd39d60f7825e98ab136426d84cd18a91d3e3a7862c9c4b39d42a1854b1c4939d671185471d8d39c626c84db15951bde21586f6948b037c5224a33839a28ca428c0df10a137f631b8dfc830b03a40c24def851e37ba448c0ef112134ce2118d3283ef13a40fb4e6f81d6464a59ac1c116690ce614a833893e30a644f84191851a0642057c0e9015d05de07381769b7706f46dd4d3b885e34ea40fc0e3103d2c7e07d92dc8e37010458f4717852a1c6a389c0ed0e2d1c3607587128e0b10ac38646f9884e1c12378c2970df11bbe03286f0807300e43774e3b80ba38ea1f0c41f07c138060e488be9bff07240c74855808221526fac1cb21a537c607b82be828701840a1407f81ee01fa36ec0dd0db9) (q (ReplayFast.packedGroup 6 0x2bfe57c8aff0b6a2bec8ca91b88ec302cc674871923ce48243b088431b62398c3138d17194a29d630a8c490b8229d2624c20312dd1d865ba8a390c2a156c10191a1189102ce059910319d21c6465f920881671c6416e876101652bde26a84df18a11d863b0820315ee33a430a8309182e156c8d14cbf8a1a3b12652c4d509b6329257bc7611d9a33a23b0cced19d21c648e982dd0c6633e467f86110f82472457c8ae923721d8409c85c115ee229c2b2818a8ec318542fd874f0ec232fc9434d1b9af61d2a67fc719241128a62868a2899f31c6457f4ced99d21c645c14ce98a0a24b416e8ce9092e46ca674cce919da0b7438c8afd14f633fc66882030a3e186c53c8cff0c7a17041958c8319f133b616e8d0699d30b745bc4ce38c322d92182cdb10609335e1848afe997f0cac86b4cab86122b9a641c62721ad2fce3149116925b24b45f94c278b4e106a5f9c2dd22f92d6e8248b5a97072cbc1848a98950703bc2ea8291245929be2d3841894bb0c24514496f8c5a43046ae492d85ba45322b6c20312dd0b762a7856d05ba24b48e68cb6925b0b742b6854f0ebf141c67144f1860e283216ec56d05ba457c8e68cb885bb44242b682dd22322dbc28391cd16b511c68978cbe85bb15b488382dd08e23f1c195892d15a62a3c3af850914ba320c10184f08ebf0b742b6910715a632ac5f944718ada2d3c16ec56d220e156c319917319da2e0c7e3832b184e33a45418d1b19ae29bc30d84710a4618f43af87250e8a0b746ae4cd7840616d466b84f18c36148c31e875f0e4a13c467d4d1b8b6a2c12541c63322e62a0c5848d1b1a0b080c0978d04984f309c2da8c2289e30dec2784b838c6645cc5c185b5170d33f61688cfc99db15b4319917319d2141c65f85b5197533a667485b519d93436539850714cd2fee609850717f5341635786d51ab933f65ad8ccf8a0e2dba65ac0a30359329e30492128b6734342d98d1a8adb47342b6850d223209fa4b3c20112cd30662868ae694f348a46ae496f92de28c22b6c50514f215b48d2850f15a20c1c4ed42e983f60ba253cc2cb0ada46f4547456d8c6645cc2b68a790a0a125c7648ca694f3141453c856d220614342da8cae94f315b488191e68adb18cc8b9854f0ada29e42828cf094f315b42a792170a0a153c2da8cee8adb18cc8b98cb518323414282910714f22bec67e8ccf0406156c5bb8fc706564a1c653875f09e21c941bd856c9a0b341428285b514ed3416282854f0b6a441c319917315f2345c101812f09e20dec9034c199832141490c4cb58c6645cc8d592111a0a441c286850522d232d46808203025e13c42ad837b23fa15b290cc5b5182d34162828d04a42f141467952158a1a09fa532c5050a1a2992909c12f09ea123a908c50514f946ae2828c1c9833141460c4d3f8a3a46aa648c6331a7e3242906c6b30e59329e2868ca6a41714349054c498a1a14146244a2b8a0a28aa904c50d2411482e2828caca413141456d520799de29dc67e856f23fb1b5435751f9887614ca3bcc2030ef147de26184c5087a14da8fac30d132147ce15382a5136d47c666f85d6a3df0b2c38c51ed88760f9a8f5c47b0c1547a621983e6826f04dc10882e895eb2b742838af4a3cf14142868cb4a3cb0d1c1914d11860e278a64eccbf0a26327264cc513193116ce2d98d10a3c70a9c15289bc99570c1c4ff4c9b993614342878c7c993732f42898c9a990b10ec1f74a8f990a2a3a639c01f00660e5a547ca8f0a1e14146384a8f98e6142465548a58c1e1574452497192e20c3454751e1970a13645a451df8616264a8eed1dd17f539c628289e4957f2afc5658b0709b22b9255fd1df1ce22afa8efcac509ba2b728eec4df17bd47565ad84dd1689473e28685071825462e59d8cb186120c2c4c64325819e0c9262ac3092315311e033806902dd133e2678c55188e473a653c5051961133e65391d5099d47660d3887902d5329e6538cbd09ae312a8eac4d109ba314a8e9c08d00563242267cc63099e33628e7cca909a6313a8e6c12f19cb13d4672848ea397135456051c995fa135457451c58c322a5a8dfc2cb237b04ec17351bba3762bfc28d8af2a377147c28e8ae8a24b03cc15f4abda24a2af28dcc50f0a0a2b428dbc50f17e9062e8db8035031632428dbc2d705b200d28d3c50f0a0a2d3259dc9a3060e2cea779cef308312d9e30c8b668bc7183c2f1454f8a9e469a8dac06123b146ce8818cd09d93440c667454f9d92117c50f85050a9e16d42878c8ca35f04bc0d651ab8a3e301a764cec9234f287c4964ec988be469c8d58ec89cc70cec73151aba34e117c50f85b50a1232628d3cce7143e3222273c47509ce12328cbcb8506122cc2192c1cf06492d3e5b78509169d435e16891a689e313d427846af854e1abc93b826ea0930cec421862921ad25464a8850d0a2224ea4a8ccb90a2a254250fc60f143d3f1e1688623234d345e2868505195d344e824849f1f8d342e3158d131a2e30845c0833b108636c473186270b76342a891c33b06b133962fd911a992b0da41f94c898a12325a50fc5ab1b3d23ae50f8af88a9f143c2828c8a89e304bc24a437791d6145c56a409f813e0ddc64484f12246153a644c09f06ee46542c8892d191232542848ce49913143c28285c11911321e2878505190d32562e08c94a18b) (ReplayFast.packedGroup 6 0x1046273809f0ec210445248c37092a0dec569874d0e4a36342b783d3040225aa569cc2f0c5a0c248284a49825e027a357c1890d5d10463b084e70822027c5248acf956e2a0618689849493156c0978c37092a3a3c1bd8da68b4709242d144e7813e440c2738761149129f656a8a6b8a122be2524c0b30aa2155c53a86d588b214ea357c2d70aad139e273809f0b623c822caca87162634946188203025e1254357837b0daa0f4a273c09f14920b448e984e70ec202cc097848f092a069c0d688ad08ee0e3c20781890316155471f91990b29297649685509493027c3b08a47a2062a02273c761146e1d8488580b30c661dec2d88761013e291c273840d0aad291e059809f0c661dec3b085b10c220b742a881891259287627980b28b470f542d1434781960d1a459cb170b6a2c62456c8b9116616d44564325943a2c4a16ec0b30c66479419282dc9473080c100896c946f17f487f4761816613cc04f4411a37e027e2089123013e2d7c2838b74813f104404f91230ec2210e51b850714711d86421850716f618543b0899690872d8c30a87611325185e2da8b7a8823185c20882d1059629ec04f4617813e104416582d11d9d104604f86170822210c5358a469087141c4214a478a0e305a208cbff0822296a30bca470a0e292404f8a470e32335c18486169493291c524809f148e1c642838aaf14fa3072523c09f0e32291c52e809f0612027c57386150ec225e2523c719180a2aac5238a7d8c2a312253dc507170529e62838afa94db16d46554a6b8a0e0c2457c4a5b86122b82525c30915c5210e8898b748823444c5af4383980216d460242dd882206a216cc38305b9027e04f82d905a22822208c6390822154a256cafd0a0e2b92238c51315c10c162838af885b302cc2fe8d6e813f0b6404f888508e1027e16c888514e6027c059830514b6116c53643058166331c52580b30aa6155c25684af16c2210c19d8304941329e45b0409f94d645e453580b30c6629f42d38bd3013e141c0498c1b14f62bf41018c5f070233ec39686b31b02282253eca6b14db141c5368d0694f3141c5bc4a6b8166331c6618a5b1497116c5254a5b8166155c27680b29493141c524488589d602ca16cc88508e20b6488c863d8c7a141c52d463d96b2144c5a642d985b218f4283850918f118f66458513195d0b6688382d90c7a141c5fb8ad9060e278231eca6b0a0e148c30d8a5b1f8e0cac284863d14ae2b3c1018a7894b714245a542d98c661dec2d88a7d042a0e5416c851322a6296c5f889db12ce0a8c8214a7d97f2344456d4a6b8a0e464a442c88514d529d60c4832494d729ac539d179198529ae05986331476169c5e9809f0c66169c5e9845b14ea141c0498a6b14e62b9253ac09314f62bf4539c2030bc20a7c6ae920d04dd28ee51d8a4b0a0e29b62da8d02949716d46624a3ba25a331a04fc5a708b6105c04f843b16ad221605988851457062439984f7125b14ec22a8556910b02cc319877b0352104422e454f819a14ea238c4710a0e461a238d13d1965117627b855685bb0e0462142d987060e0461f42d788ba115406c40b38166153c16b82d90a9e02cc16e82d71a1211c45808309183e448c5be4471a37a02cc16b854f0ebe32da16cc2d116f90b5e059854f05ae141467742d781660b5c2a78505190e465467885b519e50b5e059854f241504e67638a9c816702cc1688471170202cc30488850272132c5de413985ae04e423880b305a228ec1018aff170d0b5e442847101660b2c5698b0882730b7423880b30c12221444a889705b20b5c09c8c8e910b11c467e80b288e302cc23882d10a0a2dd2238c471220602cc168921488e311c405982d1110a24b42828a6d14fa1354652492d8a0a338c53a488581660b2c51580b305960b4423882dd0a0a47148e4876112f916ce2828b8288e30b74059892d0c120b6416b8505191e22144418139827200d41c391ac81672bb405985b308e2339c16e8d151a16465464445b388e2440c2388a4b14e62bb40598b03108636c473186270bf60cec2d9812f092606b41aa80571a5516ce8ca85b2960728ec1018b6712de132c540c12f23b1292e57680b305ba3084238910314e62bb40598a4b14e62bb454082030612302457fc61512dd2a065398aed016644aa539c47122060b740598ceb15da33645408b851a3a466c30d820314f218f42e0832b1906343a238c0b308e22c0c8918b8088e311c4581892d15da02cc5398b5b0a0e41245b74a7386162bfa238c92d15da02cc2388615160a141c6248a72960b18546248a66960724b457680b306122fea57fc9e509a227ca576c0b315fe2bb48de8b0295db2bfc0598cbf15da2b4e2da8b05232a2b4a65fd1bd15ff1c640598af495ef2bac26b8ac495db11c405991bd16112b0e1c3849288e302cc2384a7780ba0e643b1c033042d128e3b184a281671414059476183fe25ba2acd10315d902ce2ac9103016615643b0904916e91d860598559209233a48f386150e321d8451c8a758ab6080c8d08b428ec32b6c26d8af90c2f30bc3a687251b2e2b0a2acc0b319d21c643b08aff15ee156426584d5025e123c5b285fb21c5156665288431b62398c3138a7514ee33d410185590c2e43042b54ca596ea18546248a3895ef33a457b871919d21d8457f8a7d1a02334c101861912dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e45298bb506ba084c07a803303d2154c86f807294a7012430785a50c720154529833d002e2bfe5028bb50159294e024860f0b4a18e402a8749014e084c01981e914a617bc26783590c062fcc0b781cb22d5294e30184f917e60d641ae916b00e6035c72f46758b42093a2a7c033005e44848b280d707d7397c00b428386ea0fba13bc13b0926097630482e68093117c0244137825e049e27984948093012409780490506124c23c81a70e92068c89081c502cd047e8ea84df15fd012622f82830b1a1d242d285d30c1e09dc093854f05b618e42ff86030aee04dc10580f504ba13ec09685cd0b6e0fac02485ef0796120c5d48c4d0496294a024c5b707d601242e6853d032e154c05b81a710d6190c2de83f108420efc0808453023e19d437f454f85061694307854f190215da2a7c5a50506049c13b8055042603d401985530aae13b420680ad21be104a206c0cb0a9d03d622d80f4824f0a0c3a4808b0b4a2cfc20684cb09b22e8402a812700d204b40b6440d967e0a0c04585a50c1e10345d08055024e1f4431c440d831609dc141858d0b4a2d1c2bb86070ac20974206822f17e52d1e0c58a73167e09dc2c6808b00aa084c95e8a5b03d22fcc206c5b1070613e42988b631a7e10348378a4f168e0c925b1c3830b622c645afc50d14111c1e387870696b710f41db4b4784962e925a2d121034d2cfe019827700421694141855f0aee084c38c860317a505de791906f211205dc82e4b3b8bde2f4a582c0f30bc12c0e18689a48de33c3483c83c320fd09de141858d0e9216943078261014e2c0c31c85ff0aee0fcc13b827b0b92005c27d85e109fe002414589ab0b4212fc2de81e70de2487c1274b03814e0a0c2c685a50c1e157c2bb820d04f62c0c59d86390c0217dc0c58b0506f2005c2f0800908b20c040ab83ba9677029c5474b038b4a183c581440d881a270c18585c113812c66184830d130a17044c14b059ff20f9a581c6030c712bfe59f8b4509b62d22141c45f0b1a0a0a093d0c3151a049a57dc62714b6182a576caed1805287618389d48def168437b415189f205440908a1d02312be64d98aef861225d2576c50d18492ba64fd8307181d2b4e2868abc8d5f1abc5568ac7861626e255ecc551db129d6089860a824f049c173428385064abc53a4ab18c523a924b0c9610612258a546c2cd059e00d253ac2830b4a1ce42f04a5b85a6296a539c06b05b91ce602b873894db07340b74a5d829e05a2141c5750505296e16a8034949310dc2324a3b834605c2141c0a7192a0a0a357c309231d0e5e28f8cd0850716943078283025e18e400b929d034d0a0e2d286af0506015c05387490c1e0e5c019822f00e618e2357ca3b025e1d2435781a702ce28740a991209477015c05383970066097a206d059156d0e0e2068382944b14342878c7e943b043c0b34887802e18e241dc899110e146c43845b18b623b5c51283071871136641d8abf06122afc41d8789081a0c1c26c89d494131e246014971814e105a4b5c15705f524b609682ea9167182417e48ad99aa13e2442d1e116c120ee41d8beb18061364612483ba3ba137426d8be490730d341a7901e8f1327b41838ae48d5f0bac0c5410b8216043430545b1957a2c622cac98b1d6227222acc30b138910367ca905b18490e0e583897f061a2ac216ec06901a60d1417d418b83122cec5514189996225c204fc1892246027c265840d03160b745a384dd16bd0b7605984cb0aa229d42ab840d1a8e0b7426e87df05ad0b7605984cb0aa229d42ab8d4708b60b5c41d85b51071062e04f84cb031610344428a08831702cc265855114ea24b20c4c09f099602cc523809f09960b741c1818b031216542d885590612302c26b8be68b2b027c26582dd03120e0c16891bd221616520c4c09f09960b741c1818b031216c43574189813e132c16e818922162a342da8a8a8317184416891d3031602ca357c6af0f120c2457784d715911e2618485b514391abe35785b517d2135c60646af97da135c608418b88ea18a464887890d5d0626059809f09960e0c16e82d123a622cc52488ad1a4e04bc2478495035a069c23b838f081e06240c585551c7e17048cc8d22916728ec4b5838305ba292468288b29477027c26582dd1476442c61a4a3b813e0b742da8a3a94933adc04f4a3b8996442c61c496b87060b742d8c2d123790e0e04f82dd070616c44b59113147613741848ac6947713745f3496b97fe444c52d45b185ba292431483830b6245e4744809e8b6318a404f84cb21fe330a1c1c2dd013e28ec1c1911312d616c42da83091dcd16c628385b08707444c1c14a49813e0b748898a5d149229cc5d184d11d0e0c1252ec09f05ba444c51d83831497141c2688ae90612301a1c1c38314da292a51dca3b1493027c265910b05bb027c26580b305ba291e22d85569457105c5ab83e921bd0b7604f8a2b05b9156656384d70ab128ae2658a46943b2b3426b910315e50b768f782dd013e3b3c26e8507168525ae26e850718b91d865ef84d717ed16c65fc84dd17c50b7616e8b91173216d45ca42dd816613ac04f84cb146e02cc3068a2b05b9139e8798ba688233f8c76f83c71fbd027e319809f0c22104431c84e70b621d8405986330aae17741ae44e7943a103631980b30c2218e42ab8551081a29d4246847514b9) (ReplayFast.packedGroup 6 0x1ca262ecf8f03363e4a624cf351e5a3cdc21781e30e530d841e08728987328644c4820312d930c60fe81ff1615100e03485570aa2100c2ab80f9124121562d088348d1b037c0d088550d1a077a60dc03d1835309601e8076984308f437642aba4ae0aaa60ec1b51f71306e1218074982f20641de4c158196035c2334c1182260572606c2f306a9302e04380851ea13016212842f1ef9300e14891431121300607b835c8fdb06cc3f6915497ff021c145826322891fe607687f897f707bc1164bf788720dbc0ca4bef842a052c5f6c2c900b20b9a5f3cb93074e1c9e00780150e4d23c61e288f097cb2ca41848a9297c7055c0b74b23883e113a10dc05d04352926546803502460b9a453c613114d22e68cf856e913342cc2464895826a24da449c33f06a916562ca8aa5060e2cf2343c0ef0d0d223e2c28534911710b46ef44fd81f2019c0e784fc90e3109c1b283a490db043c6ff486190aa2c8c0a1483b81f2153452447c38a1a009a3cbc0e700f10b76035806905b91e0e418886d0f861e0c62342dd91160b723c1c0270f2e218409785110f051e5e41d8e11025e1e5a41dc51f099620ea436c7c3188e21c4265806b00d21f8417d832b0fca1d6a3e1c7c310da009c62384f51c15213628f807a8f87009c41887c300f6143442d812f228d1f0e62380270a3e1f0c27a884c91170b44180483b90762196035806905f52186013884d8a1a217a41dc32b0eb520ae07281d7249a01da3f2c0271076147c28e88608f8722e428f886c8f2f14443b54777804e14343de46078a321d6a2fcc06b00d2181c2fc83008e23059c09a84f8804f1e5c3f28777112a01ec28c888f00da01ac03480270032009438885932216188c3e1821911160c04100882b0c12333427a8865109a0e6c1c08d128eef0c2c3e187e50592444c37d8776911f224c5f1889506161f0c3f28e151132189c4474be380da01ac0348be31eda187c30383010fc91dde42685150eed2f8e44c888f8b76223a5f0c6270b152f7e92580769757443c10c48918522224219cc1bb067125060538a4c926f250449b4ba98b5e3a0a5d3c5ab18291c6e06f871a8a9f18cc2a74ba58c4635ba385c0630e151f1603087c48e5315ec3948a7094a30f3401f80768ddb1a7432a8075000a088a0c2c185078e16043768013000629422f5c0850bd52e8e15980d8974316b46cf4b6389e6123a59fc4f30aa11d6e3ad8c2e95ff022c04884188987056c2628b5b09852ac652d8ab08b6716cc26c4885829e0c02078c0f1015920e641c907506a6409a329cba117e2144c5fc45dd8a0e144c41f44d9a32e2a6a22fc6070bf20bfa0cec1530689047e02081b5012d020608f8884809316940248aff01021364106858d050e0a242f282b708be2cfc1c890d50ca608342d28289167e0fdc2c682610c1e203c2ee802f16c6177c1cf80d7083a10ec5e99121068a18c4203819d23f60f642e683bd037a010c75644d989b201248d74a1f88f2448226cc58d00921694307845f143e2e9c57f845f143e062c26c80490102169430791890bbe18e485f89710d520e7c5d28a43115a17ba50fca1f08bf01242d2860f08be2e8a2eec417140a17725d3c45b0c72281420d4ba59c0206a21cbd19b072e33aa59fc5a50c1e367c59f4ba38c7206b40d48b470242294c06b83e7002d2d7e23d8378967f169414385770ac2097a58cc62923d5096e090825a901f097c143408181022c6409d82eb05ce18244074b19810201242d28b19071a106463b85a5071a3bca58cc081009216943078b190c1e16940248aff01022cfc1c191b70a1e277a59fc97707062c666cf812f09e615440d28e6b091d25de58c830d0612143c4bb4b198a1e26d2040c58d01022c62577cb3f061a2bba59fcaa7061626ca58ccaff00922d7c58c85a508b6105c20d8389167e397a58ccaff16322aa65048ba315512c662d88abd1632144c4da4ba38a26277e4ef8ad69553144c5fa49b5936a2aa25afcaff07062e8c5af4afda2922bf2557c21303d22fca4ddc9bb155d2e8e57f8ad395a60e0a453c2c9114d09ae125826a8ec31d8426884dd17c12e862838bee973349a427f4b3f967e3fe25cac38b08ee124a512ca251939054604881509723073c1914b818a1a27ba5b3c0c705752d8e2d285df1cbe0f9c1c4841a968f18e494a81a8967f033415d481f808a207a57fc0490b4a183c31c81a9035a49941ac4a53838e4482502c7d1035206b4046854f0212499402d801702a30da401a414587e6157c1b4857681eb051400586d080930124040c5a50c1e020431c40498b4a183c6cf80490c1e169407a86390bfe054460a833d0092183c2d28639002e17fc2bb8057182a2bfa0a8c0490c1e169431c874906b228140a8480f8aea124a0a8d2bd09f6021c02a85d307ea2ed41ae8213015a00cc0f4854f07ee12fc03983bd00c60a4c8ab8e5f00e206c42e680b7083a3aa207ac5a514a6163402487490ba6183c31c85ff0aee015c5d580170b92281404481510a7a2ed41ae80f5015a456403985cd016e0fdc27d842b045e37d414b854f07e248d4030880e82a32eac00b85f70c021d240a885ef099e0d7403982311bea0cfc8fb41519756172404480170c06180427c8151092e45941fa8bb5077a069c39c91590362058405b84fb08564c8c1f84a5380aa01243a485a50c1e)) (q (ReplayFast.packedGroup 6 0x184469c80ab0736166c0d991551a9e15e433f83bf22a2354c2c28d4110c70a6c0f18228815734e407682b5056e03fc2e98875020e04240908d311a6a06e48aa86810d2a218c6b181210156041c0768023005217b42fa860d0c26113c20e80d9039e0bfc0c540ab80620074307861107ee0e740558d4f080234a243acd3901da184c3078e5d1a7a0ad415b801d0062008c01486110ba621d421288890dfe113c1fb839d1a9e0fe42008d571a5210ec66b80aa911334b40188261243a48bc38d8d2904e6351414b81e5049e168486f8d5690eb34e422085531ac6151c3068613070521a62688b0690c7108c018801d0c1e1844389844f07ee02ac1ce8d710802385a427cdaf1ace36846db8db30842010c07183fd013642e4227484b8bca1cfc1434849806600846fe48418602062a40bc05719b11fd63078611072a01743fa48078882106c6c18e9907da1b741fe8e9c8027490c3e2801307490c8619381c7064120062868511118d1ff64b9916f137d1fd61cd8369082d1e1e18487868ee7212c28487728f5b04ec6a143db87b61eb23c2cd6b0ee91da63b484d109b621a23b4c84909aa213a342c88910c50696045808d034a1da43c286850f451dbe2d5884087b71dbc40b880710021fd40bdc24b0122022c047808d012a3dac7a883db02f61ff2425c5110a1635ac6b0887490830e3457f483f90962104282883e909714242878874907b006c01582188bbb17744258509107926e60cf8f5490371e9c3ea83071035248606389209353168477c491583360762477c6eb190522ae047808d1155211e1c68847174d23a630c88d3a33e3632464d0f7127922f6288850d1271218648a85110a16304a3c4c5ad072639ea3a7c56104122e9a366c60f1741120e26a8402823b23a416f88d3023a23bc45e411d91a623a43c4830b06120b7c201811d09061b342838c068d9b0d64195840311d20b7c3c4830b11a60474241811b132a232419d81a7135227f40b992930c2a1d3c366448382362ebc43088c109062662469c8e90f120c2c184811b0c220d7462a89b9023a27ec0d688c28f1318343c488d306ba303c5d78aec93f718343098af10315234e47482df0c1a18444698ca911df218467748d391d2047416f8403023618344698b6b175e24145c28483835a120c7048e451c82151c723874911dd120e30786130905234e47482df10c218342838cd090c3046c0ab816701ee33b486a87491c1239046e280511aea38d420088608f1323a408d860d060e2ab43c4811d11a606b44fd8af182ae2bae3a481668f13183430886130f11234e30688d2955b0d2c30686110c262dac84c8baf0a1a2e12474c60d0c2623a457886130c1a2ebc58386110c1a184c2868ae491d333d4474834b061a046c307860d0c22184c4bd818b157a26040ab816701ee1d2486a8975057601441c082611bae385c5928d8291d3100c306861311d22ab45eb8aeb031533f6470851311c52f5e1ac85530c260cac5eb8aeb8c1e17b42fa860d0be6445c66a85850b352ab62a98613155a2bac1ac832b15e646ec3ad4bd795362a943ad851d153123a6201811b19fa23a40b888ef895e059a474c5f50c1a184c474835917ae062a474c1cf01ee146430988ef02ae058c3f1887f08763ae44748b9b1cee168454f48ef81ee046c31b861302d613b43a490d5035a014420d8e9491d30cac08d85f50c26069c4748cff18ee1d6c4774cff84e6483a67ec4030c262ab41ac832b0c2614643ad8af2915b154c4564cfb8a8e06dc0ee4aed8c222bb267cd2a10db932f62888cbc94f729ec84c4cf58c1e183431b85e10b3d33ce1e38e3895d3183430884f8958f2ba41848ac6957f2afc6ed8dd701d22272678c58b0b3533be306861116c218448ef86110c262a52671c30b15352b6630686110c263a3456c4abf9bc2177c6e84a2d83c608e411249ed998208044f649538c1a184c0c544038996046c2018170924f25fc58081ff1459248e8628a7f03fa2832241c27b0429100e08d8483080522f630686110c262784654830b15b1100e265816b0c1a1844671840309bb133c0ab80808907132c08d84830e9206b426e8557224e385c24184cb0236183c30686370c261d24676859f035a13742ab91270bbe38d445e8d8289bb18343088613157e0474493895309ba248a45ec1a1051222f2676c6130c1e013c10c81eb042a18dc3a4817f0509312e2ef859e95bb183c3088613196e27941008adc9247312c08e892299d7193c03a4ce38c1a1844309909902ae338c65446dfa3061b7a674c0e914a1339e30686111292141c49e4ce38c221d843098ce30612137456c4ce38c22184c3b083091581336630786110e6d335e06c81c9034d334e26e89ce998f06b4662c74902e1300e0778c02997f162c6df82ed0c1532c62558646995f042c01a47d9803e1f62655c38d09192ac65588034972307245c84ca580be01840328ee0993b06e40d88edc8557306c12182aa8c3711d431481570989128e237861b250e147c26684a281e3012c0784bd188ea2f42648cd9709ba467a647cd6509ca016c2464c8b88b6104a0ccc1a103323d3a459c5fb116532260f482f30459321e2178e64990706d40769166990310d41dd4c7798ee37a40d08d6c98ef067c0cc8d7098bb31747964c5f81f219ac01680d88807100c1ae4729885e) (q (ReplayFast.packedGroup 6 0x58c33881410bda17d4306861303160e0c17e832b0906177c08e44838c1a1844309848309462af2241c60d0c26120c251c4a30b61120e30686110c262822201c60d0c22184c2018483099a2822338c0690aae154422c81cd029919466c38ddb164a36ba2b4c1b3093a05221f0c4210a960f1422943b380420eda172cd8f1b6e2c946f04205820246c2083c2b5108100e6102810704e602ac2f685f50c1a184430982b50316177c2ab8553007200ec0b081a305fe073c4854039840a0ad401c86c70bbe154c309860d03160b9403781671b6e01a40a983c7029a10f46d742e5840a00e4037860f0c1a184430982b5023605c427682450d8e0b7c4c0898912f225ec30c8c9113090816083806f015618343088613056a081401d817113f613e2102c2b50c2618340c58039048a041c139803d00de09840cb80a707c215a40b381a30dba07941028de91b821cd407483b2840b091401e860d0c22235c3288671040a1c4c6de81b105c91c4e306861103660b96172830919351b766f98dcd1c1e039439a45698c1a18441f6c15709f10f860cb82b50c26183401c82450316041c139803d00de17d451d816f064e054c0ab83e11c46256c1a28e9287c318344348ac715b10e7621886d0865b447c4c04107820e00e415a86c6820f00e401e860f0c1a184413085df0b3615e41968d8f01ba041c72d85851d560f0c74f839507ee1b7432f924b07c1041e06e8106865b1834307859b007203a41e3832d073a00f41f0c24500e90e761e383cd0c1e18441308651245e1b741fb83fd072a3a741f68e98865b15e46c385851af2041e11c8da500af45746ee4053a5721b9201dc053027d00e615a803901ca0374704927d1ae100e6307860d0b52177c08380390b3600ec13d8e351c82205c679403b80be183c3088261007638d4720839507a20f1c1fb84171c8a38e465885850e6e391c714829b1aea00dc71981b71c1100ee13082710fea3a7c20d8e69078e0a5c74c88070b0a0fb432d8e511d3a1a8c0f386748073041c2ef860f0c220ad413080391c823a7c93e827100ba363c42485691a9100e608385df01561844309826100ae0cb401d8e171b0600e40cb81a118d636b201dc2711092183c30885a904c201741ce83f7082e00ec6a48d708077183c309805d043207a4012861104e221241ce83f7015609842e983e118d635246b3803b00ee196434a871321be36521f0c60f0c2221241ce83f704c2065c0d480391af20f84380924b0eb308fc43d43e18ba61c4c2278d95083a07240a6432d8c22184c7048e351aea00e40cb81a11b42016e02d813e80af041c307861104f638d402b8bc3020e09ec71a80570156183c30886130ba638f419680770076368409f80a707290cb620f860f0c22196434a844f07ee0e52083c5df056a09842e9803f07c2041c13d8e41079a01dc92586590e020cb43658e3c865b09ec72085d30d2a1c4c723843b07ce0fdc212844e820f098415a85df07c200fc1bd85a90ba6106c0838d8f1aea0f34138884900ee196434a8713065a3652365c3f916450cb62128c85089e0fe46c541078156183c30682610ba6041c1e683c30b363904755857904e239cc14b83ed065a3ad2083c03f0d96041c72046cb807e18443098077007219440cb81a1245e31ac5058db687c300fc7048e1f24fa0f346b88107820e282a196c36307fe1bda0a6c60f0c260adc2d4932b16d2022c41e8286820f2f7c32f40ab87c200bc2f685f5029a041c15a86130c1a062c180822f0af20424055860f1cba00c400e86110ba6177c2c2832d007a0914363839b0d960f345d046cb9bf61cd46eb432d8c1e18446e28ded1c8238e43368421078e22743408e350d2a1d6419646c78c26091457c89d487c302ac07480e50767177c70f414d815601bc1d9814d02cd0ece309860d056a21d4309860f1cba02ac50a802300524cac5788b07006200742e983b31c82107430785ed0c1a18442f9839b1c6a0f3452886590d2a113c22983f90a7a38f427c843b087213221d9c0ff0c1e02ac50a802300524cac5788b0715ba00c400e86110b522f5c1cd841d0c1e183414f859b157e0ecc3278c251b4a29441e38e510b0a3a621d9c60d0c1e166c2bc841d23521b1c3658a2d100a10e421e83b30b0a104c72b8e611ca20fe41f083cd187a148c62248058af2174c8aa80bf038206fc2e7875b13aa0f1c40249d58c1e18343098c6713aa08045654abf8af2375c55f8a510b0a193c6e48a2da32228b25ebc0ab142a008c014932b15e22c1c018801d1bc22f5c327841d00be183c306861107363a7c2cd8579113a3aac21c843d0b0a3ad47618e5b03820a6c69b4bd7815600c400e860f0c1a18446128da51cb60e6c2cd85851d3e2e861e18eaa960f03a40728e1e95e3008c01485ed0c1a18442f981750a5a116475084f8942b02ac03782b514292b7605582b515b92bb6306861108b2133a56ec4cb00de2856309860d10ea05b24f6c54b070502ae00e82b721aa02aa434c60d0c22184c4f68869099a1354572486993da1834309886915b927b6307860d13da2b742688d09040228524f6c60f0c1a184426684d513d921062f685f50c1a184c4204aad8c1a184c75f8e25070522262f685f5060121d60a7818a815702ac2ef8d5a81570ad400e8953029e34c4309860f1cba34f407f80310c1a) (ReplayFast.packedGroup 6 0x212624b849f109128b60db8f28942b07bc18f825e898f108c26349cb8796272a4f6c497053627b44fdc6451c963caa4f6c69d0b020522172c0f923b60b924eac04f05c903d638086fd185a03d24d3d1db21aa3cac0108989046e3cb24c4c58511460eda415c06701ee03620c6c085017a0004793833310560c4c0cb818c894f036c064887b184a01dc11f8f2b006e3cb40f4815080df01bc0b3895302ae03ec79d80db019a26144408f37230a0f1c375865910f6309403b823f1e5600dc7968575094d261607d8f3b1e52036c06680cb1e6a33dc52883cd0cb21a54226853d0a8e14cc79f4981836a0a3c368497b9e62091c03780fd02e2036c46b8c1b006e001479583ff0aea37ac79681e9175608b24adc087052a48124a9c8f102e2254c4acc4251e75254e4788ecb0172030c20e815702a61cbc79b842d12b23cfa397cd691ace220464083b51e6a15e43138373007e0bc4796823f0e5d23c60b188f08dc30a341498f310dc23cba478c42511e23cea485c6471e7123c647880f902e123c60b8815702a601a420e8c5f1e6e109c10fc21f1e71236e6ff8f2691630db45db48ad80d635a46b38c1b00ea3cac01b81e9007e00d41b68f348b73019420f808901da16e41df83c51e6a3cf40288a431e620a4443a86d10d161ad4436844b06a60ac4157823b048209847968f2b0aea052a43ac1b302c63c922dcc0ed00ca107c04485b91e620a4443a920510e306cc0d88f251e4e06b475e45b981da0d9420f8a4319ee16e40da81b303623ccc7928f2702c63cf4478870123fe21c41d3849711591b2e1798f2c8b73290c67b8f3501da0d94032841f011222c41d386e323fe0f7c380920507c616e436548b188820f54521841519ee03dc2bc91db21aa272c795801f046e08bc7964875a3fe21c443a886990d23cfa43ac41f06ca47fc1d38871092e21d40da81b303623ccc7928f27115b21e4179857b1e5921d6148841f23fe21c424b80ed00ca0224368868b10ea3cac8ed886d0196033429e853290eb0194044841f06a60904601486d86a60772434c49f09323c94427c1631e79212e1318f2e88131024229484982ba3c920d5c1ab019a00cc2c283b690833c940308f2f0ca2435406d80f71e523cc41a981b304822ffa328c42d0ca23cfa41ecddf0945201e6c888059e5a0cbc624452181d201e2253c1e9175510261e3842f0dca46141d584a71e7214842048f3e900737e486a47f5867e0cec79488db03662f548aa475786c6290479a449b8696126c79380850e41126e39a8f2f063e126a39ac08710050ffe0d781b703663cfc1ff8f248e27089c3909191000233aa36ec235047a3cac76586730c8a3cea339c23b0ce51b1e2bd842f23fe49441d3801514e119ce14d857b1e520d4c44890eb044d03be077829b047a19c61e38c868ca3109c2108f391e76024427e45f3a1de3ce20c8c1911e49137679381ad10d912e66b48d670c7110262ea80ef084210241d391ff0e02114c29e8e011e4e12c60d88f28881335a46b3835f06c232142048f34894f003c14885d501de108403291670eba1a5428784528807100c76581631e7a0f141e08f3b0947449c79a440383960f241e38f3d1e760ffe25783fd886e2562197c17f05cb08dc79542df8af60d8421783ac856f449c2cf85ad0f7105360a68f15078e425a0a6c3bf07863c7a08ec9ef065e269a083c4b1094e182a055c4b509724472025ce411c6a10046ba4047808e3ecc1ff8f3a808f10041fc8f38807703a43ab86ca807300e4023803b1a71011e3068613056a062c025803b0c1a184c15a8047015619c46ce84031c4502ae3638047809600ec05585ed0bea16a40b18dc106020bfc16f87491c12367414381ad1a4237a463b866d0ce6011a025c2b70f6500ee08e804b02ce00e4025811d1a62177c6ad8107015616a40a68585109608bc01d8033083a0eda0a6c5ed0bea047415a80390096254c17f8d310bbe356c08380ab0b52354c210803b109608ac0a680591639053608382b50072012c4a985a91a52177c6ad80ed023a34c4251806b04c234f4143804309ba073c0a6843b1aae39d41fe831f01361d1c69a403b836603b4308861304e600ec0d18d451a6a021c08282972361012e2518165056a1834309818b020e0b7c15a84a3023a177c265806b015617b42fa860d0c260adc2d482610ba60bfc19590d5003e012c028822f0b0a0b943288287035a348426e8519039e053421d85f318ee339c3ad85b08be736b41df884e89bb183430885f311590b7e0278482823b177c251810700720ad413081630282132c4a9816105e634b46a5834f023a06d416f8d3d24fa120c694803711610b7e6a5860d0c22184c16f8aab157611bc30c85b10c76346c61744a38bbe155c083806b056a1b7426e895305e6128a26ec60d0c221372251c55709460ad42e989531d263afc5568153036a03b40a6841d087a10ec7578a431d720194751829d01120fe41df875c8dbb128c363c2b70f6605aa251c4a302dd120e307861303d20862201c4030705041e30785f10bda183415a810700d2120c4a9815302ae05342518ae908b2154c21e8cf0894701a415a803912a6054c0a681570c1a184c6af867115da27b46ad4483820e01a43068613056a057c0b18671090636e40c5838302a6055c2a5814d15da36da241c107056a)))) (q (q (ReplayFast.packedGroup 6 0x40058f27038a071c7928f331caa28fa001c1d51e76126c1ce83331e6e05647968063035e035c14d9205265e492c11c8a5100ee3cac79a803700060d9c2ba83b50e6e125c61b924309663c9224dc0ed1e510e762bc8f2906663cdc0ea8f3b02b23cb406b83b707760e7c1b384971e7210540448cf702aa3c943858f33038e073c7938f3f0a0230fa199c1591e5a0ccc79281cb1e660a640ea8f3b1e5203b41ce8ecb078e10842bd823f1bcd0e761998f2502c60e72214c3bf11b90e760ea8f3b06663c9479481cd1e7e151c79e8555078a12640aa8c528667075479d842102b23cb40d78f2901da0ccc24f8f3f039e07247998f2717aa0a6457c433383aa3cec79480ed08420ccc79981c71e4e17ac0ac8f2d051a3cc41998f3303aa3cec794842101da061476581591e5a05fc795823709350cce0ea8f3b1e52108407681851d960ccc79e80cb23b6212c79543339e5212740ea8f3b078a1084076854b0ad21a0434a8697089a144c27042ab82fe3caa0eacf2902b23cb46b48d6705563cc414680eb03a90aae06585df057e42f460a41d583aa3cfc218839d010a002c79381c51e4a0aac19941d583aa073479241d583923c9c0e78f3302b23cb40ea82aba2c6056479682ab13f63b2a1cec2ab1d96191479581591e5a018c0d787a122a205647258f2c866706bc8aa42ab85563ccc0e581c71e4a3c9c19985810cd90cce1558f33039e3cfc0e38f2901ca10c4793808502b23cb403181af0caa3694795818102b23cb4149828d06650aae0ac8f2d035e035c065829908523c940e281cd1e4e3cfc794808501ca0aac79885df069e0e7434581dd0a7a11a21cec1591e5a018c0d7839c855710a47928f2901ca07147938085039a3cfc0ac8f2d035e035c065823d06a20aac0ee853d08d20564796829900c606bc2e9870d073a1ad2155c4291e4a3ca407281c51e4e02140e68f3f02b23cb414c8063035e1a2c33c86d10dda10b42bc82ab1e6d10a60ac8f2d053206bc79480e51c6d0cce7978f3105eb09c458f41f583ea097a155c42915d90a2e0758f2884c70a2c1318e6e84af3cd48668f3681cf039c1a6828f05560ccc13082631e5e0c4c12b415985ea05647658153113d05660ac82f51e52039402f81cd1e7e072c799888b035e01d49258ba117f63cbc218895a9743054c17a415985ea034c0678d691ace00f401f8f2b1e6a07a4117822d0c4e0bc40ac88b085eb2e8417a8f24835706ac5e1c585045d2c1e06b80cb1c06435244fc0cb1005222e0d780cb113e3c940e581cd1e663cfc7948bc3160e08c40b18f3d0a8a10c431d8a410b0a3cd44458f36960f227c0a98f24913f0bd45e144a38d021bac1d542f5913e15e42c28f37085e032c5208f351e522c1c79d86451e560bd42518f32960f10bc1b080ed077e2c1c1d38f330dce071c0e7858117aa1d9479f489f8196227a5e1cecb10823b2c02f81af019615e42c285831e6e10bc42c8f25039607140e68f331e4e3cfc794829d0c760214072889d25761e8479a921d0d22173c2e98bc3045a2fec0f08f2f0e2e098415282bf1e612f0e06980cf1ad2359c115824505e205644588f2a976f43a40a44ba190b23c92445c499111614ac34186e69647127c1d54b07835e0a742178af1093e3cfc0e48f2717aa2be604291b095e31f1442b8087001e3cbc1d685790bc927c613882be90b305040b343dd91023cd219bc1cb02b90936179824d07ba3cea126ca431e6a0be41788d691ace38343058f2905e63ccc1a78ad901da09342c28337077e3cda126c24d045d0cde2bc85851e6e01942108361053a0e9c37391ff25c6481419b8333010a18ec1898f271cd63cfa420c73f0feb091479540e981d233ea27ec84b1e6615e4210849b1e5a050411785e5003e210224dc57b03c63ca407681b3044a1a74578829b09350ff6328884b1e663ca40d982f51e5a13f434e85810292455424b849f07fa2f5227ec1e314e10bd607c8f290366248489390d509fa3cd400f8f3f06c208bc24f857905e919464258f331e5206cc11b824112423cb47988a4301ee200c86a8f350ca2007c1b0822f0af20aec79d84fd1e7e127c17ac85902910aee70682f51ad2359c176860b14863cd41b0865101ee3ca449081b300ce16e41df8f39074e1b9c2c0814922aa1fd424f8bd51c860aec79f81c908764caa425c84b1e763ca40d9842101da0d3c5788af9185a1a3c4f84af99e5206cc032915500160a740c04af19e5203b40d9867913e315240ee49bf8d3a49442c08973a40a002c8aa484b9e5206cc2518f2d03c608dc14c822113e21a7479385810292125c24f83fd9e7e07241fe44a3894603e4794834f065607ec0d9814106f6200c615845f07ba3cc41aa828f048225cc2bb85ad12c636c442549739e6209044b9878d00ca26fc10191d695db0e7c79c4ae9a1aa006c06c4311837e01840069205248649440088228801b002c006831095bb175474b4ad9836606d4563cf2505e63cca53ac2f302ba044453a4abb81f62562555c0f71d963ca407d8f3b01b62aac7968abb155a08ba55dc0db01ee3b2c7948aab1e5a2b1c79b8abb045d2b1e79480f71d9606cc043805f01f63cec06d83c7184a193c55fc2970da12aee01980cd076d2ab66b48d67083e10842118f391e6e3cfc0558bf6955706cc93543418516098c1558341252d) (q (ReplayFast.packedGroup 6 0x60e20e83a70dca0f144278eca8303043c793808503de10742928f2d00c60604344920523fe02e479980ff005e3ce412f83131b763cfc21e8f370af60d9420183a68173043c79381bb0656044407f8023005200bc000822901b6126c06c8f3b086a10dc2198f371e7e3ce431d850101721bd437c83231e5d02e624d8f3b086e3cfc2198f390a0202e43448683030614a40e98f288453043c79381bb0a4a3cb4031808503de092419487a1030248148a8868323fe0ce424b83b91e6e15ec1d6801504510ee624b810f1e4e06ec01884bb09663cfc79e863b1a6626ac79d4339821e3c9c04281ef03761494796806306521e848a88031067215ec1dc8f3686730cac2928f2d0222043c01783231b6a3cba194c111021e10c4217842b1e7e3cdc79c90f117ed09262bc83290c4e043c793832b0a4a3cb408881ef005e0c8c1248f2e865315e40878f2703760cac2928f2d00c6044c08881ef006200740178d691ace182c2ae83231e5e0ca40f3831506721c5c12982610b423ce42b28735042e3cac86f81ff1e7e18ec5e745658222043c0188431084a10bc79f8f3b1e6e43c43354339810a07bc90e92bb085e10ac2f98f3686470c8c12f424983760cac031808504920c546da832916421a7492892e3240a171419c4525829e1492293c5870b12182a292c02f04591386011802901f2486a0f9c585046507be0f782971e5e0a447988db104ea12e20f8c53b1e7d07be14d8f2c820f13846b48d6701563cfc0f881f3020e3cf40f78033003e0edc7978297010e126c06684391e72168429290d51d9514962a1842500be0f446348c6d18b6114c292864a89c300cc1dc44c7836e131a25ac2d323321592221c06100c61b2c79243fd884a10bc2158f3b1e6e3ce404881748663109475342e58efa3cf215bc42f0af60e9a138c23d0f2d094679681e31e6e29c4350925122a21bac12888691e5a3cdc0f18a710d3a1604928842f0536018c79482631e76126c1388f3d02c621d44b98f2484e3126c7968f3703c629c435086951e5231241f085d514863cc2128c42f053615ec0318f2905be0eb41d58f35001e01441288f3f04c63cec24d83c50f4221d479e42519e5206dc90280db21a901e6000892114863cd43228f2b00f23cb40f1825102ea3cda128c2631e7e0b943948a711e7a1a840b186eb1e4a127c16f407981f6098c79f843121aa00843228f2b0bbe37c42c1880313120adc1268f3721fe0ff4792407781ca01da029ca2d078e126c2178065052e021c368864f00a609442bd8f2d0e7e3cac01e884100f109460438297085e019424d8da280a7019424d91670dd61b4432783c70af2014a127c49b00ca290c7948f35036e0efc90140e98696126c79481b722ee03a2057c2bf04c2383421083a11ad2359c21d824f1e72461437186e9243a0f7c34884430b0609c479782970b421be405785d104a20c4c198817d1e663c9c7358cbe84e310ec79c91850dd619641e3849b04e2309479544438bca08bc1cecf2f03c20dc614b8674849f126c000857906e23b2c1e3857b1e5a1cfc2f28da9045e0afc7958f2f08760784130803d1e720a5c2d0824f0d4e492c122807886e3000479489210b723ce4199c43b10550c46188831d84823caa188c73f04763cb2131c0f9086e019c0008ae8844b098c0eacb691e5d02f63e283a4808f019c000843d017a0d9c1b7804703aa08940b54047804201fc79882911e5203ac1b78f3901120d9c79a8371006200046b38f3b082a011c20f83111e7a152c1e5844d10421bf43688981036606c47998f251e4e21f425d815d1f92294a188c2911e5203ac43588750b0a3cb42ea80630da20d4c11d923c844b12ec62f41d58a9a20ec5378668817b2d6c05e81598b0a3cb205ec43d076a12ec79284b5092e2d6c2bc80011ad2359c05e8f3b02b2126c2be829b0bd60c447938f33063a2f020acc959017b10f41da84bb00073ca479281b313d900060d781591e5a075479d849b00023ca405e8f3f039a073c0e48f251e663c9c5ea8299010a46c42218002817b075479d8f290a8e108c24d81591e5a018c0d780bd1e4a072c0e28f331e4e0a6404281810cf208e205ec1d51e76108c1ce8ecb1e52126c1998f3702b23cb406b8225038e3ccc14c80bd0af20eec1cf84971e72022442b422582b23cb41ce8ecb09c20a34798817f1e56078c79381d51e763ca42a3842306663cdc0d780d70cda08dc33f868122a21a6c112857907760e7c24b8f390a02149a270cf27010a2f540ea8f3b0846126c0d791b0873b00040ea8f3b09360ccc79b81591e5a035c1e883cd1e7a3cd429a88810fb615e424b84b31e7e3c94218829b062217ac79981c71e4d00060ea8f3b0002107c79c84231e7e0ccc79b839d19623cf21cec1d51e7600042118f3f039e3ccc0e68f251e5207245ea849b0a96000e1a787ec8003075479d849b073a3ca40008ecb00063ccc0e58f25039e3cfc2a381c717aa3c9c0ac8f2d0cda1fb433f835322a23cc40bf88631e55000e0ea8f3b09360e740008ecb00063ca40ac8f2d00c606bc14c81810cf202f479281cd1e7e151c11cc34f03b902f60ac8f2d03aa3cec24d829906663cdc1888497160d000e0ea8f3b09360ccc79b81591e5a035c0448085017a3ce4793836f038a071c7928f330622125c1da400183aa3cec24d8003010a) (ReplayFast.packedGroup 6 0x3cfc0db854509320934798828b06a6077434791ff107909363228f2b1486093440242498002058c79e8f2900ce011c3238f3f036e08a479d843518bd08a679c844103c23cc452180f71e6a105467b89a7139507860f88291053e3ca424d8441000a00040f08f3706a6058c02381dd1e7e155434584230452191c0ae8f391a6e110c1aa880884533ca46b38d6906a607743458291053e055c25e84b704521b440318dbf1e5908a60438085101a3cbc7938b9b06a907860f083c5109d07860f081f19e52152c42741e19e520d4c2dc8f39000a08a479a806700a205440f08291049249440b181f106063cb2124c49b0d1e0772114c163077e3ca424d8f3d0a960d4c11481dd1e5a1a3c11d86c684533ca42dc8f39077e07c205ec1b3093a02f20f8cf2906a60a7c0488067000a35a46b381f104823cac0f4804f006a0dd489c8e2b02d507c61ae89b283a73ca42dc8f390742058c79281f123fe08a479882491e6a08c42bc88a30622074a124c067000a01445208151019a07a418e81d2846310841df875484531084521817f1e6a3cac1df83610ca213f41d341f182c63c9479485b91e72024400081f11e6220ac07b817f1006228c795857910960aec79941f18d1e3ca40b18f2503661084032849b000a0a441a9886d240a075c2a38085032e236c79f41d39e6e3ca42dc8f390122175414880670842019424d800103a61ae40b18f2503660d4c3d087a521b21e320f7cf370ce63cb20e9cf2906a622420cac1c103862b1a055c107178500ce21e8d691ace00cc0ca80ab045d00ce019822e80eb08c439f8f2b007a3ca407d8f3b00be036c56c824500ea492c11785e5155a3cbc4ad8aab158d06460f083411e5d01de01e80771e51061611e828b0e81060e145815b8baa114a08ccf35007e0f4411e85d500762bb208bc3c9079e095a001c0031e5902e60c88eca805f177c1798eb31e660d2c976402380be18fc7138f2f1e56021c14a803d228100368908f26800b000401480230062001479b81191e4e003420e842d084e108479f8f391e760fbc16b8e00801b003479f815b022e046479380051e6e02e479281ef01fe008c0148001005e3cc41348f3b1e5206cc0c28ecb105610ec5e28f38805f001479b802f1e5a15ec0068f3f02b6045c05c8f2503de1b740c18146822f003479f815b01723c940c1849701723c940f780ff2362003479f8023005200040448f390876103406c402f82323c9c08b8031003a008c014802f1ad2359c116822f0afe2bea0c1c1b31e51056e01180290002036c24d80d9086e3cea006c00d1e5a060c05c8f250382001479b849f02323c9c0f780ff02b6490c0438a151e5d056e017815a83070034796802f0306056e0ad8579045d060e79980051e6e03fc05c8f250eca1a04375800d1e5a070424f81191e4e04540f7802f2486003c1d685790466332431d8872830315e43ce400d800a3cdc2bd80b91e4a070424f81ef01fe056c006924282b315ec36e814797261c9c1d64119800a3cdc08c8f2d0af6056c0ac4119805e08bc0b980051e6e02e40118029005e00040c0822d05aa046423e8147083a10b406c840d1e7d06062bc815b800a3cdc05c8f2501fe008c014800101b6126c06c8f3b086e10cc79f8b351e7105660028f37085e051e05c8f25010a06e407f81ef2361044e21a8f3a800b001421e8f3f01723c9420e81c1086a3cec24d80ff03de10e479c80892361001600080051e76044c2708eca8227044c798828b00620edc2bc83b503de051c2c08c2102b100160c08f3f008e3b2c00281131e61001601883b503023cfc2558f3d03de051c33f858122a20f4432a815b000a3cb20c0c49b00620edc2bc83b508fa125c05c8f2503de03fc6b48d670382108c9218085001a3c9c79681150a4d056e1458a51111e3cd2089c00107fa044a002c23d04e20014110414781723c9407f8497028d044e05c8f2503de03fc0188023005200046b48d6701b2036c79481b3236202147938115022e15f2087c43d08723cfc2808f38817302e479c81810062397a05cc42b0052008c000818101b2036c05c8f330a4a3cb4031810f1e4e021408881ef01fe074c79b811302b643c41a48f3f062606f48c08dba8227074c79b842b022600a401180010302036406d85251e5a043c79381ef006206542bc818303e1074e2928f2d0af6044c01480230002060406c80db01723ccc2928f2d021e3c9c0f7842703063cfc258840317cd060e04281bd0e41044e0c08113022200c46b48d67030615f479b4183805200040c085251e5a1b74798882b049106062928f2d030606040e98f368303060c2928f2d04520604797841d019a018c0878f27010a07bc21e84391e7e3ce40de850122ce0d5c3828757049308fc76541838a4a3cb411481811e5e1074031810f1e4e02140f781831e6e10f479f81bd2339060e1248f3b0a4a3cb411481811e5e079c20e810f1e4e07bc538857b0d421cd437581bd03063cfc1b2843b1e71092611481811e5e10742928f2d021e3c9c0f78435086e3cdc79f857b037a1cd2114c5251e5a043c24d8f3b086a3cdc0e982291d96039479442299e4e126c79d84331e7210dc79f85011e5203ac79880791e5a126c79d84351e6e15ec50141d38dba3cc411f832f1d9506060878f27096235a46b38181006200bc12c90bd07e5))) (q (ReplayFast.packedGroup 6 0xbc14680031d9608f400287ef0d321a8490e83df0d3e094c2e583130ba6119c1fb83e502fa003203cc03b1e72022403c802f000e3cb4146828b00763ce404480031d96017c01b80331e6e08f42bc90cd1e6a00fc8a04079806e00bc0038f2d051a000c765823d05162efa01dc00100663cdc03691d0806f109479d800100663cdc036842b23a23ce2019c005000200cc06080370076125c4a9815c80af28b479f4033800e3cb40198f3b0af6000c765802f047a0a3402b828b1bce0f2479e83ff1e51015e0038f2d0af600bc14680031d9608f41458712807700dc0348057084e00ec79c4057805e001c796828d0516056201dc0331e7600048e84037805e001c7968003017100ce0038f2d00063b2c077802e800f01ac01780031d9600040038f3b23a23ce401b8f37048e00ca01bc0071e7601ac000843501b200b42c289aa8067001c79d806b000200cc79f843716d203640898f2e806700bc516829106ca109c044828b00063b2c02f8005000248143d091ff018a00cc37783ad1e4a21241798f33069a4bb2019c2910516000c765805f171e193c2bc873f18363caa003c02f00063b2c0198f3700f215e414885d50076091c14580031d9602f401b8007007e00f43728f351e561ba42ba81e90d72085c13082ac8077175421080031d960f1c145864f0cb2460c34a8408806700bc14580031d96017c2c28dcb00663cac79f803d0486108c0838291046606541cf8f3901124502017cf31005e02bc79d803b1e5a1614055403b80063b2c11f8f31005e01b403f800100ae3cac01d8f2f0fde1a6490e80e9043e015c795803b1e5e3cc403f87ef0d324874074802f00da000406c81138b421e8a074c1e70526021c0578f3b1e6200bc0018ecb00be107421e84391e7e3ce41b880e91b3100ee0578f3b1e6200bc03680031d9600045b489f11c7610e42e98f351e7200fc1e6803a80af02bc79d8f3100fe015c0018ecb09363692057cf310bbe00bc21a8d671ad2044a017cd691ace00bc05785df02270afc07ad0bd08cd02be0178f3700fe000479d80af1e7203d4797808f1b223cb40018ecb230a1bac32c83c709361d6207ac0af1e723cdc0018ecb1e760f1c017800101ea3cb442a8d9081eb01fc0018ecb230a1ba48a8823f0fdd03564ad92511b6902be0178001012236447968f3b1e6e000c765829b047e000c765849b0ce1014e39f91390b1a2fba017c0031d9635a40178053057e176c5e98245047e3cac79682150b1a1cfa029c0031d9612e413e87f4805f107479b80031d9601fc0178f3b09360f1c38e86491ad2359c5388f2d015e3ce421d8f3f00a63cbc6e38638815f107479b807f00063b2c0178f3b078e126c324871d14e23cb46b48d6707aa10fc4a280ae805f01fc06a80d100063b2c0008d690bbe14b421982bf1e7e3ce4017803f007a3cd4795857504fa1dec2cf402f84c2177c0178f2d02263cac17a8f2f0b421b6a017c0f50c9e1a8c369918302ea1bbc0178f2482273774703811282eb08b45fd839c805f065401782f3053a3cca07ac00301ea3b2a089c2611ad237740f18699040e48742b3859f06e21dec13a8f2e81eb235c79440bd878e148203fc07f1ad2359c717407f80fe3cb405e857b1e6d02f62bc807f1e5a03d479d8001073e02f421e8f3f1e72107c04480031d96017c14d80e8817b01b405e80d881eb15e4000857b1e6e10d40ba80bd805a0eda03fc5790e7e179403f8f3b0bbe0afc14385ad0b3101fe2bc80798bca3cbc0008da900f23cdc0018ecb078e014c79f843b1e7216840018ecb0e7e3cac12289d280f302ac089404794ea3cca009c42103660f1424e807f001e004a001c0791e620a440018f3b09363ca40f08f250366018421285d5008e3cdc05e8f3d07c2127407a40bd9e6e000c79d81d303dd01fe1e280bc808f000c79d842500f23cc4148849b1e52078479281b300c20d4c0238f3f0a8e08a434586d100161fb203ccf2900063cec24d81e11e4a06cc03080f7084a05fc86a8f2b004205ac03c8f3713123cb414d89bf1c9501e60018f3b03c23c941d081d30ca20942001c1e102d6078479282631e7e000c798807f1e6e127c03c85df0b3a191479584ef0ca227f44fa85bb13f1000e0f881e101f24354010866b1312000a0f8c291051607847928f2904c63cfc21881b31e6e432424f80510f8a3cd416f8af11e59078642781e11e7603e41318f3f03e219147958f2900ce00042a28249086a01fc798824104521a4c35c822480ff10d403c83b300fd0926794824903c23cec1318f3f0a8a10c40f884971e6e43240288f351bbe0f0437386790cfa08a42718f310c5601e42ef859c84530a2c43641f19e5206dc1318f3e83c33ca44388249000207847988a4301ee248411481f11e7e12bc21d84bb1e7a201c155422984923ca479c85b91e6e12cc1148f3c83e314640f08f3114863cd40f8844104920934259807f06de3cf42aa8989079627444ea8f2c849b108c28c81e11e62290c79a81f10936110412484971e6e0efc1b083a50dce47fc34187010a56114c2dd85bf049e058c2aa882c8493058c79e8249049a3cdc79d81f1078a095c79f85550932314a12bc001049a3cec1248f371e5216e479c825703c23cc4048833284af3ca40db81b109ba3cfa126c2491e6e0014000815d11e2058c79e8f2904c6) (q (ReplayFast.packedGroup 6 0x43242ab410f89e62c540a3810f16221f343e78d65092a123c0b8816b06d611e402881cd182200d471f9199161d0606097817082eb346c316415989e62ef20a3ca9f14d62b543e687cf028e2adc2a98359067e0b5a0a3cba515022c4a08bc5af1b3d043e53e810f21c1044e30f90fe821f043c22d8ad508e21844087845b0226045c0e791e9110d045e08b86d5021d045e087854d08ea2ef4087845b06ed043e08784cb0aad043e08b8b13021e1d2c85b8519162a44541958359020d04662798556822f2e9454f41138b4e29f2087cc2f162900ee01d909e820f0c944e18ace80ef01dc52440fd810e45fa077c2c505c103a651b90ec81cf03c40b3407582ae44a403a8a5b155d0356887894b0262052a062c2030e4a1af42f3856a818313544b740bd86f623a202fc43b00bd000e21580028177226c7f040b986e60ed2057c42d093e0eb2055c109031d01fe1cb8d1c80f30e3c249407797da252a03ac059009e05b2037c2c917e5017e1b48e5e80af07248fc40478bf6182417f403f8c1e35fa01dc14d079a3c6a01bc475195500ce2748c36805f16b42bb4023839e14e200ac8c90a2a32f2007d14d22f900362d78970800f102c64a40058a020a82001c36317b100060008f2500062162000c00d02ae0004006800700063b2c0028f2d00ea189400a4005801a000c00780052306001c00080fb1e76003424b80031d960f1c69d4015800a460c003800101f63cec006849700063b2c6b48d6700ea15e46df84b71e6e2aec619400f82e212cc79b4005800e000400680031d9635a46b3800f1e5a01d431280051e7a12a488e822d000e000407d8f3b1e5200340028f3d095e3cfc2a3800f1e5a1a2c06d82f315b208e47994005801a001c0018ecb0002003c79680750c4a193c07d8f3b01b6032406380051ad2359c1e8807714a23cac79a913903d20bc4458400f8c9e000c765823f000e000407d8f3b001a036c0018ecb0efa3cf42598f37078e21ea000c00d001e3cdc2598f3d1e620004796828d00063b2c11e800701b6008c1e88f3b002a045c33c85790dd9008e0018ecb1e62000479681850d1e0056006800f1e6e12ec79f84b31e7a3cc479481b70a8a08a2007cf3100023cb414680031d9608f400684970046193c8c19191001e15ec11180150751003e011864f1e620004796828d001a125c0018ecb07923cf42bd84af001e3cfa011c0031d963cc40008f2d047a003424b800701b6008c79f84af1e7a0f2443d4023851a000c765823d085a28b400380db0af6051a000c00d1ad2359c0ab80011e6e12dc25e911d03e5000600681571e62001c06d80031d9600043278c1b22723caa000c00d02ae3cc424b802f1e7e0a440018ecb1e62091c351800701b600040118f33001e15e439f863f04660644795400f885a460c00380db00063b2c02f83ad001e28b43684023885a460c00380db00063b2c02f81c30da20604011402f80060014519400d800e036c06480c700063b2c00280011ad2359c0ae8953001a3cdc0178f3100663cb417982f905e23ccc12388ad0c9e1b4c01b8f2b03d222c479a889d0af21cfa01bc0031d96039c56c8f288067003479b857b005e3cc414680031d9608f40068f37000a00040ae8953000e036c44e82270e263cd48c880bb0c9e25ec794402f801a3cdc002800102ba254c00380db00063b2c07d8f3b078e00bc79982f31e5a08fc43d864f232215ec72c402f801a3cdc002800102ba254c0178f2d0af6001c06d80031d960a643f58f2b1e5206d402f889d1e6a38ec06a8f2e805f001c79481b5001a3cdc0018ecb01f63cec1e38005000205744a980db00be01d42bc834f113a01bc79a8f39094e193c92586d3031a0cc2006c005000205744a98007019a000c7658881001a03f44c2890a801b0014000815d000e036c06680c900063b2c6b48d6701f61cbc798866b19021b8414785630c4e011c796400780663cdc01f8007087a015a003c0331e6e01b401780071e5a000c765823d0002003432791910cde0752006c037001a3cec0198f3700063b2c01780071e5a08f401d83dc806f003479d80331e6e01b40018ecb005e001c796823d051600045b48f2f006e15e43f791910c9e01e425982e480f300040198f3700da00fc79281b91e4e023406c4037807e003479d80331e6e000c765802f000e3cb401b8f2503823cfc2558f3d0a6a046201bc00d1e7600dc0198f37000e3cb401780031d9612cc25d8f3d1e7e0f442a181850e02060a01fc03f1e5e023c01b80331e6e01b401780071e5a0a340018ecb0516017c0008079240a022479c843901b101e601f8f2f011e00cc79b806d0002036492880031d96017c017828b006e001c796828d00663cdc21c8f3901124aec8c6823d087a3cfc69b86b5001a3cec2ea82b1069600fc797800100f23ccc1a28313063e08847938011021e061a03cc02f000e3cb4146828b00063b2c02f80331e6e10e479c843d1e7e34dc35a800d1e7617546f7403f806e00bc0038f2d00063b2c11e828b123100ee01f83cd0a4100360198f3700063b2c01780071e5a08f4145800d0af2433479a803f00761cec379403b80663cdc21a800d0af20edc1af803b1e7200040368b691e5e168401b8d691ace0f8c1fb85d908cd003601d8f3900663cdc21a800100da01e45b48f2f0b42001c79681e7006e) (ReplayFast.packedGroup 6 0x3dd484390751f52109404182e480ef05fc03b8fd302c6420203bc1e9045a1d2403b82611c9e36c416d9113023e057c0b18ebd1f623dfc83580e1201d047e7a382651f9901de002804f21aa03e406d874900ee3fb47e08f471fd605942ea8f8b0e360d4c8e0866280ef05fc3a48c8902be058c41c8fb11efe423c81981a1023d00160bf8749000a0edc6d8826100ee061c0f98c8902c6423c1479080830f0a44840901d1ee20594188407782fe00141db804f21aa1cfc03380c703d208b42bf8db104f24ac431380f9019a032c3a48483033601dc2c7818680ef07a424184cb02820e7c1db8261256215fc313821904ea0b2488980770c16199c29d84cb0aaa0a441d2900520fa41dc84183cb0a02070a0cdc005009e1cfc0f4822d02fe066c2c78bab02be07ce1488fd2833705fc00283b7009e435439f806703d208b42bf8db104f24ac431380f90e92120c0c3c0bf06610526265860b06d20f22061c1e9009e08b439f862709063224176837502d502fe26580c705a2182c1b490b3099e10342aa4005800a02fc6d88364817f013c0f4848321aa1cfc116857f0c4e0014727911303e615d407c80cb02fe1d240a08339226232fc3338db1052e0a448008f6720ca405c830819b0e8e207a020c1870d010016020804f21aa1cfc0f4822d02924ac405f86270af203e40bf84830522001424e82f5078a0f0483c857504e90016148804100ce013c86a873f018e07a4116814904f24ac4130857f0c4e03e406680cb02fe1d2424180c305da32fc1b4831d06c60a641ba836b0662105418f853b00090c7602781e90e7e08b40a482ed04f205fc3a4816517560b9c2c78331067616c42e3810681870a4414e8b51203241d459281651f4101060a492b104c202fc0bf829d0522030c0208c8902c641d2020c04f21aa1cfc03380c703d208b42bf862702fe1d242418fd71f9e3eec7a1816505da32fc5d58f8706d242cc2c78041034213e429e8a4481870a4414e804f21aa1cfc06381e9045a052413c92b104c2030c2bf86270af203e40bf87490906132c1e78fcf1faa0c941768cbf078a05ac14c837506be0dac19880bb063e0c721e7c291053a02fc02790d501f205fc3a48c8902be2d4483990191f42152c02081a114890526130817f0e9205241b282970522405c7b39067164a05947ce4149809e435439f857901f203340a48364879314ec85983b98aaa133a1b2c17f053a0a5c1488fcb1912417a0a4c0c3017e12740a486810dd60eb41d5835f06ca0f1472f829720d90ede148829720c50ece8b281b9197d0bd617a81488447070424f8bb704450ea60d981bf2049021604291b486eb02443058375053106e685d80aa820b109403080850372041408191b101da40721d2c3a521250e9e06788ab06890016840907b21124214843900707f2001204bc0450336025a1d2c06120fe3df484e9031052210ac0d98a888743109414885d50b9d0e7e31484c50f7e180430483688553427c2ea908085470a8c1548a8a84531864114409ba172026a1ced0b309250dde1b0834c86d32c6455843639eea407c5928fa886af26545b5830d16590d3e595830d13250d36032842f24010ce6313833886830894248433985920bfa199c1971bfd030630c80c0864b3f547dd854b1fad01de048832500ed0cc673a8284863b0c7407180ed1e810c7618e844d0e021c0c8ff8679074e06447ef8f4716363fa2197cb8913360c345994329918223cc1868904864b0dd445343238c6a4ac414240bb913602ec7a484011fe10c7632f866523fe1a541d3844d1fda152c7e0431383664552188cb251f490c1612c88ec8607277c5fa4191a10240748028f710a96064217cc2f9093a0d4483f42f99fb6127484642a7944225b415389c682b710940ad42f5885e128a172c1a11b850b86635805b0aed0b7e311911a8577143c28b88cc855b0ab45f442b188c21782156cc6f06122b22155cc9d1dca06cc76d41bb837606e40d981bf1ff506ee15581b103763ef2155cc1d1f6d0a8628e851b18ad093e12790dc8533019c0268cae852b07fc1008a30851b145c289891e833f42d428a89308207109456e40e1808203841328103033e19da145c2c9221e182c24588a884eb01740f4821900d6023c5fd82c9221e22c409488a884e303ec2344269810e020c7b44263882e3814209425988ae246a12bccab0c0a2e9a129c4cb02d509460188021027d093e5ad87be849b444446f424981ba3562121cee9162d08f650c8c29060e2c2a11cc9b504670c2482541f597ca2d520c9c5fd0bea064a088c111066d064e301860903e9045608a8192845318545b64227872e341a112c125219d06460d88190844710b4591401381da004a110c4250d0d087e3198a04813f159c04f4207884210a20fcc273224907ce027814a83e3169c64541ef89d2186a0f1c0831815078623a8c8e83ab07148a541d3884a2a0a0e4c2db0ad9070e6288c610a3e31620cac6471c62105a0c8c0df122905362fd8e52807700ec0a683c9078a0f04789403b807606441e783cb1e31064684983d11e2100ee01d9094831f04d4019404788da3a2c023418da1b610dc0658538830f1bac118410f821e23aa0c2c22b03f1060e0498bb0821f043c1828ae0828f1f2c1ac410f89e6051c087816f039a2a7c5f1929b028d043e087813309e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1894011809e435439f81e9045a000403b874902fe189c2bf811f000a03e40088fdf079610047e080410106152c02b85d5020620dc41085a70bc101de265804f0e9207a4116817f21aa1cfc313857f023e03e406680cb018e019c0af814f02ae2eac01a858f0a7637541dc40579fa641dc0af840110a23e92020c011009e07a4116817f0e7e01045d5858f0b1a15cc03b81b500ae17547e98c8920e101de000804f21aa1cfc03380c703d208b42bf862701f2033406584831f82386c178814880af0044000804f0e9207a4116817f21aa1cfc313857f023e03e40da80571fbe322484540578796100420d8c4080830004265804f03d208b486a8067018e0334065848302be0e7c7e081b70a763fba008c0830002132c027874903d208b40bf90d50e7e189c2bf811f000a036c24180610282004480e8e1b205210942ea83cb08020114227875d020a1bfc0df8ffd245e408c04c8cbf032e06e40b540118e92013c86a80db03d208b4002817f0e7e189c2bf811f011200042a581b30282018404184252362021436887a101fe004432d868b0dfa1aac3fc87dd032e01047d58fa50796056a020c04f0e9207a4116817f0e7e189c2bf811f008236c41308a0b06a641da020c0010996013c3a481e9045a05fc86a873f0c4e019c063857f023e010444c8c6a80830004265804f21aa1cfc0f4822d0afe189c0bf874909060ce41d991310186400c0c8900b04ca0dc2000c005009e435407c80db02fe1d2403b80610082015c00081651efe4204819808303660d4c1548425238609841328db120d5000602b804100ee013c3a481e9045a05fc86a873f000a03e406d8bab0b1e163403e8f5d1ee200040d98c050baa04040a191b1116a1e9433f8269061a1ae46d88261055d01f602b804100ee001402790d50e7e019c06381e9045a15fc06d8483010601f47cc8e1b020210948d881bf0382408c0c3903480fb015c020807700c2013c3a481e9045a05fc86a873f0c4e15fc08f800501b606cc0448fab1f4a1094200804500fa09841328db11f3d02260d98083020210948d84057808201dc02790d501f205fc3a4907f1efa427c81881651f5e2c9413082651b6241a2020c04f21aa1cfc0f4822d09061d240bf80db01f2189c2bf8005023e01dc020814b1756163c2bc805702c638840cd40579ee63de47af800106c206cc21783530202050c04291b10fda1a047a980890a7a1bac7c083ad015e125c02b8f848337013c86a873f00ce031c0f4822d09061d240bf80db01f2189c2bf8005023e01dc020814b1756163c04181631f36040421791b103820ea481c818785da0da420641638106013c86a80f901b605fc0d981631f4e10bc1024163810605040b581e9009e435406d80c700ce10bc0d9806110ae1b4424b868b06a61f7429e839d09f1052e0308165210e3b0481b8f83021610bc1a981b301061b4404288570d16404424f81d70666429a08fc48303d215d40a5821906460a2a020c077000a013c86a873f03d208b42bc80db02fe1d240208187023e0efc11882230dce1ba48ff85810cf21a44380816302ca3d841a982210366145c0eb41638af22eac000858f0b1a04048aa81bf0baa0e843ad8c6e823f061c0f48749009e08b40bf90d501b61cfc2bc800500ee010421080cd01963dec7ad811f02ca17542c7858d02c622d43d2830b221e1f4a0c3c1e90e92013c116817f21aa036c39f8579000a01dc0208421018e15fc31380cd0196120c04180e1030e05940b18e191f2e04048d881bf038240848178cbf094a10320b1c42100c206cc42b86d12362125c24f868b0202058c7d64187884205040308067073e40b40d988570da2127c345909b02c714e429e83530fb9047e03b8141000a013c86a873f03d208b42bf862701b6120c10c8bab22260ce40918165076640b480481b301090386118811f0dc6159c917814b04c2282a020c04f0082059480f8f7520f606cc04180bb877e0dda020cbab0ace02ec0008f591ede01040a140bb8842020c08f901b1f4606cc1024077800a013c86a873f03d208b42bc80f902fe1d2403b80e101763eec7a18fd51fae05945d58f870aea06847e8881f16a608c208fc401008a0efc1b082310dbe0e1205dc067009e435439f80c703d208b40028077023e05945d585730b1e15d407080650afe189c07c80db019a1d24241842f02c6378c7e18f4b1f1a020c0d083531b863f6c1768cbf06d242cc27c853d08361a3414180ba82c701dc217804f21aa1cfc0f4822d000a047c0b28bab0aea16342c780e100ca036c0bf87490baa058c19c8355055a0efc7a280831f7e3d147ec82e51f11058e033804f21aa1cfc06381e9045a05945d585730aea1634002807701c215fc31380f9019a1d242419131197e42cc20d8283017631ec2838c8c823f0384032804f21aa1cfc2bf81e9045a189c07c80db019a032c06387490906019c6f28f4d1fe63f14041842f0baa05ac14c8353023e0bb4061836d082a02ec7f283bf17ba4364620411f86723f7410981b504c2470a070c065009e435439f81e9045a03e406d80cd019605fc3a48c8902be058c606815710722eac2ba858d0a761554070819b03e6061c08f8f8283e7155408f8fb48337155408f9036830f020c0d0855500ca10bc08f8dc32121047e2ea8be918460efc69740e1a03e) (ReplayFast.packedGroup 6 0x1454467434d96ba141c5b842ed8c1e15c4176434181e206b2199ca651a1909f613e90fd11c50bc623e82f086230e2c1884331866232ec2878c7a8663143464c40e186b215440708556864b276428b88c68647144c46243218abe1584094431f81960afa18ec0fb057d0c5e50983138a1a27aa188c55d072602fa17cc62b15a50bd619f83588243048452e416d8bde042c0b642f18c52130a176c4890c150b96028816c806f13a401b424f8abe093a16ec611025e13cc0df84950aae45c416cc73903590b5e656850b12710b5600e80ac855f144c65b42ad96020c2c50642a982d605bc02690c88533143428989dc851f259c4be428d80e62e6205fc611017e068209eca1b06162c32094c13d02510a2e141848f091a0e1c0d5428388ee02fc0d5838f09290a0628b8509126907860f0839912bd09f628a90e6825304a401a42798a2a141c4a1427585aa2212135c50f0a1a31d2134c26b0d9e0c5a132c11b01dd08c645e8515129906e649285151899020e04181b881570c84055422d89ca257a112c1c30a3a148c6294223814e06a2110cd47028f051c2a84219835a069c3a481d502d1081609781ad034e03c40f9c1d502cd077e09a8c2a83b704d488741d991ea142c5a1408981122d220ebc2c10501071e09784f3035a155c39c84948113022459341c1838e069a0dfc159025e13cc2a88e6b034d06e61468c3a803300641cf41b780320da20dac0190681017600c805c835700641124075803201d20a3c019028d068600c8afa833700645e5419180322e8a0c3c0191491054600c815082c70064484414980322a320a1c01905ad047e00c8a5a8203006486c40ff8032140a073c0191719038600c890281b3006487c40d38032430a064c01901b100d600c8034817f0064859408986122a42041c5150a26247203dc12d106501de30982c9017101060208d5c80db16bc053828680830104396406b989e0b6463340698b56106a033c3870919009e1e190548033006488480ff0fca01ea012c5d719be18b200cc019004e1e0a00cc01900ee009c418811b188e132c06980250f2a1e4c3d887910c3211bc316874d0e120404243806708d60dec1c0806b0aee1e62013c06d023e009c03b87c300d21f7c43280830656181c42f407782c60382034c4df09b62092012c35d00ed00663e88019004a01a405f8b1d0c7215cc044859e80d301a43e887f10f62050a036c4ed188d01a60b1830b00d2019c073830b00d203244a5406980ee1f443db80690c720d740a485ad0b5201b20b1c0d30f06047e27484c081131f4400c802500d6022410b40c980ee1f440648019004a047c5e9415b86920d620a5c245047e410208fc35d04fa047c15f406b803200940358212829303242ed82be828701a431c406b8fa200640128b1d0cad01a60358069111101b62fc806d00d62f842cb40bf817e08fc35840b583be02d40ed411f8bc6085a082c3c3206103fe27b8c4681a713cc62340c38b5a1dea041c06d00d601a40a68ccc80ef01dc06980830fbe019c28a876a80cf01a4033812d02cd020e0618c4701a613cc274808280ef01dc06180d314e60414889910101fd04161869113220204063b385150f2503fe3bf851510b5039e3b585150fbd034e62380c31d2201b406980e70f0607bc3bb40e789e61ef428387c081a701dc061830901a613cc070c85b0a0e220a069c0c300ee0c24036878303de003a061c0c30fe6311c27784f70fc2213401340c381a601ac03482fb029a17e48ad8344817f019c3588237015f08ec778409b8b3e044c2cc40898b522f4a03bc7d705ba01dc40986270fad020e03480670e2205ba03bc81d0b82205202ec08901061bec167860900ee04d4175849300ba00d45ca8a22813305fc0b340898df617f488d813505d60834042cbb50b3d020e09a910f0fc501f60d381ad10f2039a03bc2cd0df5015e4918926809f00241f540418d6609aa009c009002d0046212843108564292000c1ab0001002e0058aa713660c2c5f5400b80160c2450e400b95960c344ba400581361142000c1e9009e08b486a873f0c4e15e407c80db019a032c063817f0e92120c033857f000a047c00084cb00ee0e7c005806500220f1400980411fa23efc7a285d50106131c29d8fe680830f1411880e123fe3d0c7a087010a96056a009c421078a004c24e8223075647fc3808041099614f42998f6301c234ba020c15b089a406c2008f588023031c265839f0c4e15e406d80cd019600447e1902b1ebe388424e83610782020c2178223069a17ac81c83a91ffe14cc65f8ba5017e39aa008c0c709960e7c06d80cd0196010400885570a6500462658555002212642168c5310ce0f0442b8fe2808314f42a2853300233fd47c2849d085e020c42b400b80ce013c0f48483045a43540638001099601dc1cf80f9019a032c0059031002214f42a285332141004602790d501f2002c03380c703d208b400080770906132c1cf80cd01960044218853b2141004602790d50e7e07a4116800100ee03e40058feb206206cc3a48f7d01060184002857f0c4e036c0bf848310ae1b448d880850d1603fc080900d03b21f747d7819707660be2005c04f21aa1cfc0f4822d000201dc3a4817f0c4e15fc08f800501f2036c0088f471eba3dc47bb80610366152c60283cb02b61c0437e8c2d0da2)) (q (ReplayFast.packedGroup 6 0xec0ec85f70bc500465ab801081bf037c8ba40dd804e08fc16b875101ba03947ab41878bbe0ad42c6862703720dac01d4113822608ec11f8f0e82273c14123904e81d3176c5e9406980d201f61ae817f01ee1ecc1754027804e0a82034c06900fa03a41ab895081d301a407481130b3e43b430186131afd044e03480e9041a167a074c0e9022608342cc406980d201f40c9859f030e07120dcc763073501a6034807d0aea08942cf406980fa06e431583c906ba488c1d48069038906e603e81b900fa0c8416681f51a4a25746618a8706ba488c1d480691942111c1be80951ef107d6166858f03ea0d721b5d10f05922fbc0b0830086430834166c1930b3d089627b895081330cdc04c419389ee254403ec07d03260bac09883b28327353403e418785d604c487682cd1296061a03ec07d21da252c1b983c906ba180c70e803f06b2064c2fe86090c2636fc15f80cd07ce0c8c1128321046e0daa1abc3df06b901f603e83730c560d5c1ae83a90aad0d5e1f983730c5601f426785ef061f15cc5e942d786ae0b5c187407d87e608341b9862b09f20d7415f80fb00f90b5e33d865507fe104467482d687ff19ec32a86c30d1e1b048d487dd0cda1f246748ffe87e70f241b943df9aee0afa1e4c62b0b3d0ece60090d486e70dcc174859f21da180c70e819e830f0fe41c487e3030d0dce1d9835c81730dcc87280b887670ba41d492230b3e15cc2ba841b033d0ea62cf820d163d0e961238245047e40f21b5cef50b423bba150c36b1e050896122823f2076168481f41c3844a070c1508c6486d73bf41df8efe86c719b41f8411185ce04440b3422f96ae005a0fac22f0b3215cc106857506b20afc06580cd03ea18bc0ec916b0ef50d5e11f8027804e0f341e39052804f009c82b434d9da23b541df8ed283eb07d41dd803a868f3c241df8f0a864326a478042e9845e24da16bc3c31fd50a0621b855084f317342db83bf0b79094e28a85071291093628a8956845f0d745d284f701d205fc0e54219888a328a0fac27106b907664a5910f0592082c0b0822f0601066e3b98784831f0a041d2892882d30ffc28b83c882b310245f8850b121d05460a888e50a0e238a0a8c5150a162b6a09cc8cb0a0e231a078c9110a162fe2050c12f014102f613c82d680f7233428589fe80f301e459b830d133d01e603d825d00f203c427680bd025a331a078c62b01e204e428a8328827301ec1a74129865214541a740f1817a04b40d381ad10f22baa05ec16900f701ec03c8089017a034c1f140bd80f601e404480bd006e0f8a05ec07900f60224279862b02b2093428b81f48113440c1f9407b80f20224094834d00f2022405e812904ba13b4096807b01e2027c10c407b80f618f205ec079011204a412e8079011204a41a6808906ae02f2094c4f3075204d424a837b027204a40ec83cf16ca142c47d413987520542044c1390c56022453d862b2206063a044c0790c560d8c30c83470c5602240c7c321049902f6096892d034e07ec43c825312dd022631584f3220604bc1b18495017a022203cc62b081601e413f80d30315049647f850b16dd02063b78847174e0494099819a80f318ac20a8079083e020203cc079069e1434598830d133101e620a840b031e04d41ab83df08060dac1d9896f00f20ba220fc18f1681105631585b286af186431583568817469c5a740d38ede04d406943e587ca144c2868c9687fb14541fe4347a132324404441698c5629ea078c4ed025a06b40d380f102d2075466d8055015a0d1c27344098a2e142448943b7876e482c3af4151826a0542201c7ad026a0f7c03c871882b316ac12b828307e60e348948159092910063a48a43051105660ac8ef287ff238428488e487fb141c48942838ede1d3c1418caa864f245c28a8bfc8643142c5c140d3871a0c841ef80d30925056689f920f11a902ae0558326814306b4050883302b213cc6cd849487f316ac3dc43f3825e054627991d8801b1aa40a8800c87df45bc3fe81ff144d0f9663c850f19710f8e1c288f70a1223f2190cba70ede0c8442340798c1201e21f0c4f30441093e2ae824e830313cc0c04053856a014a18dc45b184d064e18d819282230bbc08843df88ee2b0a148c1b11bee06cc3218dd282070a4408143dd81d626021e7c4d711d101b603685a312810f262858ad0878b191c20940bd89ae02f21dcc50b16f5097612e85150a0e23f212ecb590a1623e20a4c13504ba2d8a094c9010a162dc203cc2cd025201e40a4427f84fe143466743b7a41632da1d9c76d0a221f9a1d6ca5306b10a6614c89e50a1e27621d5c9a115410ea609a8d6483970d6446a81cb02dd0e962858c70874333f428a90d2838b0714497893a838b145428b8c78834707140d18166873f0a6c0f385a101f9066662e819913723fda157d14f18ea1424656426b84d60abc649439d873a24fc2898932873b145428b8c7e873342bc28a90d0871f23cc28a8b2a870f2c0c59e4325864a2d2c28b88f8864b145428988f686470c9428a8322846322f41188cb686cb0d9440089e481a711e4069407d881a154a033d103025e01f2019c4e908ea019c0d58032870b145c2858b4c86eb0c24479436d8a2223021b5c9010a222df21b4c4f3148d0b6616c855686cb145428688cc849b09344794363965a0c2454b435593ce) (q (ReplayFast.packedGroup 6 0xb5c17f82fb05860b4c08f8bc30e8a0de423983e900da0b4408a85310376064c0e891b101b60322060c1fb0c561abc1c180c1020d091e5da8310847f35540b442298ace18ac2cd41e18c5607062b3859e82b70d94185827c821f218418488e6813f0044033c067176a0eac192831c80cf049404f806703c1027e092809f07c2027c092812f2206069c43c816b099608a4059810f06f60aec0e08358821f18b43a6872511a615bc51e810e813f0494151835904420cac265809f21c2181c18e409f824a027c1518125044213b4265835d053e0d640ad81c1039e046c2a98441069208fc3a682d5048d0d268f88f1c868f482457a42a384a6143415142d5818a210a10fc21f0c710aee0d38a1f092509762fb89f6849b04ac65a41499b120b548904125824a0ee44834125824a09340a4825c849b0aec5c1824d0a160dd215dc1250022097415d81d909e6291c2da83aa82a305441858138864b16d40eccf17021d04960928511064901ee03d851103b10c9628288fc85770c9415d91f516510c9631583470577004415d838511ed0aee15d83090a2e237a15dc5170575086e3ec821a8577237c192830b05761db407f88f283730d240dc8158869b0e64191c30d06450d264a583e281d303a40f743478a2e0ca2198ca9306162642190c9e90ef2259218ec9a506162a92181c2a106b90ba60a9853a83c3078417442f192aa2a720f0c30b03c10ba654a85131525095601882f083af43bc00b843d1c92073c29d84ab0aae18cc30186410bee0d2418084eb0bbe16142ce416384720c0a094c08f02c6456204cc1a9035a0424529402f80ba0264174858d038e075c094831d005e0c440df8158830b07bc2c28bf2805f1574017838b0f1218cc12a8184838f026402e862b063a08e42878383038e056218ec09900ba08ca174c62b059e0ba2188c62b12ee0e0a119cabd0a2608cc32942818502155a175c9c106162ad2071cc090612038a174c09900ba05620b4c169061a1e1a0b4c7bb06161e3a0acc159061205a20dac47509d206d2171c55915710b5e0b0845e840b0c2c51341f394962af204cc1b906ba18ac02482d7013216b415986cd0f72290409781f3220902660dc809905ae02cc1024185830a0c4204cc1b905ae18ac024809906b90b5616a8daa85af18ac0dc804906ba0b5c2d682b30f72290463990f50b5a098430786391b3e101c10f8661000e13ec00b85c900e607948b28df5077a0fc41b88a110cd90b5e31581b900920b5c094835d037218ac024831d0aa6020c1508359067e14ea16bc33107ca16d451242cf8092167204ccb3f023203ec04c42a182ae0a842768bc902dd06e602e835d031e06e459f811901f610dc48642cd82e20fb40b342558c66095405f42cb86460c2c1d0418585a606120dcce95061606e215acb3f22c20462158c47509d218a40ab91f6855705941a042a78676097a127c15709da093a150c4ed02ae05aa094c05d0c560f8c31e82a117ca022409442a1854e017431583e300920eac150830b05550a86150810e854f18ac1f182b1009216b402e860f06b2088431c8d9f25060d240a283ab034e073c15381650db10ac61f180670c790aae4cc850f13210a9e30b8b748547477c54a42a18b6a2a9214dc9cd09ae2782129cce31331093646f850b1531092607b8a4121aa13cc0998494848f29e4571423f985e2e5a071caf709be472a002c0e3000908ee67c8248845f0a6c71941298a1e136202ec92d00b9047608e89b680bb252c008862b0252017403c422d92d214344b2413182620a9a113c30102c2443a0bac61902e908960ed8936834b06943c541d7811e022c06381d683c700a4016847e82630a8c61a82a303c5048e0918131006907d64f1850d13fd078e1528a4e83c3264c289899083b3141446541b980f6141428789da827304e4285851513c5041602983530209014e3788053068d038609a815480d70384035417b82f6347a0c7c92b031d066600d8198815302a407982b08367444c49b4199805a0e6c57f4105904e1f241e6810483273f9c77183c31fdd061e53688d482f72f341258a8482233e4420c40e181c20444660415584a632cc285893c81e30ff4078411186fa0e0464f40e186fe0e0463e4069a15201a206ec24d198101fe3b4885d112e1334437407d872e01fc113851b19c1004603e80dd0e32038417182cb059e0374008816702aa2d12070c92d01bb038406e801109da2f8a070c35d0fc6037400884ed01c103a6272822d06ce0782072c635045d037e041827081bb017449b40d9894208fc0cc40cd836206cc1de864307e1026621b84668107033415f4053879a0f1c83b4011802235440294011825a0042034cc6f188611246314053802204b4029401180ba004202cc2371e0d014e0888358802301f41ae801121da180c074806880230d74008910f05ce0b3c04c8358802301a400881610bbe0ba42ab85db099e2cea008c069056a004402c80d924460ba40b784f90636020a013c83510461fdc3d7877102f620a2008c06900a6176c008864700e62f4a008c069056a016406c80532446177c2ed82e905b600ec27c835902c2009c072801081b315d40dc402790322f4a008c0270a7a329415a90f30696078c3f180dd05560d3414d882701be107406c81cf0021039602c80690bbe0ba40c3859b0aea) (ReplayFast.packedGroup 6 0x13c460f4057808203842c786232246446c2c88195221203541ae8359053e020c06f832b0a72032407981491602015c5e38a7f035a060c1324149842a052428681b515be07f453440d58c460104070858f01a905262828a0081c3188c02081490b2603820a4c6230c1a06ac17a911b06ba166415f80f3151e046e2d58b4681c3446c1db40d5a23608c202cc19302960162051c3890722047a023d0fb02c2054c31382fd068a07b473381430aa9010605191130082011c070910f014701040238d73008e010405180d50ace046c2cf82dd0959046e02380410146159c06a88ed0a2e2b5c2cf83690a2a2b92051c0d5014601040a4804702360b745048507229105260238041014609642859148823b145c0b141018a2a2822051c0a300822ed40e040a381aa448c02080470ace085451c811d06ba0bd40df80e90aa6167c2e982b9020210ec6d5814903e2028c3a483f70b4e0e6c20386390b3645641af8e3d1c5a15e414b86f6823b035418180470082035408e8154832b0c7c449411d89e6046415481530569035606a8041023a0e0c0238eba823b03540208383008e04720c6c96d060e293a06ac11b0082011c06a800f02e72ed4059411d8a0a452208dc0410381035602390cb00832e9406a81b3008103560ed804181aa010416f811b0c1a24dc54780db0b5e029c17a8b468237279428389fe81ab442c02080d509ea036c0b940d58c46446c891893706b2026604c8a8e8157188c2c8806da1fe0584164806c808301042b3862321fe0b2431180d5044d0106020819505be046c2c891090c1a036c14c894f023a25fc4f289f3141e02ac4d6411d8a1a27bc4f089790642047474d872282e7141428689e2823744240b980db0ace085408d417382e6036e06d8307068d05ce15e8567042a08b42868317139a27bc4f091f30896147c822818d208d046e29882bd12d2285c4f989ff1426478c29190468223144446840ef8222118a020c6230c1a159c88584cb2236004410a81ab06ba0d64891819d0082176c5478639049a44cc20340ab858a02aa020c32b053e159c00882152212020c13882bf004603cc0da8041035a06a408d817303760e0452a8ac5175a060c07741bb8ade1c8c39586c90d6e121c2f4846f06322eea020cbb914ce010465c41b5836a150429f9012836b40542a4904c833b00440cac6232236159c02b850d033a06520d5c623223624da0cec56700ae07fc1008a28832b25e410189648327052c77b40af83260e940578eec8327090411b82451df5060e35f86bb058e1b24137818325250616142828903d60a9a055c46f015504e63238195083103ee0a9816e80d301a468c821918dd02ae30e8742808f02ac00d802b008e18ac2b3821701f6351c0dc8d610b3d03ee2b380470156006c0158217129603ec0ad8d47015503ee055808b235e159c02380ab003600ac10b894b018903060748138815702ac00880c10ace03ec019c15102322cfc01984f3086e0ba41544139a26a1d6a07dc0c1018b01ec18588e6818302ac02380c101fe0d7411083590542132c195833f01d2154c28c875b018903a607d80c908b20afa062c0c515ce2bcc4c58acd0702186414a88b8818b0c2c0e489d713de27f41c080e88183030426580c501e20c2c1a340f183ea141428389e4818b04bc66291ae8183011c07880c1185e1d3419983470e4a0c2c1e980c503ea121473840c181e203041858b81142d03c602380b3825e069c8d7874902ce02cc0ea40e98c3222e2055c0ab008e159c07480d500dd03a6055856700662af40748507137503a6055856700662af4184830d0a0e25f2071c20512c5036e8e7917a818330645844033818207dc01982d304562fca060d10301d203040dc40ab8156036c88980e301e1043e186829b09a2334a071c0db0156444c09c40db83b602ae05586af03e6011c55e86190c5a1d3439280db030a15bc1c08aee81b7011c30c830d0c5a1d343928abd15de0e04283828f0add02ae0f080ab06d2043c023862b03c20b7407186af0c32064c0c280da83270b74315838306120c34282897c830b159c1f740ab81560614889834c830b08cc055c0470ace061427980ab03be04d453b8494815706140238567030206e40c084f30436123424a860908ee06ac0f481eb11660534055819c830304bc1a08180830b076c1884139861a04e2028c74921aa014420d4165848a08ea04cc0a7013103e63a491db01f2106a099c33b013104561758309061a260a083c37b117103065e881ef087a13a4724896b00022f8a023c047022a055c27680c1129601bc000816e8183011c08a8303022a18ac2b3816901822af457785b10c2a041a08ac1150022078402381150b52252c0fd910f026a444c099845b21c2178413d8a2a826704cc1ce861512de0712099c3230ec104563158567010a18ac3578619022a2af457781079922041a08ac6af0c32011c2b384f307920b7457784d7022a291c0dc41158c5607ec06dc96f020d01b639f8300808f011c8898224808f078411f862b0ace011c03680c182ae13a40f7859b030a0ec4169811f036a06ac172404783c2011c036cbb505f1011e0f0823f0c5608a43138247176a2bbc357838301c616c406086190c5a147c3a6874b0eb61cc4387832b053a011c083855b079e2e742e2837b09261234099816102ca)))) (q (q (ReplayFast.packedGroup 6 0x2ba006c76f107d002e00582c9001a006402d86010c660b9c0088ccb00de08ac886812307623352006c019001a163401d400d803e0034005803b007e0af400c805b0b1e014c31382c921f60bf40af8b9880a7252c09a82bd0002002427f83390262058402985ee80b7002c01d830f129500ee005801f0082444c09a80bc8067251c6c240198016444c0058019002200cc1a68033003200ec0cf4033801604d400f4019803216ac00f800b00660844105803b007e048c1c4859d00b602a418d405b8016225400f4053821e1d82023c531022605dc02989bc807f08344a5403b8016007c311806d129500ce4a5800a803f443c00540198016007c0068041221e04d41aa8019061a0c9a00cc00b221e04d400c401f8016166488780ab12950036008800b801a2e9400f800b0192141c040400b808200345d2801f0066002c2798283010214240b1403380f608f200fc00b006616b4006860f06b20cfc1ae9123069614f400f81971b5618e406f874904f60fd40a28cdd016a01cc1de868f05e630b41b1401f801600340198359067e16b4891916d0076007c2ae862706ba0acc0518bb501fe0d2c5d28261007e020c3dc820f02fe09ec023814f05e600d41d7858a808f1574307816704a20b8408681a1182e0fd42db83d9256a025a01fc5ad0aea31cc5c5880e803f16b4051841d06b20cfc1ae82b322462ed41a5853d003e050c01f90d50aa609b41fa80b703ae28ac06681dd0b7a07e43458065157e13ea01dcbb5174a1672019c00b001a2e94042400d80b6002c02385ad00d2163401987b900b6002c03a80470c1e00342ae8083041e00ec88180988077055c31480a507620bd401d40a5823e00d45f981b708fa096c0008cdc8067011c006807500b600cc0054099a2760322019c575220600cc2d6860f014e087a034c07500b60b3c023405ba212003201dc47b16be22fc264400d8076003406e838280a734fc4e4403b8c4643fc00684f501b5003e0f3829301f90036023807500a6002c02485ad001a0d74521817f0f710036023807500a6002c024805b013213e4267800d08c61574313860f059a17bc090816f025605041ac82f705de11b44d78083017214c401d81c3214e0304034400d809216b405380a5049a003486a80f7001d00362d680a7027217bc006813306b5003612680a70aba189c2d6860f056612d406280ef00190266023805b0aba01d4029800b0092183c059812f235e44145ca8749147633740d080bf0912020a02dc04700ea0b3c029c00b00ea47341ac91230131011e020804700ea002c02080d501c2014c286805a81c3010430682f504d6037e2d780a7168d035603a82df02e6167a023c07b01aa08f416f850d008d0376282808081932af4504408181022bf2062c60f071200d40a7810b02d50306791909b214605d41e18148814b157431385ad0c1e053c13a816d000210041fc401582b6005203ac075126d007e2d6801f041e029440740b38b5a083c1c987b881470d641ae833f0321020e2d68561041215da03ac2df018a432a02dc2ad1a11014e0598cc0808f037c4f34033805e326a00cc04101b9003e0c2835a8017010400780530c5600cc00584ed02ae01ec03a824f005e006412b82550b5616742bb804900b5002e0198053001e011c005808305ba08ca041c03300a60564005c03300a6011c020807b0b1a0454357862b0016135c007845b0b6230bc87081190e9614643838abc808f014c01980e301e21abc30c862b001e002c26b862d0ea619340238239088e144c2eb90b1157a0a940c085171185011e0198053008201ec007804701062af4283808193760c2489b40478066014c315804100f6003c0a884f3071a02041458cab024e1674169822b008d020e0648180806700cc04180a300a6003c3158049059603ec1ae40a3801e00cc04180530c5601240bd90e10b4a02a4010839121be07c2041c0330c1e014c0ca808306ba0afc0798b47023615cc0e3408380a6003c07f81508067003c0298041006604f4041822106ba0d6417a84cb06560302041c21503720da40a8403380a6003c0208195006608841ae835909960cac060813c8067014c019800e80a7014c041800f174a028c0c08aa88147003c5d2808302aa014c05180c9825e0e3409340a39412141c57e4053810605540078ba5060a032402984ed00ea047400cc58d02ae183c1fc839101462fcc11585850031014e06481550b1a020c0078ba5060a0474041800f02aa2e94070824302620af418285ab001603a41fc81fb225203e4029844108aa175c39e86ad04de024c72f841880a70f1402940e9871a040202dc05b02d50326041800f174a1674182811d060a291c279810081070554007815302960d7417a912301d2154c0648049010614ea064c52f1b5603cc06440fb823213cc12480fb01d105ee870845b0b4a0c6c20b838921bd052e00781530295055600781550082054c5858a85143207f48918bcd1a3e05ec1ae8359053e0cac134415580822e9411e4153974a003a0a5c0ff02a905264e7830b158103c61718309130d038e071830d12c102ce4f3830b15bd01ee196830d06162aca02bc3bb2145003e03d800f061603140598346801f015c00780570166432a070c18d145d01ee07880b300f5037e56f830717f9015e02b82df01b7036c07840d59602) (q (ReplayFast.packedGroup 6 0x61c86482a9003a07340ae4043802200b4510403f80162a6a019c00b04a500be005809f09b1009e00b800b1331005e0058b31060e2a6a009d0ff000713d4003400180ba00040c78b3f0b26003c00c8011000200bc009840d23b6000c2f14013975e00048f685a50c1e177c2f085d90bfe004c00b8027051900062c9804921c2116c2d2860f007e18e412e86010bfe180c000805300be00ca01fc5a50c1e18e4000803e80070cf4001403f88b6169c2ba8c2700aa02a2019c5a7082e2c1413140318c1a184c014402d80160eaa00fc62121aa0074026833702d50036005806705e10026005834e800f002c13f4003802e0a340059138800318cc00080030412097a001c633000239d4019881904da180c2ff85f70c020fdc2d6826100a60e242008c17080e12fc031800305120f640398043080a01c42e681bd045d000e3198e75097e018c130840f04e6173427f82350baa074c2f08a0702fa26c2000c5ff175218cc01985ad04c2000414380b1043a001c2078a43002e01cc27d85c9080e02dc0188df503ca10ac1f885a1052e018407e40018b5a15d457f800300020a145268dd90835000601f80330b5a0984006800924461eac2ba841321de0f5440c826d008a00b400085b7182e13ec19a82790b9a02dc32e83150e2a007a022c4ff1d023a147098e7f238e39f4000806506c20efc6418e4d0dd60ada004c575082643bc911881904da00245d980451d023a1470982911cfe39342bd80ed01750116016803f8e9200c606683f4805b15d420990ef23f6206413683f70e9209e408185cc801b488c8ab8645002e305c27d84ff07ea17240d880eb00121684215800d097d000e2d6857515fe00cc40c826d07ee032c06b81af005a00c477983eb1cbe488c0e7887f082619142db84fb09fe0fd41f886310b92013c5d9800301d601842188bda805b16b42ba8aff041200cc130802d008a488c02d835d007d016e0d780d7019617fc30091570c8a0de400b85c909f613fc1fa8bc310fe10ac0758179073e12fa01fc5752446035c0658aff103209b4319841307aa0dbc02d8069007e21fc3a48c1709f613fc19a86310b9a0fd41a885c2807f20641368575244601a4319803f03a101a606b80cb0a6239240e684970f56476c32e85b7066a32942e683f5084223bc103405b819618cc1fb853d0aa6476c0e6910d0cba13fc19a8ca504f217341fa80b708420f7436240458aea00cc1fb85ad149a106c1ea864507b219742db8c1709f601942178045052e1c7c1fa40338c1e029c02d88330446042408b90bd0236294c2a780d701ca097c019405d8b26012202dc8330446042436683ac801f002c007405980160cba029c60f0aee18d430540479872011c6188a39145d011e50c8c31150900de01b824d025e46bc0d3809d10f239e2020c20d00b900fe00583428077002c4c7403580162a42016c20f041200d2015c00b031100a6005818a804f16940138577224e290c2f040278c8a05fc2f0401f810e0a5c1bb401b813e01e200cc00b00f100565c8853a801f2de42828b850a0e142c5b0808912090036031800e8017002c04880cf001a18cc00b83450022002c067800d0c66024400b83450116023400c91090352005200cc00b019e003404880d1018e022c014801b011e023429d80191a8e0ad409f926307f6435436b87748033002c00680c70036435406880cf0a76024404686310db21a12006c00b001a006400f83a71995007e005800d0032009c5d28041003e0b24015802d03c62292016c00d0016444c0138ba50b3a35840cd402b803200340058041004e2e9400f81df026a13cc2ba8494804f0034164802b0082002c00c802d003e229431380d100ee078c006800b0036031c86a80191afa2d9c88988ab059203440ef813501a605c423283db004e0bb4082402d8056189c00c800b001a0b2430980d1018e006c02081db0b220b0423490d500ee163c00d881111520414417402b80160344067800d00320e9c88982c9018e01046d482fd0c46007c6be8b6701a2033c0638da9074e006c04790d5005601fc27c859d1072174c023402b803e35f4455808b011a04d406981a501b20f6c1868780803f1e6c408830d11410066008800d801a002c0208019003e164c0154019801a002c020801f0056163c00c402b82d2206a00fc7c70f360c1c408400d807e007c2c7800d060600ac005808d01a2033c00a80e70bb900561818015005700ec005400d801600a400d803f003e16340068d47005604fc2c7805305961574313860f00160344063802d00361fec86a83b501ea059c2c582bf1819014e45788b70b6a22ea015c58d01a2031c3b7846702310036005808b011a06a401f801f0b1e0054005800d007d007e00580d1019e031c6d4802b02ae0c0c0a68537003d00ae005803f011a431c045801b011e00ac00c8d550b26084c0298d471ac200bc42287ff0faa22bc3d387810f6a025412581fd1ec9014e01f800b01a2033c0638da9003600ac6aa821300a6164c024801480a7164c00580d1019e031c00d876f005e14ec86a87a700fa016200cc59d001600fc063801b21aa030c00c403f801601043e3879b061622843118d6f05be223428688528077033c158401f805a00a400d802b1b9e335200cc0c701a2033c6d4801b005600643d1879f0b821ea200cc2bf0426) (ReplayFast.packedGroup 5 0x39140148147099d013627c85f10bda1834309800b00522fec2a9835905720f5c094401b806a18dc049860f0c22006c1ca8139009e005c521804d078e0144133803f1c81014601f8e72809b35141338d3c8037024c01a8637009a006c09c8051009d006e307860d0c2201ac005801b055d014602680930c6e014401f841a80a3005c1e083c304c2183c306861100d606e402882671c8a0aac69e40519cee0aac6a2404f9c72099c736404d9c6a099c73440438c22183c31b81990bb901063078613001900fe307860d189500d6018803500161f8a01dc00d008e390201bc63700a100d6308800709da051a011c00d008d005e007803a80273bac011400f802e003c1868013001600dc5934017802e0096032801d000d005e009805f0069004e009801d002e00fc0144017802e003c186802500ba04b438c81ad034e1d240d18bc0804b004400591ef22020e3a00bc01d002700940098065000d004e0208013002d01060218025806e003c005802f061a009459c8059166201242888052806f004401f40258016019c03080250022018c026800f0a1e001c2888331006e237a012c06100ce002c014800f009e0c340208615166228d422584df054a0092033c00b00ce0044006805f1546007c1a3406780c20164017800e80cb446c09a86a480c3002c0038013170e446c2dd861f16fd017e026801300be0b6c00e8026809b013416d803e803f13d400f40138a0a004a01fc061007e002c110801f00260194285890480cb0884005830b0a16237a030c03f003e018201fc003007e0186009850500c500fe01f830b0026002c032403f8026002c01f84f300c100fe0098505007d0196279850716c1018e0058033170901862838a948027002c009805f16f20c2c0088a9880bf000c00f401380162cbc186800f00262dbc02f8d6e8027002c597830d001e0c1c54c80130bfa0b9c09a8060802714f400940618a1a2d6202fc05f0c3e01842dd85fd0bee002c3068b77165e0c1c54c871911fa145c46c8b4c800713dc001406180162dca02fc00b16f5011627b801e8087000c00f402f800e002c04f804f0c2a0494881802f173e09dc02f81fb020d00be005862b013e00bc31580dc803f1884885835903960d7407b801e805b010c5098111005a010c509812f062500b60168a2119ca018a016c02d00c2011451080630276329c17340638086001a022c04500222712030c8d10a16281a02fc00b21590176005812480b7002c18e40558c323242029c00b065100ae0058594801b0034015404f80160e1a026c00b2315010e00e8a2100862714022c00b2155010e021801da21213dc5d285570aa2))) (q (ReplayFast.packedGroup 4 0x42da802c80030034315800f00120004024836d006500360088018801300a4006801b001100a6092812f005200bc09284f3026e028416c4029801a18ac02c400d8022003200dc5070035008e285801a8043141400dc00b001e265a00ad2130c1213d488181bf0e660a0400a400580620d74002860f0c1a184c01f859f0072085401d860f0c26085430680f714861d2401b801a800b00fc01a80050c1e183430886370c26167c01c8215004204e41ca801b8036008c025401b8036005c01a860f0c1a184452b8a6314be298402a8a58800b006c00b80350c1e18343088613007e0104755880b07a20e5475783f70b3e13e42e980390a7a085471c8029084a00f40024041807e006c00b860f0c1a184430983c707863a7c2cf839500720fdc10a802902ca390200dc60f0c26098410a801b04c2005c307860d0c2200fc02080f714861d2401b8d831b1e01ac1e581b90556364a020c261003600fc014860f0c1a184c01dc0231a7900a600b80350c1e184431b80211b1e0f1c1e68d871b0604e41ca40218c1e1834309803b002e183c3068613078e0f341e88021004638e2010c0f3006a183430886370c8e205c2098ea3015a13e401088770aa5006e01f801b04c200d4307860d0c22167c2cd804d04c2010c01a860f0c1a18443098041008e) (q (ReplayFast.packedGroup 3 0x54011800d001e009c004851f0026008458f8838800b002c00f80110bee0012011c00f1339007e007801d005a16d44cf4013804a004c02b401b803e008c04d40138036004a013c01b004d009600d8eea8003188400040238b220002010c01b1319007e2c78000802b003c0058994800f000400d80070032007c01180150042009a011c00f0016008c46040078002120422e8006803f003c00589928007000c000401d80360064015401b8036001c02280008037007c0004019804a000200bc01d0001004687f80018016003c000400d8746005a004c4d3002d00064d1800b0001001600287e88003003402d800f03b2) (ReplayFast.packedGroup 0 0x6001c00d80010016001400e8019002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39094 : (runProg 6 (evenMask 217) (s39094,get4 s39094 0) p39094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h46 h55 h64 h76 h80 h84 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39094 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4428,Z7332,(R u1 Z4 1)⟩,⟨Z879,(R (R Z5166 u84 84) u109 109),Z879,Z879⟩,⟨Z1937,Z5614,Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z6272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z194,(R Z4640 u109 109),Z7714,Z194⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,(R Z5717 u109 109),Z2136,Z2136⟩,⟨Z3430,Z6508,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R Z4960 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),Z5397,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2310,Z2310⟩,⟨Z3691,Z6812,Z3691,Z3691⟩⟩,⟨⟨Z620,(R Z5082 u84 84),Z620,Z620⟩,⟨Z1726,(R (R Z5490 u27 27) u117 117),Z1726,Z1726⟩,⟨(R u116 Z2647 116),Z6068,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4116,Z7022,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4469 u100 100),(R Z7453 u80 80),(R u65 Z23 65)⟩,⟨(R Z938 u27 27),(R Z5190 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),(R Z5634 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z6332 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z290,Z4688,Z7824,Z290⟩,⟨Z1187,(R Z5324 u27 27),Z1187,Z1187⟩,⟨Z2210,(R Z5748 u117 117),Z2210,Z2210⟩,⟨Z3506,Z6612,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4994 u100 100) u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1495 u94 94),(R (R Z5427 u27 27) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2408,(R Z5863 u117 117),Z2408,Z2408⟩,⟨Z3763,Z6875,Z3763,Z3763⟩⟩,⟨⟨Z663,(R (R Z5099 u27 27) u84 84),Z663,Z663⟩,⟨Z1765,(R Z5517 u117 117),Z1765,Z1765⟩,⟨(R u55 Z2735 55),Z6114,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨(R (R Z4173 u84 84) u117 117),Z7119,(R (R Z4173 u84 84) u117 117),(R (R Z4173 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4528,Z7498,(R u1 Z40 1)⟩,⟨(R u28 Z981 28),Z5222,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2030,(R Z5660 u100 100),Z2030,Z2030⟩,⟨Z3319,Z6382,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4906 u27 27) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5354 u100 100),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2237,Z5777,Z2237,Z2237⟩,⟨Z3581,Z6676,Z3581,Z3581⟩⟩,⟨⟨Z493,(R Z5029 u109 109),Z493,Z493⟩,⟨(R Z1600 u87 87),(R (R Z5445 u27 27) u100 100),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u46 Z2458 46),Z5978,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3830,(R Z6902 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z723 7),(R Z5122 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,(R (R Z5562 u109 109) u117 117),Z1820,Z1820⟩,⟨(R u55 Z2836 55),(R Z6174 u80 80),(R u55 Z2836 55),(R u55 Z2836 55)⟩,⟨(R Z4282 u109 109),(R Z7195 u80 80),(R Z4282 u109 109),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4590 u109 109),Z7635,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5264 u117 117),Z1076,Z1076⟩,⟨Z2076,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2076,Z2076⟩,⟨Z3376,Z6438,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),Z4941,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5378 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),(R Z5816 u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3642,Z6757,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z576 76),(R Z5057 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R Z5471 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6016,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3883,(R Z6942 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z811,(R Z5148 u84 84),Z811,Z811⟩,⟨Z1893,(R Z5589 u100 100),Z1893,Z1893⟩,⟨(R (R Z2928 u119 119) u128 128),Z6214,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,⟨(R Z4334 u27 27),Z7266,(R Z4334 u27 27),(R Z4334 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4441,Z7373,(R u1 Z10 1)⟩,⟨Z897,(R (R Z5170 u84 84) u109 109),Z897,Z897⟩,⟨Z1956,Z5618,Z1956,Z1956⟩,⟨(R u121 Z2963 121),(R Z6294 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4648 u109 109) u127 127),Z7727,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5309 u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,(R Z5727 u109 109),Z2164,Z2164⟩,⟨Z3446,Z6524,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),Z4968,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1407 28),(R Z5402 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5841,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3708,Z6831,Z3708,Z3708⟩⟩,⟨⟨Z628,(R Z5086 u84 84),Z628,Z628⟩,⟨Z1744,(R Z5497 u27 27),Z1744,Z1744⟩,⟨Z2659,Z6076,Z2659,Z2659⟩,⟨(R (R Z4130 u27 27) u84 84),Z7045,(R (R Z4130 u27 27) u84 84),(R (R Z4130 u27 27) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4484 u100 100) u109 109),(R Z7461 u80 80),(R u65 Z28 65)⟩,⟨(R Z943 u27 27),Z5198,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6350,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z294,(R Z4706 u127 127),Z294,Z294⟩,⟨Z1200,Z5341,Z1200,Z1200⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z3522,Z6632,Z3522,Z3522⟩⟩,⟨⟨Z476,Z5002,Z476,Z476⟩,⟨Z1499,(R Z5432 u27 27),Z1499,Z1499⟩,⟨Z2425,Z5954,Z2425,Z2425⟩,⟨Z3780,(R Z6886 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5106 u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1789,(R Z5522 u100 100),Z1789,Z1789⟩,⟨(R u126 Z2813 126),Z6128,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4188 u84 84) u127 127),Z7124,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,Z7539,(R u1 Z44 1)⟩,⟨Z1023,(R Z5239 u109 109),Z1023,Z1023⟩,⟨Z2044,(R (R Z5664 u100 100) u109 109),Z2044,Z2044⟩,⟨Z3326,Z6392,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z319 71),(R Z4912 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),(R Z5360 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R Z5789 u109 109),Z2241,Z2241⟩,⟨Z3589,Z6692,Z3589,Z3589⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5034 u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5452 u27 27) u100 100),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u46 Z2469 46),Z5988,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3854,Z6911,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5126 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5568 u117 117),Z1827,Z1827⟩,⟨(R u55 Z2842 55),Z6182,(R u55 Z2842 55),(R u55 Z2842 55)⟩,⟨Z4294,Z7224,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,Z7668,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5271,Z1088,Z1088⟩,⟨(R Z2081 u100 100),(R (R Z5698 u100 100) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3384,Z6462,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),Z4946,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1339 u94 94),(R Z5382 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2272 76),(R Z5820 u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3649,(R Z6786 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5066 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5477 u27 27) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6032,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R Z4052 u84 84),Z6975,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5152 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z5595 u100 100),Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z6234 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4346 u27 27),Z7272,(R Z4346 u27 27),(R Z4346 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4448,Z7388,(R u1 Z15 1)⟩,⟨Z910,(R (R Z5174 u84 84) u117 117),Z910,Z910⟩,⟨Z1966,(R Z5624 u127 127),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6304 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4655,Z7787,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5315 u27 27) u100 100),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2186,(R (R Z5731 u109 109) u127 127),Z2186,Z2186⟩,⟨Z3472,Z6584,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4981,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5412 u117 117),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5846 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3721,Z6856,Z3721,Z3721⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5091 u27 27) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1757,(R (R Z5504 u27 27) u117 117),Z1757,Z1757⟩,⟨(R u116 Z2697 116),Z6084,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7056,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4494 u100 100),(R Z7469 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5207 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5648 u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6360,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4720 u117 117) u127 127),Z298,Z298⟩,⟨Z1207,Z5345,Z1207,Z1207⟩,⟨Z2223,(R Z5765 u109 109),Z2223,Z2223⟩,⟨Z3531,Z6640,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z480 76),Z5010,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1569,(R Z5436 u27 27),Z1569,Z1569⟩,⟨(R (R Z2448 u109 109) u127 127),Z5962,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3803,Z6890,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z707 7),(R Z5112 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R (R Z5531 u100 100) u127 127),Z1805,Z1805⟩,⟨(R Z2821 u117 117),Z6144,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4214,Z7154,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4566,Z7585,(R u65 Z65 65)⟩,⟨Z1047,(R Z5246 u127 127),Z1047,Z1047⟩,⟨Z2054,(R (R Z5672 u100 100) u109 109),Z2054,Z2054⟩,⟨Z3352,Z6418,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R Z4918 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z5365 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z5794 u109 109),Z2245,Z2245⟩,⟨Z3596,Z6723,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z523 76),(R Z5038 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1614,(R Z5459 u27 27),Z1614,Z1614⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6000,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3861,Z6920,Z3861,Z3861⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5131 u84 84) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1836,(R Z5577 u117 117),Z1836,Z1836⟩,⟨(R u55 Z2851 55),Z6190,(R u55 Z2851 55),(R u55 Z2851 55)⟩,⟨Z4302,Z7240,Z4302,Z4302⟩⟩⟩,⟨⟨⟨Z157,(R Z4618 u127 127),Z7698,Z157⟩,⟨Z1103,(R Z5284 u127 127),Z1103,Z1103⟩,⟨(R u57 Z2095 57),(R Z5709 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,Z6472,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z4952 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,Z5388,Z1381,Z1381⟩,⟨Z2280,(R Z5825 u109 109),Z2280,Z2280⟩,⟨Z3663,Z6795,Z3663,Z3663⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z5073 u27 27) u84 84),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u65 Z1700 65),(R (R Z5482 u27 27) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,(R Z6042 u80 80),Z2596,Z2596⟩,⟨(R Z4076 u100 100),Z6985,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5157 u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5600 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6244,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4362 u27 27),Z7278,(R Z4362 u27 27),(R Z4362 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4458,(R Z7435 u80 80),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z5181 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1975 u110 110),(R Z5629 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3021 57),(R Z6320 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z269,(R Z4670 u127 127),Z7809,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5319 u27 27) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z5735,Z2194,Z2194⟩,⟨Z3500,Z6602,Z3500,Z3500⟩⟩,⟨⟨Z436,(R Z4987 u117 117),Z436,Z436⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5417 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z5850,Z2401,Z2401⟩,⟨Z3738,Z6864,Z3738,Z3738⟩⟩,⟨⟨Z653,(R (R Z5095 u27 27) u84 84),Z653,Z653⟩,⟨(R Z1761 u100 100),(R (R Z5508 u27 27) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6104,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨(R Z4166 u84 84),(R Z7075 u80 80),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4502 u100 100),(R Z7480 u80 80),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5214 u27 27) u109 109),Z973,Z973⟩,⟨(R u71 Z2016 71),(R Z5652 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6374,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4730 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,Z5349,Z1228,Z1228⟩,⟨Z2232,(R Z5770 u117 117),Z2232,Z2232⟩,⟨Z3550,Z6658,Z3550,Z3550⟩⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨(R Z1579 u27 27),(R Z5440 u27 27),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2452 u127 127),(R Z5970 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3824,Z6895,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z716 7),(R Z5118 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u100 100),Z5544,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u55 Z2829 55),Z6154,(R u55 Z2829 55),(R u55 Z2829 55)⟩,⟨Z4262,Z7179,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4578,Z7615,(R u65 Z69 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5259,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2064,(R (R Z5680 u100 100) u109 109),Z2064,Z2064⟩,⟨Z3359,Z6428,Z3359,Z3359⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4924,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,Z5800,Z2253,Z2253⟩,⟨Z3611,(R Z6733 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z531,(R Z5047 u117 117),Z531,Z531⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5465 u27 27) u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3875,(R Z6935 u80 80),Z3875,Z3875⟩⟩,⟨⟨(R Z780 u12 12),(R Z5138 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1877,(R (R Z5583 u117 117) u127 127),Z1877,Z1877⟩,⟨(R u116 Z2916 116),Z6204,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4319 u27 27),Z7257,(R Z4319 u27 27),(R Z4319 u27 27)⟩⟩⟩,⟨⟨⟨Z164,(R Z4631 u109 109),Z7707,Z164⟩,⟨Z1109,(R Z5289 u109 109),Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5713 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z6480,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R Z4956 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R (R Z5393 u109 109) u117 117),Z1387,Z1387⟩,⟨(R Z2289 u100 100),(R Z5830 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3670,Z6806,Z3670,Z3670⟩⟩,⟨⟨Z606,(R Z5078 u84 84),Z606,Z606⟩,⟨Z1706,(R (R Z5486 u27 27) u109 109),Z1706,Z1706⟩,⟨Z2613,Z6050,Z2613,Z2613⟩,⟨Z4103,Z7011,Z4103,Z4103⟩⟩,⟨⟨Z859,(R Z5162 u84 84),Z859,Z859⟩,⟨Z1925,(R Z5609 u109 109),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6260,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4392 u109 109),(R Z7295 u80 80),(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4430,Z7336,(R u1 Z5 1)⟩,⟨Z882,(R (R Z5167 u84 84) u109 109),Z882,Z882⟩,⟨(R Z1947 u54 54),Z5615,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2960 121),Z6276,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4642 u109 109),Z7715,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5297 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨Z3441,Z6512,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4962 u27 27) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),(R Z5399 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2321 u61 61),(R Z5835 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3692,Z6813,Z3692,Z3692⟩⟩,⟨⟨Z621,(R Z5083 u84 84),Z621,Z621⟩,⟨Z1729,(R Z5491 u27 27),Z1729,Z1729⟩,⟨(R u116 Z2648 116),Z6070,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z4118 u127 127),Z7027,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4472 u100 100),(R Z7454 u80 80),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5191 u84 84) u127 127),Z940,Z940⟩,⟨(R u7 Z1986 7),Z5635,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z6334 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,(R Z4695 u117 117),Z7827,Z291⟩,⟨Z1193,(R Z5325 u27 27),Z1193,Z1193⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨Z3517,Z6614,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z469 76),(R Z4995 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1496 u94 94),(R Z5428 u27 27),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2413,Z5866,Z2413,Z2413⟩,⟨Z3775,Z6878,Z3775,Z3775⟩⟩,⟨⟨Z683,(R (R Z5100 u27 27) u84 84),Z683,Z683⟩,⟨Z1773,Z5518,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z6116,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7120,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4535,Z7514,(R u1 Z41 1)⟩,⟨Z982,(R Z5231 u117 117),Z982,Z982⟩,⟨Z2035,(R Z5661 u100 100),Z2035,Z2035⟩,⟨Z3320,Z6384,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z316 7),(R Z4908 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5355 u100 100) u109 109),Z1235,Z1235⟩,⟨Z2238,(R Z5784 u117 117),Z2238,Z2238⟩,⟨Z3583,Z6678,Z3583,Z3583⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5030 u109 109),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R Z5446 u27 27) u100 100) u109 109),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2459,Z5980,Z2459,Z2459⟩,⟨Z3833,Z6906,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5123 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z5563 u109 109),Z1822,Z1822⟩,⟨(R u55 Z2837 55),(R Z6176 u80 80),(R u55 Z2837 55),(R u55 Z2837 55)⟩,⟨Z4286,(R Z7197 u80 80),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4592 u109 109),Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨(R Z2077 u100 100),(R Z5691 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3378,Z6440,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),Z4942,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨(R Z2267 u12 12),(R Z5817 u109 109),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3644,Z6761,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z581 76),(R Z5060 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),(R (R Z5472 u27 27) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3885,(R Z6943 u80 80),Z3885,Z3885⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5149 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,(R (R Z5590 u100 100) u109 109),Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6216,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4340 u27 27) u109 109),Z7267,(R (R Z4340 u27 27) u109 109),(R (R Z4340 u27 27) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4442,Z7377,(R u1 Z12 1)⟩,⟨Z899,(R (R (R Z5171 u84 84) u109 109) u127 127),Z899,Z899⟩,⟨Z1957,(R Z5621 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6296 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,Z7769,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5310,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R (R Z5728 u109 109) u117 117),Z2171,Z2171⟩,⟨Z3469,Z6572,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),(R Z4971 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1409 28),Z5406,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5843 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3712,Z6832,Z3712,Z3712⟩⟩,⟨⟨Z631,(R (R Z5087 u84 84) u127 127),Z631,Z631⟩,⟨Z1746,(R (R Z5499 u27 27) u117 117),Z1746,Z1746⟩,⟨(R Z2665 u119 119),Z6078,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨(R Z4136 u84 84),Z7046,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4486 u100 100),(R Z7463 u80 80),(R u65 Z29 65)⟩,⟨Z958,(R Z5200 u109 109),Z958,Z958⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5643 u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3071,Z6352,Z3071,Z3071⟩⟩,⟨⟨Z295,(R Z4707 u127 127),Z295,Z295⟩,⟨Z1203,Z5342,Z1203,Z1203⟩,⟨Z2220,(R Z5761 u109 109),Z2220,Z2220⟩,⟨Z3524,Z6634,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z477 76),(R Z5004 u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,(R Z5433 u27 27),Z1553,Z1553⟩,⟨Z2426,Z5956,Z2426,Z2426⟩,⟨Z3782,Z6887,Z3782,Z3782⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5107 u84 84) u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1790,(R (R Z5524 u100 100) u109 109),Z1790,Z1790⟩,⟨(R u126 Z2815 126),Z6136,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4201,Z7145,Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4560 u109 109),Z7543,(R u65 Z62 65)⟩,⟨Z1032,Z5240,Z1032,Z1032⟩,⟨Z2047,(R Z5665 u100 100),Z2047,Z2047⟩,⟨Z3328,Z6404,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4913 u84 84) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),(R Z5361 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z5791 u109 109),Z2242,Z2242⟩,⟨Z3591,Z6713,Z3591,Z3591⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5035 u109 109) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1606,(R Z5454 u27 27),Z1606,Z1606⟩,⟨Z2472,Z5994,Z2472,Z2472⟩,⟨Z3858,Z6912,Z3858,Z3858⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5127 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R Z5571 u127 127),Z1829,Z1829⟩,⟨(R u55 Z2848 55),Z6184,(R u55 Z2848 55),(R u55 Z2848 55)⟩,⟨Z4295,Z7227,Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4603,Z7669,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5275,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2082 u100 100),(R (R Z5701 u100 100) u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3385,Z6464,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),(R Z4948 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5383,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2274,(R Z5821 u109 109),Z2274,Z2274⟩,⟨Z3651,(R Z6788 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z5069 u84 84) u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R Z5479 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6036,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R Z4062 u27 27),Z6976,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5154 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5596 u100 100),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6236 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4350 u27 27),Z7273,(R Z4350 u27 27),(R Z4350 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4450,(R Z7406 u80 80),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z5175 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1971 u110 110),(R Z5625 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6308 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z247,Z4662,Z7798,Z247⟩,⟨(R u7 Z1141 7),(R Z5316 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),Z5732,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3473,Z6586,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z428 65),(R Z4983 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5413 u117 117),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5847 u117 117),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3722,Z6858,Z3722,Z3722⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5092 u27 27) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1758,(R (R (R Z5505 u27 27) u117 117) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2703 116),Z6086,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4150 u84 84),(R Z7069 u80 80),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4495 u100 100),(R Z7470 u80 80),(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R Z5208 u27 27),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2007 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6368,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4722,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1222,Z5346,Z1222,Z1222⟩,⟨Z2224,(R Z5766 u109 109),Z2224,Z2224⟩,⟨Z3534,Z6644,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z481 76),(R Z5011 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1574 u27 27),(R Z5437 u27 27),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2449 u109 109),Z5964,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3805,Z6892,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5115 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1808,Z5537,Z1808,Z1808⟩,⟨(R u55 Z2826 55),Z6146,(R u55 Z2826 55),(R u55 Z2826 55)⟩,⟨Z4235,Z7158,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4568,Z7605,(R u65 Z66 65)⟩,⟨Z1049,(R Z5248 u100 100),Z1049,Z1049⟩,⟨Z2055,(R Z5673 u100 100),Z2055,Z2055⟩,⟨Z3353,Z6420,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R Z4919 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R (R Z5795 u109 109) u127 127),Z2247,Z2247⟩,⟨Z3606,Z6724,Z3606,Z3606⟩⟩,⟨⟨(R u76 Z525 76),Z5040,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1623 28),(R (R Z5460 u27 27) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6002,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3862,Z6927,Z3862,Z3862⟩⟩,⟨⟨Z773,(R (R (R Z5134 u84 84) u100 100) u117 117),Z773,Z773⟩,⟨(R Z1839 u52 52),Z5578,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2878,Z6192,Z2878,Z2878⟩,⟨Z4303,Z7241,Z4303,Z4303⟩⟩⟩,⟨⟨⟨Z160,(R Z4619 u127 127),Z7700,Z160⟩,⟨Z1105,(R Z5285 u109 109),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z5710,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z6474,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z363 71),(R Z4953 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5389 u127 127),Z1384,Z1384⟩,⟨(R u76 Z2281 76),(R (R Z5827 u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3665,Z6799,Z3665,Z3665⟩⟩,⟨⟨Z599,(R Z5075 u84 84),Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5483 u27 27) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),(R Z6044 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4080,Z6987,Z4080,Z4080⟩⟩,⟨⟨(R u65 Z853 65),(R Z5158 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5601,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2952 121),Z6246,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4366 u27 27) u127 127),Z7283,(R (R Z4366 u27 27) u127 127),(R (R Z4366 u27 27) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4464,(R Z7436 u80 80),(R u65 Z20 65)⟩,⟨Z915,(R (R Z5182 u84 84) u127 127),Z915,Z915⟩,⟨(R Z1976 u110 110),(R Z5630 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3030 57),(R Z6324 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z270,(R Z4672 u127 127),Z7812,Z270⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5320 u27 27),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2196,Z5736,Z2196,Z2196⟩,⟨Z3501,Z6604,Z3501,Z3501⟩⟩,⟨⟨Z440,Z4989,Z440,Z440⟩,⟨Z1484,(R Z5418 u27 27),Z1484,Z1484⟩,⟨Z2402,(R Z5851 u127 127),Z2402,Z2402⟩,⟨Z3754,Z6865,Z3754,Z3754⟩⟩,⟨⟨Z654,(R (R Z5096 u27 27) u84 84),Z654,Z654⟩,⟨(R Z1762 u100 100),Z5512,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6108,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨(R Z4168 u84 84),(R Z7077 u80 80),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4510 u100 100) u127 127),Z7489,(R u1 Z37 1)⟩,⟨(R u28 Z975 28),(R Z5215 u27 27),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),(R Z5653 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u55 Z3231 55),Z6376,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4732 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5350,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2233,Z5771,Z2233,Z2233⟩,⟨Z3563,Z6660,Z3563,Z3563⟩⟩,⟨⟨Z485,(R Z5017 u117 117),Z485,Z485⟩,⟨Z1580,(R Z5441 u27 27),Z1580,Z1580⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5972 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3825,Z6896,Z3825,Z3825⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u100 100),Z5552,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u55 Z2830 55),Z6160,(R u55 Z2830 55),(R u55 Z2830 55)⟩,⟨Z4264,(R Z7191 u80 80),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4582,Z7624,(R u65 Z70 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5260 u109 109),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2070,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2070,Z2070⟩,⟨Z3372,Z6430,Z3372,Z3372⟩⟩,⟨⟨Z334,Z4931,Z334,Z334⟩,⟨Z1288,(R Z5374 u109 109),Z1288,Z1288⟩,⟨Z2254,(R Z5810 u127 127),Z2254,Z2254⟩,⟨Z3613,Z6748,Z3613,Z3613⟩⟩,⟨⟨Z535,(R Z5050 u127 127),Z535,Z535⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5466 u27 27),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6010,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3880,(R Z6938 u80 80),Z3880,Z3880⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5140 u84 84) u109 109),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1879,(R Z5585 u127 127),Z1879,Z1879⟩,⟨(R u116 Z2917 116),Z6206,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4320 u27 27),Z7260,(R Z4320 u27 27),(R Z4320 u27 27)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4632 u109 109),Z7708,(R Z165 u12 12)⟩,⟨Z1114,(R Z5290 u109 109),Z1114,Z1114⟩,⟨(R u121 Z2123 121),Z5714,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3425,Z6484,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z370 71),(R Z4957 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1388 u92 92),(R Z5394 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2297 46),(R (R Z5831 u109 109) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3671,Z6807,Z3671,Z3671⟩⟩,⟨⟨Z609,(R Z5079 u84 84),Z609,Z609⟩,⟨Z1712,(R (R (R Z5487 u27 27) u109 109) u127 127),Z1712,Z1712⟩,⟨(R u55 Z2632 55),Z6052,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z4104,Z7012,Z4104,Z4104⟩⟩,⟨⟨Z864,(R Z5163 u84 84),Z864,Z864⟩,⟨(R u46 Z1926 46),Z5610,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2956 121),Z6262,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4405 u117 117),(R Z7298 u80 80),(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4434,Z7346,(R u1 Z6 1)⟩,⟨Z885,(R (R (R Z5168 u84 84) u109 109) u117 117),Z885,Z885⟩,⟨Z1951,(R Z5616 u127 127),Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4644 u109 109),Z7719,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),Z5301,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2154 46),(R Z5725 u109 109),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3443,Z6516,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z4964 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z5400,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5836 u109 109) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3696,Z6814,Z3696,Z3696⟩⟩,⟨⟨Z623,(R (R Z5084 u84 84) u117 117),Z623,Z623⟩,⟨Z1735,(R Z5492 u27 27),Z1735,Z1735⟩,⟨(R u116 Z2649 116),Z6072,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4124 u84 84),Z7028,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4474 u100 100),(R Z7456 u80 80),(R u65 Z26 65)⟩,⟨(R Z941 u27 27),(R (R Z5192 u84 84) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5636,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z3058 121),(R Z6338 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z292,Z4699,Z7834,Z292⟩,⟨Z1195,(R (R Z5326 u27 27) u127 127),Z1195,Z1195⟩,⟨Z2216,(R Z5753 u109 109),Z2216,Z2216⟩,⟨Z3519,Z6616,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4998 u100 100) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1497 u94 94),(R (R Z5430 u27 27) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2417,(R Z5869 u117 117),Z2417,Z2417⟩,⟨Z3776,Z6884,Z3776,Z3776⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5101 u27 27) u84 84) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨(R u126 Z2809 126),Z6120,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4179 u84 84),Z7121,(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,Z7517,(R u1 Z42 1)⟩,⟨(R u28 Z984 28),(R Z5234 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2041,(R (R Z5662 u100 100) u127 127),Z2041,Z2041⟩,⟨Z3322,Z6386,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),(R Z4910 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5356 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z5786,Z2239,Z2239⟩,⟨Z3585,Z6680,Z3585,Z3585⟩⟩,⟨⟨(R Z515 u12 12),(R Z5031 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5447 u27 27) u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2461,Z5982,Z2461,Z2461⟩,⟨Z3835,Z6909,Z3835,Z3835⟩⟩,⟨⟨(R u71 Z742 71),(R Z5124 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R (R Z5565 u109 109) u127 127),Z1823,Z1823⟩,⟨(R u55 Z2839 55),Z6178,(R u55 Z2839 55),(R u55 Z2839 55)⟩,⟨Z4290,(R Z7198 u80 80),Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4594,Z7638,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5269 u109 109),Z1079,Z1079⟩,⟨(R Z2078 u100 100),(R (R Z5692 u100 100) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3380,Z6452,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z339 7),(R Z4944 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5380,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2269,(R Z5818 u109 109),Z2269,Z2269⟩,⟨Z3645,(R Z6764 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z587 76),(R Z5063 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R (R Z5473 u27 27) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3886,Z6947,Z3886,Z3886⟩⟩,⟨⟨(R u1 Z817 1),(R Z5150 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R Z5591 u100 100),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z6220,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4342 u27 27),Z7268,(R Z4342 u27 27),(R Z4342 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4443,Z7378,(R u1 Z13 1)⟩,⟨Z908,(R Z5172 u84 84),Z908,Z908⟩,⟨Z1962,Z5622,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6300 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4652,Z7777,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5312 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),(R Z5729 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3470,Z6576,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),(R Z4975 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1412 28),(R Z5407 u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5844,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3713,Z6834,Z3713,Z3713⟩⟩,⟨⟨Z646,(R (R Z5089 u27 27) u84 84),Z646,Z646⟩,⟨Z1755,(R Z5500 u27 27),Z1755,Z1755⟩,⟨(R u116 Z2693 116),Z6080,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4139 u84 84),Z7048,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4487 u100 100),(R Z7464 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5201,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z5644,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6354,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R Z4714 u117 117),Z296,Z296⟩,⟨Z1205,Z5343,Z1205,Z1205⟩,⟨Z2221,(R Z5762 u109 109),Z2221,Z2221⟩,⟨Z3528,Z6636,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z478 76),Z5007,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1555,(R Z5434 u27 27),Z1555,Z1555⟩,⟨Z2427,Z5958,Z2427,Z2427⟩,⟨Z3783,Z6888,Z3783,Z3783⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5108 u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1791,(R Z5525 u100 100),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z6138,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4204,Z7149,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,Z7558,(R u65 Z63 65)⟩,⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨Z2052,(R (R Z5668 u100 100) u117 117),Z2052,Z2052⟩,⟨Z3335,Z6408,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z322 71),(R Z4914 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R (R Z5792 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3593,Z6715,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z520 76),Z5036,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1611 28),(R (R Z5456 u27 27) u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z5996,Z2485,Z2485⟩,⟨Z3859,Z6913,Z3859,Z3859⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5128 u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨(R u55 Z2849 55),Z6186,(R u55 Z2849 55),(R u55 Z2849 55)⟩,⟨(R Z4298 u117 117),Z7231,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4614,Z7673,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5277 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2083,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2083,Z2083⟩,⟨Z3386,Z6466,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z343 7),Z4950,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1378,(R Z5386 u117 117),Z1378,Z1378⟩,⟨(R u76 Z2275 76),(R (R Z5822 u109 109) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3656,Z6793,Z3656,Z3656⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5071 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1695 65),(R (R Z5480 u27 27) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6038,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R Z4064 u27 27),Z6983,(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5155 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u109 109),(R (R Z5597 u100 100) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2949 121),Z6238,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4354 u27 27) u117 117),Z7274,(R (R Z4354 u27 27) u117 117),(R (R Z4354 u27 27) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4454 u117 117),(R Z7408 u80 80),(R u1 Z17 1)⟩,⟨(R Z912 u84 84),(R Z5176 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1972 u110 110),(R Z5627 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3019 57),(R Z6316 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z267,Z4666,Z7799,Z267⟩,⟨(R u7 Z1143 7),(R Z5317 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),Z5733,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3489,Z6588,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),Z4984,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R (R Z5414 u117 117) u127 127),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5848 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3729,Z6859,Z3729,Z3729⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5093 u27 27) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1759 u100 100),(R Z5506 u27 27),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6090,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨(R Z4154 u84 84),(R Z7070 u80 80),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4500 u100 100) u117 117),(R Z7471 u80 80),(R u65 Z34 65)⟩,⟨Z971,(R Z5209 u27 27),Z971,Z971⟩,⟨(R u71 Z2010 71),Z5650,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3197 126),Z6370,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4723,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,Z5347,Z1223,Z1223⟩,⟨Z2226,(R (R Z5767 u109 109) u127 127),Z2226,Z2226⟩,⟨Z3545,Z6654,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z482 76),(R Z5013 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1577,(R Z5438 u27 27),Z1577,Z1577⟩,⟨(R (R Z2450 u109 109) u127 127),Z5966,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3818,Z6893,Z3818,Z3818⟩⟩,⟨⟨(R u7 Z713 7),(R Z5116 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u100 100),(R Z5538 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u55 Z2827 55),Z6148,(R u55 Z2827 55),(R u55 Z2827 55)⟩,⟨Z4248,Z7163,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,Z7607,(R u65 Z67 65)⟩,⟨Z1054,(R Z5251 u100 100),Z1054,Z1054⟩,⟨Z2058,(R Z5678 u100 100),Z2058,Z2058⟩,⟨Z3355,Z6424,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4920 u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5369 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,(R Z5798 u117 117),Z2248,Z2248⟩,⟨Z3609,Z6726,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z526 76),(R Z5041 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5462 u27 27),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6004,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3866,(R Z6933 u80 80),Z3866,Z3866⟩⟩,⟨⟨Z774,(R (R Z5136 u84 84) u100 100),Z774,Z774⟩,⟨Z1871,(R Z5580 u127 127),Z1871,Z1871⟩,⟨(R u55 Z2888 55),Z6200,(R u55 Z2888 55),(R u55 Z2888 55)⟩,⟨Z4308,Z7243,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4624 u109 109),Z7701,(R Z162 u12 12)⟩,⟨Z1106,(R Z5287 u109 109),Z1106,Z1106⟩,⟨(R u121 Z2112 121),Z5711,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,Z6476,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4954 u27 27) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R Z5390 u109 109),Z1385,Z1385⟩,⟨(R u76 Z2284 76),(R (R Z5828 u109 109) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3666,Z6800,Z3666,Z3666⟩⟩,⟨⟨Z603,(R (R Z5076 u84 84) u100 100),Z603,Z603⟩,⟨(R u65 Z1703 65),(R (R (R Z5484 u27 27) u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z6046,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4092 u109 109),Z6988,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5160 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5606,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6248,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4372,Z7284,Z4372,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4466 u127 127),(R Z7437 u80 80),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),(R (R Z5188 u84 84) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1977,(R (R Z5631 u109 109) u127 127),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z6328 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z288,Z4674,Z7818,Z288⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5321 u27 27),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2198,(R Z5737 u127 127),Z2198,Z2198⟩,⟨Z3503,Z6606,Z3503,Z3503⟩⟩,⟨⟨Z459,(R Z4991 u100 100),Z459,Z459⟩,⟨Z1485,(R (R Z5423 u27 27) u109 109),Z1485,Z1485⟩,⟨Z2404,(R Z5852 u127 127),Z2404,Z2404⟩,⟨Z3756,Z6866,Z3756,Z3756⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z5097 u27 27) u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1763,(R Z5513 u109 109),Z1763,Z1763⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6110 u80 80),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨(R Z4170 u84 84),Z7107,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4516,Z7490,(R u1 Z38 1)⟩,⟨Z976,(R (R Z5218 u27 27) u117 117),Z976,Z976⟩,⟨(R u71 Z2021 71),(R Z5654 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6378,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4904 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5351 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2235,Z5772,Z2235,Z2235⟩,⟨Z3564,Z6664,Z3564,Z3564⟩⟩,⟨⟨Z486,Z5019,Z486,Z486⟩,⟨Z1582,(R (R Z5442 u27 27) u127 127),Z1582,Z1582⟩,⟨Z2454,Z5974,Z2454,Z2454⟩,⟨Z3827,Z6897,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z720 7),(R Z5120 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R Z5558 u127 127),Z1817,Z1817⟩,⟨(R u55 Z2833 55),Z6170,(R u55 Z2833 55),(R u55 Z2833 55)⟩,⟨Z4274,(R Z7193 u80 80),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,Z7627,(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),Z5261,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2071,(R (R Z5684 u100 100) u109 109),Z2071,Z2071⟩,⟨Z3373,Z6432,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),(R Z4933 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1290 28),Z5375,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2256,(R (R Z5813 u117 117) u127 127),Z2256,Z2256⟩,⟨Z3620,(R Z6749 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z545,(R Z5052 u117 117),Z545,Z545⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5467 u27 27),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6012,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3881,(R Z6939 u80 80),Z3881,Z3881⟩⟩,⟨⟨(R Z783 u12 12),(R Z5141 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1885,(R Z5587 u100 100),Z1885,Z1885⟩,⟨Z2920,Z6208,Z2920,Z2920⟩,⟨(R (R Z4322 u27 27) u100 100),Z7261,(R (R Z4322 u27 27) u100 100),(R (R Z4322 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4633 u109 109) u117 117),Z7712,(R Z166 u12 12)⟩,⟨Z1115,(R (R Z5291 u109 109) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z5715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,Z6500,Z3427,Z3427⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4958 u27 27) u109 109),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1389 u92 92),(R Z5395 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2299 46),(R (R Z5832 u109 109) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3689,Z6810,Z3689,Z3689⟩⟩,⟨⟨Z615,(R (R Z5080 u84 84) u109 109),Z615,Z615⟩,⟨Z1723,(R Z5488 u27 27),Z1723,Z1723⟩,⟨(R u116 Z2642 116),Z6056,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z4108 u117 117),Z7017,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z875,(R (R Z5164 u84 84) u127 127),Z875,Z875⟩,⟨Z1928,Z5611,Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6264,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4408 u117 117),(R Z7300 u80 80),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4440 u109 109),Z7349,(R u1 Z7 1)⟩,⟨Z887,(R (R Z5169 u84 84) u109 109),Z887,Z887⟩,⟨Z1954,(R Z5617 u109 109),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6284,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4646 u109 109) u127 127),Z7723,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5308 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2160 u58 58),(R Z5726 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3445,Z6520,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4965 u27 27) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1405 28),Z5401,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5837 u109 109) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3707,Z6815,Z3707,Z3707⟩⟩,⟨⟨Z625,(R Z5085 u84 84),Z625,Z625⟩,⟨Z1743,(R (R Z5493 u27 27) u127 127),Z1743,Z1743⟩,⟨Z2655,Z6074,Z2655,Z2655⟩,⟨(R Z4128 u84 84),Z7042,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4478 u100 100),(R Z7457 u80 80),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),Z5195,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5637 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6340 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,Z4703,Z7843,Z293⟩,⟨Z1197,(R Z5340 u100 100),Z1197,Z1197⟩,⟨Z2217,Z5754,Z2217,Z2217⟩,⟨Z3521,Z6620,Z3521,Z3521⟩⟩,⟨⟨Z472,(R Z5000 u100 100),Z472,Z472⟩,⟨(R Z1498 u94 94),(R (R Z5431 u27 27) u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2423,(R Z5872 u127 127),Z2423,Z2423⟩,⟨Z3778,Z6885,Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5105 u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1788,(R Z5520 u127 127),Z1788,Z1788⟩,⟨(R u126 Z2812 126),Z6124,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4184 u84 84),Z7123,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4554,Z7519,(R u1 Z43 1)⟩,⟨(R u28 Z987 28),Z5237,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2042,(R Z5663 u100 100),Z2042,Z2042⟩,⟨Z3325,Z6390,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z318 71),(R Z4911 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),(R (R Z5359 u100 100) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,(R Z5788 u127 127),Z2240,Z2240⟩,⟨Z3586,Z6690,Z3586,Z3586⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5032 u109 109) u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5450 u27 27) u100 100) u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2463,Z5984,Z2463,Z2463⟩,⟨Z3840,Z6910,Z3840,Z3840⟩⟩,⟨⟨(R u71 Z745 71),(R Z5125 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z5566,Z1825,Z1825⟩,⟨(R u55 Z2840 55),Z6180,(R u55 Z2840 55),(R u55 Z2840 55)⟩,⟨Z4292,Z7207,Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4595,Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5270,Z1082,Z1082⟩,⟨(R Z2079 u100 100),(R Z5696 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3382,Z6460,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),Z4945,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5381 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,(R (R Z5819 u109 109) u117 117),Z2271,Z2271⟩,⟨Z3647,(R Z6785 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z5065 u84 84) u109 109),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u65 Z1689 65),(R Z5474 u27 27),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨(R Z4050 u84 84),Z6971,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5151 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R (R Z5594 u100 100) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6224,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4344 u27 27),Z7269,(R Z4344 u27 27),(R Z4344 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4446,Z7379,(R u1 Z14 1)⟩,⟨Z909,(R Z5173 u84 84),Z909,Z909⟩,⟨Z1963,Z5623,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6302 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4654,Z7778,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5314 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),(R Z5730 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3471,Z6580,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4980,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5408 u117 117),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5845,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3716,Z6835,Z3716,Z3716⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5090 u27 27) u84 84) u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1756,(R (R Z5502 u27 27) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2694 116),Z6082,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4140 u84 84),Z7055,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4492 u100 100),(R Z7465 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5206,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5647 u117 117),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u116 Z3105 116),Z6356,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z297,(R Z4716 u117 117),Z297,Z297⟩,⟨Z1206,(R Z5344 u109 109),Z1206,Z1206⟩,⟨Z2222,(R (R Z5764 u109 109) u117 117),Z2222,Z2222⟩,⟨Z3530,Z6638,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z479 76),(R Z5008 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1557,(R (R Z5435 u27 27) u109 109),Z1557,Z1557⟩,⟨Z2432,Z5960,Z2432,Z2432⟩,⟨Z3801,Z6889,Z3801,Z3801⟩⟩,⟨⟨Z705,(R (R Z5111 u84 84) u117 117),Z705,Z705⟩,⟨Z1803,(R (R Z5528 u100 100) u117 117),Z1803,Z1803⟩,⟨(R u126 Z2818 126),Z6142,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4208 u100 100),Z7153,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4564,Z7584,(R u65 Z64 65)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨Z2053,(R Z5670 u100 100),Z2053,Z2053⟩,⟨Z3351,Z6416,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R Z4915 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z5793 u109 109),Z2244,Z2244⟩,⟨Z3594,(R Z6716 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z522 76),Z5037,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1612 28),(R Z5457 u27 27),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5998,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3860,Z6919,Z3860,Z3860⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5129 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z5576 u127 127),Z1833,Z1833⟩,⟨(R u55 Z2850 55),Z6188,(R u55 Z2850 55),(R u55 Z2850 55)⟩,⟨(R Z4300 u117 117),Z7239,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z4616,Z7682,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z5278,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5705 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),(R Z4951 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,Z5387,Z1379,Z1379⟩,⟨(R u76 Z2278 76),(R (R Z5824 u109 109) u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3661,Z6794,Z3661,Z3661⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5072 u84 84) u127 127),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u65 Z1698 65),(R (R Z5481 u27 27) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6040,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z4072,Z6984,Z4072,Z4072⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5156 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1920 u117 117),Z5598,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),Z6240,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4358 u27 27),Z7275,(R Z4358 u27 27),(R Z4358 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4456 u117 117),(R Z7423 u80 80),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5177 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1974 u110 110),(R (R Z5628 u109 109) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6318 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,Z4668,Z7808,Z268⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5318 u27 27),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2189,(R Z5734 u117 117),Z2189,Z2189⟩,⟨Z3498,Z6592,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),Z4985,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5415,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5849 u117 117) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3732,Z6860,Z3732,Z3732⟩⟩,⟨⟨Z652,(R (R (R Z5094 u27 27) u84 84) u109 109),Z652,Z652⟩,⟨(R Z1760 u100 100),(R (R Z5507 u27 27) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6092,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R Z4162 u84 84),(R Z7074 u80 80),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z4501 u100 100),(R Z7479 u80 80),Z35⟩,⟨(R u28 Z972 28),(R Z5212 u27 27),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2012 71),(R Z5651 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3204 126),Z6372,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4724,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R Z5348 u117 117),Z1224,Z1224⟩,⟨Z2230,Z5768,Z2230,Z2230⟩,⟨Z3547,Z6656,Z3547,Z3547⟩⟩,⟨⟨Z483,Z5014,Z483,Z483⟩,⟨(R Z1578 u27 27),(R (R Z5439 u27 27) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5968,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3823,Z6894,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z714 7),(R Z5117 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),(R Z5541 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u55 Z2828 55),Z6150,(R u55 Z2828 55),(R u55 Z2828 55)⟩,⟨(R Z4254 u27 27),(R Z7173 u80 80),(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4571,Z7613,(R u65 Z68 65)⟩,⟨(R Z1070 u87 87),Z5258,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2059,(R (R Z5679 u100 100) u127 127),Z2059,Z2059⟩,⟨Z3357,Z6426,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),Z4921,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5371,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z5799,Z2250,Z2250⟩,⟨Z3610,Z6732,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z529 76),Z5045,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5463 u27 27) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6006,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3868,(R Z6934 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1876,(R Z5581 u117 117),Z1876,Z1876⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6202,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4318 u27 27),Z7244,(R Z4318 u27 27),(R Z4318 u27 27)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4630 u109 109),Z7705,(R Z163 u12 12)⟩,⟨Z1108,(R (R Z5288 u109 109) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,Z6478,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),(R Z4955 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z5392 u109 109),Z1386,Z1386⟩,⟨(R u76 Z2287 76),(R Z5829 u109 109),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3668,Z6803,Z3668,Z3668⟩⟩,⟨⟨Z605,(R Z5077 u84 84),Z605,Z605⟩,⟨(R u65 Z1704 65),(R (R Z5485 u27 27) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6048,Z2611,Z2611⟩,⟨Z4094,Z7009,Z4094,Z4094⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5161 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R u121 Z2954 121),Z6252,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4376 u100 100),(R Z7294 u80 80),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4467 u127 127),(R Z7440 u80 80),(R u65 Z22 65)⟩,⟨Z917,(R (R (R Z5189 u84 84) u117 117) u127 127),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z6330 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z289,Z4675,Z7823,Z289⟩,⟨Z1182,(R (R Z5323 u27 27) u117 117),Z1182,Z1182⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨Z3505,Z6610,Z3505,Z3505⟩⟩,⟨⟨(R Z461 u12 12),(R Z4992 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,(R Z5426 u27 27),Z1487,Z1487⟩,⟨Z2407,(R Z5858 u117 117),Z2407,Z2407⟩,⟨Z3757,Z6874,Z3757,Z3757⟩⟩,⟨⟨Z657,(R (R (R Z5098 u27 27) u84 84) u117 117),Z657,Z657⟩,⟨(R Z1764 u100 100),Z5514,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6112 u80 80),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨(R Z4172 u84 84),Z7111,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4524 u109 109),Z7495,(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R (R Z5221 u27 27) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2024 u119 119),(R (R Z5655 u100 100) u109 109),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3318,Z6380,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R Z4905 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5353 u100 100),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2236,(R Z5773 u127 127),Z2236,Z2236⟩,⟨Z3568,Z6674,Z3568,Z3568⟩⟩,⟨⟨Z491,(R Z5020 u127 127),Z491,Z491⟩,⟨Z1585,(R (R Z5444 u27 27) u100 100),Z1585,Z1585⟩,⟨(R u46 Z2456 46),Z5976,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3829,Z6898,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z722 7),(R Z5121 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5561 u109 109),Z1819,Z1819⟩,⟨(R u55 Z2834 55),Z6172,(R u55 Z2834 55),(R u55 Z2834 55)⟩,⟨Z4278,(R Z7194 u80 80),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4586 u127 127),Z7634,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5262,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2072,(R (R Z5685 u100 100) u109 109),Z2072,Z2072⟩,⟨Z3375,Z6436,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z336 7),(R Z4937 u27 27),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1302 28),Z5376,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2259,(R Z5815 u127 127),Z2259,Z2259⟩,⟨Z3632,Z6756,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5053 u117 117) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1659,(R (R Z5469 u27 27) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6014,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3882,(R Z6941 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R Z784 u12 12),(R Z5146 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1888,(R Z5588 u100 100),Z1888,Z1888⟩,⟨(R u116 Z2923 116),Z6212,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4330 u27 27),Z7265,(R Z4330 u27 27),(R Z4330 u27 27)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4636 u109 109) u117 117),Z7713,(R (R Z190 u84 84) u100 100)⟩,⟨Z1121,Z5292,Z1121,Z1121⟩,⟨(R Z2131 u109 109),(R Z5716 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3428,Z6504,Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z4959 u27 27),Z387,Z387⟩,⟨(R Z1390 u92 92),(R (R Z5396 u109 109) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u46 Z2304 46),(R (R Z5833 u109 109) u117 117),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3690,Z6811,Z3690,Z3690⟩⟩,⟨⟨Z618,(R Z5081 u84 84),Z618,Z618⟩,⟨Z1724,(R Z5489 u27 27),Z1724,Z1724⟩,⟨(R u116 Z2643 116),Z6060,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4114,Z7018,Z4114,Z4114⟩⟩,⟨⟨Z877,(R (R Z5165 u84 84) u109 109),Z877,Z877⟩,⟨Z1931,(R Z5613 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6268,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4416,(R Z7302 u80 80),Z4416,Z4416⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39094 ok39094)
