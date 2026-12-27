import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 8265123229802647207990) (lf 55528088969251) (lf 55528088969251)) (node (lf 972891882010476680) (lf 6125039693076896153626) (lf 972891882010476680) (lf 972891882010476680)) (lf 57731273498665)) (node (node (lf 86321394720901) (lf 1053958868151468043) (lf 86321394720901) (lf 86321394720901)) (node (lf 837765199746654370) (lf 9150639022727563657306) (lf 837765199746654370) (lf 837765199746654370)) (lf 12396716473473078771728) (lf 2023635)) (node (node (lf 46732801122323) (lf 1008905279020367912) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 1103496268250480666) (lf 12282388643) (lf 12282388643)) (lf 9076770979996205891734) (lf 3227907)) (node (node (lf 981886983952621714) (lf 9150611975841031946284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516129) (lf 134704133947472) (lf 516129) (lf 516129)) (lf 1843297) (lf 3440961))) (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8634058113476532584506) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300482) (lf 891800694129475616) (lf 981897982156300482) (lf 981897982156300482)) (lf 129758144512202)) (node (node (lf 647179) (lf 1035953265466703883) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 1103469878763061256) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353681) (lf 8121147479)) (node (node (lf 14295670933) (lf 954865381221548072) (lf 14295670933) (lf 14295670933)) (node (lf 7986470967) (lf 1103475378200330276) (lf 7986470967) (lf 7986470967)) (lf 15101272277) (lf 3244303)) (node (node (lf 990879889489084556) (lf 7896125296833490157620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 972852293282758664) (lf 15235375299) (lf 15235375299)) (lf 9445746396616225063072) (lf 3342673))) (node (node (node (lf 10000375941) (lf 981879282806915083) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 8855473095452583051340) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 855775195645329446) (lf 130305886871749) (lf 130305886871749)) (lf 62129856929895)) (node (node (lf 5435957261) (lf 9150359765465805717532) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 1103475376589717516) (lf 7449468971) (lf 7449468971)) (lf 1744981) (lf 8121032793)) (node (node (lf 118209782145171) (lf 1035945568885194792) (lf 118209782145171) (lf 118209782145171)) (node (lf 450613) (lf 1103500667102363686) (lf 450613) (lf 450613)) (lf 120410684874907) (lf 3440925)) (node (node (lf 12819095707) (lf 8265123228703135580212) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 7453250294686092181516) (lf 15369609413) (lf 15369609413)) (lf 1876069) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 1008906381149601846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046832169) (lf 9150666041026793046100) (lf 7046832169) (lf 7046832169)) (node (lf 7449731147) (lf 936853183077679166) (lf 7449731147) (lf 7449731147)) (lf 140753663295664)) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1103486372243030036) (lf 132503030833297) (lf 132503030833297)) (lf 52232775720983) (lf 17249001663)) (node (node (lf 1269787) (lf 1117024657037197352) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 1103490773510832196) (lf 104466155454634) (lf 104466155454634)) (lf 1826911) (lf 3375405)) (node (node (lf 1008894837821505680) (lf 8264979114614571089974) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14430101703) (lf 765693307493105684) (lf 14430101703) (lf 14430101703)) (lf 61029942616135) (lf 3506539)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8486511180285328752694) (lf 55528894341157) (lf 55528894341157)) (node (lf 118761216049288) (lf 7453232287984164061210) (lf 118761216049288) (lf 118761216049288)) (lf 66528037642341)) (node (node (lf 112710479093893) (lf 1053959967663112203) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944579064422562) (lf 9150612004428334268512) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15101206735) (lf 1728691)) (node (node (lf 10182981059645083369476) (lf 1080962874132037672) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 1103473178908606496) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 3514795)) (node (node (lf 15944730714125) (lf 7527091336166825705524) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 134705073422430) (lf 1597507) (lf 1597507)) (lf 53332287299617) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 1116978478555529244) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 9150611983537613340730) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398212802) (lf 747687705076613156) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 129207784521898)) (node (node (lf 1302673) (lf 1117018059967332363) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 1103489669972656136) (lf 130304007577765) (lf 130304007577765)) (lf 6107603027) (lf 7986667575)) (node (node (lf 117110136283269) (lf 1035940071326973992) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161687) (lf 1103492970386636836) (lf 65425170161687) (lf 65425170161687)) (lf 16711950553) (lf 3195157)) (node (node (lf 2214846491) (lf 9150503893848021368884) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 6125012663782550487052) (lf 55531042021443) (lf 55531042021443)) (lf 7181492323) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1053936877918584843) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8412679184486756958292) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 891806191687614506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 5436219409) (lf 8633886960198017777692) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 1103490769752735756) (lf 11879702695) (lf 11879702695)) (lf 12544308436063486623764) (lf 1153058410315284696)) (node (node (lf 14563860629) (lf 1080983764853276712) (lf 14563860629) (lf 14563860629)) (node (lf 434217) (lf 909820591069544490) (lf 434217) (lf 434217)) (lf 990912328639266970) (lf 3244321)) (node (node (lf 1318945) (lf 8486511179185817124916) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 7453340366678639755276) (lf 125908377247941) (lf 125908377247941)) (lf 13134604255219359170596) (lf 3457381))) (node (node (node (lf 1188972292932182022) (lf 1116992771199516683) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 58826892337187) (lf 9150593984532266614870) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 936857581124190278) (lf 14027448519) (lf 14027448519)) (lf 958547)) (node (node (lf 10134659219) (lf 9150620974244193681436) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027600) (lf 1103500665894404116) (lf 131953275027600) (lf 131953275027600)) (lf 103367511405016791359471638) (lf 17181884606)) (node (node (lf 85231410240267290920763402) (lf 8633886968994110799916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 134703328591940) (lf 1564735) (lf 1564735)) (lf 15101321435) (lf 3424565)) (node (node (lf 2886000675) (lf 9150503894947532996662) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 936830093333495828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 108203214782563847118798886) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 9150611981338590085174) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 765696606027989018) (lf 120410416455883) (lf 120410416455883)) (lf 13282196226605860044900)) (node (node (lf 918820095555379332) (lf 1035947767908483083) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (lf 16174948557) (lf 958565)) (node (node (lf 99516339626131) (lf 963870381587218472) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 1103490771094913056) (lf 99517816152213) (lf 99517816152213)) (lf 1549304248486510676) (lf 3227913)) (node (node (lf 1279038238836817932) (lf 8264961099116549947444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 6493992579054663139336) (lf 13356277955) (lf 13356277955)) (lf 1585320401054597152) (lf 3342663))) (node (node (node (lf 4630585349) (lf 100064618266664) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 9150539935839179931724) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 792723701350400036) (lf 44535388872717) (lf 44535388872717)) (lf 15906726061)) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 1103503963624030216) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14295916739) (lf 16712130743)) (node (node (lf 10256777031044682629126) (lf 1008922871206674472) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 134701181108260) (lf 135802505322663) (lf 135802505322663)) (lf 1558297154224275482) (lf 3227927)) (node (node (lf 6375596059) (lf 8486457135990288580660) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512599404548) (lf 693631315811188748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15369789635) (lf 3440987))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 8412724220483030745172) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 972870984980430890) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657386792662138960)) (node (node (lf 14026940557) (lf 8633895967397272535068) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 1103503963892465676) (lf 12819226791) (lf 12819226791)) (lf 119311307415701) (lf 2105589)) (node (node (lf 14563942549) (lf 1080987063388209192) (lf 14563942549) (lf 14563942549)) (node (lf 1531963) (lf 855780694075883568) (lf 1531963) (lf 1531963)) (lf 14832853149) (lf 3260709)) (node (node (lf 10625756950164884652048) (lf 8634103146174271488052) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 909804097522712588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 125909316706469) (lf 3408231))) (node (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 9150621006130030886998) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 972891875701358672) (lf 14966972615) (lf 14966972615)) (lf 811059)) (node (node (lf 10403111059) (lf 819749693805658152) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1103472078725873686) (lf 3959857203) (lf 3959857203)) (lf 122610110881943) (lf 2105593)) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 134703462858822) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15101321375) (lf 3440955)) (node (node (lf 15235063971) (lf 8412670160794827784246) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 765694407004733462) (lf 14564335815) (lf 14564335815)) (lf 135255434215622) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 9150666024534118629430) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 7453232291282698944544) (lf 129207314784459) (lf 129207314784459)) (lf 1630363545429098538)) (node (node (lf 139275) (lf 1026943867054456843) (lf 139275) (lf 139275)) (node (lf 1351104630041640972) (lf 9150639029324633423974) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 132505178579089) (lf 2007269)) (node (node (lf 12147990677) (lf 1035927976698888232) (lf 12147990677) (lf 12147990677)) (node (lf 134152566636692) (lf 1103503965234642976) (lf 134152566636692) (lf 134152566636692)) (lf 15101272279) (lf 3195149)) (node (node (lf 86322065875085) (lf 8855256909476329340980) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 747672311913824264) (lf 13624729795) (lf 13624729795)) (lf 8302034753247350751392) (lf 3490125))) (node (node (node (lf 4630814725) (lf 126450682626059) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 9150593979034708475980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920055308) (lf 765703203097755686) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 15906676941)) (node (node (lf 1695919) (lf 1026906483658653724) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 1103466580496564236) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 16577781975)) (node (node (lf 12282159251) (lf 1080980466318344232) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 1103489671985922086) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 121510733373595) (lf 3162395)) (node (node (lf 10805829783) (lf 8265105214304626065460) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 7453223273088327909388) (lf 117111747289283) (lf 117111747289283)) (lf 15504007331) (lf 3375457))) (node (node (node (lf 1237127) (lf 1035926877187244043) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 9150611997831264501844) (lf 2751766537) (lf 2751766537)) (node (lf 5436465223) (lf 936845486496284720) (lf 5436465223) (lf 5436465223)) (lf 140753663525072)) (node (node (lf 11879587985) (lf 9150539909450900865052) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 1103469879568367636) (lf 62125695672361) (lf 62125695672361)) (lf 9002984002601856041108) (lf 2007261)) (node (node (lf 118757994446996) (lf 1117018059967332392) (lf 118757994446996) (lf 118757994446996)) (node (lf 1414162721943142426) (lf 1103489673596534846) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832804045) (lf 3162411)) (node (node (lf 10805813393) (lf 8855473082258443518004) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511622) (lf 7305604288900155785236) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1099004218327990436) (lf 3359083))) (node (node (node (lf 42333143932933) (lf 963886877550231636) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 9150593986731289870426) (lf 129205167038635) (lf 129205167038635)) (lf 62128917192781) (lf 2007267)) (node (node (lf 14161240211) (lf 837768490630152232) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1103469879971020826) (lf 12550840499) (lf 12550840499)) (lf 122609976533143) (lf 17249018081)) (node (node (lf 837756402579759250) (lf 9150539918246993887276) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 134703731294282) (lf 12819292335) (lf 12819292335)) (lf 14967070879) (lf 3277119)) (node (node (lf 12013887651) (lf 8265105215404137693238) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 909809595080851478) (lf 14027366537) (lf 14027366537)) (lf 135255433986214) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 8412697182392592056374) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362498449544) (lf 7305631313796454940698) (lf 114362498449544) (lf 114362498449544)) (lf 66528037642343)) (node (node (lf 95118293082253) (lf 1080980466318344203) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981860438178) (lf 9150666044325327929434) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027448525) (lf 2023603)) (node (node (lf 46732801187861) (lf 1026919677798285352) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 1103500666297057306) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061472918) (lf 3260675)) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 1103503968992739416) (lf 4228259873) (lf 4228259873)) (lf 53332690018385) (lf 3522881))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 9150566947541339553850) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576194228418) (lf 936836690403262496) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 129758144512170)) (node (node (lf 647199) (lf 1053967664244621323) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 1103472077786349576) (lf 130303739125925) (lf 130303739125925)) (lf 8855446076609906966672) (lf 8121147447)) (node (node (lf 99516339626117) (lf 1026922976333217832) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 1103486373316771876) (lf 3691307031) (lf 3691307031)) (lf 1777877) (lf 3260687)) (node (node (lf 990878240020267148) (lf 8043699249423435006004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 6124985642184786214924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859683) (lf 3391829))) (node (node (node (lf 11074117765) (lf 1008900880973791243) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 9150621000632472748108) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 972868785957175334) (lf 112713566560397) (lf 112713566560397)) (lf 110620845065368920025317422)) (node (node (lf 2214731785) (lf 6715425576528734748700) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 792710508083281932) (lf 7449468967) (lf 7449468967)) (lf 46734814781461) (lf 13872496543863466164312)) (node (node (lf 7896026205551422750854) (lf 1080981565829988392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 450601) (lf 134701315325990) (lf 450601) (lf 450601)) (lf 999920078253867210) (lf 3473693)) (node (node (lf 14966579355) (lf 8412697181293080428596) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 765688909446594572) (lf 15369674949) (lf 15369674949)) (lf 55531981545509) (lf 3375461))) (node (node (node (lf 1188959098322862084) (lf 1035927976698888203) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727649128457) (lf 9150566962934502342742) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 972881980096708670) (lf 7449731143) (lf 7449731143)) (lf 1153054011597390000)) (node (node (lf 1543675923) (lf 8855464061865049227292) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 1103489670777962516) (lf 97318457409680) (lf 97318457409680)) (lf 48934106488855) (lf 17248805055)) (node (node (lf 32437673631771) (lf 6715425585324827770924) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454618) (lf 1103496271069052996) (lf 104466155454618) (lf 104466155454618)) (lf 53332690034775) (lf 3457325)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 792714905257377812) (lf 15503843527) (lf 15503843527)) (lf 61029942616103) (lf 3539307)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 9150593966940080570422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 6494019610548032061466) (lf 1663051) (lf 1663051)) (lf 62129454227497)) (node (node (lf 112711552835717) (lf 1117010364392734806) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 9150621011627589025888) (lf 1417261) (lf 1417261)) (lf 16174948559) (lf 1108019663920054450)) (node (node (lf 10537312403) (lf 1116991671687872552) (lf 10537312403) (lf 10537312403)) (node (lf 3557187605) (lf 1103475377931894816) (lf 3557187605) (lf 3557187605)) (lf 66526426882133) (lf 3383707)) (node (node (lf 18143888187405) (lf 7822239241346715402292) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 16442572904) (lf 4765294659) (lf 4765294659)) (lf 1585320401457315920) (lf 3227975))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 9150620990736868098106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 7453250307880231714852) (lf 1679437) (lf 1679437)) (lf 16175177963)) (node (node (lf 1433745) (lf 1053968765702455398) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 1103490769484300296) (lf 130304007577741) (lf 130304007577741)) (lf 6107619411) (lf 2040055)) (node (node (lf 7822230220957683957892) (lf 1080976068271767592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 1103496268921569316) (lf 105015642841255) (lf 105015642841255)) (lf 1794139) (lf 3227925)) (node (node (lf 2214846487) (lf 7896161325630509187124) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 6272586616372495335436) (lf 55531042086981) (lf 55531042086981)) (lf 6913024035) (lf 3342681))) (node (node (node (lf 13221798021) (lf 1080958476085461003) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 8855401042256591503444) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 7674755355251759988778) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913457)) (node (node (lf 9731940489) (lf 9150395794262824747036) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1103492968776024076) (lf 12819243183) (lf 12819243183)) (lf 12544308434414017740820) (lf 136905708437720)) (node (node (lf 10805764233) (lf 1117012562409111592) (lf 10805764233) (lf 10805764233)) (node (lf 991285) (lf 1103492970789290026) (lf 991285) (lf 991285)) (lf 15101305051) (lf 3277089)) (node (node (lf 53328528793629) (lf 8634085131775761973300) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 7453376395475658784780) (lf 117111747289221) (lf 117111747289221)) (lf 13134604253569890156580) (lf 3506533))) (node (node (node (lf 1122437) (lf 1035930175722176523) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 8486529212276024311894) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 972886378143219782) (lf 14966989007) (lf 14966989007)) (lf 974947)) (node (node (lf 10403094675) (lf 9150638988642703196188) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 1103503964429336596) (lf 131953275011216) (lf 131953275011216)) (lf 122610110882003) (lf 140753998954686)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 134703328641092) (lf 4228341815) (lf 4228341815)) (lf 123710025162959) (lf 3522869)) (node (node (lf 11208532131) (lf 7896161326730020814902) (lf 11208532131) (lf 11208532131)) (node (lf 14027382981) (lf 972858890352525332) (lf 14027382981) (lf 14027382981)) (lf 108203214755541699262988326) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8855473083357955145782) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 792718203792261146) (lf 129206509478091) (lf 129206509478091)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 1053962166686400523) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (lf 14027432081) (lf 958549)) (node (node (lf 117108525670547) (lf 981884780365135912) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751396) (lf 1103492970118201376) (lf 134152566751396) (lf 134152566751396)) (lf 123709622509781) (lf 3260681)) (node (node (lf 1279039888305586188) (lf 8412535051706494795828) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 7453223270889304653832) (lf 13624713411) (lf 13624713411)) (lf 123710025212113) (lf 3293515))) (node (node (node (lf 4630618117) (lf 123154362794024) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 8486466156383682871372) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104516) (lf 7453340379872779288612) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175177957)) (node (node (lf 1695879) (lf 1080992560946429963) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 134699302060040) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14295916691) (lf 2023655)) (node (node (lf 10256777044238822162438) (lf 1026937269984591912) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 134701181157412) (lf 135801968320663) (lf 135801968320663)) (lf 1558297154224209946) (lf 3277079)) (node (node (lf 4228112407) (lf 8634031088580233429044) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 6125039685380314759180) (lf 13758931139) (lf 13758931139)) (lf 15369789603) (lf 3473755))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 8855446078252865290324) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 855780693203468336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792662138928)) (node (node (lf 10805715081) (lf 9150404801462079504412) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 134699570495500) (lf 1450033) (lf 1450033)) (lf 121510330671253) (lf 2105581)) (node (node (lf 14563844233) (lf 1117015860944044072) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 936845487368699952) (lf 34638576050203) (lf 34638576050203)) (lf 15101305045) (lf 3162407)) (node (node (lf 10805829789) (lf 8855464075059188760628) (lf 10805829789) (lf 10805829789)) (node (lf 1630279) (lf 909804097925365772) (lf 1630279) (lf 1630279)) (lf 130307497435301) (lf 3424615))) (node (node (node (lf 352267) (lf 1035940071326973963) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 8855491115348650704982) (lf 129204361732267) (lf 129204361732267)) (node (lf 999913480378728646) (lf 114356592115792) (lf 999913480378728646) (lf 999913480378728646)) (lf 679987)) (node (node (lf 12013723795) (lf 954857684640038952) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1103475377260806166) (lf 3557187603) (lf 3557187603)) (lf 119311441649815) (lf 2105585)) (node (node (lf 120409073885339) (lf 9150422824656682041388) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 1103496271471706186) (lf 12819325111) (lf 12819325111)) (lf 122610245099727) (lf 3473723)) (node (node (lf 11476983971) (lf 8486457137089800208438) (lf 11476983971) (lf 11476983971)) (node (lf 14027382921) (lf 792716004769005590) (lf 14027382921) (lf 14027382921)) (lf 135255434215590) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 9150503897146556252218) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 7453250305681208459296) (lf 120410416439491) (lf 120410416439491)) (lf 1630363545428901930)) (node (node (lf 385041) (lf 1035951066443415563) (lf 385041) (lf 385041)) (node (lf 1351106279510409228) (lf 9150666050922397696102) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 16175079633) (lf 2007253)) (node (node (lf 14295474325) (lf 1053942375476805672) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 134700912672800) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 3244301)) (node (node (lf 88521223348365) (lf 9150404814656219037748) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 7453250292487068925960) (lf 14161600707) (lf 14161600707)) (lf 9445746397716005191840) (lf 3539277))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8486529206778466173004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 7453277330577507614758) (lf 114912724082885) (lf 114912724082885)) (lf 15906676909)) (node (node (lf 927837191354318982) (lf 1035913683047612444) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 1103469879031496716) (lf 3288719399) (lf 3288719399)) (lf 14698569923) (lf 16577781943)) (node (node (lf 12282224791) (lf 1117009263874179112) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 1103490771497566246) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122610245066955) (lf 3195163)) (node (node (lf 12819112095) (lf 8486466143189543338036) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 738667311682322444) (lf 125907840311491) (lf 125907840311491)) (lf 15772442819) (lf 3408225))) (node (node (node (lf 1368199) (lf 1116991671687872519) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 9150621005030519259220) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 972874283515314224) (lf 6376005711) (lf 6376005711)) (lf 140753663525040)) (node (node (lf 14027071633) (lf 9150548916650155622428) (lf 14027071633) (lf 14027071633)) (node (lf 7583703085) (lf 1103472078591655956) (lf 7583703085) (lf 7583703085)) (lf 9003002017000365523092) (lf 1941725)) (node (node (lf 118757323341960) (lf 1080990361923141672) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276715) (lf 1103496270666399806) (lf 105015911276715) (lf 105015911276715)) (lf 14832803997) (lf 3195179)) (node (node (lf 15100813469) (lf 9150620987438333214772) (lf 15100813469) (lf 15100813469)) (node (lf 13893165251) (lf 6125039689778361270292) (lf 13893165251) (lf 13893165251)) (lf 9003074083391570215076) (lf 3391851))) (node (node (node (lf 42334217805837) (lf 1008922873824018516) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 8486529214475047567450) (lf 102816082649251) (lf 102816082649251)) (lf 62128917192721) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 918833285130780712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1103472078994309146) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 17248952545)) (node (node (lf 981871590655615122) (lf 9150548925446248644652) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 1103500669920936016) (lf 12819292319) (lf 12819292319)) (lf 14967038159) (lf 3350935)) (node (node (lf 15235113123) (lf 8412679167994082541622) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 936831192845123606) (lf 14564237449) (lf 14564237449)) (lf 1108012517094375590) (lf 3473779))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 9150566945342316298294) (lf 55528357437477) (lf 55528357437477)) (node (lf 118760544960648) (lf 6272631660065350516762) (lf 118760544960648) (lf 118760544960648)) (lf 62129454243881)) (node (node (lf 112710479126669) (lf 1008923973335646294) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944579064430763) (lf 8486529217773582450784) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 123709085573325) (lf 1859795)) (node (node (lf 46732801122309) (lf 1035926877187244072) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 134700510019610) (lf 12550824099) (lf 12550824099)) (lf 9076798001593970114710) (lf 3318163)) (node (node (lf 18143888236565) (lf 9150638997438796218412) (lf 18143888236565) (lf 18143888236565)) (node (lf 401441) (lf 134704670769240) (lf 401441) (lf 401441)) (lf 53332690018337) (lf 3547567))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 9150593969139103825978) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053962173398221003) (lf 972865487422292000) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 129758144315562)) (node (node (lf 81605370723245044590002182) (lf 1080989262411497483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 1103473177297993736) (lf 130303739125901) (lf 130303739125901)) (lf 1728595) (lf 7986798679)) (node (node (lf 117108525670533) (lf 1080966172666970152) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680279) (lf 1103489671851704356) (lf 34638307680279) (lf 34638307680279)) (lf 16711950553) (lf 3293455)) (node (node (lf 990879889489035404) (lf 8265060178308352278580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (lf 6913040483) (lf 3424597))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 9150639015030982262860) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 7969786166841337839658) (lf 114912724033677) (lf 114912724033677)) (lf 13503521126143666798638)) (node (node (lf 5435957257) (lf 7527082315773431414812) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 1103486371706159116) (lf 7449600047) (lf 7449600047)) (lf 48933972254741) (lf 1153058410315284696)) (node (node (lf 10805764245) (lf 1117010363385823272) (lf 10805764245) (lf 10805764245)) (node (lf 991287) (lf 134701315375142) (lf 991287) (lf 991287)) (lf 999920078253867162) (lf 3490077)) (node (node (lf 14966579351) (lf 9150566944242804670516) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 7453277316283856453644) (lf 14295801989) (lf 14295801989)) (lf 57731139018789) (lf 3391845))) (node (node (node (lf 9740061023700435124228) (lf 1116992771199516679) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 8412724221582542372950) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 104460987465790) (lf 7449862223) (lf 7449862223)) (lf 974965)) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 131953275027628) (lf 1103492969312894996) (lf 131953275027628) (lf 131953275027628)) (lf 52232641372183) (lf 16577716415)) (node (node (lf 32437539397651) (lf 7822230229749414133804) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 1103500669115629636) (lf 104466155389082) (lf 104466155389082)) (lf 53332690034719) (lf 3506477)) (node (node (lf 2617548835) (lf 8265060179407863906358) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 855765300040679444) (lf 15503909063) (lf 15503909063)) (lf 57731273252903) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8486529194683838267446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 7305676349792728727578) (lf 58829979623499) (lf 58829979623499)) (lf 66527500738601)) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 9150639026026098540640) (lf 26941055131685) (lf 26941055131685)) (lf 132506252353743) (lf 2007157)) (node (node (lf 12147925139) (lf 918834384642424872) (lf 12147925139) (lf 12147925139)) (node (lf 3557072917) (lf 792721503199559712) (lf 3557072917) (lf 3557072917)) (lf 66526963769431) (lf 3178761)) (node (node (lf 1279039888305635348) (lf 7896026217641687826484) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 6272586614173472079880) (lf 5033730115) (lf 5033730115)) (lf 1585320401457315872) (lf 3260743))) (node (node (node (lf 1409359877) (lf 98965106622504) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 9150639005135377612858) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 765702103586127908) (lf 44535388921925) (lf 44535388921925)) (lf 15906726117)) (node (node (lf 1695889) (lf 1053968763756265483) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 1103496267042521096) (lf 130303739076749) (lf 130303739076749)) (lf 14430150867) (lf 16712130791)) (node (node (lf 1237015) (lf 1117004865827602472) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1103500666968145956) (lf 100617327796375) (lf 100617327796375)) (lf 52232909840411) (lf 3277077)) (node (node (lf 4228128799) (lf 8265096207105371308084) (lf 4228128799) (lf 4228128799)) (node (lf 46734412128261) (lf 7305604284502109274124) (lf 46734412128261) (lf 46734412128261)) (lf 15504023779) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 819754097288069172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 9150548947436481200212) (lf 2751782921) (lf 2751782921)) (node (lf 8707800064226900869260) (lf 8191264189316566958122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856716849)) (node (node (lf 10805715085) (lf 7527091322972686172188) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 1103496267310956556) (lf 11745452199) (lf 11745452199)) (lf 12544308436063486509076) (lf 140754200461528)) (node (node (lf 14563942551) (lf 1026943867054456872) (lf 14563942551) (lf 14563942551)) (node (lf 8120606761) (lf 1103496269324222506) (lf 8120606761) (lf 8120606761)) (lf 14832853205) (lf 3195173)) (node (node (lf 53328528777233) (lf 9150593965840568942644) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 891789699013197836) (lf 125907840311429) (lf 125907840311429)) (lf 13134604255219358924836) (lf 3539301))) (node (node (node (lf 1187977) (lf 1080966172666970123) (lf 1187977) (lf 1187977)) (node (lf 90067113590792198824411146) (lf 8855464093750886432854) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 108859033976902) (lf 13893198023) (lf 13893198023)) (lf 974931)) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 134700107415572) (lf 1466419) (lf 1466419)) (lf 119311441748119) (lf 17181687998)) (node (node (lf 120407194837147) (lf 8264961094718503436332) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 1103500669249847366) (lf 4228341807) (lf 4228341807)) (lf 15101321431) (lf 3359035)) (node (node (lf 11476967587) (lf 8043735279319965663286) (lf 11476967587) (lf 11476967587)) (node (lf 14564253893) (lf 720658410730946582) (lf 14564253893) (lf 14564253893)) (lf 127008828350631) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 9150620988537844842550) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 891797395594592282) (lf 120410282221763) (lf 120410282221763)) (lf 61030076604459)) (node (node (lf 918828892453732493) (lf 1080983764853276683) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351106279510458404) (lf 9150639028225121796196) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 132506252353741) (lf 958517)) (node (node (lf 117110136283283) (lf 1008906378532012072) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751380) (lf 1103496268653133856) (lf 134152566751380) (lf 134152566751380)) (lf 14564384981) (lf 3326217)) (node (node (lf 88521223397525) (lf 8486322028001467220020) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 738665112659066888) (lf 14161584323) (lf 14161584323)) (lf 123710025113761) (lf 3440973))) (node (node (node (lf 2483200005) (lf 125351036780555) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 9150548943038434689100) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104460) (lf 972867686445547556) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175177933)) (node (node (lf 1433759) (lf 810733698323644444) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 134699302109192) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14698602707) (lf 2023639)) (node (node (lf 10256777044239291965446) (lf 1035944469373550632) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855784546461073558) (lf 1103475378334548006) (lf 855784546461073558) (lf 855784546461073558)) (lf 1558295504352788506) (lf 3293463)) (node (node (lf 6375596055) (lf 8855392017465150701620) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 7305631306099873546252) (lf 14295802051) (lf 14295802051)) (lf 15772475619) (lf 3490139))) (node (node (node (lf 581639) (lf 981883683873701940) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 9150593983432754987092) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 891809490222497840) (lf 1695823) (lf 1695823)) (lf 1657386792661942320)) (node (node (lf 11879456905) (lf 9150422815860589019164) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 134699570544652) (lf 62125695688745) (lf 62125695688745)) (lf 9003002018649834406084) (lf 2105565)) (node (node (lf 87970997764232) (lf 1035953265466703912) (lf 87970997764232) (lf 87970997764232)) (node (lf 1414164371814629418) (lf 1103496269726875696) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15101305037) (lf 3260711)) (node (node (lf 123705863954589) (lf 9150611980239078457396) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027664488512300269574) (lf 972854492306014220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1099008066820260036) (lf 3457383))) (node (node (node (lf 614411) (lf 1053954470104891403) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 9150639020528540401750) (lf 102815948431523) (lf 102815948431523)) (lf 1712209) (lf 13651122103079349665842)) (node (node (lf 14161207443) (lf 1116987273641295912) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1103489670912180246) (lf 3959873587) (lf 3959873587)) (lf 122609976631447) (lf 2105569)) (node (node (lf 120409073901723) (lf 9150503889449974857772) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 1103503968053215306) (lf 12819325103) (lf 12819325103)) (lf 14967070935) (lf 3506491)) (node (node (lf 12013854883) (lf 9150539923744552026166) (lf 12013854883) (lf 12013854883)) (node (lf 14564253833) (lf 855766399552307222) (lf 14564253833) (lf 14564253833)) (lf 127008761233574) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 9150539925943575281722) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129207314800843) (lf 792721502327144480) (lf 129207314800843) (lf 129207314800843)) (lf 1630361895557480490)) (node (node (lf 647185) (lf 1053965465221333003) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 9150666053121420951658) (lf 97318390292645) (lf 97318390292645)) (lf 15101206673) (lf 2007221)) (node (node (lf 12147925125) (lf 1080963973643681832) (lf 12147925125) (lf 12147925125)) (node (lf 4228309043) (lf 134700912721952) (lf 4228309043) (lf 4228309043)) (lf 1777879) (lf 3162383)) (node (node (lf 720662262378037388) (lf 9150422829054728552500) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 7453277314084833198088) (lf 15235342531) (lf 15235342531)) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 10000343173) (lf 918828887084204043) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 8855464088253328293964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510062301387) (lf 792724800862027814) (lf 121510062301387) (lf 121510062301387)) (lf 15906480301)) (node (node (lf 1140957193) (lf 1080949679992406044) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1103472078054785036) (lf 3154468903) (lf 3154468903)) (lf 14698569875) (lf 16577650871)) (node (node (lf 14429708439) (lf 1008923970718318632) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220062870) (lf 1103492970520854566) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245066907) (lf 3244315)) (node (node (lf 14966595743) (lf 8634040095779488186420) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 6494001588452941152268) (lf 125908377182403) (lf 125908377182403)) (lf 15772442787) (lf 3440993))) (node (node (node (lf 1630343) (lf 1116991672695062580) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 8855491114249139077204) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 891817186803892286) (lf 7449747535) (lf 7449747535)) (lf 132506990543024)) (node (node (lf 14027202705) (lf 9150566931048665137180) (lf 14027202705) (lf 14027202705)) (node (lf 7583703081) (lf 1103473178103300116) (lf 7583703081) (lf 7583703081)) (lf 9003002018649834291348) (lf 140753864851676)) (node (node (lf 118757994446984) (lf 1117019159478976552) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911276699) (lf 1103500668712976446) (lf 105015911276699) (lf 105015911276699)) (lf 14832738461) (lf 3244331)) (node (node (lf 123705863938193) (lf 9150639001836842729524) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 7305631310497920057364) (lf 14430036163) (lf 14430036163)) (lf 1099008066820014244) (lf 3441003))) (node (node (node (lf 80999653353768227677749252) (lf 1008922871206674443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 9150612001129799385178) (lf 129204361715875) (lf 129204361715875)) (lf 12396644407632502292496) (lf 2007219)) (node (node (lf 1220629) (lf 954862082686615592) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1103475377529241626) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3187075)) (node (node (lf 981886983952629915) (lf 9150566939844758159404) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 860289795624386718) (lf 1103503968455868496) (lf 860289795624386718) (lf 860289795624386718)) (lf 14967038111) (lf 3375425)) (node (node (lf 8338730055520019054755) (lf 8486466144289054965814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335753) (lf 972859989864153110) (lf 14564335753) (lf 14564335753)) (lf 62129454243941) (lf 3506547))))) (node (node (node (node (node (lf 286727) (lf 3424633) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 8412724203990356328502) (lf 55528894308389) (lf 55528894308389)) (node (lf 118761216065672) (lf 7453223280784909303834) (lf 118761216065672) (lf 118761216065672)) (lf 66527500754985)) (node (node (lf 95118293049477) (lf 1035945568885194763) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578930204834) (lf 8855464099248444571744) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 132505178595533) (lf 1859763)) (node (node (lf 10182836931262867980292) (lf 1053941275965161512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 1103472079396962336) (lf 12550824083) (lf 12550824083)) (lf 1777753) (lf 3482023)) (node (node (lf 18143888236557) (lf 9150666019036560490540) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021586976) (lf 134704670818392) (lf 175926021586976) (lf 175926021586976)) (lf 53332689952801) (lf 3195205))) (node (node (node (lf 1597603) (lf 1035913683047514123) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049348) (lf 8486529196882861523002) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1053962173263995074) (lf 6494001601647080685604) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1062978719843958954)) (node (node (lf 1187975) (lf 1117018059967332359) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1103486371437723656) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 7986798647)) (node (node (lf 117110136348821) (lf 1116994970222805032) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 1103490771363348516) (lf 34638307581975) (lf 34638307581975)) (lf 1843417) (lf 3326223)) (node (node (lf 1302559) (lf 8633995059783214399540) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 7453160222693544607756) (lf 46734412128323) (lf 46734412128323)) (lf 7181475939) (lf 3490133))) (node (node (node (lf 11074183301) (lf 1035922479140667403) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 9150666036628746534988) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 792726999885283370) (lf 121510062301325) (lf 121510062301325)) (lf 13503521126143398363182)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 1103489670241091596) (lf 11879702699) (lf 11879702699)) (lf 12544308436063486623812) (lf 140754200477940)) (node (node (lf 10134659209) (lf 1026940568519524392) (lf 10134659209) (lf 10134659209)) (node (lf 8120623145) (lf 1103489672254357546) (lf 8120623145) (lf 8120623145)) (lf 999920078253801626) (lf 3522845)) (node (node (lf 14966841503) (lf 8412724202890844700724) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 792710507210866700) (lf 15369543813) (lf 15369543813)) (lf 13134604255219359170628) (lf 3424613))) (node (node (node (lf 1188972292462395396) (lf 1116992772206690358) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1400875) (lf 8855446079352376918102) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 909835983359918150) (lf 14027448523) (lf 14027448523)) (lf 958563)) (node (node (lf 1812127763) (lf 8855473069064303984668) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 1103496267847827476) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 103367511432038939215151126) (lf 17181884638)) (node (node (lf 50031738724379) (lf 7896017206044386557996) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 1103503967650562116) (lf 102816283967642) (lf 102816283967642)) (lf 53332690001999) (lf 3522861)) (node (node (lf 2885984291) (lf 8412634131997808754742) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 891794097059708948) (lf 127008023044291) (lf 127008023044291)) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 8855464076158700388406) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291179273090748661770) (lf 7453250302382673575962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66528037642281)) (node (node (lf 774704907479523460) (lf 1026940568519524363) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 9150666047623862812768) (lf 26941055131661) (lf 26941055131661)) (lf 15101206733) (lf 991349)) (node (node (lf 14295408787) (lf 954863182198259752) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 1103489671583268896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 66526963769429) (lf 3211529)) (node (node (lf 1279039888305635340) (lf 8043600170231632674868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 6125057697579801018376) (lf 5033746499) (lf 5033746499)) (lf 1585320401457250336) (lf 3293511))) (node (node (node (lf 2483101701) (lf 98959536488459) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9150666026733141884986) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7453277329477995986980) (lf 42336231399437) (lf 42336231399437)) (lf 15906726093)) (node (node (lf 1302663) (lf 1080990361923141643) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 1103500665089097736) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698586323) (lf 16712130775)) (node (node (lf 10256632915856606773254) (lf 963886874261880872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 1103503965503078436) (lf 105015642742935) (lf 105015642742935)) (lf 1558297154224275530) (lf 3162391)) (node (node (lf 2080595991) (lf 8412670159695316156468) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 7453178237092054122508) (lf 55531042021381) (lf 55531042021381)) (lf 15772459235) (lf 3391835))) (node (node (node (lf 73735) (lf 837768495797583924) (lf 73735) (lf 73735)) (node (lf 7046766631) (lf 9150566961834990714964) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 909820590197129258) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129454063665)) (node (node (lf 11879456909) (lf 8264961085922410414108) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1103500665357533196) (lf 12819226795) (lf 12819226795)) (lf 117112149942421) (lf 3113076)) (node (node (lf 10805747849) (lf 1035951066443415592) (lf 10805747849) (lf 10805747849)) (node (lf 991273) (lf 1103500667370799146) (lf 991273) (lf 991273)) (lf 14832853197) (lf 3227941)) (node (node (lf 6509830173) (lf 8486529193584326639668) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 7969903243938975268876) (lf 125908377182341) (lf 125908377182341)) (lf 130307497681061) (lf 3359079))) (node (node (node (lf 106507) (lf 1116994971229945914) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 9150611998930776129622) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 936859780147445834) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 14161191059) (lf 810742494416699432) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1103469879702585366) (lf 3691421747) (lf 3691421747)) (lf 122610110881991) (lf 16510599358)) (node (node (lf 102814874558611) (lf 8412535047308448284716) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 134703462809670) (lf 4228341791) (lf 4228341791)) (lf 15101321423) (lf 3391803)) (node (node (lf 12013838499) (lf 8265096208204882935862) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 747680008495218710) (lf 13356277897) (lf 13356277897)) (lf 135805189808295) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9150639002936354357302) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206375243971) (lf 7453223284083444187168) (lf 129206375243971) (lf 129206375243971)) (lf 1630363545429098570)) (node (node (lf 918828892453707908) (lf 1117012563415990362) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351106279510458380) (lf 9150666049822886068324) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 123709085556881) (lf 2040053)) (node (node (lf 10537312389) (lf 1026920777309929512) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 1103500666699710496) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14564384981) (lf 3178765)) (node (node (lf 88521223397517) (lf 8633895980591412068404) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 6494001586253917896712) (lf 15235326147) (lf 15235326147)) (lf 9445746397716005191888) (lf 3457357))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 9150566957436944203852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495237412451287052) (lf 6494019617145101828134) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177901)) (node (node (lf 1695903) (lf 819740897712603164) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 1103463281961631756) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14430134467) (lf 2023607)) (node (node (lf 10671546515) (lf 1053958868151468072) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 792724801734443046) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122610379350171) (lf 3326231)) (node (node (lf 10805829787) (lf 9150539922645040398388) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 6272631652368769122316) (lf 15369543875) (lf 15369543875)) (lf 15504007363) (lf 3318163))) (node (node (node (lf 1122439) (lf 1008905281637974068) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 8486529211176512684116) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 909823888732012592) (lf 5436465227) (lf 5436465227)) (lf 1657386792259289136)) (node (node (lf 14026940553) (lf 9150503880653881835548) (lf 14026940553) (lf 14026940553)) (node (lf 3288703017) (lf 1103466581033435156) (lf 3288703017) (lf 3288703017)) (lf 9003002018649834406036) (lf 2007277)) (node (node (lf 972865490509791368) (lf 1080989262411497512) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1414164371814629402) (lf 1103500667773452336) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101304989) (lf 3309863)) (node (node (lf 15100813471) (lf 8634112153373526245428) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106338197510) (lf 6125012668180596998164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1099008066820260004) (lf 3309929))) (node (node (node (lf 1155085) (lf 1080976068271767563) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 9150666042126304673878) (lf 129204227498147) (lf 129204227498147)) (lf 62128917192783) (lf 2023669)) (node (node (lf 12013756563) (lf 819754091852234792) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 134700241584150) (lf 12282405043) (lf 12282405043)) (lf 118211661586583) (lf 17249018097)) (node (node (lf 120409073868947) (lf 8855392013067104190508) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 134703731245130) (lf 12819325087) (lf 12819325087)) (lf 14967070927) (lf 3522875)) (node (node (lf 15235080355) (lf 8043744286519220420662) (lf 15235080355) (lf 15235080355)) (node (lf 14564335813) (lf 891795196571336726) (lf 14564335813) (lf 14564335813)) (lf 1108012517094375590) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049378) (lf 9150548933142830039098) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 129207314768067) (lf 855771897110446112) (lf 129207314768067) (lf 129207314768067)) (lf 129207851638955)) (node (node (lf 253963) (lf 1117015861950873696) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1103464381204840456) (lf 97318390292621) (lf 97318390292621)) (lf 16174948497) (lf 8121147495)) (node (node (lf 14295408773) (lf 1116992771199516712) (lf 14295408773) (lf 14295408773)) (node (lf 4228309015) (lf 1103473179177041956) (lf 4228309015) (lf 4228309015)) (lf 15101272277) (lf 3211535)) (node (node (lf 990879889489084564) (lf 7822338320538517733428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 792708308187611144) (lf 14161633475) (lf 14161633475)) (lf 9445746397715736690848) (lf 3244369))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9150611993433217990732) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 7453340380972290916390) (lf 114912724082829) (lf 114912724082829)) (lf 8855504637150434525356)) (node (node (lf 2214731789) (lf 1116978477548240924) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1103473177566429196) (lf 4228243499) (lf 4228243499)) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 14429905047) (lf 1026938369496236072) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 936839989810561062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122610245001371) (lf 3375389)) (node (node (lf 10671579287) (lf 9150548929844295155764) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 7453232280287582666764) (lf 14295867589) (lf 14295867589)) (lf 8634112179769926238370) (lf 3490145))) (node (node (node (lf 1122313) (lf 1116991671687872523) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 9150639019429028773972) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 909831585313407038) (lf 5302214727) (lf 5302214727)) (lf 1153054011597390000)) (node (node (lf 7674638256168252833928) (lf 9150593952646429409308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 1103475377126588436) (lf 132503030849709) (lf 132503030849709)) (lf 52232775721031) (lf 17249001695)) (node (node (lf 118757994430600) (lf 1117021358502264872) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911211163) (lf 134702925938750) (lf 105015911211163) (lf 105015911211163)) (lf 8265136760400524181660) (lf 3326251)) (node (node (lf 15100813457) (lf 9150666023434607001652) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 7453250299084138692628) (lf 15503777987) (lf 15503777987)) (lf 1892455) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 9150621008329054142554) (lf 129205167022243) (lf 129205167022243)) (lf 12396716465226540220432) (lf 2023651)) (node (node (lf 46731190509587) (lf 963869282075574312) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 1103489671180615706) (lf 12550856883) (lf 12550856883)) (lf 9076798002144061571222) (lf 3195139)) (node (node (lf 981886983818403986) (lf 9150593961442522431532) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 134704133898320) (lf 516145) (lf 516145)) (lf 8265145767599913156766) (lf 3408193)) (node (node (lf 1351717) (lf 9150548930943806783542) (lf 1351717) (lf 1351717)) (node (lf 118761216065732) (lf 82470754910230) (lf 118761216065732) (lf 118761216065732)) (lf 66527500755045) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p24751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9be039826e82d701c40b543d780aa0f5a03ec06f00f9103e03a840e87ab01541ea43d980aa0f62116c053045904c6028813082670144099413580a204d2097c051025d1f9e23c8432861f1a5418744cd8d261332265c6930995132634984c8898f1a4c26345cd8d2217322e3c6910b8d172634885c88a371a5c28d47e590121fe23e9c8090fa51f1e40487c68f832054409470190021c023a7c8010e9d1cae400872a8a5b20342964785901a1f923c1c7850f051dde3c287768ed71e143b547678f0a1d9a3a3c7850e8d1efe3e087be8f6b1f043da47a78f821e9a3ccc7c10f311d163e087448fbf1fcc3ef47d58fe61f523cbc7f30f2d1f263f987c88fb3207c3ec47cf903e1f3a3bdc77b0fd51eae3bd87aa8f431dec3d047b78f6e1fa23ebc7b70fad1d2e3f3874a8f0f203c3c3474d901e1d32367c81d0d9d205e40d86ce9027204c36747ff90321b3a3fec8170d9d19d63ff86748ff71ff433a47038ff619d2009c70300251c0638080128457014c11541af81ce01440d74cd58ab6335265ac69719691b3634b86cc8d5b1a5c35645d78d32175a18bc69d062d08de02d82368477016c11d423980b608e211ec05b0479135e34d84d6828701640a145d58d3217522eec6990bb9176634c85d88bb71a642ed44dd8d36137226cc69b09b1135634d84d489b71a6c26d43158d3a0c5218cc69d06310c4e34e83128d8f1a5c3634cad8d3a32b269dc5550ec71bd436e46c58b7600a2357c7f30ec5146e28d86af0d8930661c18c1887d301741f44d398de61bb269bc49108911ce640687389a6b070c6924d33837202ea698c02707a134be0f582209a5b0f942804d2b8a4e1682694c0dd08d202ea693c4a70ead349606e8d2388d602ea38bc71700fd348624d85a09a3f035405d472d8fce1cb268ec49b0cc5346e3c4870c9a33149c2cb4d1781a2025268ac0d1011d08ae15e822a9a270b1c05d4d1185c202ea67cc045012102960528cf90261343e0678cfb80b60b2405d4a218086025a249c49301751c9e015807e8e3b115c0278cfa86531c9c052432586520c943ab452d8e3a0292034c04f00d10d4e1a986150a5a2882392c72504591fde40a87f70ce9018e02780628ef3161c240471f8fce1de237fc013014a1c7c37f47918ef61e4238bc717014934360f6821c8f3b0294240879d0e39342e06782e29a13011c0f5821c9a0b013c05e8d049a0f02a41714d0580fa018c681c7110e35340625585630a61201e02d880684db01cc136476f902a1dba67fc0cf054e0b8a390c0cf054e1c8267ec1f3059a0a22673c6cf100a205440947098e121e9a403c2c919cd1ebe40a87ae8f472024403476d902a1e8a385c70b0ed933ce2228092991f12a43ab46fd81961bf23adc26f014a1c7c3ad4759901a1d62117c1c7017507a60f485e7045d1c4640087108feb207c3b64719901e1c623abc6750d9e323c3fa47538cea33cc3e147218086023a38bc71d101a1c5a382c04501251bf601d808e800b1d4c3ab86fd0e0a1c343c7800480cb1c840524005800a01923c5c8010f1533ee1c783d68e471c8c052473190021cc267cc73110021c82391c7230e6604ba002c00507ad1cbe406872e835f06bc0974cf7901a1d4a39dc80f0e751e2640687888e3f203c38f4cf58e5e20343864729901e1ca2679c81f0fe933c60f38cef861a00d41054ced8e0a1d5a3edc8150fb51c963ab80a50e0a1c92113c2cf0509087e10f8019044d08ae0f4822a99d703c40c04ce980b60b44673c1eb046d339602d82d103d608e23f8c6530e0f1c1c3f84ce38036009c10e480b8de61ba20fbc69b077e156426a41f583ea07dc34547098e12202a408c8110d9d338609f833a99bf02142294cdd82ce063266dc11919af1a7417b83148b1f1b3c2c78cd710251bde34b86f70d891df665380288e171c2c3be4cd98086088266bc8150f7533560ec811b033d334e34d84ad0a2e156c08d84d699a311d432c4ccf8d360be409083148ff31fe433a4ccd8932197a3d2c8090f49332e3da87c10ee91eb640f87ac999303641714cc78a621ec633a87b110121fe23d4c81f0f5133161b18365060a0a0a3b4c8090ed1330e01180250b7d33061678280997f0b341414cbd8ab218e41e48448997718bc2a78419089132e6361858b196f201c40487bc996b1bc436341ef83de07b41b34cb386c60d9c658c1ed195f0b3c14145038732140a51ec46d073210a237cc6f9147a17f43048a42947b291c2ff8a408df328fc51e860314751b3637c86cc8e671f9c3994cad85f20c4a059c0b3005132ae34885cd19531b3c3e38809102d329e0f781f10d1532962378428994703bc25f46cb8cfe1a1427f46ad8d5a1b2a650c55508a5327e05380af03c11b2634b86ab0d9132761748c9b816a07823cec80d0f393266086820f0051140e236842089fb140c34084fc89eb086c109802889d713d42758158992f157436e4c95881a324e2978c918d9e1eb4647c81f102132360f98280991720143e2c8150f89322614a8c878d9e1d8c3f98818990b155436e4c83881a14d2244c489093a02ea533c0f902f5294e34286810be1292e5258a530a16299a525c50d0a1e292a640c4b1096600a263fc2db0cad31f617a836b06a931ee2b184ab0a5d31e61a2834f122a14344884c77868a0d3c48e4c7585b60a52361c68f0d85) (q (ReplayFast.packedGroup 6 0x97e130824704be2e62431c4b510c538062d385ca9bff18a4317842080fb340c03e4dfd8f7e205a6fdc6150c8937e616780ba9bef18bc31140a580a202926fac04b005109b60f3829104d937ce37a86e69be316dc6f7c6bb0d1537b623185e107ad37ae0df80f102850bae0e0835f059e0df2155c2ab019e024a172c2eb01560b926f4c55d011a0692366c6cd1bd2242c30589d49bd3183c30489028d9b277c484860d13a514a629486cc9bcf16942e44de5894e14242644de382320c526f0c1210629377e2a986dc9bbb154c26a4ddb896a15126ecc0eb02f1375e2d783c30ba937561d284c69ba712bc26a4dd18c561b726e7c5c70f8e1f726e6c7ff0e0e195a6e5c0d10125372634385da9b8f1e9c40b4dc58a9a12bc26b4dc383fe0c626e0c76d0f8a171c33784c69b7f129c3b684c69b7b12bc26d4dbb842e0c5a6dcc2f9062d36de17c83148c3720443ec861a9b6b0bdc4584db38d7a0ce26d8c3c31b5f12b426c4dad87861372690c6fb1a4136ae3ff87df0c3936a625684d69b3f0bdc18b4d878fb21d826c2c51f09a9360e1e485da91631af409f8338915f085c65648ad84f20d9a450c5610a89226e2a784190a8522462a88862910f16c42ea487f8d7a04fc435c51d09fd218e0b985448e871e9426446f18e8e1b3a0eec1dd0e861fd437888b10d1e20423a1c1dd0e861e8c37888b10d1e1ff242cc12509b520e62d985b100511d0e0ee86f111621d0c42c88910aea221c35086f51136143437988af0d86183c41c485983ba1d0c2b086f111621a3c0388075192214ca3a1c7431122077437888b1068a218c35b885910d60dcc37748738fb2204242cc68f00e201d403983590ce6324429a474383ba1bd444d86d30e8622b442c84a50d0a12d4257888710fe142445088731b03106431048a183ba1bcc45786f511361b4c03a806f08f236043ca843490b3077437888b10d1e1bcc45786f511361b5403a806f0a8610644398479108f0cf421a4827895e150a3a1c1dd0de222c4347807100ea01cc40887d90c3a19c41ac886b1b0a1bbc1b98d8283bb1d0c0ee88af10b21ecc3ef8827115a35e445086990dba18ec6c388468e8721643da87431136154c43f8693102d209e42c81dd115e1ed44138d870c62211a6c3c8590f661abc6bdc06f00e63692688c2df1a2107760ee8d9e904319dc36e41dd83ba21643d987df1af6361a0eec743113615bc2b888590f661f7c6bd86af104201bc03985930cbe0b4c6c286e9059602ec1708297108d07560ee81d50175369e08d84d69b4b0b6c14b485990b222443a1889b0ad2367a6d1c103032136863b382989a3311d468c4d9f9b0a1b9a6cec51f0b2d366e2b486e690b31d0c44d885900e201d46bb85330a6a21fc2b084a50956221c35a851309f6165c6c6c3eb09a9216603880750a96154c4488d7710fd1d0e6c687430dba1a7434b8859069622c26ccc8110fea0d62673cce70d85365e13c83609b0f1ed4413c6dd0d1a205a3a1cd8d00e201d40378743104e156c2a8855d1b2e21fc4488873115e35dc3d9879719a210d23a1c07100ea361c3a1873f0e8e1e5c3d68d99112214d433486ce9b33363403a806f0a9e21cc6c5843519a222ba6cbc07100ea156c2a8855d10fe22444398d771b1636563cb87b29b270bc41ac4d8d9b1a22bc6bd86330fb2228434888109b2307b41414d8d9b1a36446c588730c5e18e44568d791141362e03a806f1b15364603a80730f2e3644450862d115a187433387fe9b231e6434888169af301d40398d789b1b01d403787e10fbe1e646c6863911421a443ff4d8f824e0c626c6c8731b1711e421a4d898dca0d8a6c3c07100de063a6c2c6ab11621adc6c1c34510c5063e0e7818e9b031e9426383a5075617544504d7f88d635f625080ba9af701d403986330c5622844568d798b4e18726bbc4a90a6935d635a86ee9ae701d4230852c9ae3033405d4d6f802e08723eac54f0a911c0e2f487d50e05165606d85949a370f5c68d80609adb06f406d8d229ad71a7434c82229ad316d43104d678aae06926b2cbd30bce2f2a2b9c573096a150a6b1c1bf01e205e26b0c63d08a1357e18f812e8b3f149c2ccc59f0daa16620cac0eb036e06540bc407f843e088417d831480670304019843100fd35760bc817d01f2150a6adc5c517a11b162de86c48b7f16fc3454d598ab61b726abc6b70dcd0e761ce839b0d15355624386589aa71bec32c4d5185ee0c4a6a7c0e5006901a612680689a9b1ad437a856d0dd5189e31786269a9716bc2ea4d498c561892699c0591a65351e01580628b2b16540f04d45838e0df26a1c3150445350616581c71a4934fe28a84ad03ed34f631a8d298de61b72682c0e9028500d601a830d020d33ce2c481d0855b0ab436e4c9d8fea204264ccca70441207e3bb8674903b0e441f4481b88d20fa240cc6b50dcd20563c186ce90271244331480f8c5e1b72406c0d119e50e5e1cb83950d1520260308cf5035d1b2637886c890031bd43aec6b50ada1b9a3a7c20b0e9e1d723fcc8170f7e162a19ec799102d0cd619a868306791c9638880608e2f01bc38b405380a61c92002c05500091de608e8c9888b7116c3bc41e980aa07a23f9c06f1a091fae06c8c9c8fd30174694472780de1c9a030c04f00c1019e02780668b971a442e5416980e205a203fc06f00fd) (ReplayFast.packedGroup 6 0x10c14182cf058e0894155cc09180e0aac5c6422580ea01bc0398197044a0aac41a882b1b0e2e3641a820910550aae1558b93049230ba155c23f04862e72112cc3f183230ea050c82f0c3634643198695107a2104215809900160004050807100ea01bc039846f08461094013801b07420e6429f8225175a2eac6028c0d01260aac0658c0b171a0954030870d0f120f5c5d8c5a91b552eb6038806f197e0a1c14180ab059e024c1b18bb1175a2ea434185e70bf6077268cc695107a2104215888f909618fc3ff887d80ea01bc03986af0f2e1f7c14c84370c3a07fc1d285a30bb1210631d86371da2229241fc83d0db601c403a806f111e212c31988451af21f843cc87b5086e14cc1d283ab108221f441f488f907a1b6c038807500de18ec31b88a51af21f843cc87b5086e14cc1d283ab112a220c43ec4af0236136a424c8b30c6e212230dc82f1a32186c2b0883d0d2a01c403a806f111e18c443e87ff10221e5c3d68d8b086e14cc43b83a50756224c2938ddd1101223e30d8561107a1a54038807500de3b5c6bd888f0ffe20443cb87ad1b1610dc2998877074a0eac4208ecf107d3b5e34a8c869a3320bc30d883d0db61b4c03a806f1a323aae3cb8eaa9a33362c21a8d1910ed222603a888918f6224a76ac68306c13aae34a87fe913b082414c488f90fa2114316884890fb18ec31888a290ef20f436d807500de01cc44e86310c5a210c44c820905321d843b287ad0f3210dc1d283ab10fa21dc446c52309a921de0388075094a12bc29a888c90e705cc755461b907a186c34a86d300ea01cc4388d791c8e18740ee866f1caa21cc2b087ff192a1e5c4478d8b0ad22262439c6d31caa158431d87ff192a1e5c4208d8b0ad2210a438c69510e5186e34a807500e6186c03a806f00e6321c14b864d108d20f634a806f00e621c431d86330c7221dc6d2883c90eb321c14b487190ea1a54037807310e218f431a8845114a36966438da48fc735e41048da10fc5361e14c8d871af121d634a8ed71daa18c431e8ed110e93b5e34a806f00e6082464382989dab1a5441e862f1da22122769c2ff066d3b464398d789d9f147c6ee482f905e39c442f4ddd895e3772417c34f105d3b363f686529d97147427e4ec98c0208146f34ec7859208f2762c023002e088a761c1eb04753b062d7862d0bad37fe6ff86229d7f1a2419d4d0585f20d8a002cd0502bd000e00180049d7b1ad425a857509f53aee2ba8dda9d731bd43754eb7808e04aa513c6090c06289a75ac3ab1c013ace2a984d69d631aec2d685f09d5f0d9c14e8cb28a7b296c1d58a4280fb00ac03e40f981f214f2240c58909013ab60f682209d5712bc2a24ea983863762060c0c108ba1c5a753c68b072e3a962dc80289d47143c6734cbf83e632fa03ec0bd00fa0182750c0c300c1355e6ab837c9d3f18bc2dd84170c413a76171863705d1221613c82b090f7221443d850d10f12216287850b11093a6e17787569d3315740d24e978ab2136a74ac4a9098d1db63b687bb0b21014e0f280529d2737f42c84e918a7e05ea747c06f00ea2efa746c4bf0d153a2e02e8015003e35ac5934e898d7a0cfa395c72b0e793a1e34284da9d0b0b0c38b4e8384d631f2740c05d00b21a1433f850480a708fc0294e6b82e639aa004c78d0f161ccc0328009026139fe2d685d6973f1a1433f850097332e7c5cc4e7d8d3a325a739cd730e19300e2d285c68bf317e433f85f4976b39cc6018189176939ce0c581851759346e31e808d08a500463598e72800700440018d1a9cf710ac1e847878c6617521d8c3b10f0e1c3a73cc63b0db939de25384c69ceb1ac47374b9f847e2e7a739c05d00b617e2738c6ab196939be02d805905ee0cea736c5ad0bed0aee6b582b4845b187c2f840538576014a002c005045939ae17f83629cd315440d24e6783ca0b0c116447d88fa1c96392879e9ccb1bcc3734e638b6a17c2730c39308411e4e35b86e88a7b14f40c0464383ea08da207c40f0c861edc3c94371858a0dc26afc1b301c6357a72fc4b71cbb0e8434540a7814e0e4c024802889a301241e884d1080d197632e86d30cc1363602385da8a2715b437a85130b2e12b46c684fa9cb71ffc3ef86168eeb1dd43da85309cb31bd43744e578fbe1eca663c2f502ce331a51dc5a70b5228ea72ac6b30dcd394e34f86c29ca31af4345481b880a206c2044e4f8b4e171a726c1bb1bf1130e33784c30b95392e20c84509c9316b42ea4dcf8b4e373c30b47e785fa045418b433d867a1f9a723c6410b52185a722c63d011a0aca721c3b7078e00a2720c5211b8938fe02280969c7b03f418c4e3b8d4e16a43ab4e398d66202a71bc5a50d221d5a71ac4790ff138ce6fe858c8ff71fec718c7a7098d38be2ae844e9c5b148c26b4e2b81fa068a0c8c6cf0e8e0642714c5a70b91389e206852e9c4b12a42644e238b4e09ac206861c9c431f7c3b947f18fe21ffa70fc7ff1c3b1f242e34e1b8fbe186270cc7ff0e0e1952681c56d0b351c9e01580631a061c9a384c70909911d0e3a187fc9c2f371c2634ce78d1e339a70ac2cd03e608e2709c2c91c2307ac11c4e0f84d620443fa835483f307e40fd868a9c1b1b441828e0b8d1607ec1b34e0981ba128a703c1c106be05e2702c0d9037602ea701c2c7053a097e0f68280849b097c5cf824d1879))) (q (ReplayFast.packedGroup 6 0x395c29a4099902236ac3d68098989732446bb4c3f87420e4c2ea48c383f6230a619c6031ca530be35c85f098570f047244c1b867206fc078817a9833040c3fe8dab0ed21e942d1866f0ce20c3c26581ff074a176a60bc3411431303e1a2899493230d144c84999868a2662606c6b30be130262b18e32980f0bfc4514c0586e6228a5efc2ff10952f4e1b986b70ddd2f463378daa979705841b14bc98b4a17f470f4bc581ba0ba25e0c4b90d152ee63558e64904339943798820976f24041a789cc975f1bac3418362913322644754bad839e38ca5d5c34113fd2e9e1a4834b12bd2e761a789028f731eb43dc4b9b9aee0d2c53e4b938df616725c6c3e51d7920f641e89dc800b00140ae4b838682219a40ac815070d2c662d4881e8fbb1f943ee861c935f07b42ed4907820637923b6c5090206073c3b68de491a302c401448c383da175a459c341142122961a588a38682285a44cc34511a122561a2899291270f3410c85da911f12441e08402911b1a3c34989b691130d2c52a48858782176a441c1cf1d2522061a58a5e90ff1bc40c6487d85ba373243bc8050d8521ce4d789b310e31a44424486d91960d14461486393ba212e1a28996831b073c0c64845908a160c2c48b189093169c6d541918d26040c0c848478a1e14244df4845962e161c5c14843836e078241ec34f120d11f6062847c881f11842074481818a120215dc6d7057520be25a887e8fe718c444247e38a9e392a3f0c2cb1c091ece37a8d028ee71bec68e47658c6a204a22dc0c708b507a616081e88eab00ac3f9471f8aa63612330c5511091186e2a688728b2b070c74845138aba346a1b8c6b50a250c9e2fe8de685571544431423f837a1652101c2f906c103e60e180f881431bcc72a409f859a3232040c6370c5618d403a8081015a025404988410036109a040c6370c5618d403a84250846210400d809680eb08fc2fa809280030004315861b0c5a2294417863110960824037807310963b5c14c40018c3620bc41e842b0d2a028415580010102027c447806f00e601d45e0883d0c760a8c4528bb91af21f843cc8d5b086d027e000807100de01d40408baf00e62f0405086d30c6e027c05c828506be1bb204fc001010201bc03a882f107a080c04f84751d5610d2101c06f000201cc03a8081178218dc319882f01560a0c0f688811771027e03780750eca2f2c31b8073178220bc369809f177207b414182c70cc1027e02e806f00e601d45e08637197e3a3c3198071175e1b4c04f820317a62f4433085e3058e344c7338285037e07043aa8351174e2f2438f832706e11d96037807300ea2f0431b8cbf07a63a3c03a806f1aca17e40ee4081905e186c05082ab107a10ac34a87650102223a392c425084612bc1c984da81030204000806f00e620bc30d80a10eca18cc10f8881176d17d600c801b05060a9605c8422810320bc30d80a10eca32fc155883d08560a9405c842307320202152ccbf107a10ac1418027084611b4040c07500e617e40ee88710101089636d86d30dce1bb4340835f0a8902062d4861c8007179c0014001905e186c05082ab107a10ac34a8845054a223c2fa80d10db61b4c066859d0196033c05582ab054a20f4215807500de01cc3198001010208946268c4b1836161c42187e31131089605582ab197e0a0c14281ed04490266337853480030264000807500e6025c00c8043050631346158b9b1896306c101872508b517d615582a5107a10ac36d807100ea1c1404a80930082211c425863f10fa1dcc3d985f510da212444a85351aee129426d8882908f20f4319842b0126010c01d809503061a5404c8001013e01c403a806f00e621dc6268c0f18562e6c0cb820318360184389874b03a2161c42348778856024c0218019012a0a0c16782c710ee22061018b8c90ef01c403a8c07185e30cc0cb8383182d21260b98546854b20f436d86d70da601d403780730c7618dc15682a5114a30ac6bc87e10f3210dc2e28c4e908b20bc30d80a1107a10ac42280ad01a2032c21183930732100a422c83d08561d943828093003600ec211846708da100a420c6db107f05cc41ac54510571a241b34203840e080c422476585561a5442042ab907a1b6c03a806f00e622cc42486331146082414c87610eca1eb43cc8437086a0e941d5847511020aac43b852309aa12b425788888beb01c40398d9285571b6c3698d9c847f02ac0568283004e108a050c61b105e20f436d807100ea01bc0398561014222cc42486331146082414c87610eca1eb43cc8533086e224c1d283ab110212bc44640a1905e186c2b0883d08561a5403a806f00e62104050823f17820aac0ff8043012e1b3c6d0883e855701cc03a8c2b00de2f0434a883d108210ac2fa809700820aaa2fac07500e601c4607806f17820664155c30d17bd08fe050882f0c3634643198695108201d40378cbf0bea02ac1418285003207b411280cf17a23a3c5dc824517190896319807500de0894747823f17710896319883d085601c403a80cb012e0aac1af82248beb20bc34a861b108232fc0508d190c6620ac2fa821f106917d6038806f00ea2ebc0e18cbf1d1e0b1c5e88bd30506178c00f81fb03ba344c23885f4906b01bc03a8bb91d1e18cc11fcbc5047e2e32415ccbf0c6620f4215807100ea025404980190076) (q (ReplayFast.packedGroup 6 0x109c05c8e651772009c341883d0a3618dc141836702c222241a5869318961d12444c693102e1ed45cd451b80021bcc28d483d884e009c21280b90d26102c41e828313a2205c3da836702c235dc4d18849138521064c889cc907b119c31b86588e8b28dc424897c8def16cc4d745f5974e20f2292c3ab1189146e444842486cb12a44624225875637020c9c3491295064661f8889085102061048e9080f31a0c34385f080030d9436980011dee3be437b8d1880a7126c32e400186ca18d431986370db61b4c20580a11dee3be4040800100a622641a58a45152a14944c240538a362322000c36501021b4c77c800100a601e431a863308160d2c472884911ad0206112884080f30284349863708160d2c46089831082099c5d840538da618d477c8ef7014218cc31b840b13a2014c4d4884913a9014e02988491e09014e463884104ce3bd2000c18306ca1b4c77b80a10d2618d43198081000218dc36d840b00f2040c40b87fd0f4e1da40c98053147636ac13388350dce0584355819112d20a446ee830f05de27a20c9cef70dce1aac70b40798da63bdc31a8633032601e44248f051da101e677b835100f23b620c9c6370da6064c77c896a832718dc3698ef719a1014e03d81030d263b9420587ff102e064435787970e8a058421a81930a8a20d40d480c7073e099c65f85f508462ec414b8299025611540298ba2899b13343e54e1786820d2c4b8436586ca279e37986c893af1bcc32c49d199a225aa4d3c4751d2520fe2a7841102e620fc2a286850d1232cc1b185db059e110c14181a1010a007c726496f8d0e32ca466c6bb067515062a0868a918b1a4c70b466980ee0a6a042c0850cd1208625a879b8d7a04fc27f474f997e3b4a364c4910cb10d963798e5d06ca1b243798ef70def0d2c37386ab1db91b263798e5d06ca3bdc4c583451df226da1b2c3650dee102c3798ef70d920d2c379874f1d9e0d04466474f9df2239237bc6930d921bcc20588c50e9e231a364c551104114961d5807b0f350d961b286c90de63bdc205834b0d261bcc36787470a4a3b3c37386ab1e111496081896912de01ec0c981cf0682284450386ab0a4a1bda4b7c34112dd25a61a089e68d930284379840b1db6146e4d3896913a2275c1d5807b0b4a10dc3ca87c70f4a171c2ff89dd0d92146c2838e7713793b6e3798ef706a2102c03c86f31da23b3c76ccef913a93b4677c89a880f33c1403c88949cbb30fc444842290930eac34988170ffa21243cc87c7086e0a4475a483f8aa220fa6d1c39f1cb91e6e08184370f2a1e6c3d287470996368c25281610a893b3e349874e9cb7142c2878a649bbb1a4c1048e91061e19cc36084c88e9f0eac3a74cd1868a258a3a7c8170f32334421940798d2601e4424426d8936196203cc3ab0b4e1a4c40b87fd1cb61e643e382c1086e3ad42e3807b00f2079c136860d0e9d2ebe3e38eb49113119c32c4881911226b2439c04301210d965dc83650de63bdc4368edd136d21b61a58d0286cb21cc3798ecf1dee0d946ee886286cb10f477186f311020d9477b886d06963b62440c54b10410d96439843d0de63bdc050840b06ca1a6436e85391da10d96440834b06ca26561a08a0a91031a4c5d788810a1e1f041a2880513262654602c5ff1ca52ede5db834b1db5272675588ca91031a4c4e3888113490d9634981cf175e1b3c08187830e8e06340c9816100ee0d94159836913912ebe34989d51352220640b87ff07561e643e48437110238024e4c2d3070d13363d384cc910307fc03b82b490e7099c21e8ee3081621cc34c8efb0de602845dc86dd0a722724781888093931bcc5d789c91dfe30144ee4eff8de63bdc4e48c198696212a4e4c693014209d413882671dd2102c78389c918323bfa784c34113d13c1e1a5827504e2099c774840b13913c161a28988910322044d94f039e061a541a58bb114b53c0e4468bb113613c061a4892c9dff2ec44744c198d26306277ec34f11f53bee37d8e058a961b726eac4670cbd27263498bb11baa272411b85f89bab1a4c5d88eb113931a4c40b87a71b5619bc4ed89c90a1e37547024ef39c861752772c4bd02ee1512452c467084521ce133840b0de63bdc5dc80a110e63b9443888a49dcb02844398ef31b3921ce4398ee51deb1a4c77a887110953be635586e69def0dcc35b86ea9deb27445d889ce9de71a545d8834b15253bc61d58eef9b8e1332776ca890a1229ba775c3ab1ced3ba61cc846d08453b9e2868a509dcb275443889dc9dc715440b98545106a12f41cf8275084602cc043811703453b861a08edf869627d221ec8210daa10f432c4edd868227d276dc34912a53b661a088d29daf0d045024ed592160d0c4cd4ed19cca1a0c1b34ecf9daa1baa765c4ab0ead3aae1a488be9d23169c747cca90b91396e2d38e5a8877156421d846709aa12c425784289c971ad43454e058d1e36ac2d1c5a30ba930260e78c089bbb0d2c6024da18852119c2294cb78b1a32dc3614d9d86962a5242cc559079621626c9c68f0d2a21726c5c52303ed332e66583589b0f0d244b04d8586d235d26bdc34f11f935e600d82229acb129c3f24d5b896e00a268ec13f1d95346e23a85129a3326dc681c345131532361a2898e989b074c05d466983b20682333cd110cbd18763d387ca8133026433386690c3a) (ReplayFast.packedGroup 6 0x16a435386410bd308a42f44c7b99223402617c3bf1c2d10462ae8411135e0d9c1b1801f059e0ddc04280ba882315dc208854689fb15ec1f084fc892711bc2bf44838906124a5d7c4cb0c3a393a5d5c1611a0126d6206843293672ebc3fe49b1875638aa4d2c2ef133f12ac354875692df0e741f448898d223a42434c3ab111120fe1d28786906b0d0c4fa42e7869e24ba03ac73d00e9037670480dd01720b9a25bc4b709e920ae0f68cac8fe31acc3744769896e392a39ec2f91bc5162e16d8e188acb1ff4179c7a505e61322299c2db0fe110d63d6853086a31eb46c542f381fa0c5203ace7100e904061e385d881630f0422440759db602c4080855102e60bcc21a888d06a226a44db89cd13be11e475d884700e90d4676d810102e602c41798435111a0d4461f8d030a1e2664782847900e90d46080817306a210d6058810102e63b6c179834b086a154434a8ebb187e3b7460b8f0908f201d42848baa80eb1f043dd81730aa23a4c2c581c90ac2068441a80750a8d10d61a5810102e63c42179c1730aa20bca1e6c46f08450c1e07e819e85e720fc3198787079a0f1c1db8689060a0c1c05984230a91040608082f3138a0d14767898e85e73b6c0808435136e02c44d489cd111a12a44ee840d10ba205c4088c950f6a1f642b18d77137e058441f82f313be391c61789da886b02c40808edb111a10d476d85650a661cf4648840d1aee058461f88f68e7b0d1478589888a67267c428840d102e20443da87d918f626ac35a8533136a391c4d887018b5a30ba299c40d0de60bcc0b085330b07158437345659db626cc1a28f0b132d10d676d89ad0952205c3da89a502c20d4661f899085e718cc1e6896f060a0c1c721426989161962080c0b1069604047678ed682031a5440b87990f6a37bc25481010a0e0d4477085651e12320c2068c9502c215842c18433086a1314380882b068225c41d6840d0d2a1ff43b48269142a0bcc5d88291061d1c0634a8ea68acb30fc0b081051c190d46546850914ea0cfe4518105827e0cfa080cdef09521a5440b87b50f4e0d9426483a501fa04040828f0f1dc23c2c6ee835112ea25c4641840d192a38ec0b08c7b0ac2260c65f897a86a31a541a082698952205c3da818306a227a443288691b42320c1d3840d192a14740b085610aca20ac0b48a150e7a2ec413487009bbb0bb41778f071bba27a2770c6951db6205c3da8ee102c23c4661f89949e1f37bc34a8f0b114537be76d8def1db93c362d685d89e1730fc0b088170f6a3c0c2b08bd2985f0f946174cbf8a3a20ae41f83e50d7217dc27d8cbf10552f463198e7e886f103421984370b060a445e8852e9e0f20fc65989af0bb6006436d8e889e0712a42984ee194721b7c53c8c8315193a260cf81a3019a024a740c13f1d1137be5278a5f146210346d5cc3f1b5630626c5c4a91905221e33688c4879b20fc65985d684f71a642d68dee816309ec05882ab8aea0aaa058c6390782221c6c5827b079a02c42ea86870b660d8477086e31d013bfe1dd85da91ef0d141a788f6879b157431c801b01120f344684d8d85b2373241fc6870b6626ba36fca790952295213dcd8b0aba18e413d8173107e1b8c1b186890d0e0c1c2a486df01120f346c681a2907f18e441f866084f70f0413d4e2b894e231269bced106c1335602c805702b509ee31c8edb110e09ec31c855d00b2015c00f888711a234dc0cb8cd484f7362c2ae863911a209ec04486830dc202c41b04d3782aa066466ac5d50d0e26ba13dc55d0c72234466a80891c563b820c8c0011a6d02c60c880b104f63b8266ac6850d1212fc2ed816f19651c162ad811b19aa1c140d14a3b8ab6141c51d4efb8b52190430c4ef98d461a844c649cb824e0c524d2c9c1134a320c4e54ef78376067a4ecc60f0c0e276277aced106c53b8e2568e4a9dc33b44014816f135d3b6e1e18e169db302b42bf4ed1860a0c1c0144ecf85fe1d3e1b986b70e9d3a9e1a08da09c1b320c6808a349b4328144ff89e9142e158c64a4cc58c7217524e1c3410692247a468cda108a11b7e0b98d8b082a1b7c3718e0d11a2331219fc2ff06e61adc4e1833e9cbb1b4c3744e4d817215fa718c8110f5a320a694c6990c6634a2715c699060a16cc3454e178ab6046c29184dc9bbb0584641496f8baa25bc2ee4dab82c2099c04c4d9d86962652615c6391855362e34c8639192d3466653821c99bf0bfc3a742998d2a1ff43ff87690d5e0c3c14c80771c5532be0e4819e9897058461fc2ff06e60d8a60cc2ff06e60d825dcc6b31d4d2e9e10485ca97370e4c2134a3b8236137251bc6330bb9218e10488628ce31da4338830e8e9f1d3c1b049d18d7616e434549c3997e0d8247fc34f11fd26be1b38caf06c5268e64586c290c71ff43b487c7061e218c2e54969895e362a464c6331c91231e2d982110bad22661a0897090c70e9407e84da8def1aec753443d8a9a12bc025804709b500065dc800083231bdc1414001832200043798ef71dc1064600089b70de63bdc681400180021bcc0c88bb9000202843798ef7087a218c3498d9d11322a6450b8a810b4a1a9c2548e9a913310f43798ef71831222672787cb9c621f2a41ec4a90e8b129c53141918c66064221ec43d0c661bcc00081908a37157466f443d8a3618d421e451b8de63bdc000840b084a)))) (q (q (ReplayFast.packedGroup 6 0xa6436482ef0a1a143c39e864b0102334c4de473d92ce334c4b2464b85320bbc32586c90102334c21bc5a70a1a1a4451d8c2f074a205c3fe89a10f321ed43e384370b950bbe32582990d921a4439e88170f6a02046698345132e0bbc4de473d8e7a21b666980808e7b3b3c32582990d92020436fc69b1df21a441a2898d0ac612ac6738c950c123c1420889988ce70d2c14c464b9d9e020414c86c90dbe064214cc08119a63b3c14c42ef9896340214cc73d1ce21b2442582ef02c20a62177c52b0d220d0476842999ce21b2439e884b0102156c348836704ce0a642d382ef041225c44d2897a8533261414c8a1685df212c29580810ab61a6c73885a70d22204474887d90c32226434886cf0ece386414a867305de192c6d08411182d212e0408e710d2227744df856309563254424cc2f13511cf676786c90e7a020473886df1dad1cf60408e71138a1b7e0b983630d3612bc30d86e51c151b264e580808cd314546d44531874a385a190c345121d041635e8ce08103020403a8321020a0cfe39e834b138d0c86082807501020c8419f8ecf0a370d141a58992867f143c03a8ecf0d1e1ff41a282f9067e262c501433f85f2377425282f286430d1476789f0820b0204738807514b201d4738873d13aa2a2434988170f6a021453e88b3020a30fc5d58a6e85570dcc459408582e630fc459408181021cf44258321010a0aac35a851b0d220d2c4e084a9067e264228dc08106421cf41b9834b13210c8604282ab01021ad47388a790dbe0c8473886910a3627343488995067f0cfc61f451b9a0a0cfe0b088170f6a21b42984321810239c41b9873d132a2732040c0850e7a0204190833f0d6a0d2c1a28cdf12c50cfe1b9834b19a10c864258081010a1cf419f834b05561ad43348cdf0a1e0d941d586910f8220146028345132e303c7828e3913320c8428d8e328cd3337c0c8433f90960204042873d05560da41b981910696143c1b283ab068a265c4c4833f0b1626622c3c6350d910cfe34887c10efe0b6c190838683230d2c6464081810a1cf4738808112d6041444c4081810239c4042884b0e7a064419f88490b0e04146aa8c170b1718d44f3433f867e27722c3c6910ffe1abc25486b51092161c1048c7504ce30646aa855d1145161e42485a705b61a4425489a906420c7466f899a8643157416d8691102e1ed43ff86af0ffa1e943e087ed095207242c584c90cd203f42c38c7e863b1f043bf8387063a0c843ab48a38d22205c3da8d030a5e146e2b08d74832339c4155873d0d6a337c65740819ce21cf41b98081113225aa040c3731ce20214155884b0e7a32bc451837305560da41bb8375131e1a443fe8c170f8e169c4248d550aba18d46d280811c1221741d284830322146c2bd80ba9b4b18d43798da504120d042e58867074a120c134851b0175369631a885d1aca276c300890a982f305c4ef4d658de6028432d8d410cb1263e657898f1147228c4ee498f89521a4416d88170f821ffc42487a70f6a1dfc3578387039235542ae858b099219a407e8dcd0b0f067c2c3898e8b17072440b87b5095216142c48f030a5e162c0b086151b4a0682334c4c9098e03f42e286691d31355678489a8995f3b5c4e2498f82c23c0a4c5c4a905e50d461a887c2929f15ec37348818d221f044088e910fda1f64329828d1c19212e0428e7110961cf44a786b519be22024a7c37311030d1476f898a90db1584377484b810a0aac738897914be293c39e89b704121a443fe87ff0f8e1abc1a08e0113ea0e9460c8dab04ce102c206889d18ea28c403b8a610aba18d422844118de63b82183c5ff0c1a253a042c73d010a39c4440830706963b3c738873d010a22044c883079ce22a3453489cd060e3b3c5054307894e169c34886a91d350216183834b0e7a21b41838ecf1096334477c84110a1e1a4440b834519ce1ed4426898f131a18244248d0113323c140b0808488230d2c2878173187e3be41a28ce7131a18242538999118a3b741d58f04860f21b439e8e7108220c1c657850906823b3c4ff4caf9ce20c1c7678691102e1e9c76b84a9099203f41a089ff1da236842b181610aba32bc71943078d2225ac4df89c5108e277440b856310921e9c3da8e331e0626a46f281c902c21574183441190da1cf47388173187e35544518e710e7a21b46aa8173187e1a442d387fd0f8e1044104897b1aca25c2208ce7102e630fc2a8886d1d6a0d044f4886708221a2475385489aab05cc61f8691133626fc42389dd0d52129c2d388c50eae0eac1768411135102163798ee10cfa18d42ae836706c60ddc0428d551bf126ce34889b29dbb1bcc770867d082121b6738873d1dba3b3c436441182e6104276ec691149a26dc76e816102e631ec5274edd987e3b72770c635192d3b464ff8c7b140937760b98d0505f21a7470586e51121365630e8eb48867365421948598ab605cc25784110a9221646ee4ea78aa205cc20a8d771da10a6610482ef0531359617786a91ac9212620688489d2707fc18b4e2b88f23a4a70dc1ff0625340e20582db0d221b3c3b3829b00ee31d43ff87c91c0218541d28d030b15369603b8da4996b1ac465a4e1984120a62706c5a70c31382e70589ae9c1332a47274def8ece1f326eec4151da135de08b80890345340e23a844a997f1ffc2d38e1a9923) (q (ReplayFast.packedGroup 6 0x2a465488f0912ae180c4aa4f098bfe18244ad4a918c0e18343078a909a3300fc68c4f079e0e2a5c3028a929e0f18043058a9a9e0b07e41404f0183820d7c6ae4e6188de398277cc1f919813b8607a814286af0bd41ab4edf838605e2679c03f0446087431d85d4859b031c67941f383e60b3411b4a85950a295c2878a92873311b41cc83e8909b18b44264edd88321f5276bc54b0ad2151276ac13f02b93b4609083189d37115c23f4dfd937a00a408683149ac30bdc6b08c0e9baf18246eac69119ce19ac7474d898242148c26c43a18d0a15142a483a10799355623784209a471a746aa4cbf8b6a17ca64fcdd50c4108be24c822e934b107c2a1489f8b4e1f243ef889f0b911cfe17a818f06d61cfc3fa835690a3012c60b477b8aea26923afc691197d19160db8178800f193406486150582115c03880070ef61912003c75f0652001c137473b83ea08ea22fc02d01ca0614061816b0e76018a1c7c0d700ae071c691428588be0e3c1ea41fb850a0a040fd8620909b16bc31148338c5a375a355ce710d560d2c1a4883a8d571aac42683451ce22172355c6ab00b6016419d8689106621442918c9e9067214c4198e7110ba14346c9805900ae371c6f28e7701fa0e940aa8dfd039220cc286805d00ae3a6c2c84c9f80b2015c0ae8da7193d2e0e2838da710f52246341868102e6362444846ab9da21aac42e86b717053b461a583450d6e21326d3c55b1b4d3ad60b38d008c37156c30d4ea78a46371242bc12b02b520ce42b88329d4b016c02c82f71ceb1adc19d47098e121b0a6dfc6f30f25227e70681ff04ce0ac2430cdbf1009215e1a783490686227c42b8e7510c13a6e23a84029d330f0c7244e9199ae088a0b8c55102e1395e31586229ca31bcc0c84989811a2622425c5511095224e31e88929b0718e46c147e38c5e1f8a4b1c55112c5231e31d88c69ba715346e943718aa60dc2391c6911c651136028872280130144004444b889a1b6c2254cf599ea019a716c03f0ef9386634887c08b3b1bd42a5859c9bdf359471c45298a5237ba705c5211d6537be50b891b869e246a2d1c60319cd16762b4859c8b1b073c2c6430b8ffa1e9426488c506160e942d187569bbb04e419d4dab8196024a6d4c5b1077a17526d2c6bd0a013686343867f06711cee39d870e9b3b15842cd4d7d8d7617da461c8c305112ec62068bb09af716cc68349cb8436272a6bacf01135135be10e8d6183d604126aac2f71be10a561358294978310946578bc09a4f0ef425884da9a430d0c4b84d078c66175a681c1c706c505c608881710345103e1c786150bce103a4b1c17112c532be05c8cae99bf0b1c3114cd9816a341a668c2cb05c532be05682e2991b07b41434c4d83820602625c0231add305e1c980288263038c0984c05873e10824e3c689062922363498c88896f1a646028699138e12da34ac6951119303e09f81051b66301e1688238980b0bdc7284bdf882a11225e5ca050686252a4b2c551097a05c44b283cd0a9125962a889650a8a108c0b880b28e8b12143a28a4e9783375421249cb89ea26f44e54bab8d7626843454ba18c2a103a30cc7d90c3128ee1c889bc94070d244a249e7869635ea4eec0f50d15272e0888314938f1af45e049c38bae1a1c18949c1822200a24dec2fb05fa00a24d0c30113412036022880c934b12d44b249a1860600a24cdc1970332057a4ccc34b11fd23e61a5834f11f11f9e3f3831705f600a20b6c16d03a6067a4cbc6bd09720c0c3454995834a068c0e98180932704ec0ab4991811a38ba19ac13f0669263e08c831884cb24ec1a489b6849b09341328261049e2e5a4c6c0ed01de1a2a4c5c1d9189926262ae8d6092cf2e843aa8bd492cb15442a14963897a151247bc8951167270c76a489993be0b744854895869623da440c0150042015c02e83d1080921b6238840690c712a421a48598d7217ca425c1730a912106104820711e91ece0ed85a083ab165c2d0856f03a91e662468d7c8e9f1aec2f946df8a4e3482364c56d014114662ab851903b61eca363c569112110d621a88108d6337bc14d44378d6210da28dc48f1a55125e3548d26890b12a42558a4c886f1bd4363433f8bfa1904440419186ea1ba2040c497090a02ea03ac19100ea0204738833f15110aae72b8c82853307b466c40858a1a2922040c08500ea064404082ff05f2146a042c08506960202042c74f0102064403a86c91129020603a81911ce20a644ea808105fe22ca040c1911ce201d414c808514fa275404082ab19a629ba155c69510221eb468082ab1795021603a81911ce202144ea429985f21b220c8c19105320bfc7388d9d05320bfc17c8e711082064621b834b086e06447388c070531186e08d8e2c886f064414c82f91ce22f7c4ee419190da186c1a5861b05320bfc17c8cd101021e6430d829905fe0be40c884370dbd1e6614c868902e6154404088910a9215dc08d87988c3702046698e710c360a6417f88990c3602042ad85a705320bb4344869110c51e662ad84db0346110c392461b8102156c14c82f90d1239c442e884b138a186c0b985490aee216408d872485331e6414c464b8b6e3a9214cce710532192c767899491470f942b08d1c8f330d2c325473d93a200a2339c17306c5192e04082991ce2272c767884085df0ee426d42998ce6) (ReplayFast.packedGroup 6 0x1fd463e416584a2098c12e8c2682c7058c0b286fe96ab06245d94b11976a2e920e8c18703a1280e3598e62934715641e48e871b051f5601284bb0faa3b7c2a1497b9346393a459c8b304ea34da459c02902ee3bd23f9c2790fe6222e15a80cf012108462d982111b0520662ba88188ad732b46db80471e4501f6286807c81a715ac1a5856b061a04f434b834901a62cb428e894481a7222c069856b069222cc34b869b0d3a0992459c0fd0db2040c4bd88b3034925ee34b88be91671a6434e82a7043d222e2b5830d01a604f407e86d90d2e1a345018b110a3a149c4598a69034a222c03b8a7708f228d46f4897b05b623fe643829a8ad7034c34b869d11fe15ac4df4b1196ae0e1458b48ff91fe034c2b5c0fd0d2e1a742b54a03962a0e145aa456b91ee04fc2b546d78756393a2b5c51d02b1034e50186970d3a034c2b589be81a71b4406986d70cc63c9c58841bd837a26da588c13d0a3a2e12501c34b01a61b4436b869d069e280c33189089407034c09e88ff0a3a2dec5ab864f170923fe34e899891171b4436b86628f37012c11140d381a61e6a412c3ab11f51e6e34b869d0ad623fc4df456b8d2e10e61a58a02837b0eac4d440d381b203f428e86770d2e1a7433e88f719c2016c458856b01a504f607e850700fa2e9c09e882501a710e40de86970d3a23dc0f0813f01a6056a21cc6770cfa1a5c34e867b03b223dc09f88b119c21e6c28082d108e210e2412cba70d2e0d3634e834d16222edc2878a02827b2e9c28386970cf604f44128b8311152c4634b869b0d3a2c444d54d5381c604ca5d3c07d03be141c33e86970d3a2e9c47b856b1161307e52c820712752e9e03e81db0d3a26644594b7f8d2e1a7447b407d8a0e03f403e815e9623211c4dc407d8a0e03f434b869d02b201f41a6813f11ed0d3634b869b0d3a24bc526834d135501f6262807d16220fe45b44b1180fa2c6c28386d90da21a5c34e85a116fe2c262c48bb694931a6434d869d125e292410389aa94db1a6434d869d14a224c410389ac8ea71d4c2e34a6588860f42098c1b3026122ee2d28e1e91671a5c34e88b28ad722ec33b867d0cf604f43cd8ce10ad60b4405d48bb8db21b440eb81c70b3522ce4df86970d36293408188da90f715ec732440f96222c745858b09081e2c4a136c5070d2e1a6c05d826d10f6222a43cc4a110a51ece36886d70cb110e64c580bb0386307a0dec6770cf606f40dc84fe84db04f43ca80ba827b19dc33d805900ba140203ec6970d3601f42628f25027901f634c86970dae01f40e9826d128a24fc2878609127a0c1c4a1426d8d321a5c36b826d14de222c300860b14e237bc53b43078936354a136c6990da21b5c287860f0c1a29941368a6c83a71a5c34d813d90f2293203ec5071e4a074c03e850f027a3c9434c869d060e040c4818f2d0bfe2412183c699117217fc79688ba827b1b64368813d0f661a644a68f2d060d04f634c86971e5a3c1c24d8307129901f60e985071e4a03f434c86d10d2e1a3436b869d1216256408188bf1e5a3c1c4ae85a5027a1e5421c865911660fac1f98aa90ffe01f43e48ba6916719dc34b869d0cf6140409f88b28f2b1b4436b826888731a5c41d869912b21a7448586d10dae196423a8491125a10e43ca87c70b96082447a8d110cb53ca624f866283a7141c79486d10dae074c32c8f278d3219e433b86971e4d074e79286010c1a1a6433c86770d2e074c793cf271e0d074e07e86990cfa1b4434b869b0dae1a74245849f0922220479689db020623a409e80bb0cb633ec1658e81116504f633b867b027a074c79585009e5b19e433b8f269e533ca434b86990d3a27561a489d49e571b4436b815707e61962794cf250a1e181c3078f290c0e1a6436886970dae0f947838f2b0cb13ca633d86770a0e140433c8f290be23cae34c86970d362a1424d8f069e531b6434c86d10dae101c0a585a10cb22a1a792c6990cf219dc34b869b1e523cac52c860714ae3c942f84f2b8cf219dc34b869b0c0218347938a5a9e531a6433c86770d2e1a6c499893b0bfe24d4793c3e50be13c9634c869b07ca295a43cc6990d362924306892e90a7077c2d048258d361a7443c88250206214a1acc2f104d60d62790c6311e413c8e13c827f044117a635385e89d8f3b1c32d4f218b6a188a78fc083056d227e169889e9ab31a6c6ac4f1d8bf63c74195868a9e3b0b443214f1b931a00a26e0cdc110ed3c6602080969a070bec1894c298c76085c73f4b998ab20f2426a4661883219825cac6b50afa1baa37bc1c31a05095635985f28493268437b424384862e645ca424384aa09241218c3084ab30a412a8c3c8a3f147c1e8497791e60b744bb4f178db6068278ac60911c13c4e25686bd027e14026d5c69b0a9a1b7265cc6a10ac632e201dc03b1b55372e0218dca9e23012426a4e278956389a2a0c54106cd3c3e2da8e569e1718e42ee4f098ab6136a60fc6d9033d2ea60c581851751307620a83a2982330741bf8c1e97bb01cc0388c1097b707ac19782d1046d000e2318002876300c41c6842f076202f403042418482098412d824f184d09065ed824104a630f25edcc31048e30a25ecc55909b9036e2cb80db0b352f5e34987c0974b2f645d24ba397ae2e8a5eccbdd030e2f625ebcbd7030e2f6a783ca911e0e25644b085fd12b9))) (q (q (ReplayFast.packedGroup 6 0x19f433d802080330a9c14f8b2100061b6433c867d0cf60b8416f8637013602740628b2b0c462ccc00c801f0043017423487e9087e35b43f081b704ae2ca42a18b2f16460d4c57d401f964a2ccc5988649164e0e2c6f685e10f1e1edc32340198d321a6c022844501220f4424580211315000e16f8003018602f45838cff1575000e01981350d321a6c16f828b00062cac5b18cff053a012c56682bb1cf61c9a001c033026a004c34d869d0516000c00c801f161e2b1c3aa818303163adc571401f853a0aec36c86990d3618dc145804b07a210ac227801f0e4e2aea00fc6990d3a012c11181eb03c6007c34d829d05760f442158013051619240348eb70e4e2b0455f8ab7057a00b4031870d0e2a1d643d0826f08b611fc073861315a2028c55c8ca50a56117a034c6990d360aec1e8842b0db20a2c0c181a10eaa2afc073879f0e2201a2073c64908b611fc56884550386344200cc69b0d3a2c1c5928abd0eaa060c0c58adb009204aa001c0330d321a6c1538b25008a000c1c98a64800700cc1538b25008a0a7c5908073160e013c00986990d361a7416f86491652115c0738063005a2b6c0958199011a2bec00c83d103520e44001832905822cca001cb270f221c742ef82390005039e22b870d0e2a1e243d0848108fe2cb421583ed00322c9c38e8b310bbe179411c8b1e806704d416f828b0c9200c41288033054e2cac03187110e2a1e7c07383b11651039e1538b2b053e004c16f86490f221e8422d8b2f08de039c0b5842b08fe1174599416b82d62cc2073c52b0a7e039c57d416b8842140c212802707122c9c787823908b20f5c2f28b1e81cf06a434d869d00c6117c386871315b61ce43a580410256060c166816b165a039c0a48af080670a2c16f813504a200c41d286d90c6e19242298033159a2af414e82bb00c61c543d0845b03ca2b421d8c42d1d35079633c8ad50c4611741e6847f085a2b2a019c013051600c401981e5165500ce018869b0d3a018c3aa870f0306062c38c8eb700662b9a128c031160e2c5467f8abb03cb00cc5c7871a826b013c33c867705be18dc3248137026a2c1c5878b1d19fe0a740188abb05762c2c31182c103ca2c5c24883f1114a17c45898e13085e103a0f2cb1d05822aec5878507163a1a6434d828b0922122c45288811a222c4c0d38461085e1c5a09ac1370cf219dc16f8637051607942f985f100b611a468883f1026a2c9467f81eb1ad62b1c023875503162b8a09ac1a7009e19e40188135053e0a9c590862316660b0421f8b291ce6018a09ac03100be04d40f588071ad6011c4c94135834e016c1458b2d056a2af40f980630eaa0c6c38681870e5e2bec09d8d3515e22cbc270813483cb013c33c82df0c6e079402d8e130472385401381e31642188c59982c100e60a2c248848b114a344459481a70c2a11843ad41e5826e0794128801f002a35aa128c6370cf204dc0f2829d0c460b7c67f82bb009e0a2c32484910916108c68881a704a22da45c58ad316ee2d0c018842f08c23a12128c6970b322dac5a28ad516f209441d8842f07d617fc49645998b320fac1288b39157e2cd459e82c1071a10bc5d04599809e178c55f8b35167a351c1608e7287d71a5c34e895d048b0d2c48241e58d321a6c5988b33163e2c942f1825112aa24d424883ab125104de34c86790cee1a7416f849107d617c400c82390f36000e5988b33164e2c7c16182510005006634c869b003234c2009c2df004619dc33e801301d21a7434b88f7067608e419c801d0c6e3592009c01300be19f433d81e5026e03ec0db815483cb00740eecd11091637ba0e9c6970d361a740e981dd0a1214344db41dd83a61a5c34e8b9714d9074e34c869703a629b42858a89040e254a0e9c6990d2e1a6c284850d183d00e633b867d0d2e1a742cc401385c2184436882df0c6e196434e86991d8a007401186790cee19ec1f983f90936122c24883fd0be202ec11c81a7026e14040098b6915ea2d845928b6516721f5c27182451281004e33b867b0a0219e42f8869d0d323b1407086970d36004c5988af1165a2c9c3eb84e3150a074c1d58a32802719e433b85f100721cd45bf8b8b15ee2dbc5a1831b00a204bc1c581e50bce1ccc0ee80128e6b171439a87d78fae178c2f28b708faf2d142f08b3a8e6b1a6434b869b12aa2a141228b408c23005c34e86991d8a038401280230d360b7c3248aa316fe0c6c09c8a9f1bf62ab45598ab51dea2a840d5812f0e6a33b43eb849b09220f4455485c50c2208e455285e3048a399a308cab30d3219e433b869b0bbe17c430883f107ca2abc72d8ee714913bd65bf8139003a19dc33e848b1dbf1f8419c4e87867223da6fdc4751bdf18dc5c84b978a1627325c8c6d10cb12e3e3888062887f10fc77442bb804e006c15d4599867623da0bac2c11bf502960ba8d04801f0294004800f07a9095e1b381c106c1075e0eb85988497075c2cd424381ee05e20b2c24304ae0594125824304ae05945c842578486095c12e8245172d092e1258b8e99c318ac66f865a990f31841c08c22984f073c66e43078c660c1a5c1c5ad0d662e0c2f84bb58aae076c36f4bb387823c2a5d3c2f506d6383a185c4a706152e961e18f0c970b155c3b14b838de6232431983eb0cb12d5e15f844c8ec318f464b4619852a09ac30c876084c7) (ReplayFast.packedGroup 6 0x1ba2017c9a11b6500ae2ff8ce6803f157422440198de62e52000c6770cfa000400c8b7f003e0cec02c802b154206e40ee401f803200040158aa116fe19dc33e82e105be016c6f7848b1a663b7a00cc6970d3a23dc017802b0d2e1a7401880350296006456c801f162d00d6018802f0cee19f40ac833900ae06ec0ee40318da218dc1fe8658805f015c01586d90cee19f434b869d0cf6053c0a381530dbe2c5c47b833b067200bc583803109fe14041f081c71a2100ae0158dee805f00fc019402b805e00ac00086790cee0b7c01a83f10be208f41fe832f07022a9a01ac02f07e200bc01580010cf219dc33e82df0be2384c11e833900b61a6433b867b1a8221ac1fe83f715662a7c5558aa315622aa412d85c509ca24fa017c02b00b619e433b867d05be00bc6f7803507e6122c2f88d11047a0dec19c403580b62dfc09d8044805f0724017815c80671a6434e81eb0445007e00f8bb6805f01640008b7f027634440e486970d3a2abc00c848b16122ab2015c03900b21a5c34e88f702760772010c53d1525007e34b869b0d3a04f403e850904c9006602c86d90da216842cd848d038a3442009c07316ad00362b78e6480031a7434d80130032003400f829f00021a5c17082df051623dc12c8021029a34cc0dc813f0056060c0cb81db00622d3c5748b0303ce33bc6a7872d0ea100ae22a8259005e1b6436881e10b0212342cb8471005633e4215806708fa1c3c3a6804e8057017c20040218d3a1a5c47b86770cfa0ce419d81bb0f2a33ea00fc19b003d003600686d90dbd003600c829f000200bc02f80130d2e1a6c34e82e10516192447b8259176e003400f802b02aa016409d8d1108aa122c033870f0e2a1ca43a687a1009e031423f842b19f2073c56c8021161d003634e869711ee0c6c000825900320a7c017805f0516060c04680330a0e00340aa80fd033200d40f3806115f22bbc67a81ae80c3096401786970d361a34750870f0e9a0834105834b125a3bc449d403595fa2bcc58580c31011003612c802f0292019c386870f19ee1ca43a6806115be33bc006803480c30c6c12c81e7045633bc56e8ad9065e0e04570404f969a33c457340338d3a1a5c5db800104b223dc00c829f005e017c33e86d105be266c0ae836700b204ec09f8d1100622c5c5a7803307022dec5ae8d251aad00ce18d86770da20314422806108e21c3467b86e9065e2d045c381e916d900c634b81d3069900ae34b869d116a0d2c45f40218d321a74677830d001a240c4128108803337ec31b800103fe0ad4009869b0d3a0b8416f828b00320084015812b002a012403180bd0e4e1d546a3870d0062381c0278187163600cc587404f95fe00cc5824031817a01bc027806916b62c5401881ad030e2c042ca8b8116fa0b14232852c80d302f4037804f00d210bc0198b7716362e2c5af8467030e0b140d68d13160a14b40e18465171100ce34c86970d3a00ca034c06f16b22dac58781ad058a061c2968aff08ca34d45b340638d321a5c34e8ac715a600ce12e85c512b200b61a5890280571b640c181a10eaa2b3455d8ad304ba00ac1c08ac480572b5456986790cee1b440e0835f0fd2355c2f88ac91a6a178441b402182a2051401581bb0042060c0ed8755159a2b3c0e9848b04d9008634d869d025600540248020805719dc33e86970d3a3a1a010c6d90da206ec6fc81e1091a2b342cb80bd0e4e11bc01840198c6e00040ff82b5009e004c17082df051600645738ab700de02f43aa8d4715da060c386802115b208fc575846500562b5c0d8852d058a0b0c5708add0376016c3cc81e08057126c4214021830601bc0c38ad71c0e2b840d682c50a5a35cc2328ae50b2a2baa00cc637000207fc15a82e10516006402f86770cfa1a5c34e88f7061a0964245882d1a2604ec76f815480331a5c34d869d159a1d540c1818b03122c545808843061a034c12c890b11fa149c2858b7a800318dc01080008007012c1e84001803200b414e82bb0d321a6c145800100960f442158491159a02f439340018032000c16f802b00022b3456a846508c62b447458d6c800300ac04e8013000600b400c829d05760a2c01987270eaa10ac0c18001006208fc0318b7908ca2dd2031c461085e2daa018cb63085e2dca015c019005a0a7415d80030cf218dc0158acd0c4600c45658491114900c656a829d0c6e19e43118ad3158219dc16f861500621fa456485f10bc222ac022c48b1a2100c633b86d103761ba2015c28b017a1c9c00c802d053a0aec027867905be18dc215802b159a2b04563807300622b4c3118ad5114a0b04565838d00c61c343c4852d1bda069c3f48ac8805710ac00c802d053a0aec001801305c20a2c3248033000201142178b4716d600ac031870d0f0a05d2022c02b00de013c5b98b4b16f20b0403187550e1a060c29681a709360782000c6d90d361a7433d800103061d52019c29d0cf218dc311400188460f3421380b7000205e42a2402d8032000c02782e105be18dc14582b5157a01bc05e802b00c61c9c3aa870d030637ec5958137047e2ccc5928b2f085e119459484671a662bc40da852d058a0b0c5918b1f0376016c6fc402188ea2e4200fc041025500666fd8019054e0a7c59080030cf20b7c31b8b2b026e188c59982c100422c9c231801e80430a9c14f8b210db2)) (q (ReplayFast.packedGroup 6 0x20b60318e430622088a413c82703d600fc74848279d6216b41f785d481a7384c0a380d2904b07ac01f8057040634dc11180250b6218ec3ba44cf899e328a2d1c50b0b45208605b8420903b077c06f435d94962a3c53b850914c108b613b862281f7027c1138336810707cc70a86bb134208b467e8427010605dc25e80fa848707041ae824290132ff42c48bfa807b015c01e8f1a8217042c0ce47f78fee06723fdc3b30e211fde73481be8fd3245448f850f121d04ae31d812b118e390a136c2d7040a09b2266c3ab099a08aa3ebc6830d0e17ca238c4ab02ce11c23eacb990d0a360a0cdc52303351ee62558e368f6f1a9c71b47a182ce1d6a3cfc6911c111e162548167026e1d0c2c282c481db147409f81590f0a008c25c80ed0576303a3cdc3c10e351e5678187b90b191e3e1e080c28f130dac1ab477d87ca1ca2095c77d0ba90076012801b0255005600a801d00ae215a3c2c13f02b23b5401e812a8efb20e410c85dc8eeb231c779435782ce12a43ba835685a3074c168870c8eb70dac1ab47598d0e0c0c779475586962e723a8cd8713bd1d364ea895887fb0ff4229474b86963bf239ec4b50aea3aec35a8d6309fd1ce654781cf11d91ae61a4892689e313c46b18dda8cfb0584450406f8d0619f4344806e8ca31a1c3418cfd0be505e60bc8548838b158c23c81c48493043c08f8028835304e412440bf835202fa269c5b509a5117e22f865085771ae415d4009818e002239ac4150fa91cbe3158c9e8e27008c3894011802238e2309c5230c25079624e81e4835f18f40d7472d859208e20fac6b903e90a66150829885df156417747298a2e3c4a393c5151b610f8637a83e08e3b1534413471b8c5a352a38cc6b510f506fe0df8cea8e2f015c71647158d261fea389c01712c900460088d648e23153c5ef451b8aaa146a0b6c55102d91c3e2ae8d7684d31bcc134453f860227420eec53f03b90746023877c817f02fc0e8444d847608e418d82b908991c363408ebe8163155431c848f016116562d285ff0a161652385c0a1076238e2378c3ab0a1e3702334c1210cd11b7e4438ea28da3148c6d6401f88ea102c00f44c7894a1a1441f84c68d6339c42fa45a38d3e168a34bc50d0d1b1a8467342d385a611d432b461d8b4a103c2fe861d045519ee31b8d588ca31d8403a46498fea0d5a323c51d171919163198f2880571a7c01545778aee39922cac5951ced1866204881d080d185e257861a8c27047c1e284d88c2308cc0fe45e98d261d0a2f3c3b509a9178e08d815e8bc3149c0af45c98a42369a2e2c6b7187e0bfc1b98c1a886b059c21a45998d3239e22cac61d0b8d08fe34d823e8b030de43c9443d895e10f464c40f785fe03dc322453d8d721402296cdfd023a335a295c4190da61892276c57909da151c2a181c10d021bba272c0bb0aee1394276c6db0daa01f2272c5470a863574340868517a61bbc175862889c301ec47f44d39ad218a4318809e896f0f043c344938ab21352246cc4b1d6d12063028c9088ff09fc0fe430f85e20c3a23ec173135d002e19c833b05a2002a238c40d0556185a234c16706ad119601d815488c30bdc25b445f8c5e325a22dc34911e9115e2ba8820818718b40614455827e338c0f489a11add113e17a87f6888b15d4417443f8aea12d444d44338fde1f4c2f4442f99ae354408e8d2e881f142477543eb8d0e0c0c1808e430f0d0f9e2d286a50ce905362d781750c72030c3f181ed00860a840a643e18d6615bc37343d780ba28ea1eac6931ddd05e60bc817f0386150a1d8c2d11a890e3606680948717114c2a784290895068e023804303450e260dd81e101560df21afc26b1df50d661d58bae86a703bc6ad434d85ee348c39e42e19072085c0cc42c58de23372161c2170fcd0b06075817a8123010404842bf85da3a4a0dac6db036a372418b42bd897a12ec27a42bb8a3a34b2153c6b510150a7e1b58c7d0e160e1a149c62f1b010a3e0138e9f050d0a3620c8d4884df008c00b822084db1ac42e4425d8c6209e415a425988f21942128c6350df6321211fc6fb1bbd08f64de831684570eac2e3420d87963a5a080c5ad0201082e17b811d062d07e6336874283eb16dc1f385f083d3011c01f815a83cf0bdc08241e583be167a078c0f1178e2eec1468bc283c7123c65041dd8386124a0e9c6810d120ce20e2c40d0866389a0dcc6f5001a21e405d41b780b603120c4c2f104120d64135889d03120c3a0dac3bd079e134c3f3411185fa04446dd41af8a9e069e34e86dc83370efc5ec41998c76176a0cbc62d04fe390c6a5418b8c1a24f20c3c129087a36e20bac4190c4d05ae10a8129062d053604780ab01a232ec141413d8daa1b4c2248d1508a104de3498862826b18f44c841098c8216a430c40f181e2311c1488c3081e30a4c1478c2c81cf1b540d240d38d760ce2062c1eb00c5003e2768406801707d411c400988b206ac27180090016003a004c1ab09c60022061c5af0bb502f61658cc881471adc19c409d8b6a095204dc5ed0bde1a2a041c30301e20cbc1b1407d8dce19fc310400980120f52037c1f9051101a639b879107b101960d9806480cf015c68f406580e60afc0324063872e37d2030c13b0671017e29f8a3c809f020c0d240458236376201cc6f301763994235865e806b1adc018c6f306e6) (ReplayFast.packedGroup 6 0x40228e4503da08bc14482cf0dd108be00a86f30ec2000472286790cee18d4405872f04e6197c11786e6825f04bc714453b82ce192227fc63d011a0ad2271c707113e194a269c26b18e912f6764820505ae04be09787cc88cb0bd471d4463802a1bcc0068d7f0ccd108e16781fb08463be2199cd490666395a22ec40d1b9d116633f880a889b1a1c6f144439406027428184d288471a0407786e687f716d431443f58d6639746b4417591361984342854f083205d4780854687b3005404889a500510e7e00a86c48707145c6e243818ad237ca1a3c54f101d0d0620e84e4866716ec6aa43318ad21bd42cd416f8aea13fa085c16f02150cb62da8623063f1b4c72a431b8772124a166c01502462702162c0d9058e0ba215cc2330e9d0a9625385e881ef085c31d89c280af015c18b40af8aa61d8a02ecc8b1805016e2a68dbc80b3315c30a8c4680af1a2426d4045811a18f415b401581ee0d141a7883100b60164386805d002a149c75286aa802b016402d870d00ba03dc1a5868f015e015c66a815d01fa072435b8e6f06761aac17f801503b6213c02288231dae0b1442a40f79ce2016c02c8057054a364c42e834110ce1c3402e86ab0a4e005466a815d0b9203f473a882903920bfc07b886f1dae0b1444b405d80ba016428e8da4854b39c441d83431d4a219a145c5a51c39005602c8057002a0572142c6fb044508de09389c71e1100560ed8014844718dc0d341f58d222f220d9c4ab13fd06b6167806e835706946f5846482d33854769414b8b6607ac2eb413386f60062098c72b02d104be3b3829481e71c6c79140ef8a7611bc60240e9868a23c2071c2d705ba261a070c6910d26296202acc8109b500f601e83450686251201ec911069e27fa019c34f121d001e00381eb007e015c0198147007a015418a80f305ee08dc6fe80b503ea050a01ec14703d600fc02b8ec302723a4441c803c8067001c0f580331d86301c6d08cf30d6e032201eccd719e500ce00381eb007e015c02a8033029e0c5403c83df137900ce02b803f03d6001c02a8033007a04343258c0c807b03840ac403383d600fc07080330bde17b41ef803d02b103860f5800700aa0fd40a980790629034e35d80c88197092426c40c985ee0ce2063ce590afd0316009852c817f1bd43f840a38d16024625e84bb0051020e0418a11069e245a041c34506862562039ca1906d628ba034c06906860d3c4694069916e0d1445f4055807e088c2d68cf280270e7c6914007800e0fe401f81eb00ae004c02a872d1d86301c32e8cb51e0e0edc4d080a280cb142c287893c80ab0fbc01f803300ae294c03c8bb900aa07ac01f822300ae00946fe405587de0152028ca1906862582009c3ef03d600fc02b814700263b0c03c805100ab1744606405183d6350a009ce910272390a004c96105b623d2003c3f90026001c5fd83f90296308c5ed838118c1001e02880550026001c1fd83f9007e00cc0f580570cba01940048e151d2232d42e883c3109a390c4cb813917fa2fe45f98bff17e218543268a9d14e6142c52e4065800e3b0c1fd86ad07de01e418a88f680ab07ac01f839300ca07cc11b8ec3017201546978f210846110c22082b280ab0e4c02a40658726001c0f5803f0012385411c80b91d2201561e0884d0845014640380091c25004e00383fb07de0fe4096807303e6201c6748ec314a614f40288c6917ce31b462a8c4918ba038c22e80c903660c7c00940518cba177c028806908b2019404184e307b21e2c0488be117c601545f240919aa604c46328c530c9a1ab453b83471285020e5f58d5f18c5019622c87370e621e4403284e307b101a65f48c7118c231cc271813108c601a2039c00707f60fbc1fc803f03d6015c18d807317d231c463484e31aa63a4439b83b707821e441428c6f182e020c758884d054a08e2039c31b000e0fec1f781eb007e015c004872d1c2a08e460380b91d220edc1e0884d1c86108c070807318da31546248c5d08ba03240d9801280e701cc099812f09c606cc631407388b2014439b87310f2201942718285189e315c02a8c5e80cb014462d8c5118c60156064806480131aec00383fb07de00fc75888270be234bc36d863d0d0a16dc26b83d0800f0fe40f5803f029e01540038303001203146038c868013001c07580e1004a1ccc03981ab00aa0c6c1fd83ef03d600fc02b812f0e621d240048c6b182a162416680bf03062f3437e80cb01221de41e08222801303840d580c701d60c0c01f81eb08b2031470a8bdd0899001e02b81eb007e00cc4168055007e015c0f588510e6601cc0d5814f07f60fbc1fc86830d760cc40698e15047202d415c8e431a5e088c1458825023237646438009000e0e0c3c6400798da31246338007182900260048c5480e701543998381007e00cc0f5805700e62fd460383310656018c062c0ef021a09ec1114073807e00cc02b80e9065a0ccc06240558e660fec1f783f903d607cc403823719d2051c15c882f17fe2fec5fb8bf510122fcc5f8845d018e193402a81ad00e61e72417c82f18aa0e0c62e482f8f1a0e0c004cc590012316a3c6cc610012318a399c14f0e66201c6748c108e670fec0a78c2507de30840a38bed09c60fe46118459007e00cc0f580570e661cb46038c108e670c6c2ef86bb07b21e34399813301c2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c268424581a603e4195402d848a210c303802c848b17fc3068244865736fc06942b9804e006c11041fb895a14120d4c1fb0c49055e257854d02f203ac2a4404d8b720ae200ec01d009a045e0908cd681f30dec1bc818a819f1a6c257868a80cf1d0418a404d803a034c43d885d019e071c29186bb00ce197402680110be21b6c42840cf8916127c43340678a46033c0c5865d0d361aec3c085f30d5a019c34285b90b6e102430981a90492055a067c6bb046a0b2c2f987f110a102160b38e30809b08cc11a83df07c617b412486ab1a1e019c042821f078a0132042c69b0cce1de200ec01d10ae21dc42a401d81a61c4c11a885d10f6071c0c5832f0656178c35d868f0cba1ecc00883730b161b6c31586371d3a15946578cc900da033c042857f02aa03f407c801d1d520f342a489e7094a1d0a07cc6db1e2e045c07c868a8e27217443d81c710f2034c3c086bb197e178c2f987d70cba1ab416580bb00220dcc2c580cf0db615942bf83a10fee0cea08bc5b7034a1c4c08b47f78272358c3fb8117822e192a43dce3901a521e6069878110ba127c4338e3890af1aec42b85f290ab08cc35d88550be121de11983df0a59062e245849f0175026e1ef84bf013502160c5886f0c1a0214528486f925e1434498418b9cb6142c287818a90d709bc0e84867838e218e1bc80ba89a31344201485d8142034a42bc5b910ab16dc29645938df61b6c2c986588e8304a43a044d5823a08821dcc5590796135c26a83b904910f2e2ac84b10cce09241e584dc90a316e434285b70492135a411cf1109ad1fc636d86d50cb51e061f185f881a71afc78380d30bc70f9435e813f0a3a2e7c2f840d381a62a42276c1db0bc5034e06986090c1a250c276878112721ef62a985648f03129c304860d0a16149449586498aaa15961f087cb049513b627680d30c1a182435f868f12a2250c2b289390a460d2c3668ccf024224946e286490ac62522324c5231b8a1fc44a445658d7e0d2c36682f7094e1434347856489db034c30686090c9222f2069c0d3100213b23a0c115005113b642a80d30c061e0435b8a6b0e822384347838114f612ac3de8a570696273c17b84ec8f7b1bd434785531be615842b784350496064451344ed89da1ff23c0c0d30f960f8435d860f0d7e1a3c49f8381128e12ac12585531266142c1a587fd0d9a0bdc179424b8a4e1bd41258489104513a61da824887a70f4c09684e886070c0c6ee47418e821e0466d88508f03180c66d88428e83034c3e581d58dea155c29381d504961222327c3731cd5034e069864999b6215a069c0d3150e183c4a640d390aa183c45c80d31522215c6568db7008e03f434e86c10c1e0bfc0e78ccf021a24cc1a684a505e61d043c087bd031a16440b0864f0c92341242bc6bf06961b32422c39d1af9034e35f868f0d8221543078a91108a253449186bb1022205c3d687bf0696073c441858d0d9a193c2b082f7102a0da46da833701a624fc1198d630dd63ad436a8947018a151a42ac34f12ad214e0ff80fd061d21461a589d28b13059c2c4484f8cee0c4a422c8e30c1e22e2421c34b139d20fe36d84d49077199c18d4839821a0c5a41bc41f0c4120c631a8e7c905f048472041a78aaa069a0dfc55703b6067c0df815888db398c2368d688a6b09ac29a482d8ac6331a414c6911c3d0cce379862b0666202a3f3c0a10fce38e2413c5630956331a3eec26b0fb90aae0b384ab055514d620684ab02ce332c29a424b8ae2092a211c3a501fa36ba155c2ab1c450cce2118332904b09ac35847d98f861f64706482390a602ea404c3a51955201e359864b0d151fc625584348fcf071c726837c80af136c02b84b30962085410780288fc302ac64d457b8af602ea3e6cc4d030215c475c42d385a6144a3e5c379017d1e7604689948f33039c37342b585620ad406782e88f2b012c03f479183823bda136c731062905ee0bd82c104de36e20eac55703a90256067809480ab169403d826c802b005402a40a3802a028a048c0150121031600a80c48197005406541d1802a0742124c015049104ae00a812a835300540d44775802a1dd23acc0150eb1115600a84548a5b00542964197802a065a161c01505850fae00a83ea847b005411e42bd802a0af2170c01505c10d4e00a83528c97005432541b5802a06d21a6c015069906e600a81b880c70054031478d802a2142017c015005d00e600a80388f1700544594779802a2eaa3b0c01510711d3e00a8dfc8e9300544c54737802a305a399c0151395118600a84608e6300544de4081802a0202397c0150f311cb600a87e68e5700544d04483802a120a378c0151c851b1600a8d128d5b00543f046ab802a344233cc0151ae119de00a877889eb005427a40bb802a02ea244c015091100a600a80288ccf005464046618c6e0042326c7db0fa119261b48386834f18f40d3461585fe0dcc45844ed894e142c17941d5802a1bd40ea44e583fe22221a0c2d705290a3600a86350de6106414683410c2a13b41398d11199a139230ac63508320a3414981fb0cfe17be167880a8683005405c80ad016e0d022cac3ab0b29177e0b08eba8baf0bb418b45c987561bc4335866d0f96171a112c22510ed166e68d85908b13158c3ca453d86d2202a144c6830d0e0bec4058cc11cad08be37987610cee) (q (ReplayFast.packedGroup 6 0xbca351c00f0d7e00143048082800b00143c345e58d462442179c00f06421e94080800f0d7e00f42538e77074a3c3410982f30bca1d3a3ebc2130625040610d81008f0f003c63b478380f20f7c398465b8cb6180c78a47438d660e02390c9010a1e23f2385c479110517b638585ed13dd1c2e287850d13d5196e47385ff11c519664f9850b13f919160078a0f0bfe284a2f3c50f0a1626e21fbc2f907ed135e1e2804709b90926333852309ae148c2f382488bdb142c4fc45e58d061a1c274c3df0be1127e24f86f301a505460a88db6800b001427480f7003913a60028637002217b21fbc6ab053a095a1f4c3451229078609582170f0220e20aec215023a36e206cc2f9109e36da002c005060e1d0a002c743000a003c3c18894800b1d0c002800f112a07846db4005801e13a43a186330de63b1c134838b0d7e01a444a870b0f0205740f083170436084c04b8855004a0fa4002806d0c8a03640aa8d63162217945d18ba916aa3002002c15d0c661bcc390800483c318cc08e810d0fee084c42a40058c661bcc32d86330de633640f086590dd219fc3c383f707f200120aec6f30d6a14743eb849f00da191406c815c8faf18cc37982a70e43334432d438b8c6612445d983c1096e1d9439085b1071513e62ba86e682bb101c37384f902b91f361ed847280330ddc00c446d8d3e11b22f6c00f0bd91e0e6f187818d0e0bec17e87758de21e1a3acc00f141217fc5034743801e13a42f6c6bf0bd91c2e1a784208bdb020c00785ff0c1a10822e9c213196605dc42a45cf862a14d61e283b50e6113de1d5871482470c4c18c81230e610b3639882cd062913a600e84e917a223241db83c704261d3a279c1211d4d13a600e84e9195a36dc13780470c9634bc12a44e9803a1a7400786b30e1617cc3eb86850b6e0c4c43583148917345c24544d385ea1f72236c6a10d4627f2230c1ff112d10861a28918880717b415842438ad2090c75c439b9b361f320a5c2f50a69032e0238db6803b2254007c01d001e20cc0078117001e00741e18523019618ec0a586db0da2011c6868c1908c207fc26942198c661eca0d2c89b0de61adc2a984d10a4206e20a5c00f003a03d61e1889681bf00ec0d240d587763312030c37b00c1003e00780df01aa007410c821305ee1adc34c80f50ba6174403189dd029503d6293821b04260bdc35b86990f021b6c2e78df30a5a335c345856f0736092c202814705a1037e00e800f0dea134406a8c290f960f8405d846105ca354410d8c2b0912336c03681df01bd003e00e82190d321adc06a82f7001e03d423084030d16129442b8cd701fa17a41a7887a8807086c2e785d10f01087670a88668433354406a40f581aa0bdc35b801d04f603d43168d691d821c6c2368013057a0f0421040f581aa0074614846105ee09ec252800f10ae1a3c6a881ff01ea0da41b987fd05e61a3c36787670f0608641a7838511e6248414a893684330e1c1a7897705b624e207ac0f50d6e397207ac01d01aa0bdc13d8d510436084c35b80f510a9035623080d5043a0864201837b06f213dc00786b7003a1a642d683e1017613a431d88c70eb21d0c42a44e98d6e13a42b481e4843b118406a801d043a231c31d8461001e215c2d685d5074a1d6413d84a509e5087623080d509ee086410e81eb08060dcc0ff8461013a134a10cc46109ee07fc2018373003a0864025871b09a71a3c1a586b10d9e1d9c47c834f1212134c47744e99896338c10e84bf194d100e201846101a903d607a8338880713dc439804b003a1a642d683b70ef2174c20184e90ee9100e27b88730096007434c83b70e561adc625840290e700742d686b71cba1752421c043008e069227bc46109ee03561a580d48b17092c2b78df289ef0074230800f0d3216b473f8f0d0db60e9408083b70ef212942b2885709e723144f344e981ea074a230c01d0c660cba201c1b7066d003e1a5801d09e6003c06a840309d21184447858a880713cc007834b1aa203564ec8872801f13cc35b801d0c661bcc099871911360fac0c580bb0cc60354007801d0c66226c27986f30266062c33187190176035435b840289e71adc00e86990b5a0f944cb8e6d04661bc478680070a3a10120a0c6870015003e1e3814b0d3205043b08e4b09ee003a201c7870812100c34284f31085226e1bc8dbe912f17642ee86850b6216cc36d824909b5223e2e78460910305442cb487b926a180c49c4879828e1c3243bc0eb196521ce4828603121120fe2ec85dd0d0a20fa437c63b0ee91e063c085d490cf08e416482b090bb02ac05c84a290af292c307806580ca21ba3a1c01d0d32149c3a142c38e820b0a42ac6f10ec217522c5c1410b15210e1f5869900151fde31985dd1af61bc23d9c3c30a46032a3c0c58b02721d821f7c3ef000e39b23a1c1390676001c389c98d02b5189644780430732112a2f6c8730565032e6d485d50d0a16cc065458b8d0e19fc0a544e989ea16c4230414b86760ce40a58c06890f126424380ba816f02b405b81e089a31adc1bd85710dd5122e71f803b0811037e04b80de879b18ac197c6b70de6202c07c86588657148c6e284e91ba509161a589ba81a718dc016c6ab0cc5007606982450cba1ecc379858b0d6e36fc32c82cb0c6e3a7465780d5003a00b46a88cd705ee011c6b0822112de) (ReplayFast.packedGroup 6 0x17f647485fd11c91ba654e8a47143229dc4c388ed1506052c51744718c8211c2251c04309461d7c3208020894707d42514227844e1ba2375c26b053d070e3798dd083831bd41cd8ed6818f0a0466080b50172031c377407d803619fc3a0807d0c461ecc376417d82fa07040e186ea8f673304167837d004e208212ec3b3131101063d9804104b9225e318862291273514373488f8d3a0f3c771488b872e3a3241dc6f50d0618841218e610dcd1d066aa8620825304a441d8740870b0e14612488191022e4a42bc39f106e00a20abc1570e811f3e3e788108eb30e7c0148da30c4119ae335866488933454224470b868a1c2a39ec85708911c2e4f6850b13ed1be612181b107020c5c36ac681032a3b5a304c6b30b6a17cc196c5b50d66027c196862307623972214c4290c120d1450786031419182630485ff068a284a32dc5750d6a1cf436a86e68c8b11b435f868f0f82201417986c30df2196c34783450eb21c2c322487b8a6a016a43ac54d0a2a1cf2199c6f30d6a1cd419948738bfe1722435c6f306670ccc37348338c5e34ea0bac1750dc60d1a418c6911175203e4d782c1050702d414182568f0f2f5c3bcca5f12f2287474189f48ec701ec43a475d8ab2203a145c7ff0516128a2ddc12900390f3e1e788308b6f28a413589808987130c50d40b3873a02cc4b74545812215120c0ce890127265404980a90301130e4f489751d062912251c79f1531034652f80d114390e8e2db83a30be1035e06b84a2882f1ffc1ea88c50f92130a147c5bb051e105a2fbc5b70bed075e37b81d68e7f2954530847914611cde0b3873e8cb30d1432c42b191160ac2398c75b149e059c46c4727818618b439b86208df718bc310467d8a963b9200ec6670039189e17c8731051e189a332c6911d1d190e71483271531173641e85e8883f17346f383ab1481055e20f8156815b02b452c46278d0e105c39845c7953a222454b4573875622ea20bc4170c4d010e0218a44883b10742b9459187562982297c3e30b6a37fa282c4791b99010e52f8a9900862a52123cc43048e316a166c123041e085416644fb8a0a052427d44ef89de3ba438e42c98592190a266c21112bd019e02483930e62019a228c55908a10e8e34083a288671a4c2704431873e188a0e8c047194e1a2c0e885b1044110a62368ce68793190432943578d2638aa024c04900960c6212cce191d990846496840d129503461358978815b23945148a1106ae29f2047c43304b1010e2fe85a5099900564d183c90ab218e469388d100860054108808f015a03442148cbc8373155417786b7113606e2216c6b7070110466f8864b0ef10cc62168431179d02661a2891b013220042978331000a1afc1decce7069e0c84285803c8663026444a81f98242271c7054099868a02640fc850f04d9026604c8033868a00ca136c34f1229026644a8331068a02640fc86bf069e1fa20fcc1f9000a339c1a7852f0d3e1c04210409983f20d1444a8121058608dc667826d0a0e37141de88cf13ca25b450089e1081a059c1358098877b04842868727082109b60fc8005112a0484673852f0a2e36bc1de83cf04d914be35084118d7e00f20fcc1f90d7e020a0fcc895000a0d14208834f0d7e22240ff831901fa1fa41a2800519ce07e44874411800a225435f8ed109ca020a198c121033508963d1866483b3152c3b141b18a960cc20b7c4b50d6a05ba09ac5c70cde132a098c50f0b21042e2858224820f085c083811d021a0b841dd8832820f085c31e8317020e1a1c77f4107842e0c5c11e86871125013e2ac8668803307640274001811a157431a86b5045e104438c8e510032000433e8749090e3914421810b03da04d2072c6fb0eb900de2548e251d2a362c206852f006e03940d88131020d19f63558f1f017516362d6878682c704840b1820d1bc502c631c852718560f04058848f03c60e6437e8400831b163433e818c8bcf179c4d5850d1359219e1768e1a90af0e64200484f8792016a182c30504ea06661b382570581044610b81111b761a1c17d86f1033111761d5845c8587085c16142858a960a1241cc0471d59049e11b812690671cc418942c5808a0b1427f4237846e0ef43994831877a1cc2092c0d50e65044e09281130ec1144e67481f3040504d628987370269049e6c781270f2a08da169c2d300891fde6618e4a8bbf153c2ef47f38de620c2111c6f3044515f632082588af715f42bd46638316198a3eec11102551776379867a858718ec6d488c70bba0f3c161420d8d120832276c52109d9172628785c8899f143465c42438d06090a1cac395099d1cd6379881889a31ad44a7435b8a9e1cd2177c6f509a103562d880d481c31a3c07041ad86b606b20b1c4b105dd01c603881628dbf143c36f46658d221ff20fcc66503f10d3634e834c887b1a6c21e43e78d220f9a3d9c6310fe51cce39981228e3f1a2429a871e8bef0e8c34085f684871a241218ed68e9f0e5c1e8c04907a1007600e871e8d471a24177820d85f61d0410687308c1f0ddc1ba80ba85e70d142f64115822a199c403401d878a0ed43a086671c15001600e80050c06183c1a2800f05e6246200ec6a30f661d3c00e44bb8b6e0f7c1d984bb18391e1e35980a28e9f148c09086db1b591b0617e86f085e7007434786a30e02001430787fd0d82))) (q (q (ReplayFast.packedGroup 6 0xf3c06146e9894e28d225eca75151a142452f408f8dd222e4302808e884f378421384bd06291cbe04c826301fa00f41a189f514161a4c25385090ebd18d610986348df318141af45cb8686096c50c8a1512e20d7c50b44bd81fa12f401e85cb068627d450586d58d26371c6f245cb80ca0a9449d44bd807a31e41a782a5064110ce04c88ea884f0c5421384298a4e06c436a8380884f172c18a869d023a048407083131d860ae4756822103e210a41288e570132109c41e814b12420b5c46b809511d612f445c442986260c540ff81210b961bd429384330aaa10a2219c033086510a628d848f029e1cba019c03d0852142c01945cb81620c5409085cb052e149c0cac1b10df2065415e8ed6852f02640a5892111fa1a4c46b88eb052e0c1c374429785ae20443ff87f51156181414b44338f1a3484034878d05ae0d0c47e843313d11e3649d892d001223d421988be8b970c5476082130b5e18b4310810d0f1a1c6a02aca2b11aa015450d4021840a172c76480208fa725c44c1897f11f225d2047c6e9117216a4320835f12e225fc047897486bf0b6432086530fda1fbc3ed87d306be12044f142978e0e0a5c329826b0c8228aa14bc6af0fbe0a5c77d88e69253227c1a18971142a278c25e8a16924b249c416c34313c5107e78380e11d8607fc51086450ffe1f2430e882d14c2107c54b461d92762584496895312ba256430e89448b131624502492392e227d44f482d7086504260848a2f1432298417a869300e5042616e834312e228544f18109142d246e2848a0a905b0b74416845988b201a247fca710a12296a22cc2e508b200f41a1850913e920b617282dd00d20d0c22c89f513d20d5e0e783568297052c47a47b3923625823bac95f0f3e2562032c06512a62514284893a8af325644a2892d136224ea2a3cd630a92151c2bc8ee08c6b1d843ba425f8de616bc4268ce104bd0a061a18a0a84c7026413188f484bf097c6bd8280892b142451a445992fe282c54588ff14710e2e2d2882c817b18d437984910cbe32bc66c857f1a720b2c6ab40b58c5621ac33f8e570c421ecc69c846f1aaa15fc01380b5050101f6379862b00fa155424a865f195e146c12580bd08b2337a03ec62b0de61a74435867f00fa395c756831684d318cc3798269071523c65118a1f181228920a5c94b12be22fc4a2891f124e052c49648eb8686285a3c4c94b127622fc48f8789124d235e46e88d711b6235447488d311d6121420686a511e1025651589e31446286c5168229081a01ec61d8095177d248669088f484c7257c49d891f124e09ac34982629237257c4ae88f5124e002408449038a12236a468c8d1145924061a18a1891ff08a403d8bbc91fb27d41a1893a88cf23744758e2711b5035e1ff840508ce035a47cc6410b52023a479c94b140a29fc511897d150208a41358c3891e316a426948ef917e181447448e780f6290a155c97f14d2289453c8a8d11be0aac51c47b794d229e42558a0b151628943db8a8891c7349c15c40a586ee02922dbc39d1b4617da14fc8e5152e26042db8a89145228440e782db053d23865058d0113fd207e50c8a77153a298423482f5094e1aa42d3881e91a314a447587a11501233e37a8a2d13c625cc2d382db063a072428d47318e62287238ac6a9094e169c38a48a18d6602fc1d885f28e2318f4101878b014a09c424187108c870be468282c10dee1bb22e3c7fd0b8e1f1c32188a09193018c20248a194522a4c4c08a9505b604223dbc2f50f6d01ce517898700e6383c54e48219042388445048c18c5e157434382fd0c4e188404484191329018635b8060907b03845148a9314b228444108a95107a1a9c17a8b18917b28ac4f18a1d144616943538c8e8f0b1ff43678785102d22ee53e8a6f015a158c54447318e6227d2193c7ff0d9e1f243bb8326914b222c2ed486d91d229c453f8eb515151e163d287b50eee21b43c288d911b6379446f4785910222943c281670eb6282a452ca631bca29e2440ca4d149e3ad452a486d943a287c6f28a2487cf2a6c53b8a2f14c22a5c50c8469094e0f9a2fec7ff0d9e1f243bb831903fe0c9e23488ab064e2202234c8ed145e01cc50c846915050c9e193886d0bf9220645588811bce2392397c72f0b2d02b645280ac910322ac6f3886d945228443d08a7c907f12a464945338c8214ca2f7c5ef11251cbe436861887b315442ba83d88b9f1bcc6db854b0ad2220437683750e5d14561e1883e85171a4414544d98242145425685cf09b122e651588e914e229fc50a8a430296260a449c6f31126202a459ca2b143e286c5148a2f144a187450e440f94e2296c521840f151522ae51588e914fe1e8450a45918b22291a29dca2911ca284453e88a50a762042452ca2906d62842450ca95152e2a4c2db8efa913f2a545148a11174e26022dbc5b7152920864108a10913b28fc54a8a2911ca284453e8981029629ba410ca9514523a0c4c047f794e2296c2848a8a8e6f28fc51488e514222a2453e898100f61cda131c263102113461d581f483231ad40c884d101751d7e36785e90eee1de225cc4b90fed0e862a8889102e60d9c1d0827501451d064f18a1112e228147118a1687cf0bd43bb83e6838315a44b186890d0607022e5c5cb1c02169454c44f78b4a129c27b433f918223ac474833f11c9) (ReplayFast.packedGroup 6 0x11944934055802a02bc111854d0c6e08fc02a803300960b0c084817f0866023c3488de10b4e0bb40fc820d13fe3b2c50241f99456278c50f8a23095638ea0bfc92702fe2562057c04b00aa00540fc80ae84b32a5454b8a891526284447c8a3e815f0b0c783825901060d0c50a8a17143219040574281945e1f3c24042598586254c3ba892712b205fc1d2854d01ff048402b40af85ba0962033c23b1d86340a02ac0990097005434e86310096019c0ec80af051a015407080ff124a08ac48f826d9422094e4fa8a1504da27a2115c03305ea08ac0414251892a28e2115c34312ba251449d806509ee24b207fc015015e18c4033804b051a015434e81d908da0d142f680ff0396183467341cb921e24544868873123103fe5038917141a27ec3038696815f1a7400a863100ce076402580f701c23c1c1288033050203fc0e680af067e27d2057c69d0c62076403282f5015e0bd40e5835d14b61cfc12941cd9dda296207fc28104a200cc00a8067009603dc78380e101fe28444fa89ff142a129c2d285e90cca1d5c07e82be81ff1a7431881d901c20bd407f80af835e14ac057826702c2366207fc2f51e0e038430e82db01fe072e3ff87fd0f921e9420785a51c6e08ac37440ff9512229c4728a9314de22a454b8a3f094e11e44628e2b1c6a0a943ab8dcd074e0eb40e581cd0ace03fc2d582d50dfd0b6e0708a5b0e7e296453082538b4a3734129866485031a7400a863100ce0764025825101ee3c1c0708a2b124e278c50f8a29143a22cc2d28229094e06bc2a784190a5602bc2a381f305d62fbc1928c4084a3012c00a80670d3a18c40ec82f308da005407b8f070d86201470c8082815f3b74342829280cf012c00a8067015e03dc783825101c2061445d82db05020194188890311bd0c4616d833f05ea00cc3a283110fa20c641ad8e3711fd0d6e5458a690b4a08a466384df0bd50cfe48d89fe863338dc53f431180661ebc43685a5089e27fc5028eb514150b6e019874514b6295446c89f5149a0e2c527428180661d1407088fd064e1e143fe88c503fe170c07e85d70fc9061646a8a23143e28a45128a1d0ac614242e68723030a04da128c01500ce02bc07b8c79010611b47838225844a1b0a057c0670096005431886f30446157c1208491015d055e10b878e80cf0944033869d1066012c14081571e0e0b6a0abc0150482055a16dc8fd011e00cc3a280e107ce0b6c50a84d113d10b6e17a828b07561d4c2d28297993a22aa145c34312590a06128804b00ce038434e88331456249c5148a1d143609b6300857284d324e44a1859512b509462368067002a012c12882ed04823c1c1a2826919ce00f438587b90cb10946236804b04a20ef2134ca0d13f627c42d18a0e82af055c00a425180ce00540ab8f0684831a1c341889304e6395a0abc6f50c62126c057c65f05be224c33f8e57053a0c4a033c01500ab16bc44b8277042e030c36082170625012e6f0868905fa0bec00a804b0a9a055c0bc806700ad012e6f082ed002a012c34e8631015e01540198109124a023c348820d13fe281450a88d309563ad42d287b0841b0d0c0bfc033123e252c348895d128a22fc2d2882682130a044a9408f92b20d0c5084055802a023c02a40f1922224744868479099d023e34e8631015e0d14136834f08da244c45b89111232073c28685630bfe32da02ac0150106012e10b875f062500ce01989ff0d4a2852019c6a70d5229c200ac015084e00cc025809900aa0d6c10680f080ab109c34e86890d061cec00a80330096015405e809905f60a1c783829f0d22023c1ad820d04c6172c2e3408f81320a7c3488f0711e6248419387b7102e08143da8927128a3ad445f405580661a74128842705fa090c0bf804b002a026417d828700661a7434486830e760b94783882111e61a44490805507ce121419f82db119e059c6094055884e00cc09086a2809700cc21382fb0d0e1a0c14786fb0832104c0638dfe8067005421386830096026401980550aee023c078c26301c224a2047c2fd0d1215340bc81210e4901560258099002a22740a580690d22248416b8343040a13844f440338066012c04c80151e0e0a7c0478691051620443fa84c3075613cc3bc404b8066005434e84270d121a0c39d828905ca012c0788055083e090430e40f18c8a015617d815710f5012e01984270512005478382e505f61a0c063804b0e6e248434880f10bf9012e2368c7919cd00ce00a8427048600cc04c889d0296248421982d70096180445c404b840a04bc02a4033884e0bf4121817f002a0bec34182ed0d120a2406382e51e0e00cc49080f1009603841f3853b05b60c9c45e8c13040a01a40b3894a81e30c4478c80f08067005421382fb0d1200cc2dd804a8067005421382890065012e2a98eb309b60c64471804b0a3d005621382970e3e07fc188821b0c4e026400a82690211005642780148e3f18e43438884852f109c14b871f03fe1cbc3c080990e4e042608487b28e5f1fbc38fc297084e1c7c41d872f063120ee34387270c660f3c2ed4727811e0f3c090805a811f02640a5808f08651c7e17e82fb0d0e030c1e38726852f109c17e82430e3e0c4441d84f5052e154c693483b8e3e1fbe10d842705fa0bec3edc62d10a91c7e21387db04861c7c14b47db8d0e18b441d80c28ebf)) (q (ReplayFast.packedGroup 6 0x6cc07087fd04861f1c0f0834313d228444fa860b0dad07863678777117e24b44a980ff08f2196c2838882836700540428165038e03bc35a81b30aea196c277854d09e207ea0d9c1b30d22020a0d9c92503c212b43fe82430a761f1c30581b31c9d07864ac869110221fd407f81210705071e0428701002905960428015013203be2da885901d307cc790832c810b03a402880e9010a03bc0838f070c7a05940e380830d22090c3ff84e30c820d0c50a41c792ba257c4ac86410d22138c3ff4165802a0214077880101d210fc0ab8109011e1a443678327124a1d1c3bb81ff01fe0d0c0348a051c7a309a077c0e9002a03bc0b282dd1e0e0d0c50a89e914221a446e6857308f227d41b88a0a81df03a400a891f125a059445f892712ba3c1c4ac8691102215cc3fa893b10ea03ba074cc77069e03a20b2c0f7010903a6029868f002a03a402783450ffa1e8c0b240e9838e021407b8f0701d1071e0428015095a03dc1a28919122e07d40d9c3a51b1103a634783451232243c48b85731219021600a8085100202640748987143228bc4b08739153a0b5c37540e9802a0214400809901d2061604c8d2111d60d0c37c8a14810b02140288053010a03a400a8185087e348416c810900d20d0c02788fd039e278c5028693095210d440a85611b090616042805301d20b740c2834313ea285450589e90d261814282418589b20052074c2e512a6247c49388bf00120dac0e78815161a0e245a8408598ee0d3c029868f0ffa1e8c04280e9068a059648c87e9186503a60278014810b014c07480850c061082042c68f0f821fb463f8345122a11e448640539002005600a8053010a028471c86f30446071c1be80bf8c6e02ac16f82cf08060acc223865e810b078404280bf00a600540b2817d02f22404121834313ea27fc19f8a11094e17a42d3860b01fa370c332416580a630a400a40bf89e6005402981e1010a02fc0c287451852038440881650f5a01a45e5834302ce23820c2cc29030902fe0f08053058602fc13e80830d221b3c3bb84690c1603fe48f80ef117d02fe0f0801500a605f404280bf0586020c34886cf10221ddc3d681b30ab2090c3cf83a501fd06ce11f82430366237446f88db0ac6119a0d9cbcb02ce320c3ad81b2848723ac4af40bf83c20054029817d0586278c50f8a2d144628a435484ab0d22169c44488670ead021600a87430502005402986f5034e02fc61480e103c20a2c13e82430e8a207c305895f117e252c042892c85170a040f0801500a61bd40d380bf1852038412187fd0d9e1f1c3bb873111a21b5c11f427d924e28bc3058a28848700540298281185203840f0853a81df1e844a540bf8dea069c359869d0b6a18c472a8d691c0a02fc07785031e3907860298015013205f62da86310c4607cc04e417981c2257c48f8927128a24ec4ac85a705ea125a0b2c953128a22fc121894a829704043c140af8d42179202cc84d03e632fa029c14b002a1acc02c80a11c721bcc2f781c707623c3c5c1837d0596014c3f382630b0e1fc432e85f30bf23ba41f9868502ca09bc0bc40539c7202840e3837d0596014a02cc14b002a1acc057817d03c2098c480826300d23484475822b053e0a2c1318d2111d608ac14f85ad05b20b9413e8c2b0be617c40f98ee900b10a2e12d8c2b0686248a142c26b188909f61318d2105b2194c3f6876f0f0d090e2b18434847f0a2c4f440c780ca15e2011c5b50d6637fc063827d1e0a008c25f417d8c120262057c0150d660e0435986f5015e089c04c82e502fa090c14280691a420b641a1852913c608fc5024285930e28bc4768a9d150609ac0b382d71815052e0a580151c7202840e3837d01720a04279857e8457169c30582050cc9052e279814a819f16b41e780ce82970a040f0822b002a04840a58285053e1a4440887f508d2182c0cd82ab09860b74282428582421b4436d8e98829704840cd814a8503005435986f50a42048475986e70d0a2282121c2e511ea257c49388bf0012252c11fc26b02ce302a115c1e1013108364a68697127d07863048014815f1bd472a85710d660e0405f85b5065a0df42fd82cf07be14ba02ac92d129625644af845d1275012e2d385a912a900ce723864d0901005602a804b002a026405786f3006608344fa89ff13c6282c469833f03c206bc2c441e1813227d44ff84a7067e07844f485251421083600a804b00aa02bc3798033047e026411581af11fa042412188bb041a1a4c46a8a1f0a1223c2121c0150096015405786f3006608fc083822b813207841158a2b143e28b45148a25143a286c25385090c0221a211fc09902fd00ce04c8033034e0a1447e87450d2607e421981e1011e0d0c50a89e311a627a4502860102ce0d4436b41f98132257c4ae891f124e22fc4a585a905ea059c33a87770eb502be025809900aa0054057817f03f2038478387c10fda0d0c50a8a1714320b741e441f9813205fc083834313ea282c4698a1913d20cfc1ab417f8066257c4ae891f124e251449d85a905ea129c3498756815f015402580150dea069c057824308520c52057c099006623f43a28693015e10cc14b85a902fe27fc4f188d3143227a42388a0482ff16a40bf82f5047e1f9430281f8847f08a42d487030fca19040fcc77108d105fe1408a2a815f02644af895d123e) (ReplayFast.packedGroup 6 0x2b603280af124d015e04c80e1113e015c0bc4037818201ac0728011002a154469480b5006e1a7405640bf85ca257c03288f5124e00241424037816a0a1c1728099047605fc01b80bf1a4223ac130824f04d630da05fc09900a502b60a581010b1901ae00a80e5017e02b43048119131e0ae4001881b00d601fa056c0bf01ca1a7400a80110aa2070c06086090a0e0b9408c80ad131e3b0c078807e815b3c1c056861c8183005408c801103b607042ce8d671b960c4a05ac2fb0fad02be48f892d12b2251449d895f05ea0eac38a40858732035c1c98084803700540088631059a009c012801b10ad02b60578ce6812b2a2c3028a8e806f28bc51589730c0a00da047c62d0b5e20dc399407d92be182c54e40739506182c4a54071927629643058a60806727d45308a5b0066297a028c9870fa6261201bca2f14560d7c51640238e7e298452d802305b208a459b80dd167d008e39f8d8d14c100864ab82691255004600a80210de61fcc03980230c6e19ec01b80990022038408880e112ba247c493893b129625642d286a705ea323a01bc0150232008c01082410629008e039801500421fcc0118099006e1acc06087e719a603843ff88110fbe1fd4261805106861d0201bc0150046026401087f300e6060c03e808f00e203841848036811f005404a802080fb00545da8020804701cc00a80210fe6046434e8023051201f2039c0150fba008431980150fe61bcc34e8b8500462f045c180991a52156c0388183061201cc2f7808f006f20443fa88eb0ef2130c01b8d211d0609ac07f8a14806f288c254803680e7008431980150fe61bcc34e8b8500462f045c180991a52156c038811903060c2434186b5062e1d140ff8c8d00e6023e3498a4f1462297c068840d169101ce3ff88110d5e1fd43bc84c311d600dc1a08d20806f23ac40887ad0ffa1e9451589e312e600dc2d482d70639008e19980b48043005408c80210aba008c3ce8067804a0b32011c021002a019c0568c2f01c2008c44f88110fea014402bc057145e286417a807280af23ac1158d2080a3247c49388f51d06257a010c01500421acc03380c1015a03a402b80c7011e014404188eb131e182c272408f8b6a18c404740c781c22584496893b12a625641d580c7067a03bc266405781d202b400a80210d66019c060811919a6156c0be8057074a049c0ab8a2f14322a0c54b8a9d14ee0bd434885a7133d055e0ab8691151229f451f8a6f038a2a520abc2dd0106182c3cf8dcd148a11e4546412792c224b44a9894b128a07144af40e9815a019c00a80210d66030407280e10ffe1f7c01188110fea130c3a08343024d008e01086b30d3a16d407480ef0bf60f7c1f18022824f247c49380c711ea3a0c077895e81cb049c00a40c182321a7437a855703b6359c0cf839b05fa0c5c156826e80cf008461580150fba019a047c6b301d235a428185fa80cf005401085ad0232378c4c782fd043601e41eb85d50db60602029c05100ce0d0c16e89e91416014c4fa4067925a24ec4a9800900a71a4c28240378d2628945118a2d095232542c28036804302b400a80530042157408c816301c201446f182fd01821e740c2808e8043005402980ad020e01444c7802103fe06143d9405381ca3c1c056801500ce03840298111810604261a1825280a70384029895880cf019c78381190ab6015c1d2811102120d0c04181f51429044654d8831152d04264ae81f512b1019e783811905ca049c0708083131e019c03f805301e300fc12640e5802a263c08c81111bc60bf4056823704360bec02887db030a01c2056c015023202640568315018304642ae82fd0f3a2302056c099002a046405686b30b6a03a42fd850307f60fd46b482cf06fa1b6c3c840ad815a005406080e501060d3c1a281ca81cb334c783834f068a0fa407889128183026405fc0150c5a378c4c782fb05fa086c42a40ad8132005408c869d0aae2e140ed88330a32067c31881aa812b1774093408f92ba247c493893b129603044af405392ba24b42b9893a8043055c1478732802b005435a80530de613e402986f30b0e0082027c099106900860298021170602fc04c80a10ac20054072804f015a1e242af822300d20d0c4b882051245013e33486db002100860298015017e026437986b50042013c47e8693011e10cc04a88dd11aa23a446980c18952119204ac693105a0d0c50284a90b0610d2047c6930132257448f894b0d4e12a40fc402180a6005407280bf01321bcc38c8425018223f42af86930446098c6908095011e32a401040958132348421986331d8e02541358343142a27a407fcbb11409030600a8517024236bc33484ad017e1a7406086130a6a0ed439684b9005207c472540c1836a174444740bf80a61bcc00a86b50c56224c15380bf0596204a04ac09912e6249c46a82d7012902fe37986b50d3a21ac44982a7017e088a042c3d100060c5a019c40d006501c64ae891f124e257c49d894b099a23d435385a90d2612a4269405380a605940284053836610ac0b281c7002a02140778053124a013c07082430f821b3c3bf87ed0e8e1ddc07f82dd00d20d0c0848865142227d40e7860b04560e1c3cf88891b9a194c1b6836f075e0ea4100847708f60304038818e81ff247c07f85df0eb506ce0e38165002a02140778801124a)))) (q (q (ReplayFast.packedGroup 6 0x1562a780a50dea15a43768375010216740a8859680a7010400e801100660be46568187095e10f475683610dc21b946d5871d0882048474b4041803a008404c803300220be403f81ff1966058404380e1008236dc07e8069010621fc52a8a3913662a32028c065006d0106052869d03b2173c31f403792be24b44ac893b128a365477540238de6029434e86dd0cbe062c1ba8d050a6e34e2010c01d0066004417c869d004209e4456863106c205dc0ba8023042a0142011c0411b71008600e803300221a74010817500ce080a010c01d002200cc17c869d00aa18ac04380370042008c78380528043004400e803305f21a7401080238b6a15ac0114021802201fc289801d00aa18ac01b82f9010e0b9413781ff1b6e15ac0238021073e09340a980850c5100de00e808701c2015431582e50da6004401980a500fe09bc0a18a210a2615a472a8f07011200dc0718bf3187a0c8c13640898022015436980330ad200743158e55010e01fc28982e503fe36dc010824d029e054c0d840218042020c01e83210a16375a043cccf00210156008801d00fe09bc065805180223c8c21840238d6615041fd401d8066004417c869d00fe085c10d8087196605dc27a801d0a9e18e420a83bb027a1b7200ec69d00220be4019807f057a086c10b8087196605dc3b0868b09ea0264109858d0a2607fc04b801d00a21b4c36d863305ca023c044878d00460d8437285430836183c036824c804702640ff878d01c60b946588d910046217404a80550dda15845d688ef11d90146043807f042e086c00882f90ba600ca011c1ff01321e3402882670045023e2a681211a4d0076043809900fe085c10d801100660be4659817709ea1a7410982bd0a2607fc37a856903b2152c319854305ca106c00e808f06c2183c06d878d015b09340a98db6811f32c4376408980ca038c22c40878022213402f810d032d01e6379866280af33240ce40338066046402f402381c63224349802313e90156349873f16a500ce02f80110066015437982f90332015c656829d0ec901ae49d894500ca0a9202cc10d023a00a202ac01105f2017c0cc81f30d3a0154359805700fe011c08686770c960e742fd405580b2004417c805f033207cc13380330d3a3c1c02b863d060a09e469d8099195a07fc14c829d009609340358153048e1fdc1ae84bd0c820152035c55902520efc1fe405780b2004417c805f0332019c415805680cf15ac00840598022017c019810705f2066465681ed0f36203a02ac4bd00b20732025c95f009619944ac40338d3a004417c80330d66015402f8067060a01ac3a7819903e601fc2db867680d70be434e816b0229019e34e863b042e16b4161898d114901663ec8e2880ab00cc00882f900be066402a883900fd015600880551959015e17c8079135d015600886b305f21a742d682130d1601644d7828314cd00ce00882f90d3a015c0ae805f03320484086830504f200a401982230c6e157c4578055033209c424d852703ae0b041b1806703ca167c05d814f07b61002033c6370dca118a02ac6f317361d3c1c8849b0a4e075c16083630dca197c2cf84730d5900ce02f812100ae004417c819904f202643a2830502ba0434014827104ce03f40338f0700aa00cc035825900862ebc1ac859104a2128a021c4bd00862a72035c6f50c860ddc035852709120ffc20483db00da02ea035c37702420be434e874f0722149c24486e5080e053c2cf4067876e0b8202acf0712be01544b0864112b9015e008806700be0484035855f00ae32b2035c05f00220be40cc806b1056203a035c01105f2017c0cc811d021a019c34e862b04fe0e7c03580290c42336465786c51b460b041b186e503c9015e17c869d1a52070c02b8cb303da01e6141817a80d718ac3b9406780220be402f81990242099c033806b00fe07fc03c407f995a004203cc0e31a420d0c44689f48067293c0198a3080d723d449d88bf125a0024349876280cf0be40cc811d021a026413f8cad01e61bc4756405f9b6e004202bc2f906ce095c0bd403785ca23d445f892d001201ec5e340158ac604da008c011002a191c035401b85ca09343d94015802a006c3f9801100d6046401b80671bd20b141078215097600a201bc037002a004408c816d00d6006c2a880b500ae09bc0a180870232378c03f879500f21c3c04483f10896114c02f831e810f07a403f406b802a006c3f9801100d602340b881191bd20b1410782150052105412e406b802a00dc00d87f3016a07fc02b809910421a4478385c680af0054092801a8093329c2df403780360054008869d068e14ac147808f02463ab414c80490fc5006e00d8011002a1dec01b8ee90a3a3af201bc011002a006c2ba896310321b4c25a86b50aa21a7420e80b5194e0f6442187490dde0b3c22686228037005401b805700d6019c00d80af015a1acc043820f042a00a432584e8810f005401b805700d6006c05780ad0d66046434e83130d121a1c03c865107be08f404382af0592095205ac98f002902b604c80ad01c20442057c015023200442a8869d0dea076c0e08d67055a0c4a00dc01b006d01ae00a87dd006d015e00a8617002100de0088015023205b4060806b0132039401b8057015a02bc71c80a107620df4165865d0bf20fcc12640af813202b40708109113d) (q (ReplayFast.packedGroup 6 0x4c10e404d8a2e1452020c9990a1a2eda01fc0f50022001401f804080931adc1b98169183100fe7608007007e200428e804880971a3c3e08805110e1b0a024c63b027e115c2af85990b8a01242ed86870b661b2c10e86e31d01012631d83b7078e0ac43958cfd1d020de44614043807a339a01fc03f00220014020c03d0072339a01fcec10022001c00286bf0d1e147409f845709fa109440080ed102e07241c687bf176e279c36f81310a1e0cc43a5403d8d421a7c122403993ce142c4cc40378d0a044c78440338d0a0502010c3010c21006e47d89090d6215f448240139c2a08c415a40118d7e000a002cec10009001e76080988007004466d80110d6e000c1b98c3f195a36dc2e28c191da605dc0f5811d00a23852001c011000e1bcc0018117003602843648575002600cc11140138026354200dc0110096000e00882f70006006c66b810d023a0c4c10780510022001c001801b19ae048401082230de600ce2c3855e8043088c2c980a08037001c0018011007a004e5c182f7009a135418a40038022001c44d86f305ee018435b869d0006335c11186370242043408e8313042e3844107833b016605240a38013003600840d780528043004435b82f71136384419d81470292048434e855f00660e541cb804880371bcc00886b705ee1a740d3874f006d004e03c8e030861000e008800711360bdc03086b7000615dc01e8e11066e008405d80f900da1862001c013000e004435b869d007a09bc15c801b004200e425f8ca7017a000a01cc11700210086003803d00221adc17b889b1c22010c19d401b857209bc00882f70d6e1a7429381b910d601240d284be8027004400380130d6e226c708821b060618d2009c0070022226c00980111b3e0434090820b0c661adc17b869d0036097c07d876103fa028a00dc0110d6e0bdc34e8040802735ec11c40078022006c2f1801b002200f4003801319ae083c10a810d00a1004e01e801b0022004c1198021057214b2010c03d0026004400d8233000e0bdc34e821b0b19004e00886b7003600f4003801305ca10b40ff82f7066e233404e8cb1007200840a48147049a019405f800519ce19ac106403980220bdc00d803d000e0af413d400981c60022009c121087a033c02d4007807a006c00886b705ee1a740098cd70242043401f8007013601642028011003600f4009803f0d3a0bdc35b821519ae0484086809b000e015402c850701fa085c1a684a5009e00e202cc69d036d015634e801105ee1adc00d803d0026335c090810d007e026c00382170dea069c29380538e9e101201fc01119ae043410a820f0d6e0bdc34e864b108a016201cc0e10072141c032835d080211d443e403981c217a401c881111b228743d68880807317a4029401380220bdc01e801b0d6e1a74009823300420484086811d1a5e00e4062803f19460e741d1405399ce1a841734013807a006c00886b705ee1a740108121023a00e4651839500260e742fb403985ee09ec01c405181220d32027c5e9001e01c200dc0110036012e6b08d50808f120c229401b80221adc17b869d003600f467281eb000e384406480b90272018c4b784050087052418a401b80221adc17b869d06060cec010811d0292051c00d8f07007a010c10780b31191010e00886b705ee0cec0a281470292047409082e5057200e41268ca3085a0194025401b80221adc17b833b004205140a38149023a0484181869d01ee0b940218195007a07fc109824d00ca011c00d800500970e1462d40478c5a1d62021c0110d6e0bdc19d8021028e052408e812106061a7401e8213007e02cc20240418ec2229201fc5d1111500f66a8801080731a7464c403789361002019c4910801008e01182e30071000e15c8221000600fc40d402381523b62010ccd70023004417c8de3003b007435a801105f21a740198021096a15d46db84fb073a0362010c01105f2008c0198021003a1ad400882f90d3a07cc13c827504e2017c0ae8121021a016404c8353100e1da472f839d072e16c427d86f70af60b041b186e3195a07fc150829d05461b742af844b09320e3c783824d009500ce00e86b500220be434e803306ce00dc25a817700be0744656403780220be40118033803a1ad400882f90d3a32b46db804703da0d4c756868b03a216bc43b4023833236da010c011003a35341bb86f50ada07940c8401d80220be434e8033003a0c4c33981730aa222441b381ef0346028c04885450d8e212c371861f08be0e8423e401d8066004417c869d007a01fc10782150122008c2a781af003a201c0128ee50dc61e2a00ec03d0066008c010801100fe00740d7863d042a083c04880a505f21a7401b83750dc2120c3fd8048806f1e2c1d98710804700f401b822300fe00840088033014a0be406c802305be3abc1fb85370a720102011c03d002200dc31b8023006500de0088db701fa0074010803700fe07fc043803d042a00cc107809105f21a74021810d100d010e04c80511e0e096444480428083062c3e64037802200f403f82150066083c048851303fe008404c801d05f21a7437a856903b2152c0d7867d0a860a8c154802908360d8430780db0a0e20bc0568036807b008404c801d0066004434e80410a9e014c69e807f03fe0154041803d1b6e03f403588eb1112013c305835d0549) (ReplayFast.packedGroup 6 0x43488bb71d56004c047802f187e17d40b08889061a21fa047ce71176e0004755869101161b3c3fe8207061a1d1c3d2893b124e37946138439088a252a009ce71176e00046c3801300b7012402985c4802700047388eab06921a4436787470f821eec7388001124e004c4a5808f01fa0c34404805a811f12bc2a6869b0d2221fc0c681610a0e15246e98dc510460e4c1d2810f0e5607d4208895c80271a4440b87b50d9e1d1c0b38c271a020c3421c85170025022e00582650692040c45f40899ce200042e0821f0112277c485896b05b208141728c30811339c400085c1043e21041728009186102164b5899d010a209464440858d763c3c04f8cbe81071a446558dcd074a346c0de404f936e1a443e0804f0fda0e9416981bc8027004c655406b87560102027c8c50cde20a2025cd9500a901063488cab0ffa0c343e387a5026900f634883d5061a105a01bc9cd108e26da018c6b7010900be17f83731b2d00ae2ac844908a1008635b803110d500762988caa8027108c00540118412002e348806a8003004400085c1001610bc0f3400b80162004008400b8b820004008800b13ce1afc5db80130a1e1a441a5834f116a073c0158e33114600f2009c6bf176e170400080110016279c287813f001e1a4428e84fd00563a8c40b803d0cda1e9c15d83e509920b4468e80fd0e9213aa005cd3f095a145c669869b027e1af400581e9193100460088013133200e400786a10449004e000801d0026003c35f89990d42148c0cd83bf006e008440d86fd029e339c2868bb70a361b4c0f140218026148c0fb868107720c040cd811f0002170410f8559046600844668337059e04ec2418088803b30bc009c0110026003c00e40278dea16040ea401d8d7e266400d801d13cd004e01380010082002c2a9852109ae004c180802e8083154c0ed811b01be13b2013c117004e1afc000800f0b82014c10f800b0236156c70b861b176e26641d283c50e0a1a2425986670d4214344bd80930466013c2fa40278d7e003c01381ff0016385c5db8999007a0e94286804a804f148c00786bf004e010461a40278002170410f40018022009c2f18000804f009c0008649010502261df8249081208cc0164083804e2664000800f0d7e006c00e87bd13cd009e00789990d421afc5db850d0d86200c3d48001004e020c2ac852303ee214425283cb04661c341e98d7c804f003c4cc86a10d7e2edc28686c3100a1f1404780890116002a000c00110022664000802703b6024437a851a81230004293800f0d7e006c00e89e70236185c02481be807b0d2c1a78904804f0004013855500cd009e2938999001e1afc2e0801b0016007401389e70aa6135c124872b005f07ac35b858b06f20cda016c49310f21372009c55304910006007803d0002334c047802d0002003c01e8cd3011e1704009851d005d004e31e807f09fe026400981ad0209000601e85c10122000404b409991620cd4180821c805b18f4099889b0e321bcc243802c800334fc0004097807a024469f85c10c7a025628e80ed005e1f8405b87eb00260adc19a81bb0cf1024600785c1011e002c28b802e807b00f435f8bb7133214340078ce68117022c2fa85311c9d022e3188e170c360f14342822d0ccd00be09f802703d200bc3958ce50209000628e813f0c6e0004099889b0e3203b405d86ab019a01b415b815b1d8a3ada023c63d0b8a30641b984bb0a9e09c43c5808b008d020e00789990d42020a044c6bf001e0224001808f8d7e006c5db85c913cd022608b86bf03fe003c4cc8bb70a1a3752043c035045d00662ad811b003102161b98ed28107339c1a585e68103155c0ed8d2a80ff0234317855d058a13fc0228de9034209cc13b8bc501d60ba471780a708a501ae3fe86710cc9009e0138d7880bf1a441048c888017017c6a880050d7e002c04140698d5601e202fc00b000a1d5202ec6f500b10076350810a8017002c6a8801c80970174729400b8e9600746a8805f0016012c034850d133101a635f8bb680970074007805f0696002c02586971331012e34689b880170d3c1a5805f003a012c005872080970074007804b13ce002e3be800a80bf007402f80638d6e1bd42a9806280cf1bd435b80638b1602ac02c405f803a354400789e70dea012c01c80ed03be016617786b70dce1e4c2b7886280ab0eac26540538d3612bc29f832a80a31a6c3158dab10d5007644a86bf0039012e1d5804a809f16f423f40218b720082021c5b51bed00fe34d875c806f12c418d401b8e9635d2005c69b095a1af409f87290c26002c1ee872a800f1274036881c800b006c5d2801b000e00440028f0d1cfe0e9436d856500a1006e00d803f008600dc2ec40438786006e00d804f000e004434c80390d7a04fc01985d88037004402780c3146e001435f868f00862edc3e087ed069e0d2c00d40438022001401f85190085013e02c804f0c76001c00883b7078e014c0098055007101661e383b7009e18ec1d280070022001402989e700261cac082803d1332218436140558e560412029c63b1a0e35ec33f86f1043a0c0a027c3a50022001402780518d7e279c36f8bb6809f013c00888010071013e028803f0aae3b040c18007000a076c29386b70dea089c02740519d823b3c003404f8b420fe44068c3518a22f5414889668027))) (q (q (ReplayFast.packedGroup 6 0x17d432a85d90c820e944da8a7e80270f0461586390d321af409f851d006611542ed40119ce200045db80130e9a00441f582190d2a099400a801b003e272440b86cf0f4e1d9c010890b137e00dc73b82d7074a28dc38d81ff0bea01d414a899c8043205c3d386330872142418584c70d4a09ec1a4895c803f00043a6821904ca1a545db807b102e1b3c3d38767003e242c4df80371cee0b5c1d2829b03fe28da00fc9070871005634c849118560f045d984b701aa312c342867f0ec21c5c31240119ce2004c3a8800900021d345db801f0d2a0994008801b08f20054011890b137e00dc2538021138a193c4ce86cf118a37343b383a504b61c6c14a85f4804710e435b85091c6a1b3c1528e2b0ac21d9c07e830d03920a6c03b87988043158c71a40158ea22edc00d847904ca1a544e48015006e220a00ac76d08710046132869500261d4400480010e9a2edc31c8c2b004200ac48589bf13b6005430289c50022008a015c0010e9a18e400984390a1200540c9864f002217d436782a50ece0c3414a86b8802b14242b1801480430f0461582650d2a004c3a88bb71392008448589bf13b600dc3028c09138a0534011c5330be900864e4843902061b5200fce7100260b9400480010e9a0f0c76d8523003e272400d848b00f62b0c23084e0803f148c76d83c30c721f540cd85591856312c26b8d090056007c016843b0e79007e291819b0772047c0f68430803b003c34b4019809a145c22a401589520d943fc8c93074a007a009c45b12d500462d78292801739c400140019ce2000c738800b085a000400889c50d22009c37a86b7119620043c986e7137e0dcc2b084ab086a2672008c00b004e002c37a82ef0d6e0044009849b001a034a009c0011ce2002c755842d03261a442e0801304ca040c25480151e0e15942aa87fd00361e9402a4015800239c4005801304ca00542aa806b00350056033800a8027018c0054011800239c40058eab0a4e10b40c986b70b82087c4208011034a003444d81b904ca092c00d810309521b6402580210be9004629382ef00120b9400883e10f96159405d855503be001c0368f1902bd00467838c30801739c400086910b82002c00886cd1216180412d826113b638e43308373010900460058e7100021a442e0834900221854009892711360f34099871905e217d405d849f003100467388439176e00043488011002a0bfc327837306c6064c0b08c7a802b00447388001002a0f3400e80870bba006c49d8065075600f200ec5f5124e0bc4348801988b609ac707837f00bd00564938bb708721a442e08f07002a01c403284a70ffa0a9429287a501fa006c00c8e770c7a02342ae8de9074a07244d384528033170478386911082116c0048c8904ce09ac021807c802b30bc30b861b0036064c22184a50ac632542fa40119ce210e45db8011006a39c45db8439000200441b982ff1d561a442e08f0706c617140b0805310fe040c0384011800239c475589270022005431b832e802b39c400086910b823c1c3fe88170f4a1ed475a807300a6241c03840119ce200044938eab0d22170442086cf102e1d9c3b587770f6a0c3c0088eb502060f34039807100a63c1a008c011117d004e2f18f06802323d4493818912bd002e005801111361adc31b880b06f6004c38c806880271adc405837b113618dc009857700d1004e35b880b06f61bcc37386370afe11ac4eb40119ce22edc0058001002200d4485896b05ae081435b801311361bcc348899d025e1ac43158015003a1b9c0d489b70e6a1584205883f1389004e4658e19039e1dfc29e83868023002c01a800b11361bcc35b8e710026000422d8841003217d4315880b0dce06a41bd846f0e9202ec00e813f002203f40368154803b226c31581a90de61adc373846f0e92202c1bd802303ba01e42a88d0b03410056669811b0029006673880011c521f0c3fa8349124e0bc4097826b06fe0d5200ac89b0de61adc315880b0dce06a41bd807903ba342c02b4013801600d40058e710002210444485f50d6e1bcc045803f00a1002e044800b002639c40008019136e00744e6864f187e18544e28161002a26fa00cce71000227344ef8019000239c44ef88990cae38643f6401d800239c444c89df139a1a4400e8dcd010611e40ff89a9009e011427f807f006e0b1c0378cfd0209007644c89df139a1a446e6801988f22122009c0011ce2002c0448013133a0bfc02d8049005e01842fa879f074a011c0de40139ce2000400589cd1196073c44c89df10b6217c04486910b82205440b8dcd06d20dbc1b687b508ee11e423d832913521adc3d5863d0dde15845d68507002600dc09f809507ca074c2804013898225a42888eb51389002e044801300160d2400c8e7100022edc49d864f187e18544a58161002a10e200cc0191ce20004024802f0c9e00c460c85f5046a099c44482e910e207fc10380450421002e7388bb700260224000801d1b0e01041a48e190f7624ec0058cab011e13141d283ab0392166c00d40419b0e07fc103893b011e010416283ab0035007604480131ce200045db801d19a610e408d855b1b0e1a440ff82070122185c4a54091902e1ed42b18d0102c2067c0e482c50b1e11e400d408f8d2224ec49387c10d9e01043f6876b074a0eac49682d310a637a2009c0891ce2) (ReplayFast.packedGroup 3 0x12840ef859d097e34642f040078026266435080010eaa003c0048527002a001c2ab8edb03b6279c01c84a70e121b0c07e880302be05643d4803b025a039c6ce84e6800f00040098755002a001400482e51442001c02e40158012004c0008755091e02c437a80808027002401380091002002400983070012004c17286f50162149c245800700b1004e0048001086e1d32004c0091ce200043aa8011176e00744cc40118a3a004c22a8004801339c400080110e9a147422a800907d62f446bd8c0e801339c400880010e9a006434a801300361a6428e8455027e2edc35e80090ea211e40b787ff0bc63b043cb87070066)) (q (ReplayFast.packedGroup 2 0x18ec34c8009000200140958025002e231c00340098d7616b473f8e4910de0fbc00483ed1d61002609c8712800f1adc395802902720c0c6038338800300043aa8cb500021d32002c001002600140088754800b00240038bb50002004c3aa8015000a312c6718009000e1a6435b82ef113600340d280bb091a) (ReplayFast.packedGroup 0 0x39c4000800311ed000600580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24751 : (runProg 6 (evenMask 217) (s24751,get4 s24751 0) p24751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,Z5481,Z868,Z868⟩,⟨(R u100 Z1866 100),Z7294,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2670⟩,⟨⟨Z284,Z4575,Z284,Z284⟩,⟨(R Z1070 u69 69),Z5833,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2055 u36 36),(R u121 Z2956 121)⟩,⟨⟨Z450,(R Z5081 u84 84),Z450,Z450⟩,⟨(R u121 Z1276 121),Z6274,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2239,Z3321⟩,⟨⟨(R Z651 u69 69),Z5301,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6686 u119 119),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2454,Z3616⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5562,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u69 69),(R Z7472 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2766 u119 119) u125 125)⟩,⟨⟨(R u7 Z310 7),Z4675,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,Z5970,Z1108,Z1108⟩,Z2076,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z482 76),(R Z5105 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1348 28),Z6354,(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R u76 Z2281 76),Z3385⟩,⟨⟨(R Z702 u94 94),Z5364,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z6879 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2506,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4223,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),Z5744,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1956,(R Z7603 u116 116),Z1956,Z1956⟩,Z2826⟩,⟨⟨(R u7 Z338 7),Z4935,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z6054,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2136,(R u28 Z3091 28)⟩,⟨⟨Z535,(R Z5160 u84 84),Z535,Z535⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6434,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2339,Z3454⟩,⟨⟨(R u71 Z745 71),Z5390,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z6976,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2560,Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4342,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z988 28),Z5786,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1993 7),(R Z7789 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2929 u116 116) u119 119)⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨Z1224,Z6134,Z1224,Z1224⟩,Z2196,(R u127 Z3244 127)⟩,⟨⟨Z599,(R Z5190 u84 84),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z6602,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2401,Z3527⟩,⟨⟨(R Z808 u96 96),Z5424,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1796 100),(R Z7116 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2619,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5489,Z882,Z882⟩,⟨(R (R u100 Z1870 100) u116 116),Z7326,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2677⟩,⟨⟨Z291,Z4607,Z291,Z291⟩,⟨(R Z1075 u69 69),Z5841,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u100 Z2061 100),(R u121 Z2963 121)⟩,⟨⟨(R Z464 u12 12),(R Z5085 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1288,Z6298,Z1288,Z1288⟩,Z2243,Z3337⟩,⟨⟨Z657,Z5316,Z657,Z657⟩,⟨Z1659,(R Z6702 u116 116),Z1659,Z1659⟩,Z2472,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z5575,Z926,Z926⟩,⟨(R Z1923 u69 69),(R Z7499 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u71 Z320 71),Z4687,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,Z5998,Z1115,Z1115⟩,(R u57 Z2089 57),(R u57 Z3034 57)⟩,⟨⟨Z486,(R Z5143 u84 84),Z486,Z486⟩,⟨Z1360,Z6378,Z1360,Z1360⟩,(R u76 Z2287 76),Z3413⟩,⟨⟨(R u7 Z707 7),Z5371,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z6919,Z1720,Z1720⟩,(R u57 Z2518 57),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5755,Z976,Z976⟩,⟨Z1971,(R Z7671 u116 116),Z1971,Z1971⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4948,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z6074,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2159 u46 46),(R Z3120 u92 92)⟩,⟨⟨(R u76 Z576 76),(R Z5169 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6469,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R Z2346 u125 125),Z3471⟩,⟨⟨Z758,Z5398,Z758,Z758⟩,⟨Z1755,Z7003,Z1755,Z1755⟩,(R Z2582 u54 54),Z3780⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4363,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1030,Z5800,Z1030,Z1030⟩,⟨(R u71 Z2010 71),(R Z7825 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u65 Z415 65),Z5049,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6154,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2213,(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩,⟨⟨Z620,Z5204,Z620,Z620⟩,⟨Z1553,(R Z6622 u116 116),Z1553,Z1553⟩,(R u127 Z2430 127),Z3566⟩,⟨⟨(R u1 Z823 1),Z5462,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z7165 u116 116),Z1817,Z1817⟩,Z2635,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5497,Z897,Z897⟩,⟨Z1899,(R Z7341 u116 116),Z1899,Z1899⟩,(R Z2687 u36 36)⟩,⟨⟨(R Z295 u69 69),Z4631,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,(R u100 Z2068 100),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z472,(R Z5093 u84 84),Z472,Z472⟩,⟨Z1322,Z6322,Z1322,Z1322⟩,(R (R Z2266 u12 12) u36 36),Z3353⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5320,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6795,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2480 u46 46) u64 64),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4130 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z5715,Z954,Z954⟩,⟨Z1937,(R Z7520 u116 116),Z1937,Z1937⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),Z6018,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2117 121),(R u121 Z3048 121)⟩,⟨⟨(R Z515 u12 12),(R Z5150 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z6394 u116 116),Z1385,Z1385⟩,(R (R Z2318 u46 46) u61 61),Z3425⟩,⟨⟨(R u7 Z720 7),Z5377,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u36 36),(R Z6931 u119 119),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2541 121),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z5768,Z980,Z980⟩,⟨Z1975,(R Z7683 u116 116),Z1975,Z1975⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4962,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z6090,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2177,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z585 76),(R Z5175 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1447,Z6497,Z1447,Z1447⟩,(R u126 Z2384 126),Z3493⟩,⟨⟨(R Z780 u12 12),Z5404,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1763,(R Z7025 u116 116),Z1763,Z1763⟩,Z2596,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,Z5809,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z7844 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z424 65),(R Z5058 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6178,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2222,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨(R Z1579 u63 63),(R Z6650 u119 119),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u127 Z2437 127),Z3593⟩,⟨⟨(R u65 Z847 65),Z5467,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),(R Z7236 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2660 u116 116) u119 119),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z5506,Z909,Z909⟩,⟨Z1905,Z7417,Z1905,Z1905⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z302 7),Z4651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5864,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2072,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z478 76),(R Z5097 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6338,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u76 Z2275 76),Z3373⟩,⟨⟨Z683,Z5324,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z6816 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2502,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4171 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5736,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7576 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z332 71),(R Z4915 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z6038,Z1129,Z1129⟩,(R u121 Z2125 121),(R u121 Z3058 121)⟩,⟨⟨(R u76 Z522 76),(R Z5154 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u92 92),Z6418,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2330,Z3441⟩,⟨⟨(R u71 Z736 71),Z5383,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z6953,Z1743,Z1743⟩,(R u121 Z2548 121),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4295,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),Z5777,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1984 7),(R Z7725 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2925 u116 116) u119 119)⟩,⟨⟨(R u71 Z368 71),Z5019,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,Z6110,Z1195,Z1195⟩,Z2186,(R u126 Z3205 126)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5181 u84 84),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6570,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2391 126),Z3517⟩,⟨⟨(R u76 Z795 76),Z5409,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1790 u36 36),Z7061,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2610 u116 116),Z3801⟩⟩,⟨⟨⟨Z265,Z4554,Z265,Z265⟩,⟨Z1058,Z5821,Z1058,Z1058⟩,Z2044,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z431 65),(R Z5074 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z6234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2233,(R u126 Z3302 126)⟩,⟨⟨(R Z646 u69 69),Z5275,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u127 Z1597 127),(R Z6670 u119 119),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2443 127),Z3610⟩,⟨⟨(R u65 Z854 65),Z5474,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),(R Z7281 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2664 u116 116) u119 119),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z5482,Z875,Z875⟩,⟨(R (R u100 Z1867 100) u116 116),Z7300,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2671⟩,⟨⟨Z287,Z4579,Z287,Z287⟩,⟨(R Z1072 u69 69),Z5835,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u100 Z2057 100),(R u121 Z2957 121)⟩,⟨⟨Z459,(R Z5082 u84 84),Z459,Z459⟩,⟨(R u121 Z1277 121),Z6278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2240,Z3323⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨(R u32 Z1614 32),Z6690,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2459,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z914 u84 84),Z5564,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1920 u69 69),(R Z7481 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2767 u119 119) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4679,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,Z5974,Z1109,Z1109⟩,Z2080,(R u57 Z3022 57)⟩,⟨⟨Z483,(R Z5109 u84 84),Z483,Z483⟩,⟨(R u28 Z1349 28),Z6366,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 (R u76 Z2283 76) 100),Z3386⟩,⟨⟨(R Z703 u94 94),Z5365,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z6888,Z1706,Z1706⟩,Z2507,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z5745,Z973,Z973⟩,⟨Z1957,(R Z7628 u116 116),Z1957,Z1957⟩,Z2848⟩,⟨⟨(R u7 Z339 7),Z4937,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z6057,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2145,(R Z3092 u64 64)⟩,⟨⟨Z545,(R Z5162 u84 84),Z545,Z545⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6442 u116 116),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2342 u125 125),Z3455⟩,⟨⟨(R u71 Z746 71),Z5391,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1752 100),(R Z6980 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2570,Z3775⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4351,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z989,Z5794,Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z7792 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u1 Z389 1),Z5044,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6138,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2198,(R u127 Z3247 127)⟩,⟨⟨Z602,Z5193,Z602,Z602⟩,⟨(R (R Z1496 u94 94) u125 125),Z6610,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2402,Z3531⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨(R u100 Z1797 100),(R Z7126 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2620,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,Z5492,Z885,Z885⟩,⟨Z1871,Z7332,Z1871,Z1871⟩,Z2679⟩,⟨⟨Z292,Z4614,Z292,Z292⟩,⟨Z1076,Z5845,Z1076,Z1076⟩,(R u100 Z2062 100),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z467 76),(R Z5086 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1291 28),Z6302,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2245,Z3341⟩,⟨⟨Z663,Z5317,Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z6710 u116 116) u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2475 u46 46) u64 64),Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z5579,Z938,Z938⟩,⟨Z1924,Z7506,Z1924,Z1924⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z321 71),Z4694,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z6002,Z1118,Z1118⟩,(R u57 Z2095 57),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z491,(R Z5145 u84 84),Z491,Z491⟩,⟨Z1378,Z6382,Z1378,Z1378⟩,Z2295,Z3415⟩,⟨⟨(R u7 Z710 7),Z5373,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z6920,Z1729,Z1729⟩,(R u57 Z2522 57),Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4243,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z5758,Z977,Z977⟩,⟨Z1972,Z7673,Z1972,Z1972⟩,Z2885⟩,⟨⟨(R u71 Z361 71),Z4950,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z6078,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2161 u46 46),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u76 Z577 76),(R Z5170 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6470,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u126 Z2377 126),Z3472⟩,⟨⟨Z762,Z5399,Z762,Z762⟩,⟨Z1756,Z7016,Z1756,Z1756⟩,(R Z2585 u54 54),Z3782⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4403,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1032,Z5802,Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z7828 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z418 65),Z5052,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6158,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2216,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R u32 Z1554 32),(R Z6626 u119 119),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2432,Z3570⟩,⟨⟨(R u65 Z840 65),Z5464,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1845 100),(R Z7168 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2637,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5500,Z899,Z899⟩,⟨Z1900,(R Z7351 u116 116),Z1900,Z1900⟩,Z2719⟩,⟨⟨(R Z296 u69 69),Z4635,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,(R u100 Z2069 100),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z473,(R Z5094 u84 84),Z473,Z473⟩,⟨(R (R Z1336 u92 92) u94 94),Z6326,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2269,Z3355⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5321,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2482,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,Z5720,Z958,Z958⟩,⟨(R (R Z1945 u46 46) u54 54),Z7533,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z329 71),Z4711,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R Z6022 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2119 121),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z517 u12 12),(R Z5151 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,(R Z6398 u119 119),Z1387,Z1387⟩,(R (R Z2319 u46 46) u61 61),Z3427⟩,⟨⟨(R u7 Z722 7),Z5378,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),Z6933,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2542 121),Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4278,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),Z5771,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1976,(R Z7703 u116 116),Z1976,Z1976⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4964,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R Z6094 u116 116),Z1182,Z1182⟩,Z2180,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z587 76),(R Z5176 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,Z6513,Z1461,Z1461⟩,(R u126 Z2386 126),Z3498⟩,⟨⟨(R u76 Z785 76),Z5405,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1765,(R Z7026 u119 119),Z1765,Z1765⟩,Z2605,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4535,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z5811,Z1053,Z1053⟩,⟨(R Z2024 u119 119),(R (R Z7848 u116 116) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z427 65),(R Z5063 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z6186,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2224,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z635,Z5233,Z635,Z635⟩,⟨(R u127 Z1592 127),Z6654,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2438,Z3594⟩,⟨⟨(R u65 Z849 65),Z5468,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1851 100),(R Z7246 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2661 u116 116) u119 119),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z5540,Z910,Z910⟩,⟨Z1908,Z7428,Z1908,Z1908⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z305 7),Z4655,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5866,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u100 Z2073 100),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z479 76),(R Z5098 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,(R Z6342 u116 116),Z1341,Z1341⟩,(R u100 Z2276 100),Z3375⟩,⟨⟨Z689,Z5325,Z689,Z689⟩,⟨(R u65 Z1700 65),Z6823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2503,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5738,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,Z7582,Z1951,Z1951⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4916 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),Z6042,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2126 121),(R u121 Z3059 121)⟩,⟨⟨(R u76 Z525 76),(R Z5155 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1391 u92 92),Z6422,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2332,Z3443⟩,⟨⟨(R u71 Z739 71),Z5385,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z6957 u116 116),Z1744,Z1744⟩,(R u121 Z2550 121),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),Z5781,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),(R Z7728 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2926 u116 116) u119 119)⟩,⟨⟨(R u71 Z369 71),Z5027,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1197 32),Z6114,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2187,(R u126 Z3207 126)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5184 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1484,Z6582,Z1484,Z1484⟩,(R u126 Z2393 126),Z3519⟩,⟨⟨(R u76 Z797 76),Z5410,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1792 100),Z7069,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2611,Z3803⟩⟩,⟨⟨⟨Z267,Z4562,Z267,Z267⟩,⟨Z1060,Z5823,Z1060,Z1060⟩,Z2050,(R u121 Z2952 121)⟩,⟨⟨Z436,(R Z5077 u84 84),Z436,Z436⟩,⟨(R u121 Z1270 121),Z6238,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,(R u126 Z3304 126)⟩,⟨⟨(R Z647 u69 69),Z5283,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 Z1598 127),Z6674,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2444 127),Z3613⟩,⟨⟨(R u65 Z856 65),Z5475,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),(R Z7285 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2665 u119 119),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z5486,Z877,Z877⟩,⟨(R (R u100 Z1868 100) u116 116),Z7308,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2673⟩,⟨⟨Z288,Z4594,Z288,Z288⟩,⟨(R Z1073 u69 69),Z5838,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2058,(R u121 Z2961 121)⟩,⟨⟨Z460,(R Z5083 u84 84),Z460,Z460⟩,⟨(R u121 Z1279 121),(R Z6286 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2241,Z3326⟩,⟨⟨Z653,Z5308,Z653,Z653⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6694 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2461,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,Z5570,Z915,Z915⟩,⟨(R Z1921 u69 69),(R Z7484 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R Z2769 u119 119) u125 125)⟩,⟨⟨(R u7 Z317 7),Z4683,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,Z5978,Z1112,Z1112⟩,Z2083,(R u57 Z3032 57)⟩,⟨⟨Z484,(R Z5112 u84 84),Z484,Z484⟩,⟨Z1353,Z6370,Z1353,Z1353⟩,(R u100 Z2285 100),Z3388⟩,⟨⟨(R Z704 u94 94),Z5366,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,(R u57 Z2509 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5748,Z974,Z974⟩,⟨Z1963,Z7639,Z1963,Z1963⟩,(R Z2849 u63 63)⟩,⟨⟨(R u7 Z341 7),Z4941,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z6066,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2151,(R Z3118 u116 116)⟩,⟨⟨(R u76 Z573 76),(R Z5163 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z6446 u119 119),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R Z2344 u125 125),Z3456⟩,⟨⟨(R u71 Z749 71),Z5395,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1753 100),Z6986,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2576,Z3776⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4361,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z990 28),Z5796,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),(R (R Z7796 u116 116) u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u1 Z392 1),Z5045,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6146,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2207,(R u127 Z3256 127)⟩,⟨⟨Z605,Z5198,Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),Z6614,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2405,Z3533⟩,⟨⟨(R u1 Z814 1),Z5457,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z7143 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2623,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5494,Z887,Z887⟩,⟨Z1879,Z7336,Z1879,Z1879⟩,Z2681⟩,⟨⟨Z293,Z4623,Z293,Z293⟩,⟨Z1077,Z5848,Z1077,Z1077⟩,Z2064,Z2965⟩,⟨⟨(R u76 Z469 76),(R Z5091 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1302 28),Z6305,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2248,Z3351⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5318,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6767,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2477 u46 46) u64 64),Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4126 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z5582,Z940,Z940⟩,⟨Z1925,(R Z7510 u116 116),Z1925,Z1925⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z322 71),Z4695,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z6010,Z1121,Z1121⟩,(R u121 Z2112 121),(R u121 Z3046 121)⟩,⟨⟨Z493,(R Z5146 u84 84),Z493,Z493⟩,⟨Z1381,Z6386,Z1381,Z1381⟩,Z2310,Z3417⟩,⟨⟨(R u7 Z713 7),Z5375,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1730,Z6925,Z1730,Z1730⟩,(R u121 Z2535 121),Z3733⟩⟩,⟨⟨⟨Z87,Z4254,Z87,Z87⟩,⟨(R u28 Z978 28),Z5759,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1973,Z7675,Z1973,Z1973⟩,Z2888⟩,⟨⟨(R u71 Z362 71),Z4955,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z6082,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2162 u46 46),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u76 Z579 76),(R Z5172 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1409 28),Z6474,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u126 Z2380 126),Z3489⟩,⟨⟨Z773,Z5401,Z773,Z773⟩,⟨Z1757,(R Z7020 u116 116),Z1757,Z1757⟩,(R Z2586 u54 54),Z3783⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4411,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1044,Z5804,Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z7832 u116 116) u119 119),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z421 65),Z5054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z6166 u119 119),Z1235,Z1235⟩,Z2219,(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩,⟨⟨Z629,Z5215,Z629,Z629⟩,⟨(R u32 Z1555 32),Z6638,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u127 Z2433 127),Z3589⟩,⟨⟨(R u65 Z843 65),Z5465,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1846 100),(R Z7200 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2655,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,Z5501,Z907,Z907⟩,⟨Z1902,(R Z7381 u116 116),Z1902,Z1902⟩,Z2735⟩,⟨⟨(R Z297 u69 69),Z4639,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5858,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2070,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z476,(R Z5095 u84 84),Z476,Z476⟩,⟨(R (R Z1337 u92 92) u94 94),Z6330,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u100 Z2270 100),Z3359⟩,⟨⟨Z679,Z5322,Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z6804 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2489,Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4167 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z5723,Z961,Z961⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7562 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z330 71),(R Z4905 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R Z6026 u119 119),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2121 121),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z518 u12 12),(R Z5152 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1388 u92 92),Z6402,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2320 u46 46) u61 61),Z3428⟩,⟨⟨(R u7 Z723 7),Z5379,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1740 100),Z6939,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2544 121),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4282,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5772,Z982,Z982⟩,⟨Z1977,(R Z7716 u116 116),Z1977,Z1977⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4977,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,(R Z6098 u119 119),Z1189,Z1189⟩,Z2183,(R u126 Z3202 126)⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5178 u84 84),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6514,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2388 126),Z3503⟩,⟨⟨Z788,Z5406,Z788,Z788⟩,⟨(R Z1787 u36 36),(R Z7032 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2607 u116 116),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4539,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5812,Z1054,Z1054⟩,Z2030,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u65 Z428 65),(R Z5071 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z6202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2228,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z641,Z5266,Z641,Z641⟩,⟨(R u127 Z1594 127),Z6662,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2439 127),Z3595⟩,⟨⟨(R u65 Z851 65),Z5471,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1853 100),(R Z7263 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2662 u116 116) u119 119),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u84 84),Z5549,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1911,(R Z7442 u116 116),Z1911,Z1911⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z306 7),Z4659,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5869,Z1103,Z1103⟩,(R u100 Z2074 100),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z480 76),(R Z5099 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1342 28),(R Z6346 u119 119),(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u100 (R u76 Z2277 76) 100),Z3382⟩,⟨⟨(R Z699 u94 94),Z5338,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),Z6833,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2504,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4211,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5740,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1952,(R Z7586 u116 116),Z1952,Z1952⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z335 7),(R Z4918 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6046,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2128 121),(R u121 Z3060 121)⟩,⟨⟨(R u76 Z526 76),(R Z5158 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1392 u92 92),Z6426,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2334,Z3445⟩,⟨⟨(R u71 Z740 71),Z5386,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z6960,Z1746,Z1746⟩,(R u121 Z2551 121),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z5783,Z986,Z986⟩,⟨(R u7 Z1987 7),(R Z7780 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2927 u116 116) u119 119)⟩,⟨⟨(R u71 Z370 71),Z5034,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1200 32),Z6118,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2188,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5185 u84 84),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1485,Z6586,Z1485,Z1485⟩,(R u126 Z2394 126),Z3521⟩,⟨⟨Z799,Z5413,Z799,Z799⟩,⟨(R u100 Z1793 100),Z7075,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2612 u116 116),Z3805⟩⟩,⟨⟨⟨Z268,Z4563,Z268,Z268⟩,⟨Z1062,Z5826,Z1062,Z1062⟩,(R Z2052 u36 36),(R u121 Z2953 121)⟩,⟨⟨Z440,(R Z5078 u84 84),Z440,Z440⟩,⟨(R u121 Z1271 121),Z6246,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2237,Z3318⟩,⟨⟨(R Z649 u69 69),Z5290,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1600 u96 96),Z6678,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u127 Z2446 127),Z3614⟩,⟨⟨Z859,Z5476,Z859,Z859⟩,⟨(R u100 Z1862 100),(R Z7288 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2667,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3860,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z879,Z5488,Z879,Z879⟩,⟨(R (R u100 Z1869 100) u116 116),Z7314,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2675⟩,⟨⟨Z290,Z4603,Z290,Z290⟩,⟨(R Z1074 u69 69),Z5840,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2059,(R u121 Z2962 121)⟩,⟨⟨(R Z461 u12 12),(R Z5084 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),Z6294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2242,Z3335⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6698 u119 119),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2463,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z916 u84 84),Z5572,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1922 u69 69),Z7490,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z319 71),Z4685,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,(R u57 Z2086 57),(R u57 Z3033 57)⟩,⟨⟨Z485,(R Z5113 u84 84),Z485,Z485⟩,⟨Z1358,Z6374,Z1358,Z1358⟩,(R u100 (R u76 Z2286 76) 100),Z3390⟩,⟨⟨Z705,Z5369,Z705,Z705⟩,⟨Z1717,Z6911,Z1717,Z1717⟩,(R u57 Z2512 57),Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4235,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z5750,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1965,(R Z7641 u116 116),Z1965,Z1965⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z6070,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2157 u46 46),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u76 Z574 76),(R Z5166 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1403 28),Z6462,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2345 u125 125),Z3458⟩,⟨⟨(R u71 Z751 71),Z5397,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1754 100),(R Z6990 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2581 u54 54),Z3778⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4362,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1023,Z5799,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z7821 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u1 Z398 1),Z5048,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z6150,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2212,(R u127 (R (R Z3258 u119 119) u125 125) 127)⟩,⟨⟨Z609,Z5199,Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),Z6618,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2406,Z3534⟩,⟨⟨(R u1 Z817 1),Z5458,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z7156 u116 116),Z1805,Z1805⟩,Z2632,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z5496,Z895,Z895⟩,⟨Z1894,Z7337,Z1894,Z1894⟩,Z2684⟩,⟨⟨(R Z294 u69 69),Z4627,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z5850,Z1079,Z1079⟩,(R u100 Z2067 100),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u76 Z470 76),(R Z5092 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1313 u30 30),Z6318,(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2254,Z3352⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5319,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6793,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2478 u46 46) u64 64),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4127 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5584,Z943,Z943⟩,⟨Z1931,Z7516,Z1931,Z1931⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z327 71),Z4699,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z6014,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2115 121),(R u121 Z3047 121)⟩,⟨⟨(R Z514 u12 12),(R Z5148 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,Z6390,Z1384,Z1384⟩,(R (R Z2316 u46 46) u61 61),Z3422⟩,⟨⟨(R u7 Z716 7),Z5376,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z6926,Z1732,Z1732⟩,(R u121 Z2538 121),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4258,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z979 28),Z5766,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1974,(R Z7676 u116 116),Z1974,Z1974⟩,Z2897⟩,⟨⟨(R u71 Z363 71),Z4959,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6086,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2171,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z583 76),(R Z5173 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6478,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u126 Z2382 126),Z3491⟩,⟨⟨(R u32 Z774 32),Z5403,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1758,Z7023,Z1758,Z1758⟩,Z2593,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4414,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5805,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z7835 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z422 65),(R Z5057 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z6174,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2220,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨Z631,Z5216,Z631,Z631⟩,⟨(R u32 Z1556 32),(R Z6646 u116 116),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u127 Z2435 127),Z3591⟩,⟨⟨(R u65 Z845 65),Z5466,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),(R Z7225 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2659,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5504,Z908,Z908⟩,⟨Z1903,Z7405,Z1903,Z1903⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R Z298 u69 69),Z4642,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5860,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2071,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z477 76),(R Z5096 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1339 u94 94),Z6334,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u76 Z2272 76),Z3372⟩,⟨⟨Z680,Z5323,Z680,Z680⟩,⟨(R u65 Z1695 65),Z6807,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2501,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5730,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7567,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z331 71),(R Z4906 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),Z6030,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2123 121),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u76 Z520 76),(R Z5153 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1389 u92 92),Z6405,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2325,Z3430⟩,⟨⟨(R u71 Z733 71),Z5380,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),Z6947,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2547 121),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4286,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z5774,Z983,Z983⟩,⟨(R u7 Z1981 7),(R Z7721 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z367 71),Z5010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u32 Z1193 32),Z6106,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2185,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z594 76),(R Z5180 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6518,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2390 126),Z3505⟩,⟨⟨(R u76 Z791 76),Z5408,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1788 u36 36),Z7055,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2608 u116 116),Z3799⟩⟩,⟨⟨⟨Z247,Z4543,Z247,Z247⟩,⟨Z1056,Z5814,Z1056,Z1056⟩,Z2038,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z430 65),(R Z5073 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z6226 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2230,(R u126 Z3301 126)⟩,⟨⟨Z644,Z5274,Z644,Z644⟩,⟨(R u127 Z1595 127),(R Z6666 u116 116),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u127 Z2441 127),Z3596⟩,⟨⟨(R u65 Z853 65),Z5473,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),(R Z7276 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2663 u116 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z912 u84 84),Z5557,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1914,(R Z7459 u116 116),Z1914,Z1914⟩,Z2764⟩,⟨⟨(R u7 Z308 7),Z4666,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5962,Z1105,Z1105⟩,(R u100 Z2075 100),(R u57 Z3020 57)⟩,⟨⟨(R u76 Z481 76),(R Z5100 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1347 28),Z6350,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u100 Z2279 100),Z3384⟩,⟨⟨(R Z701 u94 94),Z5363,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),(R Z6837 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2505,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5741,Z971,Z971⟩,⟨Z1954,Z7599,Z1954,Z1954⟩,Z2821⟩,⟨⟨(R u7 Z336 7),(R Z4919 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z6050,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2131,Z3071⟩,⟨⟨(R u76 Z529 76),(R Z5159 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1393,Z6429,Z1393,Z1393⟩,Z2336,Z3451⟩,⟨⟨(R u71 Z742 71),Z5388,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z6965,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2556,Z3762⟩⟩,⟨⟨⟨Z141,Z4307,Z141,Z141⟩,⟨(R u28 Z987 28),Z5784,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),(R Z7785 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2928 u119 119)⟩,⟨⟨Z386,Z5040,Z386,Z386⟩,⟨Z1212,Z6122,Z1212,Z1212⟩,Z2194,(R u127 Z3243 127)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5188 u84 84),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1487,(R Z6594 u116 116),Z1487,Z1487⟩,Z2396,Z3525⟩,⟨⟨(R u76 Z802 76),Z5415,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1794 100),Z7112,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2613,Z3806⟩⟩,⟨⟨⟨Z270,Z4571,Z270,Z270⟩,⟨Z1067,Z5830,Z1067,Z1067⟩,(R Z2053 u36 36),(R u121 Z2955 121)⟩,⟨⟨Z447,(R Z5079 u84 84),Z447,Z447⟩,⟨(R u121 Z1274 121),Z6262,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2238,Z3319⟩,⟨⟨(R Z650 u69 69),Z5296,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6682 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2449,Z3615⟩,⟨⟨Z864,Z5479,Z864,Z864⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z7292 u116 116) u119 119),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2668,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24751 ok24751)
