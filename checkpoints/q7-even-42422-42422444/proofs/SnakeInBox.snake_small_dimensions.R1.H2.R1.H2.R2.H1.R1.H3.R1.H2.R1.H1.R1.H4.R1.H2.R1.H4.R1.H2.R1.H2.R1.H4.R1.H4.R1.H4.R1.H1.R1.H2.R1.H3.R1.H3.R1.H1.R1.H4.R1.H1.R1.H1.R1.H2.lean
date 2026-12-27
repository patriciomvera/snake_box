import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 9371972904725949218860) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931139) (lf 8486511200076538052698) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162911) (lf 855774096133701668) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 112711552868493) (lf 1035926877187244043) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 8634085131775761973300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 91266847391752) (lf 1679437) (lf 1679437)) (lf 15369535652)) (node (node (lf 14161240211) (lf 1144040757645852683) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8634085132875273601078) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933443) (lf 7305658327697637818380) (lf 5704933443) (lf 5704933443)) (lf 16174940336)) (node (node (lf 120407060603027) (lf 8855473069064303984668) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 8634112166567665778764) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 909809595080851478) (lf 66526963769431) (lf 66526963769431)) (lf 3227907))) (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 8855256909476329340980) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 8486529217773582450784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 7969786166841337839658) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 1035927976698888203) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 9150666023434607001652) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 999910174259494920) (lf 112713499443340) (lf 112713499443340)) (lf 135255433986214)) (node (node (lf 12147990677) (lf 6715425576528734748700) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 9150666024534118629430) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 8191210129628363997196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023543)) (node (node (lf 17594132414484) (lf 8633886968994110799916) (lf 17594132414484) (lf 17594132414484)) (node (lf 8523341871) (lf 8486484175180238897236) (lf 8523341871) (lf 8523341871)) (node (lf 1777877) (lf 7231889373497756303386) (lf 1777877) (lf 1777877)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 8412634130898297126964) (lf 12148121765) (lf 12148121765)) (node (lf 14564253893) (lf 9371981942711529554020) (lf 14564253893) (lf 14564253893)) (node (lf 123709957996704) (lf 7969849220534656024624) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1140957193) (lf 1117009263874179079) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 8265060179407863906358) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7674512144379207122956) (lf 13893198023) (lf 13893198023)) (lf 129207851638955)) (node (node (lf 14429642899) (lf 8043600157037493141532) (lf 14429642899) (lf 14429642899)) (node (lf 7986470967) (lf 9371909862027747311674) (lf 7986470967) (lf 7986470967)) (node (lf 118761551593620) (lf 7453178241490100633620) (lf 118761551593620) (lf 118761551593620)) (lf 17114783959)) (node (node (lf 2214846491) (lf 8412553061706957799468) (lf 2214846491) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 9371981933915436531796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245001371) (lf 8191246166121964421146) (lf 122610245001371) (lf 122610245001371)) (lf 3244315))) (node (node (node (lf 1188959098322862084) (lf 1080958476085461003) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282355879) (lf 8265105214304626065460) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 720652908340805640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007331) (lf 8191327257303536304202) (lf 15504007331) (lf 15504007331))) (node (node (lf 936845490254913676) (lf 1144034161180262490) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819243183) (lf 8265105215404137693238) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 7305604284502109274124) (lf 15101206735) (lf 15101206735)) (lf 110620845065368920025317422)) (node (node (lf 14496825492) (lf 8634031075386093895708) (lf 14496825492) (lf 14496825492)) (node (lf 450613) (lf 9372062984415078187066) (lf 450613) (lf 450613)) (node (lf 122609976631495) (lf 7010483406417541988374) (lf 122609976631495) (lf 122609976631495)) (lf 2089087)) (node (node (lf 14966579355) (lf 9371900847131911159852) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 9371954913417183887446) (lf 15235326147) (lf 15235326147)) (node (lf 52232909938767) (lf 7305766425083811184672) (lf 52232909938767) (lf 52232909938767)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8486529214475047567450) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612375) (lf 7453250308979743342630) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 774704907479523460) (lf 1116991671687872519) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129204361732267) (lf 8486529193584326639668) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 909831583300042760) (lf 44535388872717) (lf 44535388872717)) (lf 61029942616103)) (node (node (lf 46732801122323) (lf 1117024658043895920) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 747674511339733004) (lf 6107586627) (lf 6107586627)) (lf 974899)) (node (node (lf 120409073901723) (lf 9150638988642703196188) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532077) (lf 9150639015030982262860) (lf 1532077) (lf 1532077)) (node (lf 14564384981) (lf 7010483408616565243930) (lf 14564384981) (lf 14564384981)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3342675) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 7822257255745224917044) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027736550504384708614) (lf 8634112177562782056544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332287299617) (lf 855777394668585002) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187975) (lf 1144014369366392839) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 118754235842568) (lf 5436465223) (lf 5436465223)) (lf 66528037642343)) (node (node (lf 14295670933) (lf 7896017197248293535772) (lf 14295670933) (lf 14295670933)) (node (lf 3557187621) (lf 7896161328929044070458) (lf 3557187621) (lf 3557187621)) (node (lf 46734814781461) (lf 8191246158425383026700) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447)) (node (node (lf 88521223397525) (lf 6863008545114027376684) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 8634085149367948017748) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711950553) (lf 7969759136447480545306) (lf 16711950553) (lf 16711950553)) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 9150503893848021368884) (lf 15369412773) (lf 15369412773)) (node (lf 118761216065732) (lf 9372026978707803340900) (lf 118761216065732) (lf 118761216065732)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731785) (lf 981902372551442443) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 9150503894947532996662) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 666609718046916620) (lf 53331750412365) (lf 53331750412365)) (lf 129207784521898)) (node (node (lf 100615985488019) (lf 8633895967397272535068) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 9150593969139103825978) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317923927) (lf 7453250299084138692628) (lf 65427317923927) (lf 65427317923927)) (lf 16577650871)) (node (node (lf 2080595991) (lf 7896125292435443646508) (lf 2080595991) (lf 2080595991)) (node (lf 401441) (lf 9150666041026793046100) (lf 401441) (lf 401441)) (node (lf 122060489179290) (lf 936833391868379162) (lf 122060489179290) (lf 122060489179290)) (lf 3277089))) (node (node (node (lf 221195) (lf 819754097288069172) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 8855401024664405458996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 882787994900283400) (lf 120410282221763) (lf 120410282221763)) (lf 1876069)) (node (node (lf 3422724115) (lf 1117015860944044043) (lf 3422724115) (lf 3422724115)) (node (lf 855780697969082534) (lf 8855401025763917086774) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432081) (lf 8191048000041778364428) (lf 14027432081) (lf 14027432081)) (lf 1974385)) (node (node (lf 32437539397651) (lf 8486466129995403804700) (lf 32437539397651) (lf 32437539397651)) (node (lf 171531867439156) (lf 9371900864724097204300) (lf 171531867439156) (lf 171531867439156)) (node (lf 122609976533143) (lf 7010510428015306260502) (lf 122609976533143) (lf 122609976533143)) (lf 69826908110910)) (node (node (lf 1318945) (lf 9150548925446248644652) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 9150611998930776129622) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 7453367399271520305184) (lf 69825364418639) (lf 69825364418639)) (lf 3326251)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 7527091336166825705524) (lf 3422904355) (lf 3422904355)) (node (lf 13758931077) (lf 8855473103149164445786) (lf 13758931077) (lf 13758931077)) (node (lf 140202699579599) (lf 7453376409769309945894) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 918828892453707908) (lf 1144013269854748683) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 9371972909123995729972) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633050636) (lf 104460987121672) (lf 43985633050636) (lf 43985633050636)) (lf 4353927054535982596134)) (node (node (lf 10182981046450943836164) (lf 6715389547731715719196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405331) (lf 9371972910223507357750) (lf 3691405331) (lf 3691405331)) (node (lf 14698586323) (lf 7674638245168773726220) (lf 14698586323) (lf 14698586323)) (lf 64877763379250)) (node (node (lf 981886983952629915) (lf 6715425585324827770924) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1417373) (lf 8043744303011894837332) (lf 1417373) (lf 1417373)) (node (lf 136904298930391) (lf 7969732114849716273178) (lf 136904298930391) (lf 136904298930391)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 8486340042399976734772) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777987) (lf 8855491120846208843872) (lf 15503777987) (lf 15503777987)) (node (lf 53332220182560) (lf 7674755355251759988778) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1302663) (lf 1035930175722176523) (lf 1302663) (lf 1302663)) (node (lf 24741830492172) (lf 8486340043499488362550) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 1621361844068098148)) (node (node (lf 1237015) (lf 8486313007608072929308) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 8855392020763685584954) (lf 12148170917) (lf 12148170917)) (node (lf 46734747664404) (lf 8191327223218675843084) (lf 46734747664404) (lf 46734747664404)) (lf 7986798679)) (node (node (lf 10537361557) (lf 8264961094718503436332) (lf 10537361557) (lf 10537361557)) (node (lf 140200551866527) (lf 8486529211176512684116) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909840411) (lf 7969786158045244817434) (lf 52232909840411) (lf 52232909840411)) (lf 3162391))) (node (node (node (lf 188423) (lf 1035913683047514123) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 8265096207105371308084) (lf 1368103) (lf 1368103)) (node (lf 14497218756) (lf 9150666050922397696102) (lf 14497218756) (lf 14497218756)) (node (lf 6913024035) (lf 7674755366246876266558) (lf 6913024035) (lf 6913024035))) (node (node (lf 5436088337) (lf 1080981565829988363) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 7010438364923710062604) (lf 62128917192721) (lf 62128917192721)) (lf 69826572574823)) (node (node (lf 10805764245) (lf 8855274910680699322396) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 9150611983537613340730) (lf 135802505322647) (lf 135802505322647)) (node (lf 4353854988144777773126) (lf 855765300443332628) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 8121147481)) (node (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8486484176279750525014) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 7010510433512864399392) (lf 53332690034775) (lf 53332690034775)) (lf 3309861))) (node (node (node (lf 24740957921293) (lf 954862086109429812) (lf 24740957921293) (lf 24740957921293)) (node (lf 11812520100) (lf 8412697181293080428596) (lf 11812520100) (lf 11812520100)) (node (lf 129206509461699) (lf 909811792090447880) (lf 129206509461699) (lf 129206509461699)) (lf 57181383442468)) (node (node (lf 10134659219) (lf 1117018059967332359) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 8412697182392592056374) (lf 7583703085) (lf 7583703085)) (node (lf 16175079633) (lf 7010483400919983849484) (lf 16175079633) (lf 16175079633)) (lf 62129454063665)) (node (node (lf 50031738740763) (lf 8634085118581622439964) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 8486511192379956658252) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 7969786155846221561878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114775774)) (node (node (lf 6509830173) (lf 8634085127377715462188) (lf 6509830173) (lf 6509830173)) (node (lf 46734412128323) (lf 9150621006130030886998) (lf 46734412128323) (lf 46734412128323)) (node (lf 105785658228184424395685918) (lf 936836690403262496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8264961099116549947444) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 9150639022727563657306) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918371161194654) (lf 909818391173873702) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 647185) (lf 954863182198259723) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 9371981916323250487348) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724033677) (lf 999907975236206600) (lf 114912724033677) (lf 114912724033677)) (lf 135255434215622)) (node (node (lf 14295408787) (lf 8486276978811053899804) (lf 14295408787) (lf 14295408787)) (node (lf 12148170899) (lf 9371981917422762115126) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 7305766414088694906892) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 18143888236565) (lf 8043591158634331406380) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 8855401042256591503444) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 7453232287984164061210) (lf 16711885015) (lf 16711885015)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 7822338320538517733428) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 9372063005305799114848) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 8191327239711350259754) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695903) (lf 1035940071326973963) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 9371783759039157452854) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 60480320979018)) (node (node (lf 10256777044239291965446) (lf 6863008536317934354460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 8412679170193105797178) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 999876090472939532) (lf 118761551708356) (lf 118761551708356)) (lf 16712130791)) (node (node (lf 10805813389) (lf 8855256905078282829868) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196298414) (lf 9371972926716181774420) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 50033282596890) (lf 7969849208440028119066) (lf 50033282596890) (lf 50033282596890)) (lf 3293463))) (node (node (node (lf 1368199) (lf 918828891043889196) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 8855392017465150701620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 9372026982006338224234) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369789635) (lf 909831585716060222) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 1144031961552699403) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 8855392018564662329398) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078755344) (lf 6125012663782550487052) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 69826572574767)) (node (node (lf 10738647188) (lf 8633995046589074866204) (lf 10738647188) (lf 10738647188)) (node (lf 1107989974220161174) (lf 8855491099955487916090) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 4353854987594686316566) (lf 7453178242589612261398) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 2040054)) (node (node (lf 12819112095) (lf 8486457131592242069548) (lf 12819112095) (lf 12819112095)) (node (lf 3615931174303144902723) (lf 8412724221582542372950) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 69825498701911) (lf 7674638256163890004000) (lf 69825498701911) (lf 69825498701911)) (lf 3260711))) (node (node (node (lf 80999653353768227677749252) (lf 1008905281637974068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150566944242804670516) (lf 1400875) (lf 1400875)) (node (lf 1053955576194228418) (lf 972865486348091400) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15369781444)) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 9150566945342316298294) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 720652913575460876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129386946608)) (node (node (lf 85232590957989897477251082) (lf 8855464061865049227292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32438948806682) (lf 8634103159368411021388) (lf 32438948806682) (lf 32438948806682)) (node (lf 9076798001593970114710) (lf 7969849206241004863510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204243140798)) (node (node (lf 123705863954589) (lf 8486529189186280128556) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 9150666042126304673878) (lf 55530505150469) (lf 55530505150469)) (node (lf 140202833862875) (lf 7453250307880231714852) (lf 140202833862875) (lf 140202833862875)) (lf 3277113))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 8634112148975479734316) (lf 15100813457) (lf 15100813457)) (node (lf 14295802051) (lf 8855446081551400173658) (lf 14295802051) (lf 14295802051)) (node (lf 140202833862863) (lf 855774096536354852) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 112710479093893) (lf 1053941277911760948) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 8855446060660679245876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 909820588183601160) (lf 44535388921925) (lf 44535388921925)) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 1080992560946429963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8855446061760190873654) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 7453232280287582666764) (lf 6107619411) (lf 6107619411)) (lf 16174940336)) (node (node (lf 120409073885339) (lf 9150620974244193681436) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 8855473095452583051340) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 909809595483504662) (lf 66526963769429) (lf 66526963769429)) (lf 3252619))) (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 9150404814656219037748) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8855464099248444571744) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 7453340383171314171946) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647199) (lf 1116992771199516679) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 111057654333448) (lf 114362968211596) (lf 114362968211596)) (lf 1108012517094375590)) (node (node (lf 14295474325) (lf 6862999529118679597084) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 9372026953419035902006) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 855760901994168332) (lf 1744981) (lf 1744981)) (lf 8523817079)) (node (node (lf 17594132414476) (lf 8855247897879028072492) (lf 17594132414476) (lf 17594132414476)) (node (lf 8523341855) (lf 9150566961834990714964) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 7305676349792728727578) (lf 16711885013) (lf 16711885013)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3309935) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 8486421107193269551156) (lf 11611185285) (lf 11611185285)) (node (lf 14564335815) (lf 8855491123045232099428) (lf 14564335815) (lf 14564335815)) (node (lf 1013431976446263456) (lf 8191210149419573297200) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 11879686285) (lf 8412634131997808754742) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 7969660049559096819724) (lf 14966972619) (lf 14966972619)) (lf 15772434634)) (node (node (lf 12282224791) (lf 8264961085922410414108) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 9150566947541339553850) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 7453205263087864905748) (lf 1761367) (lf 1761367)) (lf 17114783927)) (node (node (lf 2214846487) (lf 8855274919476792344620) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 8855491114249139077204) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 7969903251635556663322) (lf 120410684874907) (lf 120410684874907)) (lf 3277083))) (node (node (node (lf 145136138895364) (lf 1116987274648551468) (lf 145136138895364) (lf 145136138895364)) (node (lf 15503581351) (lf 8412679166894570913844) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 909804095508938760) (lf 113813212455107) (lf 113813212455107)) (node (lf 15772442819) (lf 972888577569128522) (lf 15772442819) (lf 15772442819))) (node (node (lf 1204243) (lf 1144034160575987723) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8412679167994082541622) (lf 11745452199) (lf 11745452199)) (node (lf 16174948559) (lf 7453178237092054122508) (lf 16174948559) (lf 16174948559)) (lf 110621361578709332567638062)) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 8120623157) (lf 8486457149184428113996) (lf 8120623157) (lf 8120623157)) (node (lf 122609976631447) (lf 7453205264187376533526) (lf 122609976631447) (lf 122609976631447)) (lf 69826975227999)) (node (node (lf 12819095703) (lf 8265105209906579554348) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 7453340377673756033056) (lf 69825364451415) (lf 69825364451415)) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 9372026947921477763116) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8855464095949909688410) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 7453340380972290916390) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 918820095555379332) (lf 1116991672695062580) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102815948431523) (lf 8634103146174271488052) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633099844) (lf 972881979022753800) (lf 43985633099844) (lf 43985633099844)) (lf 57731273252903)) (node (node (lf 46732801187861) (lf 1144046255204073483) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8634103147273783115830) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 7305676342096147333132) (lf 6107586579) (lf 6107586579)) (lf 811091)) (node (node (lf 120409073868947) (lf 9150666010240467468316) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532061) (lf 9150666036628746534988) (lf 1532061) (lf 1532061)) (node (lf 136903762043093) (lf 7453205266386399789082) (lf 136903762043093) (lf 136903762043093)) (lf 3326211))) (node (node (node (lf 873787397950718084) (lf 3277145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 8043618184630142189620) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504854511622) (lf 8855473106447699329120) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332622901328) (lf 855777395071238186) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1302673) (lf 1144014369970962486) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 7896044233139708969014) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (lf 66528037642341)) (node (node (lf 117108525670533) (lf 8043591149838238384156) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187605) (lf 8265096210403906191418) (lf 3557187605) (lf 3557187605)) (node (lf 48933972254741) (lf 891789699013197836) (lf 48933972254741) (lf 48933972254741)) (lf 8523800679)) (node (node (lf 88521223397517) (lf 7527091331768779194412) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 8855446078252865290324) (lf 105015911309471) (lf 105015911309471)) (node (lf 2040025) (lf 8191120065332397817882) (lf 2040025) (lf 2040025)) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 9371864822732938641460) (lf 15369281669) (lf 15369281669)) (node (lf 13960265924) (lf 9372063007504822370404) (lf 13960265924) (lf 13960265924)) (node (lf 7181475939) (lf 8191237178713918963774) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473609) (lf 1008923973335646294) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 9371864823832450269238) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 5903633720499123699724) (lf 62128917192783) (lf 62128917192783)) (lf 129207784521898)) (node (node (lf 118209782145171) (lf 8855256896282189807644) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 9371954898024021098554) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 7453340371076686266388) (lf 52232775720983) (lf 52232775720983)) (lf 9372063017957162926262)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 4161142816) (lf 9372026969911710318676) (lf 4161142816) (lf 4161142816)) (node (lf 120410617757850) (lf 936833392271032346) (lf 120410617757850) (lf 120410617757850)) (lf 3178789))) (node (node (node (lf 352267) (lf 819754091852234763) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 9150548929844295155764) (lf 11879637157) (lf 11879637157)) (node (lf 129206375243971) (lf 909809593067159560) (lf 129206375243971) (lf 129206375243971)) (lf 57731139264581)) (node (node (lf 5570207763) (lf 1144037459110920203) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 9150548930943806783542) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 693631315408535564) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913489)) (node (node (lf 50029725442067) (lf 8634040082585348653084) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 8265105227498765598796) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 7453232285785140805654) (lf 135804653068439) (lf 135804653068439)) (lf 69826907979838)) (node (node (lf 6509830175) (lf 9371909854331165917228) (lf 6509830175) (lf 6509830175)) (node (lf 15235375299) (lf 9371972927815693402198) (lf 15235375299) (lf 15235375299)) (node (lf 69825364418591) (lf 7453376406470775062560) (lf 69825364418591) (lf 69825364418591)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 7822239241346715402292) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 9150621008329054142554) (lf 15369674949) (lf 15369674949)) (node (lf 140202699579551) (lf 7674755353052736733222) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 139275) (lf 837769590141796363) (lf 139275) (lf 139275)) (node (lf 129204361715875) (lf 8634112153373526245428) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724082885) (lf 909834881834975240) (lf 114912724082885) (lf 114912724082885)) (lf 4353900032388126785574)) (node (node (lf 10182981059645083369476) (lf 7527046286976412385308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 92484965266054652776169490) (lf 8634112154473037873206) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14295916739) (lf 7969786150348663422988) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 981886983818403986) (lf 7527082324569524437036) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 102266662387868) (lf 8265105231896812109908) (lf 102266662387868) (lf 102266662387868)) (node (lf 15101272279) (lf 6272640667264605274138) (lf 15101272279) (lf 15101272279)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8633913994989921583156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430101703) (lf 9150639026026098540640) (lf 14430101703) (lf 14430101703)) (node (lf 123710025179345) (lf 7969903260431649685546) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433735) (lf 1080966172666970123) (lf 1433735) (lf 1433735)) (node (lf 26391299260428) (lf 8633913996089433210934) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 1925227)) (node (node (lf 10256632915856606773254) (lf 8633886960198017777692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170901) (lf 9150539925943575281722) (lf 12148170901) (lf 12148170901)) (node (lf 48384216432660) (lf 972854492306014220) (lf 48384216432660) (lf 48384216432660)) (lf 7986798647)) (node (node (lf 10537361549) (lf 8412535047308448284716) (lf 10537361549) (lf 10537361549)) (node (lf 140200551833775) (lf 8634103163766457532500) (lf 140200551833775) (lf 140200551833775)) (node (lf 51683154083914) (lf 8191147086930162090010) (lf 51683154083914) (lf 51683154083914)) (lf 3211543))) (node (node (node (lf 319495) (lf 1116978477548142599) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 8412670159695316156468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 7181459491) (lf 7969903271426765963326) (lf 7181459491) (lf 7181459491))) (node (node (lf 5436219409) (lf 1117010363385823239) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 8412670160794827784246) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 7453160222693544607756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856897103)) (node (node (lf 14563860629) (lf 9150422815860589019164) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 9371972912422530613306) (lf 135801968320663) (lf 135801968320663)) (node (lf 4353854988144777773078) (lf 7674755343157132083220) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 8121032793)) (node (node (lf 6375858207) (lf 9371864818334892130348) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8855419057754612645974) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034767) (lf 7453232291282698944544) (lf 53332690034767) (lf 53332690034767)) (lf 3162407))) (node (node (node (lf 42333143965709) (lf 963869285364187188) (lf 42333143965709) (lf 42333143965709)) (node (lf 1360036) (lf 8486484157588052852788) (lf 1360036) (lf 1360036)) (node (lf 129207314800843) (lf 972862187813158920) (lf 129207314800843) (lf 129207314800843)) (lf 55531914428452)) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 8486484158687564480566) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206673) (lf 7453205258689818394636) (lf 15101206673) (lf 15101206673)) (lf 62129789796432)) (node (node (lf 50031738707987) (lf 9150593952646429409308) (lf 50031738707987) (lf 50031738707987)) (node (lf 34088820293674) (lf 8634085144969901506636) (lf 34088820293674) (lf 34088820293674)) (node (lf 9076798002144061571222) (lf 792716004769005590) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114775742)) (node (node (lf 6509830161) (lf 8855446056262632734764) (lf 6509830161) (lf 6509830161)) (node (lf 55530505150531) (lf 9371981935014948159574) (lf 55530505150531) (lf 55530505150531)) (node (lf 105785658223678075989245982) (lf 936836690805915680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277107)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8412535051706494795828) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 9150666044325327929434) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371954918371161129118) (lf 909818391576526886) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 253963) (lf 963870384875814966) (lf 253963) (lf 253963)) (node (lf 1053937981860438178) (lf 8855491096656953032756) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114362968260804) (lf 108859033698312) (lf 114362968260804) (lf 114362968260804)) (lf 135255434215590)) (node (node (lf 117108525670547) (lf 8633850931400998748188) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 8855491097756464660534) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 7453340366678639755276) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 18143888236557) (lf 8264952087519248678956) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 9150548947436481200212) (lf 4228341791) (lf 4228341791)) (node (lf 15101272277) (lf 7674593216869081333786) (lf 15101272277) (lf 15101272277)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 7896125296833490157620) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 8634112179761805312100) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958062288) (lf 972870984980430890) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1695919) (lf 963886877550231636) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 7822338321638029361206) (lf 11611234469) (lf 11611234469)) (node (lf 14027448523) (lf 7231790286609372577804) (lf 14027448523) (lf 14027448523)) (lf 60480320978986)) (node (node (lf 84023517546408279781031942) (lf 7527091322972686172188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309043) (lf 8486466146488078221370) (lf 4228309043) (lf 4228309043)) (node (lf 118761551708308) (lf 76973196771340) (lf 118761551708308) (lf 118761551708308)) (lf 16712130775)) (node (node (lf 10537312397) (lf 9150404810258172526636) (lf 10537312397) (lf 10537312397)) (node (lf 1144019321196298398) (lf 8634112170965712289876) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 423388398255423514) (lf 8191210137324945391642) (lf 423388398255423514) (lf 423388398255423514)) (lf 3326231))) (node (node (node (lf 1630343) (lf 918828887084204043) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 9150539922645040398388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 9372063010803357253738) (lf 58829979607107) (lf 58829979607107)) (node (lf 15369789603) (lf 8191327250706466537534) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 6272586616372495335436) (lf 14027448525) (lf 14027448525)) (lf 69826438324327)) (node (node (lf 118757994446996) (lf 9150503880653881835548) (lf 118757994446996) (lf 118757994446996)) (node (lf 1107986125593821334) (lf 9150639005135377612858) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110881991) (lf 7969687076654419230742) (lf 122610110881991) (lf 122610110881991)) (lf 16712122584)) (node (node (lf 14966595743) (lf 8634031084182186917932) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 8486511197877514797142) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 8191147090228696973344) (lf 53332690001951) (lf 53332690001951)) (lf 3309863))) (node (node (node (lf 81000833945388945089052676) (lf 1008905279020367883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 9371927873127721943092) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173398221003) (lf 909817289648668680) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15369781412)) (node (node (lf 12013723795) (lf 1080990361923141643) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 9371927874227233570870) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 6272631652368769122316) (lf 1728595) (lf 1728595)) (lf 1974480)) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325099) (lf 8855464088253328293964) (lf 12819325099) (lf 12819325099)) (node (lf 1777753) (lf 8191210135125922136086) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 15100813471) (lf 8634103141776224976940) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 9372026971011221946454) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195679) (lf 7969759141945038684196) (lf 123710025195679) (lf 123710025195679)) (lf 3309881))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 9150620983040286703660) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 9150593986731289870426) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862815) (lf 7969903257133114802212) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 112711552835717) (lf 1080962874132037639) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 9150593965840568942644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 972874282441244680) (lf 44535388921869) (lf 44535388921869)) (lf 61029942616163)) (node (node (lf 1220629) (lf 1144042956669141003) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 9150593966940080570422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151171) (lf 8191102043237306908684) (lf 5839151171) (lf 5839151171)) (lf 974947)) (node (node (lf 102815008776339) (lf 9371981903129110954012) (lf 102815008776339) (lf 102815008776339)) (node (lf 855786745484361882) (lf 9150621000632472748108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1549304248956297302) (lf 8191327228716233981974) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9371765743541136310324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 9150612004428334268512) (lf 56630151012419) (lf 56630151012419)) (node (lf 53332690018337) (lf 7969849217236121141290) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647215) (lf 1116992772206690358) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 9372062981116543303732) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 111058056986632) (lf 1695823) (lf 1695823)) (lf 62129454243941)) (node (node (lf 12147925125) (lf 7527082315773431414812) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 9372062982216054931510) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 855760902396821516) (lf 48933972369477) (lf 48933972369477)) (lf 8121147495)) (node (node (lf 15944663597068) (lf 9150395803058917769260) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823216705591) (lf 8412724220483030745172) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 7453250302382673575962) (lf 16711950553) (lf 16711950553)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 8633995059783214399540) (lf 15369347237) (lf 15369347237)) (node (lf 14564335813) (lf 9150639028225121796196) (lf 14564335813) (lf 14564335813)) (node (lf 123709555343520) (lf 855780693606121520) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 3288473613) (lf 1117009263874179083) (lf 3288473613) (lf 3288473613)) (node (lf 11611185293) (lf 8486421108292781178934) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 8191020978444014092300) (lf 14966972615) (lf 14966972615)) (lf 15772434602)) (node (node (lf 14429708439) (lf 8412535038512355262492) (lf 14429708439) (lf 14429708439)) (node (lf 34638307581975) (lf 8412724206189379584058) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721043) (lf 7453223277486374420500) (lf 52232775721043) (lf 52232775721043)) (lf 16577781975)) (node (node (lf 4228128799) (lf 9150422824656682041388) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 9150639019429028773972) (lf 516129) (lf 516129)) (node (lf 122060489244874) (lf 7969930273233320935450) (lf 122060489244874) (lf 122060489244874)) (lf 3211553))) (node (node (node (lf 145136608681990) (lf 1144008871808172043) (lf 145136608681990) (lf 145136608681990)) (node (lf 15503646887) (lf 8486466143189543338036) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 909808493555515400) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772442787) (lf 972891876104011856) (lf 15772442787) (lf 15772442787))) (node (node (lf 1543675923) (lf 1035951066443415563) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8486466144289054965814) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 7674539165976971395084) (lf 15101206733) (lf 15101206733)) (lf 110621361578709332299202606)) (node (node (lf 32437673631771) (lf 9371900838335818137628) (lf 32437673631771) (lf 32437673631771)) (node (lf 991287) (lf 8634031101774372962380) (lf 991287) (lf 991287)) (node (lf 118211661586583) (lf 7453223278585886048278) (lf 118211661586583) (lf 118211661586583)) (lf 69826438225983)) (node (node (lf 14966579351) (lf 8486466138791496826924) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8634103164865969160278) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938719) (lf 8191210140623480274976) (lf 52232909938719) (lf 52232909938719)) (lf 3260715)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 3422855203) (lf 9372062976718496792620) (lf 3422855203) (lf 3422855203)) (node (lf 14295867589) (lf 9150612001129799385178) (lf 14295867589) (lf 14295867589)) (node (lf 140202699612367) (lf 8191210143922015158310) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 918828891648401540) (lf 1116991671687872523) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204227498147) (lf 8855464075059188760628) (lf 129204227498147) (lf 129204227498147)) (node (lf 43985633099788) (lf 999903577189629960) (lf 43985633099788) (lf 43985633099788)) (lf 61029808136231)) (node (node (lf 46732801122309) (lf 1144050653854679160) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 8855464076158700388406) (lf 3959873587) (lf 3959873587)) (node (lf 102157552558725185994768402) (lf 7453250294686092181516) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 811059)) (node (node (lf 837756402579759250) (lf 9372026939125384740892) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482925) (lf 9372026965513663807564) (lf 1482925) (lf 1482925)) (node (lf 14564384981) (lf 7969714100451206758426) (lf 14564384981) (lf 14564384981)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9150621011627589025888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332622901280) (lf 7453367404769078444074) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1433745) (lf 1144014369366392843) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 8264979114614571089974) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (lf 1621357445551800420)) (node (node (lf 117110136283269) (lf 8264952078723155656732) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557072917) (lf 8412670162993851039802) (lf 3557072917) (lf 3557072917)) (node (lf 48384216547396) (lf 891789699415851020) (lf 48384216547396) (lf 48384216547396)) (lf 8523800663)) (node (node (lf 10805813403) (lf 7822239236948668891180) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866551) (lf 9150593983432754987092) (lf 140200551866551) (lf 140200551866551)) (node (lf 1794139) (lf 765696606430642202) (lf 1794139) (lf 1794139)) (lf 3178773))) (node (node (node (lf 882795696851353733) (lf 810733703893778460) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 125906229436549) (lf 7896161325630509187124) (lf 125906229436549) (lf 125906229436549)) (node (lf 14497136836) (lf 8855491124144743727206) (lf 14497136836) (lf 14497136836)) (node (lf 7181492323) (lf 882809987951788094) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957257) (lf 1008923970718318603) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 7896161326730020814902) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (lf 62129856929895)) (node (node (lf 118209782210711) (lf 9150404801462079504412) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 8486529196882861523002) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 7969849205141493235732) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 9372062998708729348180) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 8191327230915257237530) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173))) (node (node (node (lf 614411) (lf 837768495797583924) (lf 614411) (lf 614411)) (node (lf 11812520100) (lf 9371909858729212428340) (lf 11812520100) (lf 11812520100)) (node (lf 129207314784459) (lf 972859988789870600) (lf 129207314784459) (lf 129207314784459)) (lf 57731139018789)) (node (node (lf 1812127763) (lf 1035953265466703879) (lf 1812127763) (lf 1812127763)) (node (lf 7583703087) (lf 9371909859828724056118) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 693631315811188748) (lf 123709085556881) (lf 123709085556881)) (lf 62129856913457)) (node (node (lf 50031738724379) (lf 9150548916650155622428) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115755) (lf 9150548943038434689100) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116066455) (lf 7453250300183650320406) (lf 135804116066455) (lf 135804116066455)) (lf 69826371108926)) (node (node (lf 2214830097) (lf 8486484153190006341676) (lf 2214830097) (lf 2214830097)) (node (lf 8338874188302428700867) (lf 8634112172065223917654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 7674755349754201849888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 7896026217641687826484) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 9371981937213971415130) (lf 14295801989) (lf 14295801989)) (node (lf 9371954918371161194702) (lf 7969903258232626429990) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 253969) (lf 954863182198259719) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 8855473082258443518004) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 107759522054152) (lf 114912724082829) (lf 114912724082829)) (lf 127008828350631)) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 8855473083357955145782) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 8191147079233580695564) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 981886983952621714) (lf 7822230229749414133804) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 6494001596149522546714) (lf 16711885015) (lf 16711885015)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 8855274923874838855732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 9150666047623862812768) (lf 15503843527) (lf 15503843527)) (node (lf 123710025179297) (lf 909820590197129258) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 8855274924974350483510) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (lf 61030076801099)) (node (node (lf 10256777031044682629126) (lf 9150395794262824747036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148056213) (lf 9371900854828492554298) (lf 12148056213) (lf 12148056213)) (node (lf 119311307530389) (lf 972854492708667404) (lf 119311307530389) (lf 119311307530389)) (lf 7986667575)) (node (node (lf 88521223348365) (lf 8486322023603420708908) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551833759) (lf 8855464092651374805076) (lf 140200551833759) (lf 140200551833759)) (node (lf 51683154083866) (lf 7305766421785276301338) (lf 51683154083866) (lf 51683154083866)) (lf 3227927))) (node (node (node (lf 581639) (lf 1116978478555529244) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8486457135990288580660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829040083011) (lf 9372063008604333998182) (lf 58829040083011) (lf 58829040083011)) (node (lf 15504023779) (lf 8191264200311683235902) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8486457137089800208438) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 7969669056758351577100) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856897071)) (node (node (lf 14563942551) (lf 9371783744745506291740) (lf 14563942551) (lf 14563942551)) (node (lf 855784546461073558) (lf 9150620990736868098106) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 4353827965996922093590) (lf 5903651740395191353366) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 66528373178456)) (node (node (lf 10805829787) (lf 7896161321232462676012) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 9150566962934502342742) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 747685506456010784) (lf 69825498701915) (lf 69825498701915)) (lf 3211559))) (node (node (node (lf 42333143932933) (lf 981883683873701940) (lf 42333143932933) (lf 42333143932933)) (node (lf 1441958) (lf 8634058110177997701172) (lf 1441958) (lf 1441958)) (node (lf 129207314768067) (lf 855771894291628040) (lf 129207314768067) (lf 129207314768067)) (lf 57181383196708)) (node (node (lf 12013707411) (lf 1117018059967332363) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8634058111277509328950) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 7969714092754625363980) (lf 16174948497) (lf 16174948497)) (lf 62129789796400)) (node (node (lf 85231410240267290920763402) (lf 8486529180390187106332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820293658) (lf 9150593979034708475980) (lf 34088820293658) (lf 34088820293658)) (node (lf 9076770979996205891734) (lf 7305766419586253045782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204243140798)) (node (node (lf 10625756950164884652048) (lf 9150593961442522431532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 8855491115348650704982) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195735) (lf 87968313049120) (lf 123710025195735) (lf 123710025195735)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 8486322028001467220020) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 9372026973210245202010) (lf 125907840311429) (lf 125907840311429)) (node (lf 9371954918370892693662) (lf 936839989340799014) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 385035) (lf 1008906381149601846) (lf 385035) (lf 385035)) (node (lf 1053944579064430763) (lf 9150639001836842729524) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 936861435992506508) (lf 936859778536783880) (lf 936861435992506508) (lf 936861435992506508)) (lf 127008761233574)) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 9150639002936354357302) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7674701295563557027852) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 15944730714125) (lf 8412526040109193527340) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 9371909876321398472788) (lf 8523341883) (lf 8523341883)) (node (lf 15101272277) (lf 8191102050933888303130) (lf 15101272277) (lf 15101272277)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 8043699249423435006004) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 8855473108646722584676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976446263456) (lf 999892583147356202) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927837191354318982) (lf 1008922873824018516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234445) (lf 7896125297933001785398) (lf 11611234445) (lf 11611234445)) (node (lf 14027448519) (lf 7305577262904345001996) (lf 14027448519) (lf 14027448519)) (lf 60480320782378)) (node (node (lf 10671546515) (lf 7822239228152575868956) (lf 10671546515) (lf 10671546515)) (node (lf 4228309031) (lf 8855401027962940342330) (lf 4228309031) (lf 4228309031)) (node (lf 972894631594852500) (lf 7453160227091591118868) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712130743)) (node (node (lf 720662262378037388) (lf 9371765739143089799212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019321196232862) (lf 8855473099850629562452) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245066955) (lf 855768598575562778) (lf 122610245066955) (lf 122610245066955)) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 981879282806915083) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290339) (lf 9371900851529957670964) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 9372063014101892137072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772475619) (lf 972881980499361854) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027071633) (lf 1117012563415990362) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 9371900852629469298742) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 6493947545257412608012) (lf 123709085573325) (lf 123709085573325)) (lf 69826438324303)) (node (node (lf 14496743572) (lf 9371864809538799108124) (lf 14496743572) (lf 14496743572)) (node (lf 1107989974220062870) (lf 9150666026733141884986) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610110881943) (lf 8191048005539336503318) (lf 122610110881943) (lf 122610110881943)) (lf 16712122584)) (node (node (lf 10671579287) (lf 8855392013067104190508) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8855446079352376918102) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 792721502327144480) (lf 69825498701903) (lf 69825498701903)) (lf 3326247))) (node (node (node (lf 81000834017446539126980612) (lf 1026919680147488820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8412724202890844700724) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 891803990382395400) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 125909249589412)) (node (node (lf 14161207443) (lf 1117019160485757030) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 7969732107153134878732) (lf 5839167571) (lf 5839167571)) (lf 1974448)) (node (node (lf 87421711769747) (lf 9371972895929856196636) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325083) (lf 9150611993433217990732) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348821) (lf 855766399954960406) (lf 53332287348821) (lf 53332287348821)) (lf 3187075)) (node (node (lf 10805813393) (lf 8855464070661142249516) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 9372062999808240975958) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025162959) (lf 7969786163542802956324) (lf 123710025162959) (lf 123710025162959)) (lf 3326265))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 9150638997438796218412) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9371954915616207143002) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245099727) (lf 8191327236412815376420) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552966797) (lf 1080962874132037643) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 9371954894725486215220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 891817184522125320) (lf 42336231399437) (lf 42336231399437)) (lf 61029942616135)) (node (node (lf 46731190509587) (lf 1117024657037197319) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 747674510937079820) (lf 5839151123) (lf 5839151123)) (lf 974931)) (node (node (lf 120407194820755) (lf 8855491083462813499420) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532085) (lf 9371981929517390020684) (lf 1532085) (lf 1532085)) (node (lf 123709622509781) (lf 6272613645666841002010) (lf 123709622509781) (lf 123709622509781)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3227987) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7527109350565335220276) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 9371972933313251541088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332689952801) (lf 8191210146121038413866) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81605370723245044590002182) (lf 1116992771199516683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 7527109351664846848054) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 999917870841004040) (lf 5436465227) (lf 5436465227)) (lf 66527500755045)) (node (node (lf 14295408773) (lf 7822230220953321111580) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 882782500161093644) (lf 48933972369429) (lf 48933972369429)) (lf 8121147479)) (node (node (lf 17594132365324) (lf 9371756731943835041836) (lf 17594132365324) (lf 17594132365324)) (node (lf 96114251522628260181950494) (lf 8486511196778003169364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843417) (lf 7674611231267590848538) (lf 1843417) (lf 1843417)) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 8855355988668131672116) (lf 12148056197) (lf 12148056197)) (node (lf 118761216065732) (lf 9150666049822886068324) (lf 118761216065732) (lf 118761216065732)) (node (lf 1859683) (lf 7969903263730184568880) (lf 1859683) (lf 1859683))) (node (node (lf 5435957261) (lf 981902375571374166) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 8633995060882726027318) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 666609717644263436) (lf 1712209) (lf 1712209)) (lf 15772237994)) (node (node (lf 14429905047) (lf 8486322014807327686684) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841255) (lf 8855446063959214129210) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 7453232284685629177876) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943)) (node (node (lf 6375612447) (lf 9371783753541599313964) (lf 6375612447) (lf 6375612447)) (node (lf 4228259873) (lf 9371999948313946046548) (lf 4228259873) (lf 4228259873)) (node (lf 122060489244826) (lf 8191291202118238208026) (lf 122060489244826) (lf 122060489244826)) (lf 3244321))) (node (node (node (lf 106507) (lf 819754091852234759) (lf 106507) (lf 106507)) (node (lf 127005875364007) (lf 8634040095779488186420) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 855766396733407240) (lf 129206509478091) (lf 129206509478091)) (node (lf 8634112179769926238370) (lf 999917871914795096) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8634040096878999814198) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 7969687071156861091852) (lf 16174948557) (lf 16174948557)) (lf 110621361574202983892762670)) (node (node (lf 50029859676187) (lf 8412679153700431380508) (lf 50029859676187) (lf 50029859676187)) (node (lf 991285) (lf 9150539935839179931724) (lf 991285) (lf 991285)) (node (lf 135804653068487) (lf 7969732112650693017622) (lf 135804653068487) (lf 135804653068487)) (lf 69826908110942)) (node (node (lf 14966841503) (lf 8634040091381441675308) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8855464093750886432854) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451407) (lf 855771897513099296) (lf 69825364451407) (lf 69825364451407)) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 6863008549512073887796) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 9371972930014716657754) (lf 15369609413) (lf 15369609413)) (node (lf 140202699612319) (lf 855775196047982630) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 918828892453732493) (lf 1144013270459334708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167038635) (lf 9150611980239078457396) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336164282380) (lf 104460584468488) (lf 42336164282380) (lf 42336164282380)) (lf 4353927054535982596166)) (node (node (lf 10182836931262867980292) (lf 6641602571436743295004) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405347) (lf 9150611981338590085174) (lf 3691405347) (lf 3691405347)) (node (lf 14430150867) (lf 7969759128750899150860) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 981871590655615122) (lf 9372062967922403770396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482909) (lf 9372062994310682837068) (lf 1482909) (lf 1482909)) (node (lf 15101272279) (lf 7453223280784909303834) (lf 15101272279) (lf 15101272279)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 55528357404677) (lf 8412553066105004310580) (lf 55528357404677) (lf 55528357404677)) (node (lf 14430036163) (lf 9371981940512506298464) (lf 14430036163) (lf 14430036163)) (node (lf 53332622835744) (lf 7453376411968333201450) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1695889) (lf 963872580610506763) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 8412553067204515938358) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 5903624713299868942348) (lf 5302214727) (lf 5302214727)) (lf 1621361844068098150)) (node (node (lf 7822230220957683957892) (lf 8412526031313100505116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 8486457139288823463994) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547348) (lf 8191291194421656813580) (lf 48384216547348) (lf 48384216547348)) (lf 8523800631)) (node (node (lf 86322065875085) (lf 7896026213243641315372) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866543) (lf 9371954912317672259668) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909905947) (lf 7674638252865355120666) (lf 52232909905947) (lf 52232909905947)) (lf 3195157))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8043735278220454035508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14497218758) (lf 9150639029324633423974) (lf 14497218758) (lf 14497218758)) (node (lf 6913024067) (lf 7453376422963449479230) (lf 6913024067) (lf 6913024067))) (node (node (lf 3288604689) (lf 1035945568885194763) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 8043735279319965663286) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418129) (lf 6493929530858903093260) (lf 62127843418129) (lf 62127843418129)) (lf 69826572574827)) (node (node (lf 7896026205551422750854) (lf 9371765730346996776988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 8855464078357723643962) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 8191210134026410508308) (lf 52232641372183) (lf 52232641372183)) (lf 8121147497)) (node (node (lf 4228112407) (lf 8633995055385167888428) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8412697199984778100822) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 999883787054333978) (lf 1826911) (lf 1826911)) (lf 3227941))) (node (node (node (lf 1155085) (lf 837768490630152203) (lf 1155085) (lf 1155085)) (node (lf 11812520100) (lf 8265123228703135580212) (lf 11812520100) (lf 11812520100)) (node (lf 120410416439491) (lf 999881586956746760) (lf 120410416439491) (lf 120410416439491)) (lf 57181383442500)) (node (node (lf 5570256915) (lf 1035953265466703883) (lf 5570256915) (lf 5570256915)) (node (lf 3288702993) (lf 8265123229802647207990) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579089) (lf 6272613637970259607564) (lf 132505178579089) (lf 132505178579089)) (lf 62129856716849)) (node (node (lf 32437673615379) (lf 9150566931048665137180) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638576050203) (lf 9150566957436944203852) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 7969759134248457289750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310257855)) (node (node (lf 53328528777233) (lf 9150566939844758159404) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8855473100950141190230) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424664121374) (lf 909815093041643552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 8043600170231632674868) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 8855491117547673960538) (lf 15369543813) (lf 15369543813)) (node (lf 8265145767599913156766) (lf 8191264187117543702566) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385041) (lf 954863185621057590) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 9150620987438333214772) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 909835981346619400) (lf 112713566560397) (lf 112713566560397)) (lf 135805189808295)) (node (node (lf 12147925139) (lf 8412490002516081475612) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 9150620988537844842550) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 792710507210866700) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 1286173) (lf 7896017206044386557996) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 8486466160781729382484) (lf 4228341815) (lf 4228341815)) (node (lf 1777879) (lf 7010510430214329516058) (lf 1777879) (lf 1777879)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 9150422829054728552500) (lf 11611185315) (lf 11611185315)) (node (lf 15503909063) (lf 9372026976508780085344) (lf 15503909063) (lf 15503909063)) (node (lf 123710025113761) (lf 909820590599782442) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433759) (lf 1144016568389681163) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 9150422830154240180278) (lf 11879686315) (lf 11879686315)) (node (lf 7449731143) (lf 6493920523659648335884) (lf 7449731143) (lf 7449731143)) (lf 61030076604459)) (node (node (lf 10256777044238822162438) (lf 9371756723147742019612) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517749035156) (lf 8265105217603160948794) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112149942421) (lf 999876090070286348) (lf 117112149942421) (lf 117112149942421)) (lf 17114800375)) (node (node (lf 10805813397) (lf 8633895976193365557292) (lf 10805813397) (lf 10805813397)) (node (lf 860289795624386718) (lf 9150611997831264501844) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 51683154018330) (lf 7453340374375221149722) (lf 51683154018330) (lf 51683154018330)) (lf 3277079))) (node (node (node (lf 1237127) (lf 1116978477548142603) (lf 1237127) (lf 1237127)) (node (lf 10847144912192639614982) (lf 8634031088580233429044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 9150666053121420951658) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772459235) (lf 909831585313407038) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456909) (lf 1117010363385823243) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 8634031089679745056822) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 675616917301673996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 69826572574799)) (node (node (lf 14563942549) (lf 8486421093999130017820) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 9371981919621785370682) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 4353854988144777674774) (lf 7010456384819777716246) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 16712122584)) (node (node (lf 10805829783) (lf 8265096202707324796972) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 9371927891819419615318) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034719) (lf 7453250305681208459296) (lf 53332690034719) (lf 53332690034719)) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 1008905279020367879) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441956) (lf 8855419039062914973748) (lf 1441956) (lf 1441956)) (node (lf 981897982156300482) (lf 909815090625380360) (lf 981897982156300482) (lf 981897982156300482)) (lf 125909316706469)) (node (node (lf 14161191059) (lf 1144039658134208523) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8855419040162426601526) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 720652913172807692) (lf 132506252353681) (lf 132506252353681)) (lf 62129789599792)) (node (node (lf 85232590831888008332066826) (lf 8634103132980131954716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820228122) (lf 8486529206778466173004) (lf 34088820228122) (lf 34088820228122)) (node (lf 9076798002144061472918) (lf 7453340372176197894166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114579134)) (node (node (lf 10805829789) (lf 9371954890327439704108) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 9150639020528540401750) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 7453232293481722200100) (lf 123710025195727) (lf 123710025195727)) (lf 3227961)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 8633895980591412068404) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 9372063002007264231514) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371950412022486253726) (lf 8191327237512327004198) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 647179) (lf 1035927976698888199) (lf 647179) (lf 647179)) (node (lf 1053944578930204834) (lf 9371999930721760002100) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114362968260748) (lf 972888576092618760) (lf 114362968260748) (lf 114362968260748)) (lf 1108012517094375590)) (node (node (lf 10537312389) (lf 9150359765465805717532) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 9371999931821271629878) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7969849200743446724620) (lf 14698569875) (lf 14698569875)) (lf 135255098540210)) (node (node (lf 18143888187405) (lf 8486313016404165951532) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341879) (lf 8265123246295321624660) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 6494019610548032061466) (lf 16711885013) (lf 16711885013)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3260783) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 8265060178308352278580) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027382981) (lf 9150621013826612281444) (lf 14027382981) (lf 14027382981)) (node (lf 123709958062240) (lf 93465871188010) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1187857) (lf 1035944469373550603) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 8043699250522946633782) (lf 11879686309) (lf 11879686309)) (node (lf 14966989007) (lf 7453151215494289850380) (lf 14966989007) (lf 14966989007)) (lf 58830449360938)) (node (node (lf 12282159251) (lf 7896026204447548293148) (lf 12282159251) (lf 12282159251)) (node (lf 4228309015) (lf 9150548933142830039098) (lf 4228309015) (lf 4228309015)) (node (lf 117112082825364) (lf 6272586620770541846548) (lf 117112082825364) (lf 117112082825364)) (lf 17114783975)) (node (node (lf 1302559) (lf 7822257251347178405932) (lf 1302559) (lf 1302559)) (node (lf 1144019320927797406) (lf 9150621005030519259220) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245066907) (lf 855768598978215962) (lf 122610245066907) (lf 122610245066907)) (lf 3195163))) (node (node (node (lf 1188959098322862084) (lf 1035922479140667403) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 8043744285419708792884) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 666609712007053320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007363) (lf 8191327255104513048646) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027202705) (lf 1117012562409111563) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 8043744286519220420662) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 7231817308207136849932) (lf 132505178595533) (lf 132505178595533)) (lf 110621361578709332567834670)) (node (node (lf 14496825494) (lf 8486457122796149047324) (lf 14496825494) (lf 14496825494)) (node (lf 9076653868811560468630) (lf 9372026955618059157562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 6493974572352735019030) (lf 119311441649815) (lf 119311441649815)) (lf 2040024)) (node (node (lf 12819095707) (lf 9150539918246993887276) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9150593984532266614870) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 792721502729797664) (lf 69825498701855) (lf 69825498701855)) (lf 3162411))) (node (node (node (lf 112710479126669) (lf 1035926879402246196) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831894059) (lf 8486511179185817124916) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 909818389160312840) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 125909249589412)) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 8486511180285328752694) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 7010510422517748121612) (lf 6107603027) (lf 6107603027)) (lf 16174940336)) (node (node (lf 120407194837147) (lf 8634112140179386712092) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 9371972922318135263308) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 7969903249436533407766) (lf 66526426882133) (lf 66526426882133)) (lf 3195139)) (node (node (lf 15100813469) (lf 9150611975841031946284) (lf 15100813469) (lf 15100813469)) (node (lf 11953940561512599404548) (lf 8412724223781565628506) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202833862871) (lf 7453340379872779288612) (lf 140202833862871) (lf 140202833862871)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p38045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c3e6450d904e14323c5c8290a190c4e3f98312802b1e2c00a47878f0e00523c2c78500291e063c080148eff1dfc00a477b8ef60052775c0531dd53c2e07680511e15162e39d858a9d6b18d475a426980b209a20a7c057029d39be02c8e6e9f93044428087109f8f31940ce8c629f8b198c0154eff809e3bfc3f14fbf8b2a3de639d87569ebb01ac0e5836f1f7e05d23dfc06b0f921f14420884b0fca1efc7bc47b580d20dbc16b820f050e1f8c42387b51e6b072c02983451eb93a6631b8e9880cb032c032443d80a6019421e878d0d06212479a4fc380b610f27e0c1db0c3d3efe3e182869f7b186c30e8f538a2e172a3e1cf530f85200e41788029f7707247dcc3430fb53ede19e833f1ad52076402881c9f6b139c24d47bd90921ef27d9c02708413ec6079802a9f5f0c2c388499993320d9c4f74fad83ae02f27d5c02908413ea609f81029f4f05142ba4fa5886e15d23f0c7e1050d1e9e57b836518351e8602987a0814f1e9c0534f6380a63d8a7d1c5a70c893e8606f8f9f897a02f27cec0df1f3712fc05e4f99873e24e27cbc4f10c893e560278f129f2713c43814f9190121e327c7c5a70c753e3606c808e9f1703640444f8987aa3daa48cc919014d3bae1688eea9f0f202c40bc84b102d3e1616e80bc8f430cf412d4061809e029c3d088490f1a01840028eee86030c0405e4f83808a022a7c0c7650be53c7e0538f1f02693dfe02c82df01793df602180909ef70d143ed4f79850e003c0ba4f7789d202f203ec02f00f93dd606584af0f053cbe253804f1e5d3dce05387a11092207c26a405f809e001c02f47ab8f56029a7b8c765074d3dbe02280889edb013c09a4f6b8d6e11823c1c04f0f053da63d080a69ecf013c0324eef9dde095202ec04f00660172773cee700c93d96027805e9e4f013c01a805e9dfb189c26b47db809e3c9c41787db04a6003c0028efc9e4f013c3ca87b91e4d246648c8258900321044004f6381da0724035836f068a05d47ae8f210f813c0e00a80a71e061dfa3f3c82f0fcd3d860f183569027201440947a38f46029a3d7c031009e03240cc805f0f5e043a7afc04f018201e402f879d8f221e727aec0ed02650a061b782809eb7140c2e885b49eb317446134f579812115c5bb4f5580d60a027a9c8410fc91e7e3f3882f0f3d3cc606b82c11e613d4610d82e305413d3e79087e28f531ea40534f4d84c20d5a7a5c26506ad3d2627587009e8f1cb47a2c5d90ed53d0e18683a506e93c5e06a8f169e83126404647af8f5e212c3c74f3f83c60ef279ec32d04651f860538f030fc11f7e42487de9e77083c346825a8faf211c3eb47c78f8e1e4642387909e7301440538f1f02751fb63f087ed05e91e6e425879a8fd71fac17a4f318086022278ec06b00a6083c79882830faa3c6642587e092333c743eb480d80a63cc23e9c04501191e2648c8931045a25d23bec7d30fb61df43c4878d10223c623d2c7a5014d1e0e05387a10f4a1df43c1878d101a3c6678c80609e6f211c4064f358fa63cc2799c7db105e2042798c20f04a93cbe1ea84269e5b0f542a7842c9e570144794c02f01823c4a793c05d000604ca3f6c84b0fd93c960ec83bc9e4712ec05e4f1b9e36029a790c8470f693c7e3da8f1d908e1e9278dc7a71d4a04ca3f8c7890fe13c6600384269e2f06d477247b190921ec278ac05100660324789c05d1dcf029c773878c9e2321043e14f0f83be0ef2786c2e507793be677c87d29e1707240994f0990921f4a783c84b0f7d3b8e0558ee2901321244044f05814e1efc781c84b0f453c0617083bc9dff1e0c3c880648f6f1edc42087d89dfb04cc02e8efb8f623be6424878c9def1f1477ac84b0f5d3bce3c487da9de30b9c1ad4eef8fb6029c3c487a89ddb0b9414e4eeb841e094a774c0f903291fae05387eb1dcf21243d04ee580820222771c0ad07793b8639187689dbf131c24d43bb898a18ea1dcc3bb016e0ee23adc40d0a71162e2c5875a9dbb087410f871e9db7167c3ab4ed9820a057276bc14706b53b560b681a09da71c8c3b54ed189ea02f2767c36713393b36750802a9d971cbc3b54ec98a1e1634763c1230a753b1626386fa89df13bc3804ec38e6e1dca760c7390eb13afe01280270ccd3af617282989d770b8c14d450b89fe142c1fec3fd002a201c424877a9d7311b424d42bb842a0aec14c4eb5898a3ad275bc5690ac2040a2bbc3e30aed3ad62ad8e969d6713041f1847e9d5f3abc758ceb10d4a1aac5c24eb197161a9c5c14eaf96fa2dec3548b769d5b0bd4755c7d310921faa754c4c503ca15a430b4ea7901e3a9642087b69d4702d40154ea1842e086438f4e9f898611fa74ec0f70a413a6e38987190ae53a6625f8e9783b6185a3aec7390eb93a564f48389167d3a4e05480b104093a462d2875e9d1f02dc1024e8d81b60c122bbc4c108ed15c62bb87150ae13a2e12486809d0b10fc2b8461987ba3a1230ac61901721852744c1db0c6e3a1e25f861a9d0b124c126c4bb08ed08fe126823f00553a0e22b85b29d03086c14c4e7f88ae1af273ec71d0e2a09941ad4e7b88ae16e273cc4e109e602f273bc101031d2eae38c87150d312e665cc8bab0afe2f725ccc5810b062e6273ac5130a2a00aa739c2f10df139c6186839706e539be10d82e304d139b62e88e6b8a0616ca734c2f10559) (ReplayFast.packedGroup 6 0x83c0358053036e1f241428c8918ee0dbc7b187bf050e31ac0fa87e51e32188478887a302f216b42e98ca11d52325c25b8ca48f9306dc0ba820f19123cec7b180e70f7b31ac0a88c64836f06dc64483c518ed1e7e19e8eea836f06dc0ba82d1041e01ac0298c8906de072c14387e31e323c843d18f35094a31ac371c0571f5909ee8018d76836f065c0ba8275036e318c161827a850b072c0e08de284f7065c0448c770082066463241b7816e0b44107806b00a608140db863719123294650836f039612e43f041b780d632746448ca506de072c25687e082eb382480f82751b32382463f8df71a060a140ba8dd3038240b4060802f009e01a40db80df1c263d943c6878f0f2620dc3cd87c900f613240fa41b79c1209d46cc8c7f1bee340c142902d02ea374c170802f206105d613a8d991c1231fc6fb8d03050a40b4060802f0dc606dc0508f650f1a1e3c3de879b00f209ec0ba80ed02a235aa0dbc2751c1237dc68182850dc6366463f81b720691b8e6cc8c7f205a03040178d4701ce40dc6cc8c7f1a8e039c0ec80db205a0b84060802f0f3e40e43c6878f0f2a1e5c40a879b1dea20a4412807900f6044415183050dd238647958e131c36384405181cd0dc6385c3b08637097e3ef2708c7bd1a8e039c63f804f00d220dc0bb84b9096e16b470b8e110c6e3ad4754815c9e5703040278f2b091235ac7e580a309ae055470a85830d621abc81dc6490ce53f2e0348fcb106d40e6060802f1ec940de0508f650f1a1e3c3de879b02ea09ec03c503581b60764102902d05c203040178f650f1e1e5c3cd882500f20a8c18286e9206a13c4709503583b2081431080c11e5635ac26b8057094a02f2816c0c1005e013c0348197033606746e98d4701b60764102815702a238546b581c901da3d943c687910f6204d42a58e170c6e386c70984ad1c170b543d2428598fe37dc68180c1005e38246cc8e0b050a409c3c68f64850b36647048c7f1bee340c060802f04ea0a147b244d98b5a05ea142c19b1ba6036c0cb8e0b03960dbc16980c1009e01a43c687970fbe20dc4128285054601dc81683050dd213647098e1b0972385c0ed902889b312ac26c8e170c42076c102502d81b602dc70d84ad0972384c70b90298c6e08126fbc27501ae31fc6cc8e092052374c064902d205e382c1709031006600c46fb8d4703763cc2818c0c90382013c0348f650f1a1e4c3c887b10f7a1f240fa90311ad603b44208f0b02ea05dc2e8833906d6385c819c1e7076d40c602b81e3017a129480f87a4a05f409c3c68f650006001479d502786de0b4c3de87df204e003c143502d81ae065c0cc8d47008240ae1618088a0530b14139502786de072c0ba50258fc61e44031502385c2079c7ce50218b12143c3ad501f85aa386a80ec2c31e2d406e41887dca0331e347b3501781e2053a80ac03100c5404e77c8062a02307d403d87c58f361f12807c03b065a043a806c013084d402e1a883490e3d40261628df8a00f0b3434486ed0dc13cce32b86c89c5b01a4029802d0082010c0228f651a9237e4716878f01ce08241968ef50f9a1dfc08983f504691f1e799842a8c5318a47b387c703e9401673184b91cc1400e1a18f0a8f3f0aa43cf500186160dca7ffc62903e93ab616686890dda3ab412a4ffd8a9e04ea7fdc52b02213fe619c83b69fef0f6c7e14fdf82a23f7a7fac20f1fe93f260b28fc89feb3c243ef8fd184a63f441434ff3837602227f8c5430d063f0a3e1c1750f860a1a7f7cea1049d3fb677987951ecd3fae1b0810e9fd33d7c3f14fe79fc20ee27f2c6e319493f8e25e8fc29fc31d043b84fdf9faa334a7eecc7702a23f546354fdb881e19e27ecc4e70e051fb616587ed0505358e7ea8d629faf06e40444fd586863f4e77587b71e153f4619c8fcf86d60eda7e6c5d30b653dd610580331ee91e7e01c820b00f21e7c1414f2b83923cac7e5c4ad1c353e8677d8f649f130f841ef871e9f033d9477d8f0a858b06e402180d5058a02227bac2831dde1f8a7b6c7410bfe1dc27b5c20b065a0a0c3e7c2330f9e1f8a1aec19d06b93da62d787109ebf1f5c775435d81ce3cea1aac3550e2e0d72777c7911ec9019602780649233014c777450b80a62462284c5090a153d760368f748efb01543be4f1583863c52795c0671e553cee1698f5c850301ac1404efd89563bf2796c06d1ed53c760368f88909712e47c0484980aa3cea423c4b11e591ebe07387ae908b019c7af484380b63e82420c1c31ed901f6033807c90770b4478e4063809e018a0bac06902e9094e0298252850701ac141417780d205da0bdc06902f510a602a8428884f0154213407980ce01e222fc06d08bd10b602a842c88570154215417980d205e212bc05304ad096e029825a84ab014c12a425980a6096209dc051027504d60288134826f014409b413980a204e2099c05102651176036845c80f7019c03d4839899a122a143c06b050d11860368460850b01ac142450d908e14323c0c8470f011fde42387f68f9f211c3e7483790923da23bdc8490ef52056424883a900b212440a478b900a1e2a418c805108920be4028838905b20144184825900a2092415c82f108520a641788368ff720bc3fd47d1905e1f42189c8410625209e420882c8ff3210441547f390821fe23e4c8410f911dfe425877e8f9b)) (q (ReplayFast.packedGroup 6 0xec06480c10126362c67180ef203a3502077c03102f20b840ec80ee82f336dc018833d20263baa049c07b00760304064809702ea09d40498cf31fbe32fc21e8d1b03b20b8401880ef9fea1e34031409380f600ec06680c9017e05d413a8093008205e4170901d1bda358c0f1816f108637bc0778dea82f3024c03d803b019205d4107809702f20f346f14179841e3c5c15182830fc63c843eb8eeb02a23edc13d409380f600ec0ba827502f20b8406680c9041e024c04b80bf00a60d746a18ded01ce00c46b181e3108637bc6f5868d101a20ec3ea82a30efe0f3c6f480451e810d76170809703b23fd43c69015058a35140dbc03300c505e603d803b019205d4107809702f2378c6a1836f00620dc20bcc07b0076033404b80bf02ea09d40db817907ae00c421e835d008637fc7b582a303720f621aec097017e06e4798808906ba37fa1ecc1d7011e139410243d7841e0f346a5417982f200c41eb8fd51aed0f5e107836f06e3409414341799a9605e469e41b7841e0f34728403b98e201ec0ba827507b200ec0db8c6301863f720dbc03b00820b8405f8fd518d6078c0b7815118ee034464e8843194a325c077c68d10760a8c280403b85c2083c04a8097007631947e38c6301ce030c3e18c7706d607641db83bd06721d847af80ee80770b841078099012a025c05f8c6501ce00ec0db8c770f8603441b88c9d1faa31ac02b81e32046210c6528ca1192e1a3440687d50fba3c1c409883102ee1b9c2f185af0ec610b41eb871081df026404b80bf0fc620f414182a3060a1ba47f2403b85c207641628c7b1fea3f543d68c6b007603ba280c08d09be0c121ecc17500f6025c1ec443d841e0f32212cf4f050d0f661078c89079b0dbc19e8fe9050d0d761518f6a836f31940cc8c7682f30d147e9407b82ea09d4175807b036e05e41e6835d1a1a00bc7b2878f0f3601e4139822705590d761ec8d4905c2369406b8425036a375c7b381c100d2014c3c687910f62400c6b6816f094a0d721e6c3d91a9236940cb84251a1a00bc0cd8f651bae1e343d88151079910966d280d71c5a40aa1eccda505d600c47b2878f0f363bd41ec80ef087a1094686443d9b4a00c47b2878f1dea0f640778df90f1a1ec48018d6d0f220b84034805301ae0b140b78dd7094a07041aec35d0f490f660188f650f1e1f340cb819d1a1a035c7168f31011237e415182091e7905e60db807b1b4a05d413a8e351c460b5c19e83d91f7635b4175843d1a9205e4686802f1eca1e3c3cd8425033605446eb417985ae0cf41ec8df905823c5c0bc443d85ae0cf40188f650f1a3c2412c86891c6d1096156807887b3082402e8ef904a50f368018d6c86bb0b6471b41b780f6320a0bcc3c51bad03be073900e80f705d413a80ef00f605e41ae8ce3005e0b841688f650f1a3c247758343036e35621aec17906ba0f343c6805d1eca363c0188f31037635021e6c1bf05c20b447fa435d81ae0b8480c82d100d6014c78488371dd612941a1816f1ab10a162628fc282f30b441708f670f1a05e40dbc1e31fe905e61688f670f1a3c244068fd51b021a246c1416f80ae078c05e407b81de01ec0ba816f1b6e338c0178f650f1a3c243cf416f9b6e05e46db82d1041e0cf477587d51de63c643ca82831eca0a8c0188f171a81044e3a085ff0ee901ee077817504ea01ec06b80db01be0a141ae8d1b1bc639440cd8fd5084a18a46bb8d4b02a6394a088c797104a135a03dc0ef02ea0b44107806b00a609d40db83cd03960a140898d1b005e3d943c6878f1e121f7c3cd8ef5101a0a1c0b2816f02a201ec3bd8d4b0c9e044428083f107b21a2c72b411383960a14168820f00d6014c0898f171a96039c0188f650f1a1e3c78487df0ef63bd4775880d050e193c39983711f910f360ba80ef05a2083c1e68eff050e0dbc68d802f1eca1e34784843d10190f3613a817501de06dc168835d02260f346f184251a9601047f9443d9cb21a2472b442581ce00c40cc8f650f1a1e3c7848ef51fd63baa1e6c05705a2083c03580531e2e352c07380311eca1e3478488370ef6203425283cd084a393c21e8e590ad212e472a435d85a2083c1b78eff050d06de168820f06ba35dc1b7902f050e065c3f1879100ba3d946b2802f036d0d761688fba836f3cc4669411385460b047ba8dfe81df05d413a80ef18e20b8408980ab01b6037c63b8c9d038206dc2568ca482270d7463b81c102250d766518113039a328405182e11faa31ac0f1835d0dd20c14151883b0d1232921aec2d11fea207c3cc820506ba1d8465286890dbe406c40647998c4218dc26b8c9c82270b847ea8c6b03c6015c3cc403b83c60b84168819702a205546328fc7193e039c7988c7b00760cb47fa8f6b0f5a0a8c08980890a56011464947bd8cae19e23ccc0bd094a06da1aec38b077906de168820f00d6014c3d287a90fae1f9c7e840ef82ea0b44107806b00a609d407780d701b6037c6388c8918ee318c1428c9d06de066c3df87c3050e409c0fa80031e321e643d184c900f503be0778c7082f30f146c540ef82ea0b44107806b00a606dc1ae82850f7a322463b836f1e761efc14380ef03ea1f9478c8f110f463f340bc47bd833631da1aec20f0f9232241ae8f630f791f2603782d1041e32247e3836f050e1f8c7908f3502a231aa0dbc17505a2) (q (ReplayFast.packedGroup 6 0x415e38585290ce5415623684a0a0a7195433c50518cae0a24362504f80ee1242826c7490add412e2ea85b2a0931b3432686b8a08f13b403f849ea08b101420b802a9f6700647d950438b3a386a820c045012140fe113867082f305e47b2503d8b9e18ba81cc7330c9a1c4281bc73f0ee540d61ca8772a0630c341d28fe4a05f1924388502d899a18aa2d2c5a50ead16462c88f78a057139432250298b9e3b4a813c5a10a7540962cb901f886e113280ec16d06e940563a28fa4a027161c6f64e0189661b9441587a89a47348c1548e00a013192c338500388ae1ae27fdc64b04fa115c35f47ed895e1fb27fac27d0d7535366a6819d1a3d36f63a98dbc9fe717fc31f479d8baa16d203ec02f1eca1e7403e4feb89fe14ba7f4c6db1f753f9613e83729fbf0884111871e9fbb01ac16587a89fab233c1c8808a9fa7187405584f89f0f12bc1ea842d1f0e11827e8c0df09f13f3625983d50d1a10b27e5c0ed1df13f2645c847e98c303140678c609f8f082411943e58aca0f947e14fc58c4617c27ddc72b0ed13ede06d81d901793eb606d81db01790ad616e82b51f37085414c4f75885e00aa7afc0571ebd3dae3258672890b12142418cba9ec719243268b0a9ebf016c2b84f4f81ba0354660479b89521e6c2154f418d6e0f323f4c8310fd13cf617083b69e7700f47fd4f3585ca02f2795c6c51d653c7e07280ed19593bfe07f81949df3014478f4eb5809600aa754c20b05523d5273bc65f0e8e1c7a72cc4b70d0e109a72bc1dd01f2053a72ac1df0702394617283b69c9f0e0475e4e378b4e18fa71ac4fd1c2f15f42974ca58da21da2644c6490ce123fe1cf8eca91cb1cf43ac48b98a2e171a428c0f3031916a6367876884033294428806900da019c0d181e9040232244728645098e139424688b884033294428820119262392100c2010b5223fa6c7c6571ac52406206854091f7144429c48ef81b213e246dc7150ead233e06c808c917f1c4c33d48a18e3619fa100cd8f119e22fc100857b1c2e14ea100c20111de228448087230eaa1aac47d88db11ca37be27886fa91b7228448088cf117e363c2d08def03d2386c46d8e318baa18b270dc5110a75233e71888b9119e080447788a112021c8c3aa86ab11f623e627386fa919f38c445c8e1b11f201a403685830afe239446785af18ee236a2d7c46d0b5d38c610088ef00da019c717c3f7091d38b62ec8f471c470f143164e1b840232744774e198b3614ea70bc8a1120201a403684fb0a22143c46d88cf0b77178c2dd4e138a2214fa708c249066d38260a387490af137e618a8dd290bf1d241ac4201840215ec2cb85a1119e22fc27e885f1ab30fbc29648818a1e14f2100c2011ab2363c0b0815d03ae0d9c102888101b6092413b42018b4e08046fc88509bff104c2a04df983fe37ba100c2011bdd37de2e787669bdf363c0b04ded8a1e14ea6f5c315066d217e340822700ce01ac12282b110bd35661c78d589bd311b42e5463d83fe18f26f1c59b0a71375e20c867e9ba71d240a383589b1f04140348067034a2144652cd8f1949366632b86c29b1f22844808d8b80d201ac1bbc39d06ed360e23685c49b03139c6bdc59708a135de32c86789adb1d240a38d6b8b2e15ca6b2c749028e16342b94d63882619e22dbc5d50b6d357632d8659005535661b388809a9714442e24d4180da01ac35e430189d61bea17cc2f90601328e10180bc840307a40348067034507e610081f9017922c617882ae9143350446d88b11172322447285f911421dd41ca8ca29a93042c0d24ca380d201b4033848d1946131c428864103d2068a6a3c4c71f1d22c664488e50bf2351c2e288b10b8d351e64488e51a8b17e463fc7150ee122c664488e50bf211b447c806d00d61afc386877718fe0df44584d438b3618ea6a0cc8911ca01a40368c770b6e16e445f85cf09f6140c46787410b0e15bc31d8d3d887e14e2679c28f0d8932266798c891161340e32b867a99e701a4035837919260c2c428838f1101334e1858378994b0e2c4584ca380d201ac1c5837711613286762848c993f085414d4c9d80da01ac63d4c97899a1232649c06900ce320a450c73711fe1d0c1b288a0991301a4033838b10a2320e0f881a298ff01a4035837889ef12fc27b80bc98f7192c35f4c7789fe16e2638c7410ef131ae02988111e6e3bcc3d2800b04a931961b783a698c711ec23f83dd0945207e63181c9103d318e6318d5703a236ea631c1cf0396074c6ae484781ba40a240fc1cd039635ea3f6c3d50f3d1f8626281d50ac21dfc2df82010c2d1f260ed80dd1f351f1e028854f108e3a9c09d47c5806a1f0e0658f648f7f197436147ad806a1e7e213879b9f223d923ccc1dd01f206323bfc5bf1ced1d8e37586870dc11b7e19f813283eb169c321407980f21f140fa4629839e0d1409945af8a2e17d42e24501829e15740b0443d81e607540d4818c87b31d4c35743d7831a064408085c4879b0a9410587ec86e31f1c775435d8cca3f12141cfc3089509ee170830482eb1d0c3b840ef8bfe18ea03dc3e707ca1c7a01dc27502ea01ec04b803b1906032406680c11bae38c4686901d20123524018820901de0b840ec88431c5e38d4345806302f33be412a40ef841235240188e23067a404c1294093868a3cd43db8252807701ec04b817504ea) (ReplayFast.packedGroup 6 0x18b28fec3e3098211e28fdca8f18f62a728fcc36115b547de1b0894ca3eb0d8457c51f38e461cac61f51f18c961ae28f7c7410e3d1a8e3a286a2a3db39d429c853b07ba046c01551eb8b4214e28f4c6470cf1479e39685e30ed5479623f84bb09453ec629c853b07ba3ec28f1c02708fd47862ec8bcea3bf0d9457e51dd86c62c328edc43d0c7d47662d0875aa3af009401382a1017611fa8d8c0b7017246c28eac2e51e1d474e1b28b0ca3a30d9458551cf8e321a628e6c5190055472e299852d065a415a8e4c1472215471e397839f0ed147161b28a12a3870d9450b51c183ee02f28dfc2650d3946de1d691b6a37b0be438051bb8e8a15ba8dcc73b0add46de3a18778a36b02e40ba5117a22e1afa8d9c3eb07ba19e28d8c2a1005211fa8d7c51b005546b63549064a3571d1434c51a98e321c4c2b751a7881e414a8d2c40f0d01468e122867a831f077407c818ea3430e7c50f519f8e1e14ba8cec3611641466e1b28a1ca3330d9450c4a2186ca28828cbc4e50c754656841847ea327192486d51918216463e0f881a6a31b1924352866ea317091434051898c9a1afa8c3c72b230b1b443b3517da2fa2f0a8c1c26904e546061d58358a2ff1ce434c517d8da22eea8bdc6cf0db62ef28bcc5d50bb22e428bbc6cf0db62a52825c4ff209545d6015832322e7146c38f51718e6e1dc28b7c5e317b545b60f8862ca2d70d845754f7381a63dca8b4c43722054416882815ea2cf1ce434d5127a24e0d9c8b2c3611149458e3668bc0a2c30e741b94b3d873a2cf28afc39d16a1457682c87550e4e29b28adc39d1e8d45662638700a2af042c71a51558e5a1daa8a9c36706c22c3a8a8c3651289453e1b38c5aa29b0d9450d514b86ce2d828a4c367188d451e1b38c4aa28b0d9c48651439316042c5e451418da23eea89fc4e9094544f6207867ea27707c43185139926a44de1b28920a26b110c34e513381e604ba898c363129544be1b28a1ea25b28841b28aa0a25707c40d051298b0615f45355127911644961b28868a2470d94512512183aa081203cc0c300f114060f28500833f030c0cf50c78e56431a7e9c5171ad93f1625f8fd298cb12ac7e2479b819a1e6a3e3c1d10f8d1d8e1698c6485af12dc3b1409385ae024a2aac7270aa9421e0e690869f8f00cc7e34fb785c23eda36fc1cf0dbd16ee28185ba85030b4c1404efd81a23bf2796c4b31e593c762578f1c9097074c425484985aa212222ec4a708b943560f090d49a7b1d0469e4c618196318288fc6a519113f5606c8fd4908f076c423511d8d1a08022dfc1e10b7d434e17290d28eff07843bf4e8185c63a0288dc47b08f214441ee853ea2331a343be51178e1616e288ac18321d9444e18d8356a2231cb43b3510f8b1214e2886c59b11f5442e2cb85709faf03547eb479f8f3e095a884c575220f1c741ad5105a02e05823bec79f0ef941ee107907aa2071d0428b86090add440630488b8a1ff011c09750fd8d561aa45a650fb8d561aa461d50f987ee3daa87bca07171231141fb904e8aab15fc27e85549a9b35346dc50f58e621c9c3968c54a1e7037c06d8642a1e33224338864b17010b0606b82c1060943be32a8698922f2efc1fb8b84908b00bc42245bf820216fa48ac913122e0fdc48a50ed8a22171a875c1e110a143a638f8f8921cf1984015445d87a2120c22e4ebb84363aea872c2d7067a142a871c1010b8606520bac3bd02ea0eda870c66308d61b0a86fc05706a60d2c76e871f07d600aa86ec21304d122ee86e88bd0b0222ea86ec5830afe232a86dc3090e21424e3469092a1b313fc296419f806e067a84cc2092131435e31985ad0c2d43562e0818ea1a70dec15d50d186723952808c1d10a9e04d21afc74906bd067e0cf9010a19f1c6429f50cd8bda20b43dd50cb8412094a864c27d1ce1431e368868ea18b1b441cf8fbaa187083c48c4021802e008419a824e901b0b4440650c184f239c2852c743214942fe32a867aa17b1c643898574a177205c3ea50b98c9219ba350c2d71ef51a7635087130d3942de3918766a16b11b436150a78e7e429a859c39d1da53f2e0e48fcaa153428c854479f802600143cf50b189fa14b23d6c3cf0f5942b605a80b100b6015c30e90ad0c35326602d80570a1e15d2637c05b00ae329c637854d193138361cf8e0ca15f16ac3af50ad8a2e15d2855c25b0f6e04ea854c0b30162016402b83550e7a0d6c18d83bca14f016c02c86a0a14b016402b83ad06360d7a851c7370eb1428602c8057062a0d6a84fc05b00b2427632a869ea1373bec09c5099859a24623bec77d04a9425e38c871d0449425615083890535424e16c82549ddf3bbc4105091803a008c0148e750a79423e32e8698a11b125c845c3dd08ed42263a187728b7f16fc0ca50878b6205ea7b8c1d305b63dc2842c1c901da04ea841c51921030fac38f507f81520f74024802aa0fb17042bb507b85a2096a83cc0fd0aca053a41dc1cf02750bce03686b7041e246412a883b0fba0bcc83bc8310dc106c60d88850a0eb080c32050738b1e18ec7af8e789a7b17fc2c3863b0a1e34f42b750718bf21dc2837c27906e541b61b38a68a0d7015c05e506980ee069a833c73f0ee141963928754a0c7143c830c7490e3d3f8e2268fe308a1417e2cf875aa0bb192c337505b83b23cd282cc7230ea9)))) (q (q (ReplayFast.packedGroup 6 0x178c2ea8bde86fb0df447c847d07ba0fa48f58188a42b0e2490a52218bc62f6290ad2210c8249cc90a526b865e49b433952698cb608ec33d51fba3b206221bec18906fa476628891d896cb0cb4159437da47e0df23f4c65b047a19ea1bec1890a2247641be8189222a0e2428885c70fd22d948fd891f045a499c7b551fb831214442e3802307121fa422991fb13ea2dd403b848f24cf0fbc8f551fb8a22171c0b192689d530d844dd437d831244541c485110b8e1fa44ff8ea9223644544bd85110b8e058c61281f12256041429d92670af618b42ec837d18953aa64bd816300462df44bf8c2496cb058c22989a516ca3aa488dc4eb1a853aa649a8a8f150a47ec0f881a103460414154853f07de3daa5b2c93502c6008c5248a8512ff01dc64147e986ce062428887e923b2062488a845316ca25fc4984b65a4a20d9449b91b7124125fe8fe869d04ca25fa3f4c389031214442e3836b23b2058c3748453004649c40f88c83225649ac08291f118f614ec29f911b05aa15ec1f784a524562d947b586e50fd23aa2011d27308f200a4011801d0b3a3ec2939c4bb1a8549c64cd8a3f24df01dc24781a524db0fbc082853ea4d7290403b899ca4d344ac0829026a4cf16345f45265820a386a931c0470a7d498618d8384a39f473c2b7525f98662fdc7368c18a4bb13fc92dc4fd17a949660f483ca8cd719ac388525787ee14b2910c4bb2441485623f921518c5493e17f8f92a49707a432152498db61cac3b3524784ca491a920c32b0e2148ee19590570e214886275847aa43f160c57e5215803a3f5a0c4c18911f246ea8fcc7170e361a628ddd23d08f546e68d9923d08fd467e387832ea2ff17643b3514d8e2a1dd2840c367129938be18487330e210df63bb87710e2a0df42e34ca18b0648aa5d9c58314fd2dfe263863096d30fbc2284b658c6218b4263876516c7488437f49fb8e8e0d6a4edc2270cf5273e18180bc92ff0e2c89b4977a33e0cba4b2c51712bb1d240a3857292b313ac320418991f206224abc4eb0c75246e18182fb017924563a284370add1f3e28b856e8313062491f87cf122a46dc1b387710e6e47e248ac189247e1f3c8db8a1306ca45c452d47cf83121f3c48a8453236e0e2c1b3891b249e0d8449d491ba2e225ea48ac38b08a62494927892e8f9f0e240c487cf236e114c1b38915249e1dc439b9216922b042c48a891b00ee069c0f88361161e2bf439b85a492370d844d9491586c22b0a3e7c453247646dc1b584530f9e24549279171151d24568b88a488f9f48543e7914c83130e2c0c4891512ca249c229896124a2257c8fe836724ae258a48ad23f0712062448a89db16ca01dc52b845312ae2eca48ad23f03120e2422991fd122a25744ac845324a225dc4bf822d139e01dc48d49cfa3fa2d8c92b8b6692ff47f45db9257176125de8fe89df24ae27624aec995194228e248ac367122925665b489e1177201dc4abc22d1237123492682b2922b265451c8077091e1234489c3ef121f131c2254189871647f41c48189121e244c4ac891b122a48fc4bb4915845a0fdc48a89890ce61c2c324852d12fe15ec3ae49158cea1a9c339897f0e1646ec2964913a47e0e241c58189121e0d9c48991fd08a6255c4e7897d12f6494491e8975122a11e24abd1fd08a6256c4ae923d24a211e44ab891587d645fa489c4531226245490f490fa3fa114c49b890f126627ec8d9847909762dfc928893093f724cc2298925125e273e1fb8c7b091e0aa487c4189a47e0e240c4924106ce042c8fe8453139e27ec03b8e2f188a123c24683ef098e3efc2238be50af62de627e852e93f72de45c4924906361cf491e847913cf0fa484049cf939e27ec50383f70a6614c42bd84fb09fa46e44f3524188a648fc91d4189a47e06225bfd0bf0d3a280613586fe831306241c48a0096ef058c2e34a0186ce28040858b7700ee35240b1924096ef47f42298b7f24a22ddc116832f0e1e0c2437d852f097615ec23c875f07d62e1456487470d312dde5be8ec116ed2dfe5c78b7f11ca492a500c45324b2493c50089ff24a23b044fc5259a3fa114c4e989d124a2273492bd17f0df60fac90552558afe160c5ec4189831248fe8d9923ea4a70d944c852518c9a1b6c35c524f87ee487e762848a8f9f1f3c63d41898712114c927836b24a206243e7c3f723e20b5424790f900ee01d410587cf1d51062622991fd1496487c37d869d0dfa12ec06f84791efe0fa40c485c6a4a3114c520899d194301dc650524f98f629044ce8077055e1234926c2eb22b149264e79249158d492e4e98acb249308b4184832ea48f1d1c8895245871624ca921c7150b8d49062e383e9247f11e491ec4bb0df548ee4d08a8b148a48e61fb923780ee123a91ac9a1148a01dc0d15233a38a47e452d51c586ce4712918c4c7091948a6914832ea27344e4917c36723ed48b61b08b04a4571a9c83252298e1e14c2913ca8b153e41641b286a7143e0bfc549922584ca09d2911c39524430bac1e5521f9482290c36d91f0a43b0fac333521b898e18ea90cc367225d485e1b08ac8a42b0d945085213a36611e2908d0450cf1483e28f920d8316171a8ddc57b0afe46ec4b5520b897611e28ddc517237548261138674a40f0bfc381520589fa14c2901c4f10c754806085852ea343468454f51ff8bb2) (q (ReplayFast.packedGroup 6 0xaa46fe4cfd99fa0a941558d0e99fb33f41538dfa93530e7c1ce89a8a7730e741ba53b7a6f641829dacf530b924ece25f861ca6bf06049af53b185ba0a72830c51720c14ebe16e86c4a75b0ad436253ab85ba0a629d4c215053d4e9e13e82aca74b0f7401553a381ca04d29d0d38913494e7e1f48476973f1dac7658b9ea66302ac998534da1ea4d32948d2910b954e1e9c38a0ca73b153c7e5539b96c20e5c59253278a3e060499392b50b954c9e2e285c708f20604751525ba64e496c5d153998e8e4e5e9bd871ea72b0f6c9c1539386163f929c8c39d16654e3e1ad938d81fa1c7a9c5c39d1fd14e2651b827d15394e1e62d827d16c14e163a49172a7070c5c18c802aa6f70c749bd538180b202cc9b0537f83ca057a9bec13f02b54dee18f802a85e70b6417953798ece1db4395839d16a93cfe1ad8f3f06ad45e62ec8bd4972745e45c953778302172a9bac39d0ed53cfe1728f3ea6e72d6c36d8b5482fb05f408a81f703794dc63a4851b063e1c7a9b7c361156d4db60a38354a6d71c741ab5369873a0e7c5554e438b062aa25cfc72b162d2e4e5c985e3173d376e6ed83c3079237926edce43078a376a9b3c39f073a2ada07ac0f501ee1c7a9b2c0fb0e3d4cce3919332a3830c7c1ab41fd83fa47029b1c39d22814d8602b80b1077a0d529afc51f0b8d4d763928bf298c713142274463893e318c2318e9ea6b710bc2275359904a13529abc7230e522c8a9aac6a70d562a529a9c5e31d054d4612e9096a69f1c5429c534d8e562fc29a5ca05045a2a5a0fcc63b0c8a180c0fc5349845a29229a3c4f1089d4d161b38992a68710dc2c7844c939f0d944d544f7a0ce40dc4e783af09ed273e83390370c061bfc1d789cea6830d9c551533f86ce296299ec36515a94cee2d38f96a67328241168aa0a66f459444553358b4e1142999c72d0e5e2baa998c0af0c3d169639e85a4a65f0c4c3c2532d875e1dca995c1ff265313947d1532789fe140c5cd52e58d4a1b3497244dd89da137405e532586ce2a42991d255264316045ca531f8246409a98ec7450e3e439e32f90e69f6b10347da531b8cc2097c34f4be18afe2f8298cd27100554c5e12e8272a62b3b2452b51c38d9e470a4eac5810b062752989c5891bd94c4611c824700554c3e3a382650cbe10c434f512386ce448a986c36714b94c2e552836116494c263a48ed6a60f0e3c982c36714f94c0e1b2930186ce286a97fc36714a54bf69168a84a4a70d9c92951c38d564b921a0c36723850cee1e5833b06821c4297dd0670dfa408c37d5217a42e292297cd1f514f118463088770a5cb402437a82a525c91fae06986ef059e1faa97bc22d13d14bd618192f389ea1bfa978c0a7104e17b2977c4370d394bb618492d6a5d7173c3b5527f8a0649fa974c437237d4b9e266863097a717542ec8bd2a5cb192c35d52e3881a497a970c611086615c296fc4c30c2d3dde26d8f76a5bb115c24552db8c46122a96cc3f721614b5e39a8710a5ab01ec7e152d387de19e2968c7350aa54b3e057861ca59b14648f74edf88a63b7a965c2490cf94b2628c871ea58f114c63b52c58d9e43a2961c5d9230d4b0626686f6a57f1b3c8e352bd86c22bea95dc2f10de9276e4ed8e68a573103c24d52b78b0618b295ac4c308f14ace26385cf0c554ac632a92a89c47388c76952af89c61bea403c437089d0ffe3bd880707fd4ab611392ab8caa19f2954c43723554a9e2e78774a5431d1c95052a58e2e1dca951ce7315b14a8621b869ea53f13fc2da435f828e0d7a73dc4ff1cf54a76383852ca53713fc3ce529984961a0294bc7290e4a2b5294ac65b047619fa742c1511d094a4e3928bc088cb12fc232849aa523130c30e528f80ae057a946c05702b94a2e39187290e4a2c6223dc47b2513130c8b852878c9a1b3435d5285a50a29ec2e88a6ca50b17642ea8a5ea507395c0ac528186420c8c015527f8ba23a0a8f2d1e5094149f616e829aa4f7092c33e52798e4e1ca457052778176185a937c71d0e2a0eb41ac526587ba11e2887c50f221d497e09185a10a8146163919184a47f1d1c91ec2650caa1a6a7a5c7471e9548d62f191109db71cf476d52278da21aa4379521586ce48b28ddc41320a546e636786b90e0a1da28a7c5990eb9446e38c869aa22b133403b848ca1d30bc437b497180560c8487445a3845a19d20c4c7230e522c7a011c1890046485401191bb00460df40c484530b4629d45408e6d2042299a2d1c5a306fa0624011923d12e2419c8db8fe106ce2fdc60c8c45189e2c742818b738e6a464a4b8c37d0312008c91e838b229e3acc22983671832262461985d503e218b41b0857b163a497c287904c8b4746e4011c1890b4614442e3911b0045168e0c48b730712144491385c702c644541be84530b4624cc54081f12469168e28885c702c625c42d1836111ca2522913cb7324ee06228fdc57b1c35168e89581050b46386a5b9d1fb031214442e38163222a0df45b98a9d12662a0491f9227236e44ba913c1f1246a489c2bd926522552dce1be8189222a14442e3816306ce2624619912b020a27c62d08e1a92e32dcc4b8926f13e1484e25d9212a3c317548f0523da47a11fc1f483dd0b4614e21bec18906fa167c3af52778a22417a93ac39f1e8d49ce386832ea4e31d1c330871ea4db010406b808888fb) (ReplayFast.packedGroup 6 0x3e72a2dcfdf053151660ef838107ad515e261908aa8ab3f7c75e4d57838a355aa29c0fd029d499625d9264a8a30c341ba544f83c2063266dc06b00d2336aa26c677139d1ed665c8cab195a32cc3da8cb4a89700a401383251f113a1e0f28e869fff03447ff42b99e620ae4112544989820f8c7e1544798d6109ca22c00d00262462a21c3eb0b96171c33e944187ba4ad2a1fc4b9095a18aaa1ec4b90dcd50ee379845d23e11a4e3538692a87317e42e3543786ca0d9c5085435820a0582a19c14702bd50c62e8862ca68b09941394fab80963eac1274859a15e274442c9344a85f129c26a49cf8096093a42cc859215e274242cc859139d50b69f383b6a85713c46a15429849242faa13c65f08721a7aa12c4fd0afe14baa11c6ab139b1d543828670939713c499a485991ca274418a88592842272c35389cd0e8e0994987835b04e604fc9885421849249a4745867b066e0f84024811700550fae38c85c70b960fac95a541f8e821dc4304941d898611daa0dc71d0e2e15caa0cc4830de5503e1328747280f197434d536184f2400299bce6f04dd4a9e2d3863ca51f012c9d248ef892a23ba8a2c62b0dd61d9a893cb1706c22a5a854c1d501ba3c8a852c1d503191e161e8803f0f093ff61a18eea9c3f0f8c7598f2b0cba3f0a706c2e3017933ce07381c102ed31be14e829904461b0a487c1d11ff9022e06c84bb092a022c00e84769197195c8d148738cae1b12438c4cd0c5d02d6637887110e6232c05a88ab00b2015c1b0890f114931be1b38870921f0d6c38e890e816b21cc43880b5115621e4a02805900ae0d9c1b088c3114a42941aa835b116a0e5438e8e3500ae04140ac81e90c5a173c2e888dd16ee5042439d0a3016921c64388869016a0d94851888a90e322ac02c805706b61c744398871121f1684637487390e621e4854888b0b02015c71a90b1020a0fbc0ac81e910f2160402d890f0c6131be02b815f1d8e3a4a45dc395254d223e3c98f64816b02d4455805900ae0d9c447836506b621a2447c0b300b20d94434831b26c106d632e8cf2816b22ac05a805900ae4cdc893831b06b502d62d5805702ba02d444790af228902d605a80b10c3a21e400f80171c1a04bc45d85d918de42bca0280571b0a016470f815f068606a40da8dcd1a624496060802f1f01397e0f8862e9c1b02c40548057024608140af48bba15e22ec46a48cb86ce2352455d0af115522ee1b38872915722ec74988ab0af64a3a45dc8ab11961c54706857b1d8e22ea706c8791156232c2c1874906ca3b2444b48cb915615ec02b88cb1d26057a465c8ab0e2a501c2bd8ec7280922ae89290af111650644659125115642bc3908e0d1cbe503c4614e0d919622ac8579125016a150c058861d2836383402c8057121a21e47a3839506a9383648680b30162016445283bf1c19506e45590af224a243444591650e421d1c47e868d0ecd397e89288ab1196168405a8543016218748578e5f1219232e89290af280d22ae89288791156501c39b873d0e76232c1b08872a80f222c46a874922c922ae89288790a8622ac445940728331d0c8b248ab90f2176439b873d111e0d84455512586ce4492a06c39728214496a0c8879224a1d243a1940d10e5506602c805706ce0d94434874306aa223c1ca8ed2a82f03942838552a82b09f435f541382da3d6aa08c30b06e9503e27e8550a81b17644474e5f80b6016402b8e1f1b0a397c390876b0ece0d1434688a50e8e23f2a03c90d0bb22352465c89b0bb222aa45ec6490d4e19ba44ec12f02b921e643c88cb117a22743a490a1280d502e1248272a813016402b871b0e260d6a473c0b30162016402b8315070e0d541ad8743077922f6857836511cd21e685788e710f2502445e8157281522f6a04857b00ae0564082812916f222f2a05c05702b20e3c749540980ae057c0ae940702423a4aa03d0af11ce21e61b38878a80b150c45d88c30afa239a3b1c1cb0ec5021e04384a09c0301b47004f1b80a23c6a9d1c1c327453f2e0348fcaa80710dc2cb844ea8030bfc1208276a7ff166c31f53fd84c61a6a7f9c5931fe54fee97d9036a7ef19e493490448eaf3db43ab85a7220a057c30281e30eed4fce30286408eaf4fcc3b88757163a17fc57385f915ea140c1b38a1f03fe25249fb93f982da0e1c55953f795ea173c2da47578c6a4fcc3ab53f5908e1bfa9f9c737163a1d0439f8b130e421c546f78b1b0d521d542bd93ef06ce14ec0948a1ea7e30bc41e553ef95ae15fc573527b828e165c0ae51e98a5e14b419583ef23d21c4284fc31f063a1d1c84f8655261e411493d937aa7db175476553eb829642f29c2d37b27094fa609f835aa357051c4ae871d10bd10ee21d91aaa7cf0bec37f53e58e2a1c5c0815127a702449a9f1c659081619e29f0d3a50b954f7e90a9198a5074a0c0de53dd8e9215d29edc35504d619ec9ecc71b0e260d629ebc25d04494f5613083bca7a7164c85e534d8e464d329e8c4ff0a614f3e0f383bca79b1d1c34f53cb828a057a9cbce75272d4f262888515032945e623e917918094f1e32d867aa78b0c6c98452c98e924b229aed0f526b94f0e2ec862aa783048c0ff859d0c7e06f42df853aa77f0c5473b53bd84fa0dda9ddc5f5117145ce22b92509c43048c8214dfd83c206f26fdc74522e533f667e8e211a26))) (q (ReplayFast.packedGroup 6 0x32bc06f8cc1017e02b40e182d11966017425384a92a4632fc65e826928920ce42a1909b1ec9017606d8caf18be070c035804f017e01743c6883705aa3322a91c4a7095212ac65f8cbd198a548ca2442d183860b447dc4fcf85960a947e78f54aae31a1c663556f8d0610aaab6c569198955ae05f901a904739e441184ad1981208e16786211cf2330437784d710461b82ab4c5cb0c3d39461c081e71ca1559e35982a08023004400981350f6e0952ab2c80f10223a947798135001e09523cfd5590f3d134e1e28cb888bb037c66080db195e02fc05780ab19761214793878d0f2e2014412845d09a616b431086270c2e3312ab0c4271f233e447b342d380d60b4c3d24351aac2051c1a89449197e53762598cc886a3015ca6e81612aa6330466484b3097232fc66283510f92099c65954dda9ba558eaa98cc0a9bb110cab0435184a2051caa68cbd289210fc3a3913519761a6c1a894dcaac3553465e555faaa63d3aaaec3c5195d0d460a38339069a0d241a88cb302c2015c04c80a5094a317c01a8f650f1a3c247758259196a1a0c82d92d51e9e12a465e4eb59f123ad2aadc7610be155663458cc6aaaf0554661555580661fb2aa9c4ad1991554665783c9196d553e1678cc8aa9b12dc664554b878632e2aa4c0cd1ec9551e06986f109ad511e15282f4a1870f5478e88191e6e3962849c14306b11fbe03590c286e31bbc069822705b21a3425b944721261fbc410883d05ea135c37283a30bbe1dac396872f06e20ac2849c68d096e3cdc3eb84270026424aaa2c0d32a870b64a33526589264992a9cc5c11d65426637682cd040e00141078cb505ca0a6c15182f52a721fba756cfed18bd24663768689059a24640358069001632d46568ead04aa0e0417282a30fba0a7441886b30dc1246616689192132083caa0ccb121a632d2a82c68902f25412a9fccbb0f8a317a411c82b104554f6175825104e905e6000800b02f154ee03684a700c1406e7b38c5e9ef73dec65546af8ec2187216bd01b04a9015634382cf0dde034c25480552a76109c4088f37105220ac41086ad0d5e0b5c37284d7193a54f43d2553b8dde0b3c069868709520154006953b0856204479b8829105620843d286af0dca135ca9ec3a30bbe3b4aa9dc00d0dde0b3c069868709520154a9d8821107a1e9426b86e50bb61cb41d1876aaa77001c06995398f221eb67b28c5e80bf32dc16786ef0952034c663827700be1fc417a82a307860f2465c8caf03b21eb202fc8110f2a017c72c47ada8ce32cc17382130d0e20a441586ad0dca19a43b087ad077a32ec1c389ceaa6f0f2465755358dd61bb46608cb705c2210aa99c68d079e12dc2165531895a033437781111ecd54be0918850aa5b14ec7638850aa5702f43b884bf0e0154a61818276a28f451c54855278b2e057a596c39d165954965ab839716312ac6588839716a5271e1cf839d155d26f61cf839d156126a64d489bd072e271aa91c5610ace3b729cdd367273554861b28b10aa3f4d9c1ce94f9073e390a349c6490d25547686e8276aa374dec42f5519828a05720a6c14d2a2f1d242b94d538d4e1d52243d5171aa6121c66055178912120c65f4eef819a3bbca1755158052087c33d8420aa270f3c72c5511922e30fa072c0e51e35543e3018770aa1b1ecc78c8280aa17012c210407d818201f2a84c041025d541e024812ea85f120ca17550585b20182a81cea52a031e4c03154ff86b2077c08154fd83f618faa7dca19136208b457e54f9873a0e7c55654f781fe063259acadd072e2cd25a0cb41072e2bb2a7ad3af0df953ce0f88ed4a9cb195439f94e50d314cee0ff933aa9e30fbc86c5231a4621bfaa77c43f0d3153b61139344a9d7104c34054e980ee042c0d351e989fa47a27cbc59b1f2d539e209910ea9cb414c21f86faa9c70e743b447f383e20f2a017c0c1005e3d943c987f306d1538628185b499371a2c64d54df996219b465d469f84ca1a7ca6ec71b06ad423e39f908ea9b7145c2e654d989ce103c25186811e623f62a6bc029004e0c92a6ac119028216340ae50cf8832433c6eb54d3804e1474a27c5cb289e1712a68c65b047a375aa67c6091fc1533635486f4a997165c0b054bfa97e296aa64c22704ed531e23386c2a98b0d8c58454c39df604daa60d35515121aa454654bf87ee2922a5ec4330ae952ee2e08e9684af082412b478b85fe3f6200ac78b002952e67c88062a96f12647c154b584d209b2a59c365129552c60fd86010c7d50d62bd9434a95f042c4b954ad979252ae3528bbea9532ed43538bbca94f0bec1308274a94b13cca51c2030c89528639783a50ed1506636694192091527e0f38616a93b192c86d549b84fa39a2a4cc3ad248d525e288853b292b172ca49d0eb0b8952460208090a91f106429c5385a70a00aaa46c7410c261dd2a45c4c30f7d522639f869aa90f145c9cf5485933e28c413e8a92a907013c06582cb014d52063558974a8ff143ca3ec749028e15d2a3dc7270ea951e62ce85409acb143c6b254778c9651d61fb866ea8e7404c2c380490a7151c61d2830d06e551be2818e82a8db1974362546b81e603dc2e3546989d6126a9b5c71526d5509e3a2931b284e00aaa33c4b7223151960e280d10f55518e31d80dd0c7d5186355905c967b2cf45fd545f81da04d2a2ec657275e) (q (ReplayFast.packedGroup 6 0x425465a4177819a330425f8cc5097632fc2d880991e22209c0bb85ef03de56023c1cfcd2aee212a3b1ccc901f232b40e580a11966014c03480930f06202c3d480a70f4a3bcc4138f370ec6150c5598cbd0d1a10b400987a09567150c07c8cad0396007c03285690abe33146618765109631942d685b1198232fc7bb85768ec703e465680690126072c0508cb300a6202c3d4882b1de62acc66287631f031a2466347638eca02846598093004a50f43599095196a41ec19c876295670284659805301f232b403480930396202c3d28f370f523bcc0138285197a1a3419e825ba01a096a405c0fb01f212e425b84b3198a32f465f8eb728911e0e66480a11966014c07c801f00ca1a0c3c187450e7e1d1c3b1880b094a12e42568cc5198239e430e480b8d661a0c6648cad039601a404987a9014e20ac78886e70eca3314a4581cb01c6019430f85ad073a05ea3b1c0f9195a028465980fb0126009484a8cb5067a1d8a3c1c683199203e465681cb014232cc02980fd01f6024c012871f0cba425465a820f06de1e0c14386b7197e1fbc3f2c027003e019425284ad08f23ddc660478380d2024c07187e51e323c443d1817b096e12cc2d68cbd1d6632fa3b1c1cb072a014c034827906de41ec1c28ab30fb21f5c40087a50dba1d8a050c13f014111867a780df2aa10efe25b8c5f2ae21e0a050c0fd01f6009413480a1197a029634a86970e3d0286012826919921a0c07c8cad0126108c0508c5f08c202940e68cc5098612fc65f8cc1077e017a230c4b701c600940668cc1097612fc65f8cc5198e0f542d884272186202c65a8f07102e421c230836b2acd029662f8cc9096e1a0c03487828143317c00f8065017a02fc0128269199212dc34180f9195a01a40498783003e019405e81cd038233146578f4f1f5a017a049ccc9014232f40528097012632fc1ea8c5f198e1a1cab043bf997a09a413586831962555462f409385b632e405095a301260b2401280651f0209a484783be9f03568c16a8cb50d820b3c65b82db1972024c04b8339063e0d341a7871f19560404656826b1962317c0198f808143332416d8cb90592007c0328fa1197e130405e95a30126009c00c802505aa0b3c65a8cb70d823edc05082690d2e0bf414c9175271a0562050c2c900ca0b3c65b884319823e8465f95a305aa32d43608093014a028404b80e306720c7c1a6834f0e3e32ac28f81330aee1eecabd848126b13e8604980a1012e038cad383392b2e32e41a6958d1956332416a82cf196a32dc15a8cb118be00cc7d08132ab2f0b6c664558d98be569c049834d19560ce405082c901c6007c03281331d4a1e4cac68cc1097a55ac05e558d8142569c049834d19560ce407181331d4a1e4c1c384531992568c00c802505aa366465a828f2b2e093cac655a788a6568c04982c9004a1efc13455a5998a421c65f55a38126332416a8cb51ea20b6c1bd8cb8ab430e2475d8384ab3f1dc4acec7130d85562634482d904aa1f7441288312b1155ce16c854f0d1a55caacdc4ad096e33044218cbcab3304c40ac5595878a036c6575591839e014406695952b2e1e343c887b102660024ac85597819a3d92acac1cf00a20334000800302663c84ac8ccc92abb12b416d87a4aa0b1bbc6645501aa8e331a150c4230d39001e3ee8f0910261e34213800700c50756779907a837f3c9c65d40cd819a317a049ccb305b23322032cc5f198e019465981bf019232bc0eb81d503b232ac6568cb9068a56440498ea5000a54020dfc06519660a840df8cc909b30b64a8242a1999202640528065196606fc25c8cc503ca079c7bd8cb881db0a8423f836b09b1019603287b101da32e4aae81d72af25642065c0cb18bd03b60f18cab01da3322032c78d18be019465b81b784d606dc658559183ae0754ac88caaab273a943c98f66ab1b00cc6585577904e203aa6fc4b7095a55dc65e48418a9e10aa076c0ed03b22104657539da9be32ba78fc78d0f621b7a076cc5f19720b6c2698caf03aa076c6568cc509723c7c0198cb104d603b40658cb69e3f075478f95030dbd21060f38cc50972077c6568069037e317c0648841273a563465e48419082331aac8cf0b1959563e21f8cbaa9bf0f1c65b40ed81da01a40df833f1e35210605c80ab016e02c462f809705aa0b6c1678cb5197232dc10d905b03c6077c0f38caf195632b478f8cc504d632c40198f651f021e343ca83390f6220a4134884120221a0c2a58cbd19861104a6f86ad08861bac660558d80d23f2c7ca854b006a330c2208cbaab17016c05e82e705c232cca9ed53d196d562616c84a5098a12f426086e5198a330465f80cd2a76177c26b54b98d0e52e42155585998e5614ac3c26b196156161e78c5eab070d342694f2f81b61b8a1e7c4a9006655243cb88250f1a20240668cc90dd61a1c72c84d51e5e0f3c247558182aa32baabfc34d2a9555f602c834b0e3e3e2407e8e750a4155ee3758cc6aaf30cfc655557788863302a23c689199142ae1e38cae801f073c02883451d561e9479c87d7001e096a755c009001642aa1b8c6ef01a60b2417382e5196632d41b88cb1101a3aaca23557585920b7c1708cb31972083c1a2957384b61edc8424f738dde3dca179c4b305e5548e655834d19714e361a6814f01f64e32168c4411985017662f803301b6) (ReplayFast.packedGroup 6 0x6fe21f81be85e701941e082df05e504de62f80ed1d4a1e4c3dc8ef30126109409b8cb701320f0209bc093026e3d92212c7c3026f001412940ed80a632ac03284251972129c04a80a303a2070c6628caf01da32cc09b84af09b33d3cac5413780a632ac0718543026d12be1e08cb70126009c0328fc30d06096466487dd0dde209441884d70dca188435740ed812a0b9c07644a780a632ac0718132884b014c65580e3039e04ca1e0c0531956038c1e082df05c20b746648cb3197232d4663868920f63bcc3dc8628878f1edc83d43c180a632ac04980e3003e019405e80bf01b6317c65781c302663c6c1d3cea50002223a076c01f00ca02f40298cab01c6009c0e881c3039233146578cad0fc203fc62f80a51f86150ca618f6680c301ac0298cab0126038c03281cf00c232dc0768cb305be03e478d82f3ab36332207cc0532af103b60298cab039e01ac0288093068a03b425284c5014e331466488011ee103b60298cab068a083c0e7806b00a2024c071802701da1f8c3ff87a5050e0f041d3406180a632ac0e7806b00a2024c071802700c232b41798cbf01f232cc1a2842501da1ffc3d283a7078e129c2588761195e3304662884703023a22212c4a5098a3f746628425199103e60308cad020203fc0298cab039e014401280a501f202ec25284c504d23f746628cc9067210964018f7081f3018465680ff020202941798cbf00d6537407c42f380c232b408080ff00d6014c655802709820bcc65980a51f8603e42a1833f00a632ac0e7809301c620ec3d987b91d4a3c644018793074e317c1e08287000a3d921e0c6dd19910bce2608061195a014c65581cf00d6014404980e3004e083c1a280ed0fc61ffc3d28287074e1acca9c8eeb198a1f642f48ea5107503b679087d702763fc483d406180a632ac0e7839504f2038c0b1806102f616b419e80ed05e632fc75986b30f690bce07180531956073c030817b012601ac2d6833d01da32cc1a2820f004e0bcc7e185431e72421422c842485e71a0c1798cc8867b13142608cc50b6232fa076c06b0126014c65581cf00a209e40b180ed1fba20ac66480f90d061a547958cc7197e1bb435b86e081f3014c65581cf0126038c0138fc30a860cfc79c40ed894a332425c84b3198a32fc70f8f2b0e363ada030c0531956073c035805101261f047888791014e33242568cc1087e54fa029ccc900a6018465b82e105ba0b7c65c8cb5196603b43ea80f90d060cf483d40f981da1f540298061196e0b7c65982e119720b7465a80f9197a0cf442440f980a6018465b82df196603e465682e119720b7465a836f01f60e1405d80271f863adc6388cc5198e1d943448b5681db03e4656805300c232dc1708cb905ba32d41b782df1966083c07680bb0126038c0138f191e0e0a1c0bd86b30d6e16b423f8cbe80c3014c0308cb305430b9caa5406181da014c07c8cad00d2024c0308cc509723e0406587ef196a0b948728cb882ef1364663406180c212b4a6f84b7101633046618cbd0d0610fc65d8c5f198e1bb43e2879510520f62030c0cb01da05dc65c8c5f01da03e465680690126014c05d802700c232f434690e480c315a47e1868300c105de0658919198d03b602980bb015a03e46568093012a072c65c82e71992317c65980a128ce32f2050c0652b15014e0508cb30542014c6578f2f2a79014e2f98cbd095e32fc664801f00ca0a8405e80bf01420f0402984b9095a566c40587e5198a330465b865d0d6615a441194891eee13d47e2405381f232b40e083c1095e32fc664801f00ca0a8405e80bf014232cc02980690126038c0138025014e1ea4788882b02ee1fbc3738cb50d6603b21e0ccc901423e04659417781f232b40e080a1196633243b08f81014232cc02980f9195a01a4049801f00ca0a8405e80bf0f5220ac0538f110be632f42578cbf199205dc65c80e3004e142c19c83c106d605ec2d6847f0d661b84a9a8cc68be7332400f8065054202f40508cb3012617ca257ccc9003e019415080bd014232cc04984af197a17ce05f85efa8ce317a257c4af0ec23324259801f00ca0a8405e80bf02ee32e40508cb300a603e465680fd01f6024c01385ef1f861a0c39f871f0cba331ca9a8e010dca070441e8caf0fae3cbc12a9099196d17be2578761199212cc00f8065054202f405f80a11966014c07c8cad00d203ec04985431d6e33140e685b1014e209c2f944af999212cc00f8065054202f405f817719720284659805301f232b403480fb0126038c2578cbd0bde052c75b83c1198a0dac0e68f05210d17be2578cbd199212cc229801f00ca0a8405e80bf02ee32e40508cb301f232b407e809301c6009c7e186830bde55a466244af99920284659868d003e019415080bd017e02846598093095e1df462f45ef80a601a40e6850b014e0ce478883c106d6421a150c5ef014232cc07c8cad01fa03346608cc9097a12fc25d8cbd198a173465f868d0b62317c0648caf02aa330c2a382a102822f422f7c4a5014232cc07c8cad012617bc0e68cc5098a332465e911918bd17be07c8cad014232cc25280690126014c0f7c7a50f22406a0bbc0f9195a072c0508cb30126038c00f802500ca33243b180bf019a02f466084bd097e12ec65e8cc5197e1a343b285b10f06151c6618177107e206ca1e8f1d0d66))))) (q (q (q (ReplayFast.packedGroup 6 0x962008ccab019632dc0668cc100ca01444218cbd0132025404b8053198a3e7402c8cb30d160044ab2842680a732ac0658cb7019a33040328051108632f404c8053001e210402c868b1965014e40788131d4a1e5c808800300c5014662f80cb196e026416f82dd199232cc65a8689101a01440038cbc80a3317c0658cb705be32cc664868905ba32d44068f090f1a03346608063006a563a007c065017e033466080cb196e332442180bd197a12ec72c83d5197d00360308cbd2a9a3324007800d198a018465e8051196603e404985ee801f05ec0288cb300c232f40298cab0126028c0808cc90d1a003c65c82e105ca32dc65a8371101a33043ee88131f9a54cc65f86191975040605d817b00a232cc0068cc500c232f40298cab01c6025406680cb198232dc09b82dd0276332465a87b90d1a0752051ccc90202028c656800d198a170465f85ad02f601446598061197a014c65580930d1a003c7c38cb90d6e0b9465a4101817605ec0068cc500a632ac0718095019a032c6608cb7026e0b7409d8cc9196a1ecc40b810082f70144659800d198a018465e8053195601942a1854d198605ec06680cb01f2330465b80bb0c6604dc16e8617199232d4346907b217604020bdc061197a0144659809318be056ea338cc880a3056c16f8cb705ce32e402890aa8203028c6568061197a16b42e08f1d197d01460ad82e3196a01ac04982df196e032c0298cab00a20b9c65c81cf0f56207466480bb001a33140518cad00c232f408085430a9a330c31a817b1d2e32fc2d68f1c8203056c16f8cb70196014c65582e71972073c1718cb500d604020adcc5f1992056c0308cbd2b0a017a0bdc4c32975056e0068cc501f2028c6568061197a014c65580510126007c0328cc10f9212fc65781c318be0bcc2a1854d198618cc30b85c1197e01b40f740f9803e019405f80cd017a12fc660400d80c232f40298cab0a9e056c6598cc9001a032c65b826b1962331c62f8033297100360518cad01f2003419c8e55196a01ac0298cab03a2018465e854f0203024c0718ef8801b056c65980f905ce014c65581d100c232f42a780a3195a040407f809301c6009448787bb102605ec79c806b00da003465a8cbf085a0e043418f5104d21b041a7871e82f701840df8cbc81f3056c6598061197a32e407c817b019632dc16f81bf999255c419e417b9972018465e80e300a632ac07c890f0f76204c790815b196607442a780a3195a03fc0288093004a3ce4169800d196a10b4171868304d233241ac885f0e861d9446c415b854a056c65b8061197a3324346817b00a632ac0e8854f0126038c19e8eab1e7105ee0308cbd00a632ac07182dd05c232d465c8345078e243a0adccc90196014c65581d100c232f42a780930d1a31aca22842c814733240518cb300a632ac0e48061197a024c34684b702b605ec65b80cb04b60d140df8cb882f7056c05d8061197a028c659868d00a632ac0e480e300ca0b741708cb51972083caba836f068a55cc2a1854d1092096c6628cc30faa03347838cc121ae05ea0adc061197a028c659868d00a632ac0ad83430679096e0308cbd096e014c65581c9012601a402887ab10261ea477980a319661a3412d433d80c232f40298cab01c6007c03280bf019a02f466084bf097633143e38cbe8147018465e80531956038c00f802500ca028c19e80bf019a032c6608cb705be3dfc7ce8269097633246628339197e331c34387c6867b33240adc06900a632ac0e4809300c20efc65e40ed8c66185a051c16300c2014c9f291f90d321c64081406181da018407c8cb880c3014c655805100c2028c0ad8cb3074e32b40e4809300d213543d4882b0f463c1c6638cc904c61a5c34a868301da0ce407180270032007c01280652a6a0edc1b5928122ea029428f817b0dca1b8419e86b31d661d8430f95a489ab028c0ad8cb304c6007c03280bf019a02f4257c4bd19810e9e07f810101490a960298343195506fe17082e5196e32d406587ee82b7014c655834301d9018662f806101323d9a030d56300a6110c030955f02b501863c68f0901321294076801f00ca02f40df8cb305ce383465c8cb5072e01820dfc0a30d0603b40298cab003e01941a2880d19723cd465a413780a632ac00f8065095d028e0298cab01c6009c09b8fc30a860a946608c5f074e028c04c81351df606fa1d3c027026e0a946608c5f087e32ec01a80531f86150c65580e3074e33140e8950302690e9e1528cc1026e03b40298cab003e01941d38cb7095f408c06f8cb91efe0d1465943a7826e0a9462f80531956019406583a70386073c65784d919710a9601381371f86146c076833900a632ac049801f095e33142ad85670a16070c0e781c9195e32e46568fb701fe32dc38f8e510c8e0a9465a42f5806a033477784d5197e120483e42a598be330c06684c7198e11447b386f107de1e543f8882905ea0a943a986730d61142e62f80cd2aa60e9a257c0cd00a632ac0e884ab18be0e9e01381371f86150c179c0531956024c0718135074e3be209bc0ed0672014c6558025017609a41a18cb281db014c65580510126038c07684a5098a130425e8cc5197e330466481d100da03343d58f39104a152c66184411976331c375942e81db03b4752879318be04dc65982f3094f32dc1e0c0cb1ecd) (ReplayFast.packedGroup 6 0x317c65c81cf001e1a84659400f800e32ac62f8005001e32dc06d8caf197202fc1358cb100663c547b280091e3d003e00280bf18be013c0038cab1972073c02e87a50fae20dc3c6800f19660d14212400f801e001c6558cb9039e317c0278005017e017441b878d00aa32ec030802d006632c404ac213000a02b40548c5f001a09a4341802b274a0f6c65f8f5d197901860038cab1972073c62f804f000a02fc02e8f1280ab317c01a805480bb32e40038cab0002002478f8055800a02fc3d6400f801e32e2029c0950009003e007800519823d3c06f939c80a3084c75a400f98be001c65583392b21001e00380551965001e002800f01b6001c02980511012001400780df1982001c2a184a92ab210aa02ac00f18be09ac6588033000a317c007805d0d06037c66080db000e150c3cd805382c2157c65e40518f1a004eab58004801f001c0078cbd0ad233142af8cc318be32dc03088210026330425586232a01004e65b800501ba54da007ccb7001e32cc16680070a8601443c688091e12556412a8013085101462538c5e801f32dc0038005017e02b40548c5f001a051c0298cbd0abe15942b6856919863b746628269087233240158cc7097200b4376800f00a1014e00280bf18be40644048007028e150c0298cc5000a02b402a86832a39015625a88090855014e0038543000a02b400685630ad6140476e8f4f04d212a4ab74007801a01940a78053196e001cabf8cb2800f001c65e955900a632dc1668c5f000e32f40068065029e0d4400280bf0ef9014e0038cbd001a01940a783510672001405f8c5f00a632e41a68cb31ece1e34784879e80a756540024007800e055465784d3001a01940038c5f029e0d44002844102aa014c070845d197e51243418cbb017e3c9c3c68f0906720d346598eeb04ae5502029c443000f001400380519e9e0582003ccc91986014465b82cf000d014600280db02c1001e62f84c7001a01940a78351000a02fc05782eb0dde038410195311ece188c3c68cc5102a18743b0874307861b9465c868306924b52002cc5f000e026465e80a31982032c00284c5198a33240e381d1195e32ac0aa8cc30c4654c2002c099197a015465980cb000a32ac0e78cb900ca016c79a8cb501f21e347848ffc800b02840518cc100a6026465e800700aa32cc1668c5f001a01940a7833901f21e34784825304b2001434194491fee32fc65d8051199103e662f83c1000d028607c8cb90132028465e40f98196026465e81cf03a60402065c053000e015465982cd18be032c02780f90f4a3324088868302f1044602a8cb31f02080207ccc5f00c2001a066c1c3195d028e6648099197a12f4029800700aa32cc1668c5f019601940308177198e20f437686892b161b941d18cb880a7026465e805b000e015465982cd18be032c03284a50146014c65c8f35196a554c6608cc9087e32ec01a8f650f1a331c78486891019028e04c8cbd001a01941a8814f0ad2331425c8cc88133001c02a8cb3059a317c065815a80ab0154150800680ab0164032805519823c8c65f80a3013232f2051c055198201640328f9e8133331c1ea80070196317c6648f911cb1015602c800705d6019466380bd013203e402a8cbc8133331c04c843519790266003805580aa3322003ccb7000e331a028c4c7090e3bbc1e895490d9a1e34402845e801f188c0889548800f317c0038683001e32cc04c8051197a1a1c664405198be028c257400fa88e001e003805700ca05640ae85a7040a165c1c780b4800f332462f8065000e32cc0078f85017a32d40288fed1019001e0038cc918be01947bf8435197a033466084bb197e0f5472c88130f2e06da066c0cd0276561a003cc5f00ca04dc659809905be09ac6588007027632f442180a3198104ee62f80330fda32fc25d83cf198104de6648065001e3e1405e8cb500a23ab4406400f85b2317c03280bb094a001c3be8cbd108613142608cc1198a32fc375953b2b1207340e9820f195a32e465a8381056a0824658400798be003c0034101aada32aa07cccb70de2032c2608cc9197e03e4109821b19623d0465a40f9898232fc2628cc51992032c0068269020203e462f410183a2074ca9140f9809e01b416784a51ee63e54242802d07b63a8a051c097198a12ac066826b196200cc04c84c1199232fc66386eb1eca3bbc3cb8cbb104a135c31182d0812f131404c80a31986131402c804f00ca32dc07c8fc30ad232ac1e087910202025c05e4101819a0b9c1718cb9196a33240e7806b2ab903e61ed8cbb006a0f8c65f95051ddd028e26284410ab632eca248035197e331c04c8cb70de23bba04cc0651efe01761358cb10066036c65780df198202fc00680991cde32d47b28cc900ba1e5cabd8cab104a3bf42808cc48133036c65780992b0632aa04cc0bf04d632c47b3878d0f62036c657833900ba3c2c65a8cad078a086c65c82fd1c9d025e65b857b015a54741e18cb9069a057204ac0bf1ec9024e10e834b04d1018606587911ecd014e65581cf1ef5004632b867e801f015c0648caf019632dc0668cc10132025c032805110863e740078cc9197a331440886871de60044a5c800500660954658826b196500462a39556800f032c65b80cd198201940288843197a026404b8cab0022153c6628f9d00b232cc3458343000e)) (q (ReplayFast.packedGroup 6 0x12fc37d47a383d20d9450f8a6714ae050c27e818f1502160c297810502b11e860c78a8114ae160c441891b22b218aa3cfc5a111f51b862e78a9f0e461b823cdc4f50f2311447fb844e8dc3063c54087910f3615ec2c086e08f372a7c3b58a9f073a28cc0c78a8122da49123cbc511263d1e465338fbf0f222a723cac127082a14f23c8ca67153e0d9450f8ed3072a0e746e9831b14651a5683b9464831f063c7488a9c8c67514c80b853a831f169c0c78a9f1bde2a6c31985cf11061a545338365143e096c3c8469586ca287c0c78a9f1bde2a6c31985cf2222455436886948f23461c549478d880614e20c7c18f03fe1e3452b859d024605823c6c633031e17e40ff8a750bfe299c281857f0a5e1e0e082877d8b4e05823b1c59d1d8d063e1b28a1f0e8618cc2fc876306360eb41ab8359031e56823b1c6330bf229d449985ff14ce140c2e78a330ebf05b42da475d886e473a373c3c30de91b9612291a48adf10dc3a2850f0add18ce3198a450d43169c8cb46338c66295c25786a114cd12be2ce84ae8d4318cc52b859d0c761b7453a8def15361a8454f85e30dca169454e8ed3230a1a561ca839d0d291b9654f85e323423b4c370c75f15391b7647d92651a9518ce6f78a9b1a8e1a8454f88830b4e18fc0f4863327e245044d08a930eba003454e8a8b06ca017c50f825b14cd18ce6f78a9b153e0e548d0839d0b4a28cc54e92270c6507d626381f48d5f077c0c846a18c5245c454e46298c521dc2257d0130a1e12bc29c46978b2615c234aca330c67491c54946298e8644ba30ec3b3211117ce3a3869e8bdf1c7418d831d031a4f822f4c10b0341159e60e816d13191596896856386c20d9c590455f86c62c522a6c54d18a21b6c62b454d8d9e1b44627454ba2464c2a285cc5518ba1b3462d44d980ce013c79444d7863603fc85244d58c1e17242e281df2299134e05e860d0b9217141eb87150e3246dc3bc8e550d950c9603b82b281f703ec19244b58cae3f6a257c63b1d0a18fa255c3f70a6512a614b8224894f0c2c19744a585ce09a224bc16d28a1121e3249474890b0e542e791aa88c304840b0445f8c12259222ec39520dd110e2928710884f1b4421344398dde40f43bc4427884e1bca216c6090853145c6c144278c46461a212c6470d890f6602987191bd10f56007869a879f15f496c43c786ba1b221e0c4f30c890efe38d831f063a48421d3c2ff0df90e8e288846d292a14fa1b8c73f2a1d0d46a8b904d02963dd21a7c05b27290d260c6819303c217121a3c2e720650d162bb824d08910d0e0f182e7076d0cf67ff8ef71e750bd60ec8205015a0eda179c27d250d0b4e07b91cc85a304a429d871d0a2614549888336859b0c549df9318856310bc3a4850f082a4deca6a93091dba00aa152d4931ea508fe28f851d047d0a869c1871e84b71d141328ed726da051c9e2871d0e3615cc2ba8ee3098a079c21c80bd27320b84080826c84b3165c7d242578e821dca12ad3df25f9094e9b38b24843b45e461c420f8052438414f420988da1b1a103c5830ea907be1c085be83ab357433e41c7899a1bca0dfc597089906de17d86fc82f74fdc9348d5d208a4a620bcc143063646020adc315024a0cda09bc1371eda1c9c3948adf0e421dcc3b88605118e180c1d980bd0e4a2f44382923f179e0d9c52f82030ea21d3c0ad8b9102ef04ec082903f1bd5056e2ce812902c104ee383852e826f1c9c39287290e461c844708c0717ae2bec60a81470b26099473e895d0aea4c241aa85fd08724dec080815f1f6e09b2088c65f08721a62080c04702b903e618a930881c3044c1da85ff20e5033650489f5099a2742065c4e5094502fe2e88bfa81532f442ec8c008147300c5e98c1c8143078496f409983c2065204bc7150e3a0d6204aca930d522a6a028c05900a10196287948e80c301dc158405f8afe4b6202ec3ef044e3daa02ac1e70c39014e23686c8805b126c7c584a0802745e43b3400f8e361c4c1ab400d848a42fa003c4ab03a620da002c495119e00749054003892e1f4a000c00719565664000800501b6553c65b400180020014aa98461198100060038cab00060334001800f001a32cc000805d00260d1c0168cbd000a3d3c62f805f199100b60028f4f000e32ac0e88cc5039232b462f80970fc20292009c0051e9e07a400180130f2e20943ca88290f1a1f7c0038cab039232b40e8800f001a32cc000805d196e02b40328e55196a00b465890dd0d06331c378954707b218b2016c20b1f9d000e007800d1966000402e8cb7000e32ac00280bf18be013c789802d000600d40198f1b197632c419c80948003001c6558005017e02b462f806500d601a404d8001001232d46568f6507021e343d88ff9026500360038cab001a32c410480530f1a3c241a1825280a700346588c5f0066014a006c061196e003c0038cab000a317c04c8055038632bc7a780130f1a1e5c7848825001a32f4aa28cc8801b00140038cab038632bc7a781d1198a072465680af0152317c00687e1014232eca8282f48143012c1ed802b040e3a8412a85670d063fda02ac055000902660038cab000a02fc62f806b00d2026c65a8cad21a21f6a030c0071956001405f8c5f01b632bc0e18fb880bb001c655800501b632bc0e18055817e317c0278ee6801f001c6558005017e) (q (ReplayFast.packedGroup 6 0x4d9c49188a31446059455b48a38b9e3b2a0b2c1f106c244ac1e5862f0eda228c45381650fd5248e8fb8934920f533c4418a8506c22c14477c81d0ad2386c28b853900920f749bd860b299e2632408c0a70a2e171c2e78f531f7e0e241c8838d17220e742c6853907ba1dac499872f0e5620448b68b050fca30b2408c94d0fca260a053c5170b8e0e241c683910a2e3efca6785cf054616b4053857b1106204447f860b0c0e23bc5598ab7098e051c12c8b5510061b448de8b5c91df23fc5cf839d0eda1dac39588ef130625340a3825891df01a40f881650c5e0f2c26382eb0dde1c0448387ea902323fc5828b49073a1dac395825b1859029e5c88b9f073a1db43b587070e120dcc16a80a7175a2a149008972814f01a4316916d287e07ac0f9885312c6029c2978f1110210d7e28b89c70b8e173c1c494cf071a0d9c47783670a2e271c2e3860b0b9e3d4c1c48391299e0e34859851710da248c0f88ed30c5a0e541cf8583141e2f5c514881d0232049c88783e30bde00ac76e835e938f0e241c894cf071a058c54985cf21d6271c5e78b9f06ce2f5a5fdcb310d522cba5ebc8ef124645b42bd85831c3628a25e8c58d1c352f3e4e383890722533c54990eb0b9e0e345e78a87126e45b42bd85831c3629725e7c367138f0e441c48a9321d6173c0b18fbf299e0e344e3898f18722a940f8862d0af6386c2f48bcc938f0e241c88a930c16173c0b18fbf299e0e345cf8a3706c2271c55b4b9f873a1dac38493b897232d248b6895295f707c42f44ab39692397c4a94ab19e1a0b1a54fca23154a3d0c51b4a9d872e514254dcfbf071a40849194a938a2e0e241c88a8b8f3235aa540c39d072e253a53aca751bb21bb46f94a758de21bac6ef4085871202144c64a6788da127a4e3c79929ee2632042c38927020e44234846d26f6271c0428243058d297e6168c33249230e252bca7d03e224ba520c367148129162fa895694670d841b28a36943f145c30491010e821e642b949c79e1a3d441aa49a1a86e485a4c6c35b27aa0d624b2c2f705fa02f2499c58d2626212c415891991563262487cc3503e2262a477ca2d21662a1a470d1491519231e2ae87991171223e4e38ab0910722ac856484ba77617d48ed4849873a5042421d1dd15192106415853a81ff03fc0c9483f874a3b2a41ec7290e462bb241dd3330e6a2c9241bc36515c520c68bc8c1e90570464093802a84b31d1412c48298e5a45fa234c46929a51a4e3928692904b01aca4147f1804a1fc23f7c7ef206d208e2d08794869b13cc83a41378c4204da1a1c34d068504463a2811090431974a4442198432513240ec58d28fd206e1708f24902b12ec4774811833233ca407c0591c1920363b0934c8fdb1d343f646118e821842405c06719b52026287947283bb0774774480581b252da401d0b726f120067698b9e8fff0c7c9c747eb895a1faa3f8c019264d1fbe85392fa8fdb1c8c9ae47e5863a49c21bec6b306f91f8e1a092f88143170405047dd808e3b323e2c2df1f591f0e0e4945e8f830d4c03d47b78e2a441a095c12b0236439a3d0c4e525711b868338347206d18a60949312831f025454d818f0c521d0430887c1215e2a7444193fb15261a9c545817b036e146c0a08d6b0c263b4437d4629a15e2a7431485cf0f42063c3e08095153642bc54e888327f62a4c35385a1151637fc08c817a8c5342bc54e8629031f42bc54e818f15022a7c37087b70bb217543ee8a668f6f42bc54e87c10ea61edc0c7862d15011f060c78a81215e2a743e0865114cd1f062cb90af153a063c54087c114ae160c3e18a9f06ca287c22f927b14ea04147f547c18f8a0e543e18a9f215e2a74810850f0b121f0453a8ec912660d9450f895d075a173c519816d0ebe1c3c1ba47c58f86095c54f47c38ec21f143e147dd94ea0d947e98a1e8f8b42bc54e86e1031e2a042c18a571aca44ba3e1d0af20b22a723dbc7b7153e42bc54e87c50fba1f0c82c47dd8f6e2a7c3ee90af153a063c5408a670bb21e823e1c7c3151642bc54e86a715261edc3708437239244ba3dbc7c31516025454d90af153a220c3f186a70f6d1f8e0c78a810fba295c04a8a9b215e2a74441820727f61c9454947e1a53a081a3eec18f150207c4499809515361f748578a9d1d92299c39387c315161f1444193fb1aa62a4a3eed0af153a063c54081f112663b245338a9f0bb20f1476947db824616846ff47d98c563b7c2d947d589f61c643e3d2d30a591f160c78a8103e224cc8578a9d0b02160c98a8a668f8742bc54e8365143e063c54081f1126607a4441817b022a04fc0ac47b7a7f62a4a04ac7c3152602548578a9d031e2a043db8a570b060d9450f87470eaa1c9c53381471cfa09623e1d0af153a02540c78a810f6e295c392820685db0bb436a86f4812b1ba48578a9d0d562a2c04a8365247e287a3dbc6e9215e2a743db80950d5646ec54547b7a15e2a740c78a810f6e299c287858d1d9224cc0f89021148a133431785cf12ba44ba3e0c609220647f46a547b7a15e2a740c78a810ca31604a3d43ff8c9219441ff47b58dfa1bec135843f0d391eb62ec83a50ed51e8e30687708f43295c0c78a810b0618b41b28a1f14ce063c5408a570f422a6c3d180950d5648fc54547a38e4e081a3d0c3c506ca287c3d187a11da62a7c3a187ab8ee2) (ReplayFast.packedGroup 6 0xe341c8836703a60d940828a191426285c49084ff02da1e745128741006e0e441c494cb05eb0bd43b94607a6f600ac33290628be30414989445da1121174a3641d3820a4c4c1c6838907220d940e98591820a49ea140c40f0021029e2ea8ed2809f4c4c9194037806e013c7b68591010a0e441c680a706c22a9453c893502da3d0a053c365006d013e01b83890b220e34519403b946e0a044a94037871a013c1c48391010a00dc2c880a71eda152c1ce803b0b9e17c41b3894d15f205b442445f19da6288a01dc39d0af63db41dc863f03d217c40829013007604e408592328077285c4908a2302da00ec0c88dbc8be31f8c76a8138895f0e5c24b414d8c020532077c2e10e01013e3a480370af600ec0778165193212bc40e85fd087e19140278ca28bdb05b45d1810b14f103be01b857b01de50ca164c3891e022ac2077c0370af600ec07785ff0bfa080c16440ef871200ec0a380370af6506c07744d994f23b5449a44bd804e007409744b18e361c640a5810286bf005c00f889c81df374c98482e71eda0ef2027c1470b2620240b2881d07b601e201bc03b0b2600dc31d864501de17f4101804f06be0b26164814702b90d7e0a387490406164c4048165193220741ed80bd00f34dec03c42c987124e041c8838d0592206c1de8f0d05ce4c2418f950921fe0b1a164c14707220e349ec936d26e2203ca8490ff0f8a0b1a140c10b1665074e507893902162aa2027c593010a0e441c683891ef21f8c02780c702da44e20e8c361126904e68408920818f28cc053ca0f06ce2ada045ca811f31013e2c983890076209c0428391032236e402782bf014d013e2c98389010a0e4401d8191104e36e40278ce70586029a027c593071200ec4138085072206446dc8d91071a00dc7bc8dc50fc618ec2e786450a86031c01c929f2466404c0a88c731ab63d9419f81cf213500de1c48085072200ec0c8838d006e013c2c98f790272211c0458fe7022636e42a59367073a0e7c1b38a0e8273164c7f98d8d1e020f146dc408b828e211c7af8571235612f47db404f806e0e240428391007606442c986210a8636c40278339028e356c1e183c91b7236344238dcd0ae2506c0e8930906be04e41738dc30f760ef4258882d2ab5013e2c9803b006e0e240428391032236c41e183c91b7236344238fe68077164ca5840378b2602141c8838d006e518c7af94fd007617c4089804f028e3de42f682811c9239047238c8503a6022c79187e30a96344c16484d88bdb164c01b804f1ef2051c01d8085071a0a043038e488503164c01b94fd05ee41ca027c5f10076164c01b94fd28c618840428543054615c41af85ed056e0b0c15f86a10592013c4088e52809f058c40f88451106082c14087c31b0a335463680c1009d0a063d987bb1e3220b414087eb1cb51a862c98571097a3d7c05e45f18076164c01b863f0c4202142a18389114615c41af85ed1eda206a2f6ce491c8e1a846b8403b8b2600dca7e8f5f0c7e518c0b18621010a150c1c485ed114615c441284bd06be39846bf905b039a1f0c71987b90f763bcc4168fe706723db41de82e71c2a00ec8028e6320f61b6c2f848a3828e209e7b683b8904b3d7c2a18571097a416c42288a31b0a073425887eb104e209463648a38a863d7c2b884bd20b621140e487c30f763a9441687eb1146209465348a38966399a422ce391ade1a860e688448bdb164c01b8621010a150c1c886a101160af41e185ec9107381c6b388458b6212c486687c2902338cc7028d7f041654343e145ed9cb6394c71281cd0b6212c42f68827104a322a350c593006e18fc0b18621010a150c15183c31cb607343508d790ae21f0c1af87bb1ca620b43f5c5b1096217b2350cd1f02a235344228c8a8c0f16c43f145e7846e090c01544d98bce13621afc6a10aed013e03485b109624bc47e5804f18d900de1af85930c0217fc31b80370fd6181c40883c91a2520461c48f01078a347a303c59306be18dc1c8838d0c0d1fae1c8838d19ea181e0af81610282542201bc63706be164c310803702bd01e63a48ef12a3500de1c68f79010a0a8c0a392330fc613fc01b8079033a14ba03cc2a3108a31e201bc4ff0336070403c80370a5d0d7e2c98391071a0e242879013095e059408c8601100a0d7c02b81470ad6512c41587dd1fbe0b1c17b8f9c86bf164c257863702bd05962878538814f0f0c6d84085810a163c1c4808507224eec3cc884b02b90216053852307120e4404287491f7e145c1c682550b1a4c4c29c82a508a62a6c1c689a107de20e42b2848b098e481a053c0850e921d1439087131f7e0e24a67838d0546152c053923302ca1dac3b485cf0bbe22e40b1835f0c0e160c1b381f119260d9489d83cb10ce1faa303cafb153d0d7e1c6923307120e441af91f7153d0d7e1c68391040e468c1af86a706ce24c21afd153125d05961c683890a964d9ca8f89bd2456468c44740a7871a3efc042874904a902167df8391299e145c1c689c71ea6171c2e786070c16029c0b2835f121a263c61c81f10a9618bc0a38965098e481c0428c5d099a2e3a1afd4cf06ce2a1c49b8a5d03e24ada0b2c389071a3efc4e38f530a2e171c05394cf0b1a220c477854a814f145c4e385c70b9e3d4c7df83890722533c1c682a306be029c408857b1106386c082890711de)))) (q (q (ReplayFast.packedGroup 6 0x210215ec74704ca0d5c1ad83b5076604fc05e85e705fa09b213fc037072221541c68935002e25b41b0894d0b3a09fc39087310e5a260c4c7826508b60dc415e841b080e4dec1ab83b5076602f426e94a284ff00dc1c683910b3a24d41b0894d10aa09fc4c4840d0a72150428985151056179c146935088b709943a3865d0ffe136429c85410e3a144c22d882a89b3106c203937b0056116e2f38459851a089213fc391006e09fc4bd838d126a16743c5898b06c2253442a86b308b2099420682bd91f614e42a087190e3a144c28a882b23ca179c15e822488b3192c4c186a50d9a1a3c3798423098e1034224442788da1efa13fc0370b3a0914040d48f0e32375a01bc39110aa020401b94d1048a375c8678659105500de1c8897b01020e441c689350712254c185801712da09fc01b89830e6240ba13fc50323b225ba01bc391002e25b41c4895312e60e3449a915b131e074c01b92ed129a0994844839504630f2c175827483a70e341c889350712254c18586470c96262422e86c521822532040c037072225cc1c689350712254c185801712da256c040897b22b6263c0e9898b099a4b9c31785cf0a8a152481790671305074e1c8801712da0e244a9915b131e074c3f7898283a70e441c689350712254c185801712da1cc48179207098e18c42a2862e81030e441c689350712254c185801712da00344c187312346191c32b87110a0625bc1f581630f325044a06839527b2253201bc39112e607cc0f5838d126a0e244a9830b10a6215c42a801712da00dc006897b01020d841e2894d010a0414093811921ce074c4b791e7131e11742539411200239b44c4822b046205cc22c845b04fe3c0a0e9c51108d24e62042c5a1120102061c8838d126a0e244a98973002e25b41b083c5129a50447a382650e8e058c4c788210ee6419c34e869b03ce10d41f58616806f0e441c6893513060d844a6839103d221541c485a102be05843cc813f0286049c0bd897b006e14448ec88fb0b96171c2f78403274a437c95a85e7051a00ee3328224806f0e4400b896d0e620e3449a838912a60c2c4b7801f8a0640ba00bc391071a00dc00b81d31f7e136401d896306c2007c4a6403b9f7e0e4400b84d90076260c042896f03a613fc0408105084e25ec3248e2f24f62532213c2451f7e0e4400b84d9006e02144b9896f09fe46944ad859107de43642138e8308ae4b6a2c8cfbf09b2005c1c891a512b602144b784ff03a60e244a9830b0076260c008867f13121c6474190390b9e35b44a644279a062622040cfbf0722005c26c81d323ee005c1c880851f7e13644b784ff0a623fac1f784d91f7e0e4400b803712e600ec4c187c3231625ec1fb895b0f16262c3528427131e1ee41028081227d136601b8017010a3efc0e9838d071213645a48c05242a007c5d6810b02da50441e28ed489b3074c0428fbf002e164446e84d902160e342f48c0d048a462c0bd91a307de101420b851b0a661f8c2bd81471ada1f0c9f5807904ee13147d645e9802e02147df859103a60e245a1803b1826136408581f1006e0e441c685e916de1e2c60d86a521721f8c9b183ef034e1f0c60f806f0f72128c27482048bd3192408584a728ea089c352827705fe306a2c8cfbf0076005c1c485e902da2d5426c84ff03a6042c0f8803707223fac29883ef23162d4432483f7164e1e2c5ae86a5084e452c71781a7156e01bc25187c309d216422f4c1d303e217a426cc017010a3efc0e9838d071213645d18b3302da48cc2f694108be317543b545ed8712005c7df8749072a4e443b98bcc89b307c40428fbf071a13642f69313020a3b543f145ed871a00dc00f44d99f7e074c00b8037071a0e241b0801f156d0dd6399902e83a73efc00b838d010a00dc1c88389146e24d454281f103a60dd45508a8509b20f2c926862e89b30e541ce825715490dd651b893514f205b454281f10c5e1334524902109b1074e1c68017010a29e401b8a850b9e17547f08aa48077005c01b8085071a1d147df803b150a29e40e985cf0baa1dc455241d3871a005c7df8389007628dc0e98085006e0e4453c816d150a07c41ba84d9a53e296a1bad313020a1362027c4ff02da4a7c29786251da900ee01b8fbf00764ba490a403b809e021400b81d31f7e00eca7992e923e9013e1c480171f7e0d849748ab68077005c1c880851f7e074c1c68389020a042c2f8803b0bda0c2c7df838d009e051c1328355072a0dd20e9d2e9071a0e4400b81d3229e24d20e9c391002e3efc8fb401786ce005a097c4cd0df1007e2c489190fd5005e01b838d0722074c00b801f00ae3a4c0ac815f0b1a04ba0e9c037010a0e340e983890d4228b45158365141e1fac4088a288d43203c01b8085071a074c1b286a1143253cc50b48118b063faa350d27b10220e341c887eb097a051c350918b082e541ca8d9371072a19dc1e5881f85d609da350c38d0fd6203c01b808503a63b540a38a6f0d4229c48b6922b0b9e29cc73e8d6c9023165c0f49432901f00dc1c683910e9a24b4426880f0b06249c887836502720ac440e480f87220e3489b808507220e3449581d3101e3fac493480f909a1fae40e82b1221d1f0e0a395268b231ee410241d38b22074a3dcc1d9291903fe07f819103be374a3cec06f09411a865378583149d074e2f88037010a) (q (ReplayFast.packedGroup 6 0x51642e448558e2641c2427c35d0e3d21361b3818e86bb00841ae466b804208e498886631105193e102910489af11cc269435f8cc6507216cc5f90c7d0906203853881830b6406041218d9a4aea05ac5ad08ed02ce38e853e81630924681405b9faa06f202bc6cd031d0086010836506ce016c4348057071e213a02cc4fd0cd614b202bc05b00420d941b388690166225c02b8197016200841b2805b06ce016443440b38b4204a49464059a51a016419a82728163169c2cb88791d26226c0ac81051c69016e02c80570f6e016c05885a711ce02d2058c05700b21edc02d835500420d9c05980b1251a057c08281e9024242841ad80b506360d7c0ff886d077a54bc42694391daa21d2090c74327020e1c3a3805700b21edc02d802106ce02d443f835f1bc60fbc20988bd10f90086857805900ae0084484812111160d8445283550f6e0e5402d80b50b4e0d7c946815f0ec60414120835b0e861d1c4eb424190aa07a405980b10636135c45a83bd28723b5446e405b80b6015c2cb93dc824342bc02d8057048223542cb910b13c604849464241a15e008448480570c9e15ec2d088c309fa28ac54d805905d60bc4136824110c5193e85780211212016402b815f03d228ac9f883cb10c60bac120826c804342bc327802111a9193e857805b00b2015c2cb89d50c9e222c1af836111564424452464f8b2e4a344f1805b00ae442c090c121108e113a010d0af00b6016401088f30d3a23f2010d0af0a86243402c80570c9e5004139827505d600842bd85a1118613f45158a9b95022a4e92c815895030414297402180424a32486c05b016a169c9a3464f95022294a04864f1ac602d42d3835e91e742bc02d890d11e62a0445294091ac619e446183ef09fa14b42bd934728092a0602c83612816222a536c5a72405243632490af121a016c02c8273044e19cc1f7844d1396112c2bd8879098e4f0a519c4c70c5d275602b85a102be4a340918e93215e04a444589d522c928ae02c8057072a0d544528397070e22d24f1c0572a4d0d7e02b835f02bd275e47e914112190d7e0ff835e93ab015c02c87b700b64f1470485ff2701193e3a190a087ff193c1ff49c78afe42c21c1c71f0706516a4c6c2272349152636685490de525be07a85370fb9259618f8dd292b70ed4a46495593aa278c2bf89d69267266c2c1899492570d9c2c8d2850b2229ba491c34b028e220cabe491980ce01b467144b78b7a130c9cf442b896e10aa483c7490aea42f438e80c4907b1c9c41e49019cea14fa067c3f70921031696493848187030c6af80c51995030e06780c3199d23be415853c91470644081489d862a0d62441c71f0a3b147c28e485384b214648d7451d8a3a00aa422cb21072e2d72420c7730c3d20b60ec8204904f03dc87f48258c8a076c31d4811a1fe541c33f480f8afe46b23f5c0b908ed1b765cc8c3517f215f45e446a198462f9c2ec8c48851b4d0462e41cf84ba09b20e5c665051a1b120e4d5930269070e0e581c90386073c6c441cb8d4207040e58d608d43355c6aa45f79cde1b122f7ce811dda0d5a2f6c18b0bd3147c081437f83be0dfca7b40c18182519a045c08b150225522c8ca870bc629822a6d221184d152624186b88a173ae49598d8289b3145c2b9445d94da15fc52e445b941228348a08a04859311cc164440b98aa31743528c4a859317dc2e442bf8a9a142a15ec06b00ce342a15bc4eb0e06127c06b827e851f0a3c439427f893e3dbc24d41d38b421b7201bc391002e25b401b87310e6a260c4a681d184ca09cc15f8274806f0e4400b896d006e258c27e838d126a0e244a9830b03a225ec817871104fe260a0e8c39103a21b944ad41d18722005c4b6803712c613f41c689350712254c18581d113061cc40e9897b0e221934465898883a70e4400b896d03a2260c398803712c613f41c689350712254c185902e83a30e4401b8963002e25b427e838d126a00344bd83f703a2074c976867329da25320e8c391002e25b401b896309fa0e3449a838912a60c2c13f84d8806f07441c88037071a24d442a859b1bc6150438c871d0a2614541b0894d1056179c12e8225056e09b213fc3890722254c1c689350c96074c4c4898f28da0e749b041d18722005c4b682c90a060af41c689350712254c18581d10c8e19743888731130507461c8803704fe0b242d6845b03a2253400b896d0a060af41c689350712254c18588550d9209e41468373073a263c3a1845d1306102c398902f12f5102e205841f272d116ea2b86191a8507461c8838d03a10b261c8896f006e0e244a9838d126a005c4b68361129a116c16444dd851a19949eb445b872a0e744c787430bf21dd2164c5112822058ca1c90ed131e173c8aa42bd87220e3449a91f707222624164838d126a0e244a9830b002e25b415e80270a260f74a27896f0a06116c26cc98f0e5a1c4222dc39104fe256c00b896d0a061d0c22d8770857b0af42cd8036857b0e4415e898888b7173c74142c98c9619344bd800d13050af61c8827f006e0e3449a838912a60c2c42a801712da116c15e89830e62193416484d909f61c4226cc74308b614ec38f882b043e003c1ad83b5076639e40a886448593263c1ce86db0ed10af61c8838904ca1d1c1ab835b027e050c2f382bd05923b8c7c142bd86e20af222dc71d063a) (ReplayFast.packedGroup 6 0x355c4ba90711812140c1b38a89070e43f43af8d718b9e1dc25d8c6a91ade2f8c3a980390b4e1aa41b38a89071a0b444fc8bb105e213f42978105070e058487e81e9073a0f2a6b7cd6f007232ac1b88cbd8b4e32fc4ea8cbc8783169c3a38265261e358491282730bce0c1474683c08bf7191431f85fb13a9357e6af8d70859b1d1c1328d6119ce0b326c4c5e306ae0e548aa4d7f880620aa6b7c0391ade35c26bcc19b055d35c698782650e8e358491282730bce359c182834da6620d326b3c7471acd35be6ab80391abf4c3c13287470b4e48941398d5f1ac22e442f390ff02c23a346b3c2e107a9358618f93e89a9b05840ae881b0f3235326afc511208604643ee4d579aae357c1c788ba9abf1aa41c78cce9abb169c0fc8cbf13a9355e01c83e183fe09943a385a702c2047c08a809599321a6a01cc095260e00e204ac095071e00e211ac1810bd1025645d8039071e355c35483e1199e1d1c1328273244a089c11a887f0d420f5417583b5076602f417e8367012a4e9c4ce423587c24c9411a83671ab70e747a38a629aaf0e2c01c48ed86ce298a01cc03911da342e1c3930491db23b401c8cf386ce0e1c54648ed807223b41c38ce386ce24ba476c8ed0071308e64c888291db0e1c3548ccf248e0e5491282eb0fe51f460a58b90846b165c12d403980724c3c132874719b608d2350c435237d194e6738c22846b00e498782650e8e1a84912827305d608d41f0c367145d08d61138367031e295c1e58395274e47042f3899c80730f8435487530d4243ec61088ed040225d487e8ccf06ce07c489d838d0de21bac26584d113f20f2c13e93a707320e6c15786bb0f5200e432987d104690f864bc8b4f0d420f843a38265261e0d9c5468cdb862a339c1ad8c2399ea04fc01543e19846310c61e864d07c2312436d8cdb071a22ea66dccdb18850f863a9874306ce2a3418a8ce719ea44ec67984c70cce0f841f3844a99b73fd44fe48bb86ce2a32350ccdb0d4222ec3548ce30cba198c6858ccf0b2e051c6fc8ce7286601e47924ce39aae0c546738ce319ea03146854d578d521d3c6678d5306ce28bc5488a631aab0e747a24d5384ca4a826a3c4c50179342e354874f0ea631045f185d9228922ee35487530e8621fc4ba836703e22a241c689f905e218b445d83ca913b050c05e46a199b62d3c3a78367151a339c67a889d18920e74053876b1816173c350851d1ad9227667a8ce719c60c544bc8b4f0e8633cc38c835d022e04fc19b927b113a05740ac810321a60ed42d08205032202bc06e92d5089608247d94cf584ba08e41394cf38e3e24340628883176a2f9c60588bd82da22f2673c24702b5338e3a3865d04ca4c3c3ff8b9104e5336e61186a9281e308266ac8211d0251b2667c3671511325e13182e88a33146464b4587899a413a1d2c3a527d90b462ce82d082cb161c0b244d98bea1362665c4eb0c89332613c86ca998f3f7c14f435f86be1dca65bd067196e40da662c6170ee1330e22b8503198305b42dc4cbf8c0a53f2451c13f114521d6642833686bf21d41af4cbda94602f265dc1290a76150438e83ef24120cda65cc1291bd532de0f39277076d32d60568e8e99671ddc0ec81749963006c14c4caf8c0a1dd2656c5d10c5d32ae1d99036994705840ae81f7029d1d8e18282e10ef1126612e802a80b709741274045a7821d8c091859d03fe1504322863f008a12642df805a89ef419c30284f69247035c04740218042248a4b7c02112dd24060108900920f008448348838042220a28ec0210a39031601080c491df008447748538042214a303c0210c0d1f7601087dc8f8b00843e245e78042179a415c021105501e6010807882570084095491b8042246a1e3c021078d0ac601082b085a3008416841d5804207521dfc021077d08fe010823e85a700841694c998042439a64bc02126390d46010835084b7008412d42a180420a82166c0210599322e0108f22990b008475a4c7980424a3a639c0212a3531c6010952a98db00849cc4c6b80423572632c02128b9317e0109426983f00848544c07804250820bdc02102f507f601081fc980700849d24c0180424eda27bc02109ed2f5e0109382979f00849bd4b9f80423dda5c8c02126212d0e010928092e300844b84afb80423ec2559c02123d92ac60109044953f00847c24a9b80423eb2515c0211e69278e0108fb68f9300843e449d78042408a05ec021017927560108e7880570084015490d804239d2484c7130ee123f633192cc91e71bbc3bc84ef872a0f2a26bc31b075a374a26ac1f12861134e2fc8d8283f300840fc42f9804211b410484d711ce135414482f909de134a473c46d041242d4637871305ca1dca26bc021017602bc05c84d691bb1ddc3b887150e261d0c2e38e550d890f5e1eb85c891ab1c143aa48c387ee081c382866e917b174494f48b5842a1b12455c7170e360c5c452c7731d7a1b1244dc27f1136022206ac4eb12ae191423180d51fae09fc44dc01d1d3d225e0228fd6884b09e4212488b872a4db243fc265104121d61728c6f10ea51521afc6c706be1b120b9c0210df61bf4acf86c320461c4c3b9417182e205cc781487d8dd6122a43ccc97020a07a403781bc90eb1c5425b877090db1974365486987861be2431d3af01ae0c121c0c209070237a2029c46d00a6))) (q (ReplayFast.packedGroup 6 0x302c1c3855711da0d9c2d0925f263e1e5c0ae84150e2a14540498a7082f3029c2a68c0b070e155c0bc858111d905e61c388ed0bb20d9c52b862c814f05e42a680a70e4a155c45e85d906ce2cec9ba8a2e917b0d9c59d8a628a9b15342ab88bd1a1515362ab88bd260e155c45e8b45184e0e7401c94a702f22e941b38a7d19ce33d47698bd909fa49542e7854d17fe147429781050df6171c2e28c1f0f32056245ec8bd12ce155c1b383871521259e45e855702f24c8c1c5855706ce259c2ec838722da24ba4b3c557070e298a45ec55702f24c8c0b7896706ce2d4c5dc8beb1522339c1c78cf512fa25a445e8c0e92d325f40f8851d12d2173c316496997d613f41e094490b89259e2ab80a702f20d9c3928967165a3d145ca49678aae259c1c78d5b145d259e2ab803912d20e747a3839d1b1a259a4b4c0a70e4a155c19c8133167105e64b48179007125a601c94a712c9029e2ab816f014e2d341b383871511029e2ab816f188230841ce8723014e1dac7a38c090b9e3f4c5f145578d4e05bc4b4855706ce0e1c54c45578ea605bc4b486a70aae0d9c1c38a7e8aaf25a41c589690e4600e40b781790d4e2e1c2d083870aae2f061b38a64970f1a9c0b78b870bb22f048b6895e97830ce45b84b878d4e05bc1b3838714c905e618d94a70e92165c6e981790aa2113c21992f50751024e0498d888aaf17648ff862b03d2131c0af8557089d25a601c94a70d4e05bc4b28969185e2e1c4c2838f1aa92e1e0b786a7170e2f0459d8d5586ce2a625c3c6a702de07c45f98581007213f492b8b8709ce14b41e083ef2892126a4b4c75306ce00e4a5389650d4e05bc4b4838f14fe28c48ad8a6496e31c8c09949698d4e05bc01c896917b629fc59d8ba709fa495c47c8b7092d31c8c353816f12d22cec5188d5514c92cee2d086538252194c201909092d31c8c353816f00720ce44b48b3b0266257a59dc5d922d925a659d8969073a36360f883cb249a44ea6b7ce1b21da51ac3cc90a502bd25963a481471816165c93d94331e4a37e44b28097235615d43e4843308a207f4a834d5f8b42113a6abc54d17fd353687684c3195533ce63786c699571444a4a4c2b81564b3a5d8c3b50766154244ec4f109c613d444e4b4f8aa21bea4ebc4230aa9154627184f5017904ce2ec876b0c5a0714414942509fa42c4a0b85510aa604cc753951292eb4c845d2489d80aa079c3f9c3b301790ea61d483ab01791f064eb86fa8cc304b45d84407883614ec29c84071055106e289890d1056106c2a045eb8cc217aa095c719025614ea2f5c7190cbe20ac29d43d583f6057a146c7dd0a7d05be9748039051a17ac27893e70b4e0f542279225086a0c0c4f1816f02bd17ae44e930f06ce17ac01c874704ca501c6b083d5072a529c912827305d60bfc1138b910f823cc43f9892d14a2266c1928975147d1fce76985d90fe522761b3930f00721d1c1328d6107aa0e54a53922504e60bac5c887c11139155e21181310aad25d68ec840d23c90a3681b83b325ea0a3234fcf0124490f56132874707a917ae01c8523261e09943a38d61294e48941398303044e2e44146869f072a1f0487f85eb0af620b40b045eb86ce0bfc17582650e9e2d3c4ba899b125a298419284fd0ed614bc2f583cb033f067c159497592ea1fce3f98928969f0bac44ec9370fe62a1a3e0c7470716206c1de814306b6056408f8bce8d3f09943a3869f06aa10d444e428d8d42419c81b81e7017900e63e0828d169e00e2605c5890a1e20747648d6529aa208ca198433085e00ac65a8a9b04ba09d25a7c36726aa2bee0a3859719ce194c67a842f120d244e201802a8f834ba414643c18a5a244c318428d80721aac1e086a7051a1f045de82d1169d1f0601c86a70d560f045f784fd0afe0a343a685a70a5a495c1f78eaf07c31394228419381e6064a1e0c28d07c20a341e08d5e8127098412e80930056100c3e0844c851b00e435386ab051a30ac5f78c0b130216040f8836726aa339c67a862d1956173c2e88bbd1822168448690ed15f61712655c6a70d562fbc27e85810e9a18c42969257098e0fbc7578c43893630f6a24844a98170e3c5a7c36726a914de2e79066851b1d1c132930f1ac248941398d671722179c746830501be0a342d082c982c2114429b87dc851b00e4355828d06ce2a0a146c26504e6089c91282eb00721aac83680390d561d34132836714b225d4146887f29320b224bac4fd0bb216044ba800f15030e547a349758e464f34211855085930d9c4d1818f274e28d201cc03905920386070858f028e50cc10181fb12ea09841aa93c51e0209d24bac58f13aa02f4300c433089d038608983b301c1099e2c781ff286509660a38259086e1c648e493cd0c02099c4ea940285931d344ba80390b4e0b243a188e1062a194c1a9cf8906a5194e67a8ce70ca632ac015435380f61132164c97517ce31241648c0b0bc642cc6798b4e859325d43a682c9070e2382164c9751892355c4bc80391ade169c61e8be7169e0e746c68367151a0b445da857f09fa3fa46218a8104c20d4c0ae815f040607ec21e82c901792a0613a82731e622a046a64d8d92ea00e46b7874d0b4e30f4470831519ce33d44418fe91886198c1ae86531957045c0ae4bb1823a00aa1e0ccab078125d601c86a91ade2ec4620874317c6) (q (ReplayFast.packedGroup 6 0x1ffc01e8743007200840b782830476169c84483b3075a2754228844f0cee2ac4202828501ea32cc9be4283807a00840b78caf0ffe169c139826113aa0eea010ccaf007a1d0c01c8021044e0914125823b0e062ea418f813f06b20eb414183ef0cee03d438f815d09f615ec1b3818f0a5a2fec4ca949b14b10a0e01e8ba9063e1d0c09f8359075a0ed46b08261004e00e46578021049608ec38182450ffe19e438c86471afe267c081815906ce063c14187f1126d0a0e8908b2d01ba0a0a4cfc039007a32bc010824b04761c0c12287430ffe2ea418f8d6104c204fc1ac83b50cf235fc32383ad01e60d9c0c783eb126f24dc35f94850d52267c4d14ba982f600e2381c743077e31c409f8d6106b209ac5d88702804332bc3ff803d0e8600e42a6827704e60984010865902f604fc9ec83b5194e2ea454a80bd1a620454596815f0af600e48d2803d0e861ffc2a680210e3232bc13b827304c219640bd813f27b20ed46538ba9152a34c41f78d0a9a6305641c882049a17041407994430a660d9c49b8a5114b220e451c4ba987de2ea4746857b02b204141b3853314aa1aa452c4ca7a3160c1405780df05050086139825d194e098413b91a30cfa1c7c20b80211f12147474e8e8d02b12ea613b8e8d02bd2a5617e8276946b0ed48494a01aa1e32f23ffc03929ce1ffa4cfc27d146924de0c78a770d52290c22b8a728fff2bec01e89370ffe00e249bc9670079221648d92f301791ffe0a3927b0b2e057c97087ff082e1014639807913c607f413b95070cee4dc23ffc597028e4b840af927b01c2114406e84f9234a34c450083b504091a5e4ad86110c3a186ea9480bc87e3051c34b403d807200f4a73836da47e0242108c4131bc61a0428981d58a2a2e92048c4130b4224da01ec367007200f4681824901221aa40ea87ff14a9075601e8ba901221aa401c803d0f7a0fbc681824906ce186c4e38a64812300e401e87bd07de340c124809106ce186c1b68a58807b0d9c0488039195e00f40ea86a9181229520eacc0914b100f601c8c0900720d9c657803d0d52186c3f68339031e299454c86cf0afe13f40998a7f1ab2169c8c58451133e131c874403d807202441b3821103aa00f45514211812200e41b3861b07de105c108836d938e29a2108c2491b0900f601c809106ce186c0ea8a690afe0d9c0c780910c3629a427e8caf22ee00e454a87ed067200f46858133150500f60c7864d110a221c523852f0e221aec2968fe9007a0db410880e907e24cba0eac24919ce37ac08b81d4952b302454a4d859bd619ec08b8c6a9aff2e7c6214ba980721ffe32b87bd0e8e099484e83db0ffe2ea26bbc1ff02c135ae2bf8bda9a6319e40bd813f27b108d608a82349a171e8420784e51879329e38d831f156219f253bca47031e115c53b40f78cae340c3de80f724d2259663c86c28c37051c3a4803912ca092c11d80e124f6165c0af82d3120e35ac613842f03b62f3c03c861b20c21f2461dc67708a125960a3809101c2165c13b827302be0984746838912c92ebe32a8d52975342fc5d2d269049600aa5a9c90d083d28060238115187524de6bb8fe2913b02b405d84f886970d2c0ae40919bde024220fc82b1c310a3600c841f174a4f8c33c87190e260a3208dc11b0a7d024604881f797b200e207bc65726e10246048803902f604fc08a94a702b207dc2a8838b1e4a2272048c03901220bfc12282768123024401c817b027e2d4c01c817b027e05640828c09140203dc1b389a7150e292c49b892b83e241a207bcba9012232bc01c83bf02f6006493480f70cae03143f6803902f604fc1df801924d2195c0628c0925ea1bfc36193db072a0ea43b5847312552ea607b80390cae529c9348b8785321b12048c039077e05ec00c926901ee195c06287bd181204fc500833909c62cac22280f301ea057c423875301212dae2c1857f16d5024600c8091248624ac6988ca71b0a44946e640f781ee1bea5a9cb530dfd22769ed870281ef00e41df817b195e2e1c6bf8a01027e009c263920b113a3f8c0ae815f07de041407980f703d2211c2e687530c6214cc5d38baf172649245d4489d807205ec0138a012416529c2a884c7195e1fb409f8c090af6111433c871927b20e5444e81df0b9a342c1b385910c562a1a6bfc13f0e924c243e1851b1ad609ac9fa4b87807205ec09f86810cf64f645c38d5b888a1bea685c92b0ed532be91f803898e32ac461dcc6b0cf12f6620985a117b1309e2cb94bc8757050c1d58354965713d4222816102ba32d43714b29965216045954c21822a4df25cecbaf0b022e72500ca0102f5156e759855b26bd28067ed871309ce46945008d609817512424e4c09862a301a5ffd2b500452f669f186790e32196c4774ba58d0219ec20f8c6a96a72d4c9ed4b8784ee057c5a9c303105901962c68064965b02bc05c820482df1d0c1da8cae808b0e2c0224093a082114201cc039012605bc5968b44969b0e748f34b4589e22cee2d383bb889e11441dd8ff6965b0384049497d8a5a2e5a4b4cf571875024e01c854d0125259e3a1895b0c22246c38181b709ea31c245ecebf26e1155e1d690888a9b1d0c3b98bb10df505e62c08583172d024e2ab80930a9a2cec98240a78b42386c6bf88fa8127155c049854d16764c92049c54d02f2048c0b780a70636) (ReplayFast.packedGroup 6 0x2e742c18be082f3113c2288431084102361d3808c819f26f4a92408da55e0a3427a80cf011a05e492f8ec91fee357a146c0cf051a02340bc925f008a3b2409185a1263e4b8c3cb87d30e2a1e443b88e991bfa185a0bcc08d051a033c2ad8bd902f1156e69e8b4482f302344a78179015e1ada0bcc021019e0a34046894f070e05e435b4185860605f6a8e827482f313d42d08a1b0f2102360bc92af019e06140bd81b70032156c97a80bd011a05f22adc4e7081e4ae422584510ab651220c2c28d02f24abc356817b24d206dc14d888506460ec40c283848d5b05e40bd8833072505e60678939019e0a340bc8f6d168905e614680cf0042253c3568387143625d435381791ad62e9a356c94f070e033c146802111f2286c356499f8e0e1ca4392929713462b12356c02114da1a9c4cf86ad07ee2cbc5dd8ad521922762536c02106ca25045618b0915c62b4c4a289b316162abc27e81f104fa462429684830c61286e3a086110f72246c3b88275068e095a356c6ad21624cf23dcc5970f724f2a4bad25512e9268e92b8b088fab1c944d1428d94361f54010874d02f620cc2a5411b851a1c6408d8c6a8fab1f541c78a6c815302a42ea916e95571c6c18b8319156219e2536ca1b0faa29b401080cf02f6009c3f8892124320d048b9943694db286c06784e7081e11442cb8c4292730e3c49c49418042250250ec59726b5286e3ea838f129d27c68fe926508991f566f787d4929f033c49c494195fe1a9c57e47d58faa2f6406792f50faa1adc49cc0211271205e2739021081a30f47da47d58ea61d3440b80210faa0e1c2a547d592821d3440b80cf00420e1c919825512421a9c981817b0faa009c5ff92192492173c2ea85c50681250640b94d9019e00841c38939a6061a9c490c36506ce2872488cbb314a922a657f858315a917b619185ec902f1d4c3a680cf0042205c2a587b50d4e548441ac83302f5205e40b86fa90670c6460348178042033c40b84c706ca20cc7dd86db129244ec5804833811644eca7c48178d7e205c1b2913b128d205e263928b137a1afc3b5862716c51ed61b28b188d7f0d9457f46ad86ca2b922b8c517117217143cc91fd0ae1034e20a840317ad033e06780d3004207de76481230b424c7c28a8ca282671a748fe86be819f034c99d80d300420e2c1cd875301a61ab40679053217e05ec1f7840504921fc43a6802103ee48ca067c0d3071e1ab4069874d004248cc9818255026650dc26383f70c6214cc06781e9020a01bca6592828e9f098c2a846bf8b8a1c5488d46ad81a60e3c3f784e702671d3401087530e9e48cc2a5825528060d940108133050917c63a284371f4d034e06990bf0f6a414a069c7ef01a50e6e833903703ce1b8418fc3b705970b8413a40d3863e0b2c01080d306ca253a069c2cb0e46034c010875306ca0e1c4a289491222250c49c808b1c46456c9de827d0be2173c49f816318f6250422994da85970b2c18fc0d309e200841b2831f05a2500c2d3845115ba2bb41f789c6863f00841b2838709e20b44a01831f0602223c9b4839d154e017c55442cb81a60e1c35f875301a61ba4010836507360f0c1e486ad04ee089c7ec82ca8d5b04a435646bf8042034c1c382eb0ea61ba41cd46b7825216840b0815d03ae08121cdc36507360f2c0f88b07155a2c044d893bd04fa35e21cdc683078a223c4d486b7163e22a455c864b04fa0e6c1cc86bb0d7e0abc0388e008d6f0e74a7c91ff2276302455546ad8b421bfc29d85410bd61c54a774455825227c218fd02914d90b2e01082cb135a2aec56b8add00ee018439186b70ed10b2e01087530e9e0b2c18f8b0b07ee495c3858672863f43e458889b30ed201dc35b806085972b048ac863081a7008418f91a729ca414c1f790bf044e1a0c37486690d5a20cc41a88171436063c1b28a11124221ac4338991144a01dc3918491246e0c9403080d308ae115479682cb216e001c3b44a1b804232bc18f90bf2376089c010874d0ea62fec919431f86ce008489b831f14360d9c1b28cb292271d14287843729aa208c0df931b122532ce0108a11132200843a98cb3144a419c27b85cf22da4662659c0210b421d4c659919909e23e5c6a18f9327ce113c21a8a9a996707c44bf8e231c62058c2e790ed142d32be3a683630271329e080824e8d6f1adc9184a1b943631c601091c494370d9c50d8021226d286e010831f06ce0d9450d4c09898e500a50dca11143626441fb904f098e017ca018a1489ef40dc83381e709e213dca164bfb8216467c900431f863e139c2068fb508964764759431f80421d349198365063e00845fd83ef06ce063c7b58a1a97f71fbc273802108a2112c2bd843706ce289450a8b710602286218fc021063e19b61b38990863f008418f8921045a251218fc0210cda139c18094fb0b06500c18f466d804219b49814ba99f121082049cf8d0125268e393872915c9267e1b28ac492cb0084a624937820a069a1bfc5f906fd1ffe3a685648acf159c5af437f86fe1dd2381cc0f0ba22faa33bc9b3128a413c561431f8a5a14cc27e810b14290a161b38a1483ef43641a0403d814a09d201cc0b724ed00860fb803d0072008432b8d030f7a468c93486570e860a1418f871f027e0d649378ebd10e50a1632b8964804300e46048020850705241ac4021995e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6240808d08a2131c27486f905d609dc12393a901121d746548d331c760a9c03e475d85e22552309c73f0b2e500c26386f905d609d43ae82630c262e7a48ac59b011a24542bd859712731d54393872924f22b3455e88c315c524562cd808d0222244c1f78451089a10d427c80ab01ba4412489c7ff0eaa1c1438387270cde14b45ca47ff86ca156a088d403203e131c37c82eb04ee044412384208d6f0d1c3b9459b871e0b441a7c1290b4205740b081d70d6e036c06e922504ea253c49c94031abe514c1a780a488c3166c2728399881a11420fcc415080619840e9c90d1c3104ae12f8272811b008404686a90256074c41a892083a7074c09581f90a6e0e620e9c08d0d5200840e984611241074e01081f906ca04ac23081d32562156c1c5808d18e248640108367001a264450a8a0f216209f41f792ad1cd1118641a812a83f32f64095c365011a1aa4355802116121ffc2d3812b073207fc230930282571ffc1b2808d00421aac3548b09161607e41688ae303a64b8c710931f02562b0c57884fb26a62c423ffc365011a008435586a916122bf43ff8399071e4c0a3ffc913011a00841b286ab16161aa458487ff15c64c040948455010a2bc493f8ac292270d9404686ab0042160c2c08ad303f22b8a3ffc50f2042162448a8ac30b9e40b20fccec90c52074a095c59b0256304439f93fd03f1180639f88828a6f24cc08a817a811b0234010874d0aca0e3c04683650c02008461e87ff1606252c29b8455070e244c57b8ab528262ba2300c08d00421d3441a856489b7165c26d86008fff1ffc1b2808d106a30f4168838f073125e6094901292a3114450e84208abf169c272855e926707fc3be483797862f2c4ee903116611fa6182817c8de331243538c528adf140c2f1875e8aab16242b7450187be10821ccc1d3285200841cc85010de2169c010808d0a0225e435580210ea6155441b45018b4e4d0c3a2843728061fa47d9869919324f4c8d480490c6e1402378c3990b4e1bc248ec94b130e247486489508de31d4c0468021078225e42aad425216204141f7815d089a04c44eb43c186ca2ba21ccc1d3285214dc355802122a214dc35580210732500c263875312650e6629b808d14da1aac01091d112f21aac0e9802112661bac3788d4106ca2bf457184d1099613f471a81f122da041c1e083cb0bb60e1c2118aaf0aaa0e6478d493386ca44ec57e4537811a0084a59808d1266500c5cc897928060d94046802116062ba45b8916d0a6e2c8a4bcc36515d924ce263808d004224cc1b28bb292670d9489d8b0283a7074c01087ff0d5224820e9c1d312662b841b3821100424cd4a0183ef06ca284c4e38a14858f0b1c354948092cb1cfc83849338ffe1aa4010892118121ffc1b380210ea644dc1b2802114322844429c4cd2275157e20784508ab7157c2ad8ad08abf160c2c08acc89172c0c2c18ad883a7074c4998211144a122c49942c793021a9c4bc41d3926602344c681d326aa0b1c3548bd915110b1e046893317b2214a0e9c753131a24cc16380210abe1aa44b281d3204202420e9c4c706c6251c57f8ac5136a2c4c31591150b9e115c0e98af292cb1aac35489648abf26342af8bd91265157e04680210abe1a9c8ee498d926646ec5704933811a24cc272898d1442302448886a917c128864c6893309ca131c6858a210d5229fc89d8930944302340108a20931b24cc2728d0b00422f9c35486ab06c62fec4c68b0897cf0234010855f17ce0d8c3538227234a2c32685c9331813469c570493380420d9c89b8367144a24cc7b687ff0d5230246858d3194aa15fc5324d0b944a3db41638ae1217e089c685857f147232cc4ca4d0b9476265c659c2f1064930261b3818f0042289449987ff0d52466c263874d0e7e48cca1b907106823fac22b8c091cf5328e2bf8bec989b2b542bf8ae492671ffc35482c7144a131c1b3818f189a24444998ca3124e160c4964ca3994628fc528904f16f632be1f79024994715ec2c185811472293488a916908ae293a626c367004244dc1b3802106ca131c89d8a18987b008458686a716292fee1b1894715aa22a45fd4be7a2620d8c5818ad90b062fea512c2c70ffe0d9c0c784c700420d944c892c514492dee2c18a778afe29823ffc021011a1ffa4fecb7b12f2413c4fe496987de23ec53b4853a6aa2a32421cb030b022ba23f4c74510a5122e6088c3d1a7a1394263808d0e9a3abc3f483ef10861aa435589690915210e04680211a7a1f5442186a717ce4d52608c73f0ee218144ea903705ce1a6c34e8719087e378a5f3cc4d18222c545f38bee987b17e40e94853886e06fc98d8401082200ac0a08852981306742464c0795a615fc5714be78a0652725dacbb50afe2f9a5f0ca830b0629625d9c02115da160c5814b9d8e4e1ca45744a1b8826462a3f4c59b1fc6144c6f142c79436008457087e9048a462c40282c705ee460a163d337058d2d8e0b080f102bd2c661848ab4943702340068a1a95db008456c86ab15a52b860468a1a95733ecc6424a6d97321aac4ba4a1b80421d342b286ab260526f62c488809347090c11b8832929f105449cc5a108a11a6e34e91350d3610fc9a74047882a011c2a04833921a1e362d0853b0b421e3441547d38d4e033a3cbd1e11aad1ab653e858314a5156e2bf8ae0851b) (ReplayFast.packedGroup 6 0x54046905d07de0d06272933481674c0c2ce874d20ba0fbc0b2853911f60a1427d83411396115c74185652092173c2f1892120ce152a032c2491142384200ac065106a019400a8365011a02cc3f08a4520ba0fbc24887b50af6160c03e89b1115204842fa848a8f6b019404684910eaa416483287070e42288429781050b2e0e1c1c7807d02c20bd43da449180ca023405983650fc229141c3905d07de00544d68aa904fa12443aa807d0af617d449f47e1871a0192059c06514220052032c08d0e9a0194059825512c248cc3aa87e10e4a0fbc8298920816701941b2808d0e9a4c0c12a923320ba081c1f787250e4e2484812828480cb00541b2808d0e9a02cc03282550ca20a12075c5810ea902ce00a83650e9a09540758581016503ae9818365011a41743aa83ef0e4e443c14240b3a0420a1200ac01501d602cc41a8960816702341b2801501d602cc04687550e0e124429781050cdb2aac708449180fa4a5a059c74d04aa50dc91982070fc24164392872707de152c49080b329ca40942b28a19135d03ae00a8365011a20d407542d587de1242075c74d04aa50dc05980eb0af61f6c209879f02720d042288457098e123403b866c81d71d3482c90650a962484a728565099a4b9c1e486f881671d341d3800d0aca2474490401586ca023416a80b31272150c522864b2012417464e89b3044e00fc1c387df1102041419b830700fa24ac3a88a250e22225455d89ad01d60f4c1148ffb002924ae4cf875491030b541b2808d110202cc52289b3128a24ac55d8583158124aea3b893d15a224ac4d64a4586ca02343e5807d20ca2c224d9c38d05a92516046875500fa267a49cc55b127102ce1b2808d05aa22040948387071a02cc4a28afd158626cc557807d12fe2c240b6906523f62bc2059c1292012417411383ef01660cda510c07d0fa922061c782d48fbf2aa45568aaf11862a9a3e5d21f15a50b560468a2106ca2914046874d05aa04e41b38255286e4c0c0f8899120ba01dc1f781a70b4204140b088810a7a05740eb945285ab0d94522808d0e9a0a8c09c836704aa50dc98181f12012417401f83ef0f3e16841a0845718f647c473682d50416285411988810f9604143ef8ed51ea9291604681f7144128962c1852b20ba477a510c74d04aa50dc98188c3246528662668e72942304a40424a0f8b9e492a4fec66f0e1614c24fcc57f0ea927ce2bd889b87de17d6273845088c7164c66584eb148a255c101889b08c515c62fa83870ae127ae2e784c7254d25863a682550b0648ca24ec4e5265218ec78b85f912c212724eec9e10afe27aa4ebcbb90afe2faa300c6550c011026204841d005526e62d391a7081e1e84272896a931b2dec526858114a1261e73989f89303246c380496ba89211224b0ceb30891253e27b8b449297167429d816102ba14540fd814e8f3702bc3cd47d98ba21f6249fcad9250e2b5248ec6cd038d24665748ae5024226ba48acb0d13660484584491384924692479c2df04d10a2e486828b212d235616f8d6690771c9c41d478584261e121bfc71706fd210e1708e8c8fe3009c3f8483780d224623f0c5830fc10a9628b82a48f0b006ca8a4763a79254b23a7c06d0f091a7e49091268c272584a12896a80fb0e3403e45f18802032a1e0ccab08f202e44288d4c86ff1c741bf943887373e240dfc049084101f6a1481bf00fa0c543a3826506ae0d6c0f1839b070e1a7a1cdc74704ca0d5c1ad81e320ce187434e84c525ea41aa0dfc38700fa37bc1cd808d0782184c1e0807d07360ee43a28437280606fc98d84e71f660a7ca0184e3086e06fc2cb85f102c2546459581fd1236325a2f8c745086e4c6ca018597024a0b4c62f85f10e9d1b8638e85150a262e4419b43c1871e0d3a088c6e125dd01f6270838700fa1d8c42182d1173a02343aa8111106e15fc1e04843973a02343aa836510851d8e03e808d0ec610dc9549403037e191c26384e507de19bc1c789fc8ec718a403e8387011a23543b18307122a1d544798729163626e455a838f1fca09f41bc891d0786067415748d5811a4d5c41b820712251d8e314807d122a02343b1822711a924561b2848a906f20dc56c491393e630c45818c3720622d1a479c7550e0e1ca42978ad891ab1d3419b94cf020a1d543d387291fd62b623b1c08d11aa023433891d28ebb0e1c35bcf0104d919de1688acc8b37131c37c407d80fa13863a38265261e336a165ccf5005501f61c7838700f904461b88cbd04c60b2c81b407d80fa166c046811109c2139499a940307de20f43aa8365180e51849f744e1811a01f42d38677266a113426384f309c210c437c82eb04ee09d411c824704c600ac05e81fb16c519de2cd807d0b4e0fbc33b84c702f2091c024827704e6058406d8263060919de04686f905d609dc113867506ca19da088c07d0b36023439f83710b4e41c435b84c7266a113c0888eb32652080c13f46b78e7e1be417582750d6e419a088cfb30e7e04440bc8247009209dc139816101b61f143b14111898e10fc37c931b05d609dc8fc8c8480fb166c046807d0c26165c21b8745280604440df84930d322eac85e91a90be21e649da8e868c2720f43ff87548223165c088407d8e7e166c04689150c26244c1f7807d0af61d54393872924f224fc4d792bb22da44ec0f885cf11e5)) (q (ReplayFast.packedGroup 6 0x29141c6838f070e045c427866516461b0c4508b351d020a4ca43826d1d1a1c7c7e8815f0ada11223e9cae127361f4c2c1951f15f914d619a8333148a0e1c1c685350b2e1d2c08b8125109e00a43328b230e3e1b0c74e846d1f862bfa427c35d16e11f4e57087d301664e6a29ac3330b1204b408e85350e96213a522c38d070e2b3400a939b12322f0c8128a44978700545068b61802a316c5b090c916492b3632e8387071a2b345d58275107b3a0436247a78116223c9cd9423107a1e9a5d5c65d27592b365d5838d071e0cdc18c865d159a09dc56192a916552eae1c38bb9071a0cd41c7801527360ee413b827327622b0c1318b31060a02bc5d5843723fa267c61583d697774ebc1824bb9871a0cd409583870cba09dc5d9d3ab0d892eae2258b9d9fa209da5bdcb7b066d2e569bf9104966b1b147408b3504d92dee38d831716e32e1c9d785f78bee09ba29fc6e10a7d2d2e4c48953123e4ef44c74b47827a1e6449f4b4196a209f44ff4ad39ed62b4a566ccb515992cd69d78b31a4da0c1406f84a29657053c0ac4b23817602bc3628305043609b2585cb0b164d2c6e03d8ea325a92c4e5e28bcd1fd22efa588d1f118b52c2e56489d121922e22583cb55140a313c62a9031162d2c0e5e28bbf0db62f32580d37316c12bc682e8c4e89232f142488b3295db2bc48bd917c8cbf197c22746998896197e44e8aed02f90fb632f83ed0d312bfe22584bb1fa222740be446b8a66415c296420f841e11aa57ecb4b072e2c1a57bc6630d852bd69b48b4095e32f2c8b18bc69277080c0af491d92762472576c0df06091f365d68bc9099a2d9a1f1d05d177646345e1423387c61b0a105c365189900ce01980630f1e1f341198fc70416383c7378e2a95a700549cd8ad295af3dac56b4ae996a2311c6259363187d2b9e7f58c0c95cb52a45e440cf819e1f4c6444ae3862e23ca570cb35073a0e7c5544add84ee2b1c1394ad981ba1e42479c27711e609ca522d33314892b5e5e28b8925b22fda56acc3917fa2e3c1e78bcc933f087430a8e27133e4e1a569cb51161e31141868ad2956b0d943e547a7967a1e9c05185030ebe154c19f8ab495a72d447f289fe8de34ccc3b4440b8de2102a566ce8d04ed2afe05b80ab157d1f4e44787d327352b2e62a8c2d0bb22fc2563c2df06092b1615a827484d302b41344ac3816e02ac1824abf860a52d255ec6c51d0209b2557d009223e313a555d25d0a5d2a9e33a8c8907ee2e0a544cfc3089129b693e8ebb04e929162d4899f144b30cc2ec8bf689571b745e48c4709562e2a510cc572012311a50cd0090cea43c464483f7177526de21891f88de31bc435486ab18811e5e05187970d562fac7ac8c0e8f2f028c35587969367227422449b19746400c5b349af88ea513a4d5cb211316306c24b8b5c933f4ccc3b54979817a275421a844e92c314cc5cd8bcd12c62e8c2b78b32929327a44fa93c3141911ae23586c8928b1624201842f0899110e2218b88927f4a442e34831971620c4623893987ee2f22381c93912761a948f08702927702a460a85d117e524e648e86a51aad24760548c2e90632f2486c8c1a843b45e410e88310ba22ff2221cbc5189e110c62249199412315c5ae8b212062317248ac07b0ae9244e32e8dfb0a3200aa1f6c71507d91ed63da8c7d0d0e3202450c35d0d891ed63448c9a8d1f1f543aa45718632053a27cc533178913660a9835a817f1b3c3668bf2814702fc051449184fa277a051cbdd186e178c05140bf97a602fc051448b81ba13e2221c6a5090d0c063a48593028e1362142c64d0db649242a3868e83131d0c838413b9cee326463640b382761d5200ac285106a00541b28301158e0a1458580b30eae062404682d100fa2b5c5898f63071a322485c822707de110c183888086030a141b28015161602cc3ab8b1f011a41642bd8cbb15ae01f41fb90b9162502ce059830112260a12180c0b306ca00545808b0b050a284456b858300fa48ac58940b3816620d414240b3802a0d9456380b312922c040468b0b11862b5c1428129071a26dc1808bd115ea4fe44bf430186ca0054142808d16022b9c51080ea850b005490c40b3802a0e3c426401581660c041428015011a1d342b28f6d0a961c8c231c6cf0dce16a2142c285016720d405943019bde0052142c30106ca02343a68285092248ca180c015042202ce0598365091601f400a808d071a37bc48a40b3802a0c0424580b306ca0234325905d20120fbc113838f0ae23db41c684630f6a2204183844300fa4a2a221c4430ea9220619b812501963f5c99447b5935a2b748e18ad88ae3122c0468387071e417400a83010b2602cc1b28571002e3db43da83f713562afc553893b159605b49de47b595762aa44d68ffb159d0c0624580b306ca023451088a11102122c51080b3002a0d940468755070e0e3418087b50afe01f448c47b586ca2b643da89ad23862b72440c48b144202cc1b2808d11022286603875491030d942458a2101660054046864b0eaa41742bd83ef0fc22aec03e8c4d0a922b6427884508fc315fc1fb8abc8f6b00541b289ad155209f403e894f127d122e98180b30e9a48cc00a8365011a122ca1b87b50b2641741f783e08f6b0a14248c72713f1122ea3b930281670054059812912f2252a059c01506ca023498180b3286e) (q (ReplayFast.packedGroup 6 0x542b6842d0a321d5438387250e524a5c2968201128e1afc4da889f162a2c245798feb07ea0fec89d916d03e24aeca118107099613442eb93f105b608a4781456d8d1e146628c8365161a1aa458445198d561a9c1b28b1487b32a741ec8e708a1b2ca42bf8583166d0b1e1c380d300621434a6782c70ea21d4c1b287cb11521f7c324851928ea2b3c568893d135a14fe0b6897e8a332aec1038ac0858f1d34163892a8a1b1f543a687ff0eaa0b1e75782c706ca25044298c3c89a71bf437d93ab0052093221dc741299e0d7e1af877080a717e442a84d300a645321e9c3d30a1910c6a7c8afc87db197495443d984f2058c1ec4333988a2df461f8c4b22e63032198cfeb0a660fdc5b74141a50e2f1209ecbc513be2ccc8648ada819f01dc157408f81be2eea026c41108a100c60188249217e043a018c0311bde00c447c80cf01a60e3c1c690af00620e1c026808f002a2c4c3818b070df62f0c26386db21ee2622047c031009a1bf41c3808f066a091c19880e7856a0c0c37d86c50d8e2284271853f0e32198c09e80e708ed04ce2cb94cb2a320812047c0a304e6045c0928e6f114101361c383b9071a00c406780d3215e00d400a8bc3009a08e4198808f0e8a2ae4812408fa752267c999876b0dfa173c1358132809b0e1c1c68031006a0e3c85780d30772033c00a827704e64ec412f804d1f66023c19b871d0e3605044cf944f0df626dc905414188760502047cfb3071a0e3c1c38333024a108460183df0a3252544cf404d806209cc12f838d070e00d413b93b1071e42bc1dc808f178600545859025133e4ccc3b586fb0b9e131c1f68337009a2bfa1f6c015022e0494015851d08620fb42e3844d08a6058c2bd848d169601dc4a440cfa15e034c01883872736005401a87d3019e041411380a2806b0e341c38035047204aa29fc2fb153e322c36342ab8bfa26020a0c27705d6246c0a28a92821f49a447940e7830e040a051cae3066d023e7be9529011d018e6918e28807b42e45784035a8da00ce9d586fc80630e1c1dc838d071e0c9c01a803d01463a442d3803302c205743cc8141002a0afc9cd8c911aa236fc01880e700c61e3c77a810f033a225c6924141870e0e3c05185a7006605743cc816103f6034c01e8835006a15b411c8247058a07e47d9814101fa139424f8de90c76119c30f4033814608c4748803d006a0e1c1dc838d071e0c9c19a8049022e02240528015057e4e6c6488e031a4a00cc15482ab1c564ec472240a586ba2eec2fb40a3807a0e341c780a5066a028c29ac17d02c1028e1c3838f071a20d4857803d014a089c0678331048e08e419a8abd0772165c05140a5870e0e3401e90af157a00d42b68049022e0d7405240d382524c4c2d0816102ba075c319403d906a00d41c3838d071e3b0401e85a701a608c456e8335048e05840ae81e903f61e644bc80bb04c609d417582b50d3a0f6c21b843f084218ec30f83d9002a4e6c1e542318b4e529201ecec1106a00d41f7838d071e0e1c1188227007a005448c939b15a630cc4c48a0707af07c49f8403d84620cc41238239066a0e3c1a78835006a0e343df83dd18f2108424983d7089e05840ae8cb51d1a03f401e43d7871e0d3c1c3838d04621efc41a8247006a0f74210846d047231e419889130cba0cd41138ec1064e15ec3d383d7196a3e6c36243d78c2a0ee40ac879901fa1ebc38f821d0e421e5c3aa42319d820e3c1a78035071a0e1c56e827704e602b405580df1d1a097c7409403220a15ec11883370ae20562118cc2b01560fbc1c78387020a012408b907f19321b241eb801512c107e663c835d0d85034e01a840301a607e411c83370256198201ad0af006902963628e81158a09ca01ac0a504620e1c1dc801527360afc726838d0a6a00d419a93a90a7e354471584910a56169c72e4035814a08c41c383b9002a4e6c15f8e4d192200d429a8621064e380c2d38063006639743c987f90b0a150c3788b6084630e1c1c680a504620cd419882390a6a169c0ae858f0e96223c3318fe28b1f169c1238141172208ce1ae8233089908c6052856d0666029429a838d070e08c43a585a7022e0494440884f0052199459186c30e3e4b5423b85bd08921b14a7e829313a908c619980a50a6a0e341c3858f1096045c0928881109e00a433283450d8502965228331070e20f45668015273614d42d3816102ba11340f481d720f202941184a45871a291429a4aff936e2f5a566c38d0a6a0cd4522c27304ee098c56189d5266920f629a8bb9071a0e1c41e83310b4e05840ae8bab089a075c13a9079014920f632e883d04e514d61c3838d148a14d455ec015057e1c0e00a939b160e3eec5e145358e06291429a838f0ada0cc455e874b02c205745968cb50dc64b5406e8446957b291429a856d048e08e4381838d071e0e1c0b0815d196a05041ae8b868e073a2c5228535070e0ee41c6838f0b2e15b41138239048e0cc406780a3814605640beccb51d1a05f2051c74b0af60c9c3cc8155111e1c641ae8b470c2a1ebc10e80a30e061a3a3d7cd4f1bca36ec3d78c8c911f2e1c38f80b728a5033e067888e8adb0e341c38b7a8a6b29142b6874b025214d419a8333071a0e1c08b8125109e00a43328b230e3e3f0c74e8449216a3f4455e456d948a0cd42b6801b11e515b629a83350666) (ReplayFast.packedGroup 6 0x3a04a2a8c6f00524c240bb8520820f041c03d80310f72184448d86fc820f041c03d8015070e03b601886fb047203b41f1847106be082c3898af709a61b12238c4eb09be11c436287130ee6527c3b844719f363af405b86170eed0f8e1c783e308ea2bda1f1c6fb1722045c46e884702c103b637d81b111f20d7c105871315ee1b142388f9b016e03b475e877684170d7c126959c83631bec97a86fd02e606dc64582b50c1e2424362410780f600c400a8387020e006c01280290cca22843618e81052605dc47c941d08ee46d43bb417791ba11cc3078137923609b2083c3870062041c19b8125022e00cc45041078e2e1c6c452407b820e01ec09b80ff8af6194a03dc10702ee01ea054c3150eba0d5a03dc387020e339c09b857b062a02a43a480f9028e1b8412e890700f600aa054c107004204dc07f850103620f8c054857b0416089c50c8ce7071e0d3428c808909ca100460584468a3308e4673802b066a17da105c107004204dc07f8501071e06c41f180a919ce0c546f58271020a045c015834d041602242f843e3976a275c2eb85190afe2f8a105c57b0ace082c263859b07de0f8c82e918d1945082e105864b0c9239cc501459b8c8a18ec22484c51f81159e3f687af0ace166c36d8285167a1da22cdcc170c262fd42b78b588acf316460e8bcb0ace39ec5c6420b84161bcc57686cf0da251d45c0420b9ce627720d8c0ff036208e4083838f19ce04dc2bd851d04162e44234944f18f247f4226420b8af61b820d8c1070a02082c07f8ce7071e04dc18a8deb022e06c4138c25d04e22b0c9d88f01001e08920d8c57b00421474015944f08d2114c8fe846f07ba06c45da89d70892131c2eb8986836300842cd857b004208c422484c70bf602dc13081b104da171c17585cf0df21ebc3818a0b2166270a3d7cb8317de017c5de47038c921c0c859924916b11c0e62c941516bd17ee05e81fb0bf514061c38501020e0c542f78743026e15ec381823904ba37ac984835b06ae09b40a881e3060a037c057864519891c0e08381370af61d0c3708ce7062a00ac7c4807b0f5d17be3a183b31e991406083838f19ce1d0c07f81370af6008418a818908be25d45cc89550a0211a42f782390cce220a2f7cce7071e11a43a183150bde37ac08b802b04ba0d5c136822507662cc432383ef0cdd1406178845f19ce0e3c3a183150df2131c50c82271bd61dc430690eb25aa0fac22485010e3d03fe1c380fe8c3f0d7406240ff81fe0cd43f040ff8fc208e411387cb020e339c1c78703026e15ec01080ff0bee0d740548b87172202dc05d820f0c3e18ec26387ff176a275c2eb87f88fff32243fc8aa717791fe637c8e73078627744f691e713c91f863e5810719ce0e3c38181371bd6045c07f835d0fbe2e1c12e87a701531fb4146850d17320e748a080a90ed51f7e13093af04e11f2e08381370af61f2c19a8ce7071e17dc3e9c2390a3a26bc5c847cb820e1c0c105838f19ce04dc01083151bd6045c1ae87970e2a513c2368475289206fc015825d044a0a4c2cd87a784620c14136459b8af62e644aa82f10b3611223cbc88304ba3cfc1124703826e041c67387030f2e08e419a87a68f5f15ec22647a78e8615ec18a85f70e511e5e6738743062a37ac08b878f01f20974394478f8e861d2e1ae87290e3e00a474e472986ba00ac4f386c28e07339c3a1857b062a533c210866b0dc3045c2fbc13f02b9108667383151bd6045c1ae8883005209741368863177602bc06f8fc30892299c2104137820e0c5409b85f70e8e01f432e871f02521b822fbc107026e17dc11380210c5219da330c261279d09be6f5838f062a083c330825d044a0a4c2068b3104dd1bc637089010e3e3afc43a46bfa43a525234ec743121a2404642813f1f520d641da81908cef27343aa86338e4e1c945f145f7820e32e409bc38f026d175e9b186d1257627022b8c6490d2104de1c38107026e05de3a38265280e01f209bc1770bae041c01090590eaa15c438487ed0e4a04dc6fc8b57130a0e5480e45d782ee041c10587ed0b09163e36892ba8b0b00843aa4177820e05dc132882100f905de0bb8571020e008483287550e0a1c1c3938585044e19c47b68be28b0b37ac082852f1eda2e5a2b8c10700420c5483287550e0a1c1c3938571020a0cdc113867124f62f8a2b8c52f12be2e8459794f3174d05de08394cf004241943aa87050e4e2f8c0bb8b9681ff339c18a80f901fe0974062835d0e32045c7d4451995da4aec4df89d926c62782105cdf901f2145c13093cf1ad9082623682390d86339c18a866b0a3a04fc9ec94550411041e1c3838f020e0b4410542c78b9e486a105c571020e0b1c1058365180d0b1e7b68030841715c40838031002a33542bd8519041642e41f782c709ca14264b5849a858f15ec28483650b0a1f8433b8abb135a140c163848325451616567857f15bd15c60838031002a335428c8f6d0d1d15b62d38509806217e48388a1f29fa1c54a1c8e5710a205721bfc37f05b241c419b843d8e2a10f4a1c4107871e00541c3803119aa041a163cacf1552330449e4107870e034c01882c70a32041c3ff8ab50ea20d940188015085a1d0424088a9217232243b885cf0ada1424103852515de1d7c4a14509807e2b3c49e89ad113222543af82290a1115b67218aac820f)))) (q (q (ReplayFast.packedGroup 6 0x49403183150f1d018e26986f1014604a40928117016200d408280d309561ca488f8063044e213a031c117024a00a43328063114201f4361472996aa260c60984af162d1bc60518129016200d40828b4501a6029411386e1892e5444324869d0ce11abe49c8b8a8d3b544475786a51271184e60d898b171628245ae807702da337a24bc6730e1619242988bbe814b2d1408b8125046202920aace6f06ba1d72069cb5112f62c3c606849716a20e5c58740a3806a0e340aa80a3062a17bc6f58e1101a6115485182270e8619dc3d192d50d321a7456b83ef0c26112a34ec57b0c261e4234ccb7d12f627fc33380608cef183430fc6532a22447c62b8b8b21f22f22306cc45188e30fc333928681a7028c6f58239062a384467385ef0e860554069860d255e4b543098ba90895184e3a18bb121261542306c0a30e860c542f7803502aa428c5008ce71bd608e406982271c22187c2bd834502c1034e70886f08147428c0aa80d30c2611541c680350c1a2d140518677044e15ec29f866d95ae2c2c1fb813c8ccf2d04622460d82aa034c3098455006a0e342b68b0b027a0564113853f07ee194a29fc53f161d05661c683370e2e0c5c18c84a5157e09b40a7877102b2183465a8a9a8c270924708871d0e2e1c6c18c867f289e51043b840d382aa0e3401a8613214619b4069813d0cc6199c05182270cee15ec56b83f7161519de3cd816102ba075c3274667929e184a331cb7d188a2d444bd8c0d19862fa2309c155071a00d40698835214615262a4813d0c262c2c331853f07ee46345aa84af182514fe6228b51219227fa0becbbf0c9a26c20aac17d19ce19dc6f580b10a7e199c0aa86e10fa5055667381891bd608e43a1831502aa05642f4c13f0fa505560aa8b2d0e524b542f4844b01ba448233bc17d071a1d0c1af461f8e061ebc6128c0d0ba22fa229fc4551bd608e467383150d3905f6851817c868b2cb430f417d81a602c41a286af0a7e19dc12382390a3a0e34333817d02b2395c2e594490d311ebe5be8c47205a309233bc38d066e1c5c38d8317063212943618abf04da11cc0a78771275e2a6c0ac453f806a034c05883450d5e0e3429f8677044e1c0c36e911f0ef32fc45df857d18591c0e4188703223e544233bc38d066e1c5c38d8317094a19dc3aecbbb04d91c0e33a846b29562b921a2c56d01a602c41c685a702c205740fd814f004a009c7d983450d861c4c1f386c68d5f0e3445580ed066d14fe5be8b5112f63094606853f13fd19de05580af1989199e1238fb30fa50cc609e833115cd110e22186a515562efa331cab7161e26ec57c8ffb1639194e3398f6b0c92313a30fce970ee11296252877289a705cc1af84d30e261b12309c91f1312260c972897a8ae7260c352897a8a93315c5c58bf91316306c6618b5c8887110c32585732a220cc42a48b668af318141db4573a31a2bc2280ceed0ee5100637992bb01990f9e14c8ebd016e02ec420877886a722c44e28e711375064642289aa80fb01f43bb41378d8a1b1c3318476820f06440ef80ff83c21dd203ecebd05ca0edc01487ea806b0e3401a407b80560b4c0788572806b20d401a4063a83a1b0a01ac07b00c600d403e4063870e03fc09b810701f2097413080630c2637ac08b83e680c7041c03180ff1bf201ec30887c313c63f6207fc07b00c6205c03d8063020e03fc5a2857b071e339c273845119ea1e442008b2d16c63a8a07fc10700421404083807b19ea018c2738137062a1d0c95792d508960fbc20086670e3e13ec010875520ca1c9c4be406380c618a41a9810701fe018a1a9c3530fda16140834353820e1d0c0318137062a339c0948deb04721bc2031c1070af204dc1a980630c2708e46fc80f9028e09847928159117a0f9a2bcc07b020e008409b8063044e0d4c5a287ed0eaa25d48048c8917da19446144353820e018c1a9807b12b6187412385970aa225421a9c1070042018c3a18227062a19dc2bd83530a31018e09b81071bd6184c0318749117a02a412e826107cd018e3098107004201ec0318b450fda1d544ba850d051a42cc48e8b930c9251d45b540638c261fb40838deb071e524409b802100f637bc2c2850d051a2554673839d19ea29b4a53861b00c50f9e3a4831519ce37e40a393cf018a0b4c01583e70af1186e28e84708c27041c03d861d0c2618444ad861a8c2709cc083807b04ba0c546f581170e86339c58d839b04ee4abc2268deb0e860c540a98359076a246a2f8c7b702061abc1aa426b848e08e418a8749018a0d6c33187d0826f17c4083813700f60e1c123823904d6184c26f813f1ac24f941aa87131c9e1b12135c26b1fb1184e08b84de8a37243481343e3862a37e407c814707c6098408b851b02060e1c78745f18be20cd409b45f180f6041c18a8137048e0e1c073c0e70df9175e13586fc8acf093437d40a9862a0d6c7b080a88a031fb43aa413780f623e409b44df86ba083c01543e399ce0c5407c825d0c3d04de1f1838700f6041c18a8deb071e339c0948117026e137c01486650a02093436145018d8606fc2bb844a89bf0e1c0838deb19ce045c4508e81275609b209bc35d0f2e1c54a4a847508e600ac12e8225052611c41aa8143026d11c678793cf0b8d0f8e03d854d020d082e6f587430ee618741c3831519ce04a408b88a10e52) (q (ReplayFast.packedGroup 6 0x32244bd417d82fa0cdc38b831706320d1455f8b2a82fb00bc2728b3a82b71ca4644815396a22c3c2578c0c816300bc19b831706321394058823104fe10446014145942200ba087c13d020f49742984065805e384403283170632102206bd2e5186501060178e73098e126c251926d008202241368029043e02bc59a847e808349b4020826d04d20222058c02f066e1c5c18b80cb094a09b406b827b0ee5018e59f82f317ed015620e867e807b318c3c8402f871e0e1c0318031005e041c02a817d062a145c3a482a52106056c0588129037e00f4130847110be1e6446388b90ad21132083c8e50061015602a8063005e00c418a8145020e043c11c8249048e06c2087c02f028a018c018831500aa041c054825d021e054c38c8ce70f2d054ea4a921d0e3d043e745867b080a1c640ad4107806a018c1c6814500aa041401787150e265254229815b07ba041c9658227021e077c5a28152820f00bc02a8715292a05140ad846f004e114c031838d006a043c45f81df168a064c15f80b7020e47c40c2818c83bf041c56a847524a22f144c48b892472281a0c9c5a7046217ea0add49508f24ad405c88510b8d051602a833500aa018c0188315071a00bc0a280a903260d640ad871900f9056e078949502b6437a0c9c26104ba056c30d414580aa0cd40318031071a1c4c03e827280ab00bc0318031062a00d46f5822704720924123845503be05142eb805506b6064c441405580c600c46f581df006a089c124802f08aa05142eb8b450e2a01541aa87990b8e079449f40558e421c540ef8063006237ac124802f006a0e341238239072a186c05b80bb031a009c23c85c50b9e01545a2845b057e1dac20592bb18b906363908715289e063422985c7127e173c5a282bf020e1dac58841df80c600bc0ef81f9006237ac12385e883f300c46f5824704720c541ad835904c2186a0efc063006237ac017838d048e1c4c3e981df027e01f41aa41dfa1a61b120d8c51d0d7e220a0c9c79907d505f6018831520c2145c6f58239049205f445e921d289d05f60188deb048e08e43a4831504d619ac130814b0c36217a083cc45187e199c8c4402f80c600bc073c031062a4c243e18df904c23c9201ec031066a02a2017c063006223940178335020d00be01a819301ce018c41a8333005e2d1410e8ad508ea203492481850ed500be01a806300620e340738107020a064c41a833329220c5419c8327057e339c08b8271005600f401786af0d3a110c20086f30af6131c2cd402f992a00bc693403d820a0afc19983ef07360f6c0be803d0e4215ec205844f04ee09cc00984f3158d05f615f8aab02fa13e20c9c129020d061662d839d16b5041e031803111ca039c0318031071a37ac1248227006a041c0c98b45043a061434c951114be2b54406876724922c048ad8bf68327018c01880e71bd600d412482470472089c48083ef030b194c199410781ce018c0188deb0492089c01a8107028b187c57440e781ce0cd40a241538dc22ba20a2c06300620e340738ce7022e09dc67a835d1765039e0318031062a37ac12380e7021e018c01880b11bd6091c4728239044e00d457487030af617dc28c81f90465043e094810780c600c46f58239048e146a051d15f189501f612e8261170d018e1c6807d0146018c083810f0c22165c09287b912a2246c2a8827505ce095a03ec063020e184403e83150bde256c442407d80fa018c08394cb026632d40c2410f8c220924a9481b724d2095c05e83b511e5041e851810700c61d0401a80a3106a19dc113810f062a22f46f593090b2e339c0a3825d00560b4c48a410f806a041c41a80a30c1a018c09e8b0b07ee043c08285310a6613fc2bd8a1f0e52463460d410f806a041c05188350cee089c0318337062e1d042528abf04da3cf43b9410780c6043c18a88fd020e049408b84992611041e031831511fa17bc3a08deb0472091c15d94cf0c22041c23b86c9096200aa087c07d00c600d405180b12146165c50f80d30e5214d409294910326043c352869d12a2197c21f8612821f00d48518063016201f42cb8a1f01a61ca485c83ef021e057c0a287410ee21dcc2b489b3076d043e3a082f4814718a4031407d9eda018e851838d014604a408b812500fa018c18a874319ea2c6c41a839b089a112c0a98bb106b1018e03e80a3024a04a403180350362043c29f820b0662089c11c866d0af61e6c327851d0172183c3c889f10b9a077c3bb433180c6028c13b827311e60c0c01492af08f23dfca4a860f18fd082e01a8129021e041419a827311e600a43c28fe30af60cc2087c249021d06c65a2807d806a018c0518129020a01f441a84ab07be11d435284010d9a2f145c48bf7079e30ca03ec07d02ef0c540aac74301db17bc500407d80c6028c0948035106a15b42a44063871a428c051806300fa03b40d8820a81db1d0c0588315022e04a4092835d0cd6220c210825d09b101f603180a3022e049403e80ed11420d7473781770d8501f603180a3025200d408288350ada12ac1ef8475223e089c08b8125006a04a441a856d06ba041403e84ab07be11d4352918d11421b0c13c8e6f02aa51241a9826d01be0bac22486f90af61f342448b7916d911d65f88bbf170a0f3c61643df97d22edc71a8c2480fb06fc1ef84752929018e0518129022e) (ReplayFast.packedGroup 6 0x1c6c389814504ae09ac33d871b0e3200bc13782718c3a4abc02c888484df09bc286828d06ce1644859426f9ada4c243308dd284d705f4017826902f21d5434b823284d341643aa81332525095e99d812084930d9c52a41458fe20512123c3b304c24db2090d4eb0241087e287858d11dd083e12e845883bf173c907413d84ba12a2090c179005e05f4090820f03be1d0c10f857b0cf61c6c2f78389027a1dcc13b82fd04e60d0c0af8a010409077e0178d03048e083c119817d0eaa19ec323827704e60bac12881df0afe2bb437a86911779077e426836708ba077c5344247874e0482105c433075104ce94e87548243340c017817d041e04cc10582330eaa2e644aa8367031e0484488421f84661d52099c20f043e00bc0bc817d0cf64abc30e871b046601643aa857b026508e648d8276841f05e433d86810cb2105c10742338e4e1c945e0421f841605e40be867b0d024f1c32c8417041e1fb43aa857b005609dc09f8b6327b22cb44f1420f8e261c642cb81471d361f0c6138079153609da105c02f0b4e37bc105820902c22d8c25e95071fc5082e0bc8def0f86082613b827305be3a320fcd4971c3623ec1ee83c083bf1b3c37a41d781ea20420d8c3710e7e1efc838908a8323078405e418d82c205740eb814e830b050c786417d9a0602320bccd03002905de212837282b72d9c03b89de82b321cc6cc82990176422a0a9cb9f0945052678b9432828b31ac441413d8e860ed43b9413b817211e2099c5510f2104b6a2486c6824b40d47f2411d8c960c3496b41178a0e0ff2054c0a916e9036e56d80db15d504460888aeb0e622c5a088c7330e6a2fc2087c9e900ee2db2083cbf7186615f45e240f985b210f483840e78d9a1bd206dc57d1609035e2be8ada81a70fbc3de40b1908e1bea054c57d16d901962368d98806b0c34817402f870e00ba018cbad07ee2dd2017c02f15f600d2017c02f006a0444018405d9d7a1dca01ac02f1d8200bc02e8065062a00d401782650e7e358467380a90472308a054d345005d0196017803520ce40dc3078347063d00d6017803500bb13840184035805e1cfc03282651ac200d402e82cc806b0e3c01a834f005d019601a8cb7005d00d60178035062a1d1c132806519ce35840c480a90472147409d4065806a00bc3a3831504ca0b446b08ce7027601769878520806b0e3c032802f00620e3401a94290162259427b8cd5032214fc09e925d01a6035c99484e504064cd402e8adc81af1d5c4c484af1831034e5ad8ab7138a192c178833b03d24ca2058c46100cb0e3403240a5a8da419c81b82890af10196017803112ca0e3c01a802f0062335439f82d1106a198c09e8b0b24ba0fdc92b810f0af604140b0815d03f61dc40a78847003205e2017c02f11ca00bc8518030805f0e1c1c7802e80830c341ba402f805e23e402080e7014a0cd4052804100ca00c418a838d005e02c42348117024a09c401540b1808200c4052803500ca0afc1c68315005e045c0928271053e02c4440834d09ca300c13f40b18c2a087471e8803270d02960328041006200d46f5822704920afc0be8ae9014a102c40694e2814b2abc5104065808200c41f1802f008200c41c6803500ca04140528117024a0d7403e820f17221f7c3d3826d16620fbc85a818503be041c0c640a5805e00c41c6811d025a0d7426f823904dd01960208031071a00bc6f5806508da1b0c389820880cb01040188deb048e0c5405287190e260d7403288a2814b00c46f5802f062a0e3403e820f172204fc2f84065829253fa02cc7431469010602088f9005d01061c680590e82010418a80f919ce051c12e927b022e0b4c01585971229010602c94cf006a019441a812502b6089c0c880a50e52034c8c686a507de01044dd891f095e27ba052c03516aa2d444e286490d4a19bc1f7804080cb016401a8f6d00ca029411394cf02b502963a08337062e129409994cb01b609b202cc059014a02c408b802f08d2339c16540b180b2029401784690e8637ac11c83151c22339c01788831722082475f40a5806a029409480590e86045c41a810519ce0c542f7815302ee02c40a281df031a064c555804f0dba27d43a580d682a704145008184814b00d402c83150bde1d0c6f58e11044e02940be8a010162051488f8bf9121e30d460d86dd286105164c18bf11826504c61640b192f630345f4941318490296042802e80b302c401780a508d2016408b8b9080b302c4113802f014a00d441a814502b205f40a981b103f231445fc8b210dba3224398830d00b107e688f8983162e2814616839707ad06c658783d90a7d05f65aa8b51223e2d720a9c1531665056622a80a4828b02c41238239014a1474a1c8e570b4e0572058c0b1020a00bc50880a5106a00d40a283df03be06140a9815917f238d461a415982fa30b4352815882fb07c471a89e915d60e5c9f84159985a27d4582812107b230ca0a9cadb07b204f20a2c5a706fd02c605280b102b1029601a8835032202941138152814b05f40828035028a02940c281b103bf258c4b68e3512e506c60c68193009e05b454e8b0483272f5471a8c04831b2e6c5d19413175906165998b3f1c6a2d22052c17d028a041401780350b4e029424e83ef021d05f601a883502fa089c0adc19102a71ca40ad911f02a615ca0adc72902b6))) (q (ReplayFast.packedGroup 6 0x6d489188210e7e098c50041b586ca19d41f783f7266a4d0c17a84c705fa21a48f341898a96095417e85d923fe20a4769862b05b6132434a407586162c6202fc02f0236017c520802f00ea017c08d8189036a0d9c0108a630ca229f20c4c11b00be06d403a83670312044c548418986ce00849a28b45199e2a3436886e7228102362298cc880eb00bc1b38075011a00540c4805f0236063c18c8a7d14ae071c2c68d650b9e18bc2668a8d04de073a0e3ca9120b215ec6b2825b0b9e49246674075831201d40dac11b00be4c0a0c4c05f02364c0c1b3802114a606d43568189026641641f78a910b2e073a0dac3670236017c4979303060229c493d87c3020a07a40d38ed500ee28bc1c4899c831329f452b86ad25ce2a320bac25d261101d640e850f24f6208c21781190c0d017e017805f04be01d40ba934506ce28fc51d8a430b0248aa0bac25f059a017c12f927b020a01d40108367147228fc2c180b280eb017c12f802100ea4d145a2811306ce292c5218a4702d71b443738ee080eb3db402f825f24f604143e181e906020d9c4928a4b147a3b5403a8a26829b0ca4338405f805e017c12f802106ce05340c4857b036a05ac2c08929268a07c453281cd0e864d14532892903e242e41f781cf14d213340e3812f0c5e10e42e783b5075a0ecc0ba41cf88a22ec484441cd8af642e41f7879f08a24a14519416b8a461d441b38021067224b4530934514fe073c3a1934514fe192443b887b0af6008419c90b90ce20fbc18a85030e220c1c2f7805904122a0c176816b0a8e17942f0869304a2432c10587d703da1e920b5c20d0b6616d43af816b0399082e136922306ad08262a88450839f2a1c53088770a46192485c8c8907de1e7c18a85910ade140c2d985b50e2205ac10681cd86261d3a0dac1b51186160452641b594ee29420c4c25f029a00843aa93450465053612f805f0f8632d45968189036a097c02f927b020a1f0c0f4814d0b2e0d9c01082b108be4d1448881cd11860b445278ed509ae28a20e6c48714a106d612f82cd04be017c3e185970ec2096c93d810503d205341b380211222121c12b89270412069c13b807705fe09a20a6c25f06ce008415d905900be097c3e18cb5165a05340c4c81d1aca09bc2178a9b039e087a0a6c7c303d200841588a5125ce08244ad823880e7073c015405f84be01cc02f831902260d9c01093451972167454c8b45154642e41f7831f2832063a089c74301db2804056814c80bf01cc12f836702264d14010802f036a1d0c119805f14aa29340c48a4f0a0640bc18380ec80bf00bc010805e836b297422e82ba822700bc0a3859312764d1401081b502de044c1d98611017906d652e8487153105360b787430ee2422430187f280e700bc039413d87ee14c2039c25f027a01cc9a2802120b215ec3918319168a0d9c0c7917720ba118c4b491f0827b01cc391825f004241640a6934500ea0d9c0c7805f149a0a1452a40758636008482c857b028e374c49d83951da6173c03a407384be008482c857b00e60cc418d8761268a0c6418f83ef082a100c3378647027a2d4a03ac20b07e101ce12f802102360cc41c481b506360d9c9a2807300be2d144ca8a550b1e2962039c543028e1f0c93d8dd303d2041425e81bf072a0f2c0d381a11dc23b4c167806700ea01cc03b81cd09723f2c7ca899507ee31a2198c25f268a053412f802120b215ec1b3876106320c7c1f790b914ca24c4518856f216629cc2e78d6e863f2d1447d853928f20d3438a87190e3a144c415825d041e09b413d8356863309bc0b242e78a221f94053414d84be0b9c38e9345004241642bd8319028e0534a3e895d127613142e780bd1da6098444542e780421d849a283192612374c1738f250f850c661b38b4500be295452c93631451017e243805f14c906d60108367124e0fdc243947500be19d43c486471aa624a2052c1b50149097e3a6802f04be095418c86ab0d4e1d4c2b289210fde152c00a874d005e0d9409c916d0bb20fb417e431986ce00bc3a6825f04aa268446192330e9a00bc12a89a106ca04e40f885a1063e0c642b2431f805e09dc18182fb05fe248c4c8807719ee2cb4371893702b90c662668317903e1be218aca510f3e29ba12fcdef06ce1d3401783150b3a268412f854b1a7a32fc4a59105020a049c0f483650e9a005409c8833039641a44c8425f8e9a00bc18a859d0aca0c5c490827304be1e3428785131056252a18bc6ab0c9242e491390c707de131c2118448862b00bc3a685650d56268491982bb0afe0c5417ec36705f90c56355802f002a121c1f6892085fb0d9450a42f59426443450b42df86c6156a168c92711862492166c26f221d0b2e116832485770fdc099417d939a4164116817c85632a1c52e88c314950a968c38547218d0a362a1883a8483144c120417180d205c213fc72d0f5909be158881c84d700bc7f742699336264c461899484af19249139475099a2942104ca83118629620faca4307ee29520bec9f713a6230c4f041798b9e07d20a2c4730045048699890f2823742fc0a2812102f2046c33e417988260516340812107220fbc0908179080a105c0a2817d0af6082412b417d824205e4017817d0eaa08cc2cb814704d24b8403c81fd04af308424c8272828b105c68183ef024205e433d838b278e) (q (ReplayFast.packedGroup 6 0x10540e9825d066a4daa109ce190a26410c80981fd85a20d3413d922480a3014409381fd0426014408c882b0bce4c5a0fcc5a1071207e20fec0291065037603c881d085e00aa039c237262d0146109805103a216840ae8161027e050c65a8b2d1e5e081406e81fd080610542f38072830b0974145818484a308dc26e421384261684042840d204209041288fe284273b6c0238051042609b403c8945105509b601786690426041412882610232049c2d0826d044e093c10a80291fc609ac1f783c70ca509b6093833684d715dc126844e84b7322412d8a9684c300bc053879f04ba0fbc13982270ce61c34324832f152d094608c81270625084e2d0927b02c2057465a8b2d1e5e489410941fd8a7a0f94224417d82fa42e45024051872207f43a1812306864c7c38e85150bde1684028816104ea0d2c74641fd83fa0e2c98f85150e2a048c2d0805102c24dac40d827483fb0e2c98f8185121a105492f418584ba425c9b581850f6d07ee5128c5a82fb168c85c8a9682eb09944fd40b3845a096a026c4e50936032c229806f0b66283c0d34047805e19a415b804701da05d40268f6d00b7051c2c9893b0f8607ec15d8261017a17f421983f0809b05d433482b7008e03b403c805b028e00841b387c324f6165c65a8b2d020a0ae41288265062a01340be80b30ea224445f084d705321a4c2b884230d9a42f4362818e816702cc915824882fb0d9c167817d0b0624445f082c3150d01362738277009a093a0bed05901664c320bac047023f01e4062c1470e9249ec2cb8115023e00ac169842f0ae9016e15b8669008e051c010807900b6017c113824f139a15ec080405b808e099c02d4079863a05d202dc2b70cd2011c0768147004201e402f8227139a15ec080805b050501e633482b7008e03b40a3802100f241640be82470f86165c97081fc80f3051c03c927b0e321c743db811f04ba031203cc1470e9215ec2ba87c324f6309c217811f00f207f2076d0210a1e163476481470e92017c080826a808f00bc02340af89ca169c2844047808e1d0c076826c808f0d9c02380af056e00841368b450592073c698845d0c920a9636882a52576265a164c02105e909be1b38249261a26542c7933e84db0084057826e83eb139c75c404786ce4d1411382650042011c4109009031d011e0578047004207d404ac74704ca35842d384e5009a02520fac26905e902be02380af0b42139c1cc40af856e07d402385a1010a4764206840704821d6c093825d0e324dac16480af04f6022413682150d8a4792057c0af09d22a22164c2c9268907d69718047805e0adc02383010cd20b3402f8fab03ea0d164e59335244a13cc46a8304859b0084023830103fe169c0b08c21023e0c4c16683338c3a3572166d33b05ea0d9c16643138e8e099404a4301805e0084137c26f268a0c4a023c02f008d084e0b0815d02860cca023c5a106020adc3348345008e093ca53821304ea0d2c1c983ab169d0d2e2d0812302c205749578f2e868b017c1a1d25f082a0cde98b883286030adc180805f24be105441985a104ba0cdc13643018b42011c33482b7049e0854012822700422284180433782463b1c0b0884326d50b262d0874704ca4c3c9128d6111aa0c1474680df05910cd613d827486672cb456c8204856f0e3415b40518a820d2c02843318b2e051c3a48433184e472438e84bf0736111a15bc1d1056d0c06804884c856f005c1c882b685ef07fc2d3815f02860bdc4ea803d0c790bde13082f704e90ade198830106820fbc230823300420adc3aa433180be090c11b883303e90c7e01e87708603005c18043198b2e136c3e182b904ee0c563e289e323550c06180831384660ac2180c391041e268c02f42f98e3a1e5217ac36722b90b461328f4b26d60c7420f42cf94b229541618a5c859b073c22e8d3105871b44a6683c31dc10aee14193c50d6e4db215cc7c305064db44f1826c839f0d9c0e742b780420d9c85c8d308563008414242ab875a444a142c2690ea907d6017805f044e008433886750c920d9c0fa42838e9200bc93d8d6121fd09be11389cd04d30d9c4c6420f881a1e7c20685a1010a14e412081190e321c7420d85e704ba083c13682b923c9098e05e83b50505097e0ff8fa284b749cc338417d82fa0ac212bd1e30329062687086c5052e00aa0b5c02f02d61aac0c4874d11f215920b5c1890e9a00bc0b5825504ae160c2c0825b2465095e0c48257005e408412f42578e9a00bc0b58255246604cc1f782070ca21c9417e90250d3d05ae0b582570312098c230874d005e48cc2bf8f6d05f9098e0b58257005e3db412fd47b05f9095e3a6802f0a9505ae01781890e9a05ac12a825720b2160412dd02105f9095e3a6816b04aa48cc2c1905882d7062423090590af606243a692330afe0bf412b856509ca500c0b5869e829b0534817425789d6255c41282aa84731674322421f9a0e1a34695420d8b42101a0e3c1c7041713ac236849f05861c02104c2f9216a1c6438983810ee507b627d853a839f29642bf8a68839b1d5c58f41c788da0ada0c4c02f031106d62ec902c831350dc1b380150d661d341b2886710d606d435586a70ea615944908def07da1fbc0c441b580be089c3a689cd036a09542c082fd002a0fb46448920836b005402f82270e9a37bc2b28c891242) (ReplayFast.packedGroup 6 0x169c0178b4500f6041c0a68153020213941dd415381d213f409e81051aee050a0a6caa10d4a2a5a0a1c32d0216262c88f8982820f041c0808117815e0fbc0be410787ee05f2080cb8b171e2e149b18b26812b00bc0e89345068a02547d540b1a17202c454b40e997f22cfc5fe936317e102c633a832d13f901ee5e68bbf17924d8c599403180f6003c0178031028e01e493d87c30b2e031459682b9062a09dc080882701620d42054c73104b1010e96c8a48806301ec2a6807b11ca003c023804305fe074413b8227015203a4083878b0061041e81d8c2c81d303a41fb878b022d03a617f8277044e11ac81d877881532e6c5d68bcd21ea17643b583892721010e03d88e5001e00bc02380e900862a145ef89f5187213f4116872d020e503c616864924760964339813d0af6226c054410797be00bc5428c33020e192c1f7803104b2139c2bd84508087011c007807b005e23940748043029a050c11b81bf14d5053647283ef07ee05342738c42829b011c08b4143805e0894324827b0ce5010e023800f00f623940748265244a4d14987940f044e041c1fb811707de139c22584351236128c0a18043179e27ea08bc0a903a5041e7b5810708d503a60238b9b175a2f34066c5d90e5a1dac1e28ec50c5d016602c85ef173d01ee472818507de033400780e900f21f0c2cb80c5165a0ae418a811700f20314017927b097a165c3e1874904ee1144121884700f5045e0178079018a165c0a38669194e0c62074c00f019a06140a9802f008e096c074811703262a146168bdf0d4a13f439886490299064e017825b054a1a94151802f008e0ce41c88193111a0da4444823714d624d43fb82ed227645b426584d10bb61e920c9c6490d4a19c4023832d045638d44b681f10342069c0378e951c6a235c46986a507f60fd41f794f302d2064c3c0905510322fdc366943a854b011c54b8bf10ef213f490083911305045e240802f008e296c46088c517362efc35286490e6219c401f822b065240bc282811681d300bc007815304b6011c0748a85185a09b613089f481d3011c017800f019a06140a9825b04da0fec1fa802f008e0ce4152911f04f622341b48889134a08dc53587f5045213f43988b790ef603a4817427b845a0cb413d42a587de2a5c5f88779140a4d2c27e920105e2260c159838b00de2d549d38c4f20aa1284609828b88a639b2141cbf10ef238b462a426d805e296c4ef8bbf04c308b488f425b808e2f246288bf90dba1924398825a84b313f412c425b89fa011c5508259a4822de20a9c18507de03340e89225268a2b0c46a82c102a507f60da81bf9c5a2a920dac4fd240238b44c7418591ca00bc00780cd030a011c0da81fd037d08969a5877908d506d60e89225268a2b0c46a8e8d060a089c97481b5005e11ac2bd823702c2041491441b5a5d24d14113922511aa0bac0178a5b175a2e6c1128b33036a50d42534225a932491c5408bcc836b277c0da887f09220ab20dacb3317362eb45e683bd185617641ce85f31c96110472d4185819a003c0178047030a06d40fed27b020a01e40628319044e125a0dac04717921b7402391cb154106160078047179200bc55092e90dba472a066c00f11ca03340e88047036a245c01794bf0d5e07f4334818483fb1a943248047006207f41fb8b6d015213f4338832d0a5d07f63528649008e2d9c5cd84cd0e6219c437c8329079218bc38885450c6106d6472800f019a07440178669036a06fc0c2c07924f61f0c0628597165a06120dfd18d008e1de411241b5808e23940178669044a15ec36e927b0f860cc40c2c48b08a228740df40cd801e061402388e503fa1abc01881b5122e1a94324804711ca00bc3388227019a0c5a0dac74311ca0994a4c9225268a0bac113887f036a09644ef83f710b10966156849107ee2e249d38b2683fb239402381fd24f61f0c12381051d1a489413641fd91ca011c01781fd04c2089211bca852252296a066c0cd099a4d22112c225231a08da112caa123962f220fec8e50cd21a849129345261e3f44113950b10fe11442bd8ad6830b011c01788e5001e08940c286af122e00c435281fd00f249ec3e180c50b2e0414596825b05720c54a6441fd83fa1a94324867104b208b419689df04f738d44f44259854a2a920c2c00f044a011c01788e504b2061403c927b0f8603140828b2d05720c54136d4c9092d06160c282618ef2463436e42598af6165c0c2c17d030a4ce43528237977e472c54b42258cd2011c7609225268a4c3c46a8305044e542c97480df08a215ec0c286af006207f60e983f7099a2f349e18b9a83a72e3c7168b6c836b40240979407171106162358bcd175a2d9c5e481b5173501463a182aa801f014400781218b3a50ac7cb84f10226080ca538d47089d044e0a183d4801f01440898051001e01ce090812700e620ca090c59d1c32150428a8513082a179c0c28b52801f01440e98127001e03760aa831d1065003e02881d3024e20cc12e827500a2011c0e981271066097418e811901ba07f42d2859d046e048413d830526d6003c9d782dd1bc608941f782270ca508de023805103fa074c2d2810504c1030663a8cf11ba237840608de683fb0964173930f03f9074e2ce8e190e2a1c740e9816f0ee217bc30180bd040605820e9d0430b3a15048098e19069a))))) (q (q (q (ReplayFast.packedGroup 6 0x1942048c03100b2024403c8147048e1f0c2cb927b1d1a09dc12582d3120e35b421787c9174a114410c9370812301640188013001e3b3c0c28079028e091c3e1859724f6135c2c182991d1a329c0a48cfc80b3004c02c805100260164119802101220a1202cc031002600840078ecf00b24d14a4c887f244a089c1758651055a2ce413e8be480b3003c010863306ce03ac53140318062025c93480cd00b1025e0188013004201641b3809702fa2a8c02880f705e23554073818e812f004c391805900620084028820729ce09ba02cc013006201443f6802106da0a12028c747261e469c84f82650caa07ec08d4031802600c403c814701da165c0628ca70632017a018c00f00420d9c531858105e9004e472800f002630940188051077e09c2028c03111ca003c0098c2513ea30d402c8baf01ee30b42ab80511865016601888e50026003c6128059012e1d0c91e4097986630d44fa8c2d0aae01461798b48806323940078013184a00c41df926902f601443a4814b06b24bd4051405191ca003c0098c2502f60efc61c8a8517be1cb41b6813f175a05d4616805118661b6c7f492350ece0e541ce8c050b9e025c9068b4880a3340c3de822707de47a42bd8ed9245100c64728013187227d40078c25186a00c45d780f7185a30cc39582f316920c6c6e983950b5100c600988e5186a27d40078c2505e200c461c8c3517be30cc3679235180a1cb40078c250ed21d9c1ce85cf036a2d22018cc350f7a340c207822702f60efc5ba813f064a25cc11a81928027004c018805124d203360bd92f50032009c0a58c7301471f0c062882c80a3004c3e18079028e165c0628ca7165a09dc18a8272802700c4472800f00262a3c1df817b00a21d0c30e92af25ea098a028c8e5001e004c547803102f6038c53586e906722a9409f83690fea1ff47a387b1105e0e541e186df0d624f6c6b940138026153401840138062239402883bf02f60db409f8175014603344068153021208ac5fb86db2492077c0094109905202c458140a3827e05d405180cd97fa2f3487a810c814704fc3de83ef1a06089ca539269014603345cd922902160e2c4b640cd9e8e0e549ed86fc81470a644394051801e23940188be9019a312a018c03111ca0144031c7490f8601e40a3859724f6031465a8e8d04ee092c48382d3085e35b43ee884718764dc2028c00f188e4ba402887c300f2165c93d84d703d2031422f810516a225ec76a8c0c80a3003c6258c3f23e61b442cb8767090a1da2018c0a30e8600c491e88e5014600c40288aa1134a2a5c02c818f0aae1b3432693890d75014601880a30e8648f4051803100b223942ab836d00a228145f88779177e2d540848c4e80a3028c018805911ca155c1b6874300a2018c5fc8c5716ba2f2436e810989fa0892031c10900c61cc4086c57d23d10426248814080b31d0c3de8d030cae105c11d817b077e220c09f871f10e649bc1f3405193be27a42be873100a205bc50340518f7a340c32b83ef082e08ec1df90d9110627ba018c0a311ca003c4ff8c4705e200c49a2949910fe089c33382ac8063003c4728a8f17d227fc47888f5187e00c45db84fd0afa1cc4178825916f214b4086810907fe1334097868521d100c6472800f151e27fc0078be90b4230fc39882f10e8600c45a8831b075a01441ac825d0262029c2038c0d16fa140c2e884cd0df243a434385588063003c5f48c3f0e620bc43a1830b05e6311402c8b7d099a04bc87486850e2213ec2818031014e303202cc5a1081a101c284831d00b1028e47280a302862a84552825b14d507ee0ba8357174a03f48054143814648fc05188e502862ff45fc8bf10e561b443b48767073a173c10e8b3f036b483c0bd414381460db4472814303f60e2c0da87790afa099c5e6414381460db44728d030cae08ec03e81fd04ce050a0fecbcd0afa0e2c0fe4267a5861b74716407d970e01f49d7827484b74b0c91f8a9683f70afc12d880d0ece20a456581fb17f227a41798b3e84b7316c9c3824318a9028e472800f188e2fa40078c4b0bb21cb4961876b187e0e5492380a284a31d0c3b988730ee236641da83ad28aa130c2de86168487193435d41b5836a38b45e6422b97fa2fc459f938b17ed0896185852f065a045a0eac4ff21b218ac2d983ef1dbd074e395876a837f1c9c3928bda832730e410e9187247e30b20c2c00f01da4bfa0bec367134d0206120808103aa523a0b7c64d04b1058612789cf24c5054e1418c2c82871de4716411784fa0ab41e18fe4820f2efc08589828203277c085891e816315f4716407b82da29e2023c16d282100ee18e825080630c7412e8ea11fbe00ea007c03100f60c6c007816f236e17bc30182310179003e017800f006201ec334809500b62d141c485a50b4e011c33481070162102c0a6880d02020fbc1fb80af1d6104068e58101020a149c195810b02c240bc0ff89828163045c08380b102fa0fdc35789d10b1e2e3a083d4ad179a2efc5e4858f13bd0406298922909fa4bda03dc031001e19a404a807b1eda03a2058c917016103a63a185a702260c7c30e89d480f719a40078031012a169c2d2802f008e016c5a2807b020e04041a083ef01d213f4058814d0a620bdc0a1410182020fdc05881530299041e5a28bcd177e2f249c8880d1949016e133805a80f7) (q (ReplayFast.packedGroup 6 0x2b84218951f0b0601845c740c1818239146488d7d18c20722060c0c1018604d43dd8ea510261e4c0648c87191e1ed421540c981923d9a061cc671aea35a4061954281c312ec3de908b03b6079430584450dfa4f6c5ca40dd81ba1ddc26187bd0df61bf4845860f18c903768d992b50eed03661c5829c819b01cc1c587bf28da197492f80cd0d361bfc15a8272819b105410d8e8115660bfc22286fe818b001c0b540bf8ace05ca057c38b00a501ce003801480cb001c34f406387164ea2029c2b50df900de01b8065161d00de01b89bb00a62c8423687bf162e192404b867307de07d201bc053164200dc1048b2500c62c1423687bf162e0e2400b825315d617640e94037871600dc1c888e6806f0e2c55b819708da1efc58b84b5161e192401b89bb071e025c511830b00e62b6c288926a80e7018c582838b156e0c2c23687bf162e12d45878649164a1cac04b902f0ce613ec1f785250a15018e236805316421efc58b820b28d2071c1c789bb07de288c25a8091161d014e25a805307de018c58740538dd212d4029894d161e11b404389bb012e1efc88f8b1680a7014c5828b2100e62c94017842d018a288c57584fb0a222b6c0858e1680e72c3c0298b0500e602bc05f83ef00c7463403140c588da1efc58b8b21017e0fbc032918d161d02fe6f48d8303c2058c23684651d72415406c80bd005e288c3638279052a334c55b40af8a2e20a45754053a16a1c646c18197038e2c840298b2500e616bc9998df681531c340bb40a38d9e46e43b685b11091025e116802f14450246116903a80fb1bcc76f86b880e71b3c3688b1d00c7109c58b405b845a3daa028c0ad01560eda01ec635214a171a01dca751be237d43778ddc800f00bc00340218cf20fbc858400f8cb608f433f4007801e005c0034013848a004a007c00f074e001a009d1a50235003e0038013001e09142d3817b234609dc09f8b6305d64f640f484ee8027001c007800d048a23941b686e52316232c0bd811b07de468c13b8a95027e191c17593d9007615ec0098bf917922a840548c50802700845b68bf717be004c5f8403b96c605740ec8115040900868588bbf178a2eb45b380138d9a4b02007c007001e004c2d28021228e07440744021801e001c00985a50076024401088e100a2074401e880f001e1694470803d0da20084396809116fa2a3c3b483c3078a0bdc37b897b00b6042c06e403b801e004c2d2803b00c6451a01dc013000e1d84039401391ca00ec003800f03a2004c03e80208027003c009407d801e001c03e803d0e6202442c2800f151e455c01b4091a5fe2eda03ec9750afa2eda01dc007072223940288007001e238401080130076025c5be897b181a01e626681f1195900ee053803b03f10146003800f11ca0144010834107de10341c8805b138e4bfa02dca8f12f62edc02cc10b240901460038391000e0744472800f041e008401e80130e620ac4547897b22ae2eda01ecccf187d00864768be880274c1461240078026038400980070b4e2d149128113294e0c0c4bc40078026169c02d800703fe30840bd4007800e004c02d805101d2016408d823b049608cc10885a700421d540e780790a3a02442bf807d109a02fc37984c7089e00f43c884c10b8901f62d3865702f601f45b1920f0c6e00f2048d30d0586092203cc2110b4e08cc3a68755039e024c08d823b04de15fc03c8a6d109a02fc37a8e3f1a760a9c0be89c9133245cc4f240798b4e195c3de840504d61b0a02dc0590026001c010800f11da1c9c02d804513f24bfa02dc007001e290402f8227001e001c6718ecf196622ea02cc013000e0084007855f11da01641a280ae80b30fbc20692ff0afe04ca003c00700263db4003801300b2084402d400780b248fc0038b450025001e02c923f002603a419c807906d21fd400980590b4a2a8454b8a6b0e622694444888d154a1b442af8a490ed21d9c87483a1099e001a03cc01301d2024400980590b4a169c2af807901ce2e2c5e48bf909fa28244c591430126028a03cc01300b21694048855f0b4e14dc04980791306041c5028bf1177e03145c240798abe169c06689e917fa2e6c5b6896d101a1b443b3807700f2173c6a484fb16ee4972073c1ff16c605ea066d0f50abe169c04980cd09fa039c075898f171e042c03b8001097a3f8ca83906903d22d8a075c5a70da21d9c16390e881cf033450689d10202247c3688769078a0f0c37b853101bb12240d340cd93be258c5e68b6702b60bc436883250ed20cb41e281a6818b13f4051c077000214c425e83ef1fc502561e294e881230164108801280b3004c070800f0026024402c80a313fe0254199800f17d230fc398933b188e312c36890e913d61d9a051ce9100250246009800f1d222a3c4ff8be912f6169c02c8bb7012a13f461f8b45188e01e40748c4a80f3042c36890e9098e2da42984059801e004c74885a713fe04846238063189601643a38345268a4c3c10985eb12dd018e2d3815505f2037202ccbe9187e1cc436890e90ece131c2e785e3089e3034a248d4a806315f42e881d48027003c009803100b202443a4930500f2051c3e18597018a0efc42f835b165a028c18a92f280b30164031809180260164018836d00a2008413481bf0ea901660188013001e4c12018c0310122259c02c40978042) (ReplayFast.packedGroup 6 0x33e2005c90b0bb22342002ce811a1206ac0418dd50c4e3872001c39100fe3a04004806900ce002c06c8063053e02b405d802904463f248b3820128920264001809b013a1a340028cd880070a7c1118eed00d2019c6768dbf0032000c0fe867f0bb2082204eceed27623a04034809b0d1a366c6ca8d970dde1d94380890a81370a7c1118eed00d201b4033806b19c236d400187650cfe081a04ccdcf1b3a1a346e0400b80fe00241c8806900ce1b040058ce91b9e020c6e386fb10c636cc37781fa81071b0440a809929ea32c2005c07f07223a0403480670106002c9d5801b1d8208040ef8099892a233a005c6b300161bf440a400b8016027c04e806900ce33646768ceb19ba401c34482d6810701fc3608009072201a4033808319ca372c37d81fb10c636bc3768dc8810701fc36083910012006404186fb03f5020e266808310b6219485a85d510b9020e033806b116101fe034806b1b56202c004806900d606e46c380190c4a16ac6d440759d82080200cc06900d623ac1bb814a801345c476180190722084c04c880b25121cdc01781e7001201d4304847b232a3a7c03f87f329ad01d6034806b00320e441098099101600240028da71b5a079c1ca92890e6e00bc30b808307d601fc05e80ef05c20ecc6cf86ef10c2240c44380751fca22ca041c00700d601a46d683471b26459c10094490d1a368a004c2130722006404c806b00d236b439b80090d8a01a4035865d0cca0804a248da30d1a364c00384a4801302644059289032e002404d806900d618248468da103721b1409b8d870cca020c24a84df0376369c0718d3f067a15746d44099a5121cdc03480671d0214043608ec303ce515451584b70b7a01fc30b8cd919da1584351911d19c1006639b8391003245c476181ef28a9006610981b3251200bc1c881970012019c03591710b8202840f085bf03ba026477f82570a8647bc6668025003203cc32b824f000206b467d8cef27461ecc77a900e8427084c0d98ec307221cdc034806d00d6369428082e519e5084e761806700da01ac6868837000e3952108c8b7072e001c456420f80ce348468c8cd10a9e233446c85d51191082e3b281fd11d61744471420980da01ac103c8f718f62412102c90b073a22ca0fec8d9073a22ba0fdc06900d6242c1bb88b283f301a4036806b0b6e16e445b870f06f107d66828d390d1a34a20cad1b123ae06520efccd919da1a24675410f8402019c08781db1a021a1c684410f8402019c08741db80ce1a243458d2c83a7001c45341a9805e061a0adc007071e05aa066c15b0e9a001c0b58ec9071e05540d4800702d61d3435386ab00ca033409041a98e9a077a0adc02f0e9a056c0d781a90e9a0d9c0ae80ed036b02c407341a9800e00541f6816b071e1d340aa80ed194206d20adc15b005e1d34003801503a606a40da865d0ca24aa407341a98e9a00bc0e9800702d6056c0ed81a9118603b476481df8ca2039a0edc00702d600bc3a692e301da1c940e9820702b5074e017874d0d4e1aac0da87ef0241056e017815a83a303a40c68a8e80f701ec51b41cf82d603a20e4d333051a2ff20e3c20309da08e20e2c06f05a903be05e80ef0ee504e60038138838723e45ff41bf800e0bf20a2c4c3028906d60038920835f001c2a541a9800e50da0c9c00724290636003915282231f54088418782622a820c2c0070fc505f61f789bc82ef21cc0bac2791cd102a61ce80a882e7114c41c405380a6340a0b7c64d200505760ad90af1509056e3a68154811b0184046923682af14447099055074606bc6f44155800e09520a9c02f0241052e003802f145a0d84556403d807a169c16c410f843e34ea07cc10f12d900f60a5803d03523514a1c403d8bf2052ca3581530ee203e438a803c82a717e483887150b8a50e40a9863b183e0ebc3bb415382ae052e0038f6d20e21c54a1c8e570bf23e3c31c815c829313fc27e8a79299e29aa0a3c4a7000e2ada02bc0571541025e04b89ba8287169c5ca414181d6288a09fc007134104d614a839280a7014c43940e5a54a0e1204bc097161d00de01b8af881a31cb42ec84fd0afa47fc5bc93c30ece1dac0e280d1095a0b6c072855282670a0408d41318e9a0486003856481c35304070410d800e0432089c4fb0b7104365688361005e294207ac72501e904264c68236820f001c0179232805714749bb802a81470e74051410394562102080d143154103f622b91b881f7001c017869e81ef140c97640f58e661cac59240ed800e48ca075c94d02162b6a074c0072605039e00382fd22d629aa071c7190e36040a070c14d151d03260358e0a818716b430a40c19b3215dc877408b800e0ee2025c6fb000e484c3de8445087e12ec845808b01821f3c25d92130cae340c3de908b07ba012c06080e10186111406480f1174903263de8d030096195c06440e1847e0a82064c0e116860322070c71f01fa0632064c21701f5030e90987bd088a03043de8d0302ba012c1ee865701ea22d401540c1a426195c3de8d03011622d438a84bb211631e42e3818729ea1542045c0e118ca12ec3de908b0b82340c025822707ba195c25b85cf098e037421f84451ac613c427a855127661b14171829320a20a547bc8c0104f231e40578093040a022c2b593648117038c2a181c3018226a4218808b0c56))) (q (ReplayFast.packedGroup 6 0x114c3d040d18c9a436a04dc021007a1cdc3a0873f01f637bc017809b14f2015c0c789b902de292204dc021007a1cdc39f80fb0e861c4c3b08361039a2be40298fdb1591014e366816e807702f436282890269008601787370e7e026c0108031004203343a180150e6e00bc01d8043805e03a201dc00b024100c68d68064804300ec01880210b5a010c39b809b0e862b6c01b87370e7e03ec32687410e862bac27e872101a2014a010c73701361d0c01d8adb00422c12068c38b1f5e2ada010c7370e862b240688b0f0e822bac389802081a31d0439b8743079e2baa057c737020d00ee1b080428063010c39b873f01f6026c3a1874124b600c401d8b9b15d60c242968b6d07de0fdc5f487bd20722fda01dc0310e6e1d0492d809b0e861c4c01d8adb159214b41f783f70cf22c3a01dc737020e1d8401d80af00860c2439b874124b61cfc07d87210e26034406b828b0d85035e04e871081a3026c38994f10cf102be01887370e82496c04d8713021a2dd429683ef07ee19e4612409d8c92193462240878e263f6a018c7131fb600c439b874124b6010c39f80fb0e8623e45908bf916e6311a018c7370e82496c021873f01f61d0c390871300622b6c1848fdb205e2eda018c7370e8200bc07387210e6e1d0c04d873f01f6010c3a0925b0062010c3898fdb0e6e0632018c761216200ec1f78031013a17449009193129a021c22985b2813b14bc1c894ae806300c413640438e6e1cfc07d802f0e8205745358a5b0086061c04e8a8f079e292405789a525ca063c068803114f1034638990b4815f1cdc39f80fb0e8200bc5358a8f0e86288c3908389015d027639b802f14b61d0453584fd01361c4c3e340438e6e00bc52d809b0e2603440218a8f0cf20fbc04e4043805e1cdc3a0809b008500d601a8a36808723e4535804314b5034639b802f14b61d04535809b0e26468c547878b297e42c2057ca37061a13f48174037806e2c72029caeb129a13f4900400b80160a3c029409b8e6e02bc04d40bf805e0552057c7410e6e00bc084874305bd026e3a0802f02121d0c0578361013502be39b8741005e04243a1922c815b0a4c450404b8772012c6cc40a18dfa1dcc3e08770813f33541918600813b00bc0058007002a0524296409b81ae2baa024c7ab017a1bf41708772801701246cc91b31bde1ef420c941f04a202fc4398d9901ba395417290ed001640ca024c6570cf200bc6cc91b310e6195c04e809f0092340c0578ba5104e44cc02986fd013603c46f481451236057c0ec804a813f36648d98d990cae340c33c86fb0136014c37e8ba5092612ec2f6891b03c6012a04ec6571ab619e204dc6790c321bea02ac055023502663a29025086e4c6c4e7400380060342047c0031e05022e00187a88113000c3c340838c06040a03fc32701cd01d6681822702ed01b636786d1031e01aea3680fa80d30c2c092406380ee464201dc0630075019e11d86570f7a3f6c0ac4063805e428c0c2403b805e29ec00392bc803b12fc0c8401993162624367898e801721cc6cc837b01b90026524893500ee2692002c02f0ede00f474f8029003a0224056829b01ca0e4a001c007000a000c1b3802f10d500161b28003a15e0024001885700d2019c0d28c93020a23a482188c51a920012004c00310ae01a403388df0346324c47481e9034a041400580091189002e034806d18ed002611c859d28f2386440286190c7e1dfc41b40038006074c0018361000b00bc44640039d220e2c0038003001201a403680670772002c45b8893073e0012005c00900060ee4034806d00ce362c4568397000b36dc0d98d1a80070e3c00380050006173c005886f107e21aa005c0030b9e0014003836111264dd43908758800b002400388ad06c20e3c448400380d60014001800900320844005401980d6001400180090032001c1dc8893073e389a00cc009000601ac002839d0017022c713400380ea3efc341800500060024033806b2892006400588d903660af42a385ab1a1d002e034806b0bb20ddc4574005800600241c880671d02475400280d9032a02dc0c085c3198e1cec39e8739029e512410081b303ea002c01d8cff0d1a346201dc765116e0e5c456400b9a4a34b466b854f15e90016004800307220014005803b0d821bec43181ab23aa376a01dc009000a002c37d800323aa019c6908d391a5e08143758d368017001436083910006020c03180671a7200248ea8d21072208140478d150dda34da002c6c107223a040018009000a00ec005807f0132002400c817f03f6459c10086d103f2238a04cc6c11d02459c87186c123aa026485a81dd1dfe1c7c39d820b2892083a04cd0e30d823a0444e83830e765124087407f8722018e37e84bb2756037c0148a9f02fe139c126400b8df600ec00286c10722000c004806900d6006403193ab1586088401790e30e3e1cec39c800b04021b4445b8cd31121018e1c8800900324754033806300fe026437786eb1a2d026600c8599001501fe03380630c46344c68f86ef0409018e0338d111a3a1d9410282f110c900ee0d98002800b1b041c880030012006400280630356020c37d88630076189c31285951cc900ee01d81fa80c7000c00280670012006403180670c4a165469a400580ce0e440048019000a06cc76082012892076c69d4063835a) (q (ReplayFast.packedGroup 6 0x2c00c414d8016072204bc00b012d051e005814681f3002c07c40578016015a075c00b01d5040600581008297002c9d04149801605320a2c00b297d050e005939a826f002c23e413580162222099c00b06d104c60058bf88257002c5754127801629aa092c00b1591046e00589d0822b002c524410f80162db2086c00b1715040e005891e81df002c51b40e98016288a072c00b14b5038e0058b1c81bf002c56d40dd8016283206cc00b160903560058c5c81a3002c5c740cd80162ff2065c00b187103160058b248183002c55b40b380162a92057c00b137502b60058b20813f002c4a9409d8016263a04dc00b13d1023600589a48113002c49a407f801625b203ec00b129901462c383ef004900ae0058aa500fa061a00ac51100e5002e003801500fe1d340338657005e1ef41f784b5011204cc113802b011a002c1b28138805700bc04e809a80170e3c3a6800700fe019c3ed800b020e005432b84b50f7a05ec028926901120fbc20281150096048449981550b064364039817300550276003801500fe1d34465806680ff01fc003839102d502162e28072810743b4039407f813a03340628083010a04c40ff86ab0efa01fc08280b2813b056c04dc00724a50216193807f0199020e062933b019902060ff85a7220a050ca7e407f8e9a07fc022933b020e06a4355932b01120fdc337870b0f0604f2025c38b009501ee1868124807b001c7544031807a1814041402d807a01ca007c00f0b3e236c82f400f801e021409485a108c20204018400f8136021409492e323b2001c03d840d0b4214e4007808502524b8c8ec8461024e00b422984fb00e640840aa85b30ba201fa007c40d041a0214082812908c24b8c04d91d900e6001c810800f006201ec04e80ad013e2adc39a8b3e815b253439a896c813f05b41b0912b160901ee49a8a37144601ec54e409d813611840428129081a0834007800700624dbc0428129041a103400781d10b4214e427d824102320c2c2f3812b205e03ea04dc38b23b210342d0808504820e2404e809b1dca479204ec40d0b4214e438c8085024e04640c4409b881a13a422840898e9a021e017813e80fb1b3c0c7406b8da201aa039d0af005e0612012c10b065e089c955929511e5006e2ce84070cca009400d8cbf038e531c05680bc80cf00bc0e8406587ee19ca02ec1312671015635280fa808715f4073403b80e60afa013c4bf18c5004e19f92d0801701cc01d80430e9a004c005802f004e0554076812100ca160c8d6405184960152013c005004e01cc43990bf234e414c10a80c1082e2ac4122809e808700bc00381ce80770e2c0178013019a03a401d8007002a195c85a8005000e0e4408d823b00ba21cc00a403b8722004c066802f01d2001c00a80671a0500c606680e8804f004c06680428027001c0028013004e005401e81ff14024ca405d8289026d009e7b6803b004e00c201dc74d020e0144017807d000e00543a6803b0d5233540324051805e014203ec00500bf4cb450040518e4e06fa01dc74d0eaa15fc07340318e9a054a013c013000a001ca87803d002a3db43b988f90ee204dc302810307160142009c013005e001c0b5855f01d1004e0178013007a001402f8007002a05ac0748def0cae075c3be80670f7a080c99681b10fd1004e003802f02d6004c0744005800a0084013802f015e1d0c39f87410e6e37bc0c380650d5200ea002c021005e1cdc013800500622a3c6f78187119601d44d240359a06089c156827910e500c6013802f0e6e00840188a490e7e03ec05786691bde03842434031804e00140578021007a1cdc3a087130062496c01a84eb0d863d24233891b0c0a4fcc4f18776806b1cdc39f80fb005e021c54786490e86288c44486b30e42061c07084e50e2242e4188830d061e0fbc1fd83f505da022451b84a30fce0e24037828711622692018c021004e1cfc39b8713005e01f46f780350062061a03ec021000a009c05787430e7e1d0439b8713005e01f427586c31e92119c01780e902d607fc9f9891a80fb038401dc0e70afe1a3a01ac57b2056103c89e82c50195009e1b38005004e340c39b8021007a0014013874124b602bc3a182450f7a019c1f7838b0a620d84075402781b21cdc39f80fb015e00843a18027161e2c84352918d090e0fbc1a08ac8804f02bc010803d0e6e1d0492d873f01f600143a187210e2600bc01384e50b4e32fc118825f298e00ea013c02703a2121c352919c804f464c5be40058e86005404d8021007a1cdc3a0925b0e7e03ec057802f0e420014374802714462a3c02b80e1257626941c48034804f005407d809d004e436c5874027802a03ec04e86a5004e19bc1f783f7068203445c440278d4a00f400a8761039a2be43668053231a2b241f7807c800b1cdc3a180150042037406a800509ca0d849038b20800b1cdc3a1802101ba035400283610ead00160578021007a037439b87410e86005492d80d5233a13ac00283ef04be037a002c02109d6097c0109469019600bc1c981c306fa009c86a800481ab00f40178187249e038c2d380d481c713ac12f40df81aa15ec29640dd8e6e1d0c00a809b004200f401780dd151e29e4a5f8187031e292422b924f2676002424740dd8e6e1d0c00a919d01b3008439f87411689026e0108def005e1cdc04d812081af) (ReplayFast.packedGroup 6 0x4fc40f4800701d201b408080b280db061c03691c680e3018403881e91c6d01c61ca806f030e047404682f10046002404482af04f2068c003816306de03a4077839f070a02cc38b877480df37bc030402380c2008c6f781868047018408e808d0046015e00d90e9098e190431d81e927e20e543ba859d0009006e37490670ee203ec002801b00ad008e08e808d05e21ba40118163011204d4059806f02ce03fc01586d70db201ac13c82af033601c49f8808b073e1fec099406f81661ba4046808302fe04b40b4818f08a602e407491b90d7a0e5413c926080470184011806f005a05a4050412d8166061c01586d1025905a60598187238e4314015812d81f605cc3df406f80c2008c0c3806f03d204b49ff80e4825b0184011818700de07a408080b3253e178c093859309ca190a080d3ff018f00143b8406f81120474030808d03424fc40828395000e03a41cf80b30eea1c5470c80048047018408e8089003a256427580b303d2068c0d0806f020a127c2298393004631dc2dd80e52026049a030c08902ba07c406380ef00c204048958105190601bc09681a9003a02cc0b485d51c624a6c2da857b03da03920b4c15d0046021424f818316fd008e0b98022825b05740448061023a07c4080812d01190406044815d023a02344bf8114810705cc0bf406182c6031c077808902ba07c408e808d00c2040404180e502fe01cc0b984fb0e3a060c011852f030e06749f888b1072a09e41c24101823a0234044815d03e204040c3812da7e20e5400380e9073e02cc00780050ee9040600e80b30baa032647f80a080c30474046808902ba07c40b181150012069c08080c904f201840678227103d04060418101023e05dc229848d091e131c1f78d7a82030574093810925ce47fc08040c9822a02240ae81f10192049c2e884d50a0632b4741857b098e063ca36812d089d0326044815d03e2047400481a7020a045404680c901ca05a48259115020302cc00e810082d302240ae81f1023a00240d38105022a115c2d8818f0206040400e946d24f602cc074839f1001032604480c90b6245b42bd8dec819305f424740c7811205740f8811d011a04d41b5818501660e748ad93f10796001c09382ef01d21cbc738830d1d96471c7a190c904f2052c15383cd0bba177c064816302d2031c05481a710e60454388806720ae175408f817708a60f4c91b418586d605740f8801d0082061c08a93f105e2033c1b7897e823b02241c480a701de00740c3811d022a062c0c4815d10a606140c1819102c601ca0c8c389030203ba0c5c0a7003a061c08e811501120e2407785cf0206057401685ff02da53840934183823e00540844157805a057400e81870b9e056c084902c823b029c0c5808902ba060c0c2818d023a173c8b6800f02110476053818303160e24077801d030e06140c6812700e605fc27d871907d200540ab845302e6179c0728109031e42c482483ef01f619fc9a28067023a03a20c6c11f02b601ca0c2c38901de0614044418b814e0e240778089031300b40c2c16d0301060e1c480ef02c6060654e80a080e7171c039417f8b9201ca0bdc5cb00e505de2e6807282e711b4039416b8c1e01ca0b0c18b00e5057e0c1807282af147c039411f8a2e01ca018c5ff0061040e0f88870814f029c1d38186814f02cc37480a7005603fe00391c701d1029e059838901de03fc1c480a681ff01ac13c80fe814f03bc05380b281ff51c4050400d801a03ea063c5cf0baa17640398429024d010608180c7030e05740208073085a03fc093810901ca42c41f7850b0e3242d2020c0fb018e010425a80e08083031c0208117896a019a020c00f01ca13fc077818702ba447c85c822f04520fbc1fa811702ae14ac0278089023e0104074415781de003c072813503aa174c73982ed098e134424d8171258d045e07284ff02ba049c08487d88207031c1518cd481ff109c0ab80fb07de10648c68066818f0a8c05dc14b01de39c405040b9807a03bc0599031014102de85f80fa8157133408a40a7a942028600380e880d30c9c076404982c644aa01cc02f011100ce044802986c204e2010c1f10205007600e80070051007637d8007003a1fbc0b58021265a12941908033076203fcad040338fde4374a948048804300740b58717036e15441d895a103c21dda00ec38900660ec405580b701421ddc38b801d070a008464f8272804300cc1d8877701421c5c05580b7003a0e146f7802117b21c54017829702c209ca019cdef0aa202ec99683af0e821ddc30b82fb265a37bc01083af05d20a440534029a14601a401e83a7005200cc38980a080671b1401986c308e61b1414980390eee183c44240398d8a0a4c36188f911ba1dbc25b945a80530e9c034803d11f210ec1af87130d8a1b0c01c8029049a507423b87010eee02e479e40399bde0a6475e80390eed01ee005808c80d30e9c063806900f60c2c0af80af012e045a0afc36100f700bc1d3815e80d3031c1d3802f17b2001403480e900f60232034cbd90016001403440c7805e031a0b7c30b061203020b5c7ef1cde1b1438986650949057e07480ef219202320adc60900e5056608a822d0235053ea3780e681c70d84060403d800e038c1b0802f031d002e005803c806f002c01b40db8016036a004c00b0011050600581408033)))) (q (q (ReplayFast.packedGroup 6 0x7e0068621005e028408a400d803a00bc0908041003e02fc01e800d00ce021c0168457005e47c43668f6d01f6419c2e7814e801b00bc09f803d001a014c0164041803e00bc0aa802f00f6011401e802d004209f40179393072a010473f813e808b00b4010836b005e00f408a814b08ae445c0b68089005a07fc022808f1d06173c08040418d9a01043b9401f80ee007c010807980ce0dac017807b19aa03ec130801b803a00bc00d401f805e01dc03380bf005a001c0108391023a0c2c052801701f6044400f80e680ef01dc32b802f234601ea03bc0bf005e001c010836b05460e4c7b68080804300bc010802d02aa035c069802f01920e2c0668087001600a403b80f08043008401780cf00f20222067c02100f202b6017802880f30e2c0694021800e03240698001015a008406b82f1023601e404d4021805e035c0b081970192035c0698001004203e4656819b1eb500860cb80c9019a034c000802101e2046a010c02f032e12342298457007a039c6cc8cad00ce0b2c01040cd803a00bc0c38167022902b601780c901a60004056808d022a049c281802f003a061c17881970012033c2e782790b663a0c229803d1e6621b403380fb01c246342418e72815b03240698001003a0d8409280af019a02b409580d905e2140c067832504f2025c19681a703d2040c22984571e6600f2081c5b302f21232079c7bd00cd03c61788b65231d037e933883881af00bc00e812081a700bc05e40cb800e0302064c02f071202f607780bb800e038a039c17b256a01ca05ccfbb0ed203ec383814d195e14c2049c11f00e500061c5800080e3001c038407d805e0392012d2ab01f500060008def004901463868672804b001c01f8327004e00940ac8027007e0c9c0038001004a050403e80d903e2536406f8097034e03344bb89f3245100ee68190bf006300f47f480fa804b0d8401f4001800200c401f4001800e00fc0058027007e0c9c05c803b02aa48bc1b0814101be0bc4012855f019a0acc2c983290001009601380df00ce025c88f9229195e03ea000c327065e08b4033813f012601dca748025000207a45b19506807748bc01d8309064e03b4085805080771ba4193814105e207c489583cb02c60e548c780bb065e089c04b82a901fe340c01d40bb860e0ca405e40b9807e0c9c0138f6d01760504057807d01b202e40f882f1060e06841e5816306520e5405ec175070902ee01f800b007e0c2419380290173009c0838f6d064e042c0aa8051865e089c116806700a2469409f40999a06089c19740918b9e05fa01fc387004e022404680090b9e01bc00e85ff02b6061c0ae808f05e2040c0f8862f022a001c26380e928060cec01f86471fb501be00485cf00db0324059405d81e60d2409d8850804f539c2c48ded0c5201742aa850f0b1240540f2802707da10dc3a28ec90b16019c0078017003a03c40a888231f2e201c4a2844d098e138c93283ef00da3ef4037834880bb162c07d8ec9004e0074003858b005e03d402a858b002e019c88783ef0122002a02ac0b3026e4bac0044027802e162c013816529ce0fbc033805501f600bc02e4055804e202421b8745263620ca013c58900aa10dc01384130899009e989858900aa04a42aa8017001e500c04c802717390156a7385890a1e14e41f7858b01f6019c3248673002e0fbc2c58067005e015202ec6490ce601568c6805c807703ec01d803c80630c9c090401b803604543348187011a04d4178803101f6038402a8487231a447c95d86f905da057407283ef07e60fe424182290da6133c0168de302e2044a018c36b19aa02ea00dc031001e006a020c73f01f500c61b5808d016602e41ce8007030202a407480cb0e5e0c347b48168803702341b58041000a00b4047808d06d60104016801b0b9e16cc22980310ebe411c04440318c06181401880bd0c3a03a486486c70079006e1b58041030e006c95d90670291015e046836b0082061c06985cf00ad034e046836b0082003c016808f01ae16cc01640a182ba0284059800701d223fc93a85cf024e002408f815f00e5028600e8157030e002406980a082e70e2c0778e710722052a069c0e50dd21204069803d257e02cc016815702ba02ac0af818d02fe049c08484531c6a21e4318415f82c6057c54e80ee81a70ce41c580ef153a058c069839709f601cc2e781570195034e1c580ef1ce209e406980b300d6471a069c157005a057419c838b01de39c41868a9d04f2058ca36817f031a03ec0888453205e20e4069806682cf022400485cf02050586266813e82b301f406c8141019a463a055c0ab02b904be0aa85d101cd00ee01d824280cb1c14033872f01da025c032405585e2015409740ab8156061a09bc39f01d1043e2ea904b1002114c3df407580ea019a047c4ff020d00fe07d8733003a00bc0c382f1026a019c0708649205e463488f85b306764aec188830f07a200fc25981f303d61b5404740f7824a03dc087407181a201c48e381248267366401e412d805e06ba07fc227217e025a066c0af00ee0492065c0b31d9603a205ac12d0ecd011e03e80470181022e0598083a46a049a038c10d0d9e0342037c16112e101b605a87bf007a192c33992dd02b1018600a853a804704dc06585d10199002608e808d00c2008c004806f030e0bc4157827900e2) (q (ReplayFast.packedGroup 6 0x3e0018001004e053402a400b8002009c0734005801e0002001c001001e0032000c00302a6005c002832700260064000838906c201740a340018032004400b8005064e002c359800706c200a40d7807b01d60bc419282ad024a051c13c8037000201ac91a80e6803300140058019000e0d8419683290132025a00cc005064e005c014800500220e240058013021600cc1b0800702860304800827900d602e2008c013002e0014193800b0d6600340038361005203ac01b84ff0a5e15ec9e883ef0032089c008809707120134060804f0325006600b8005000e0d8407581470712002c3598007001a00141b08037002e03ac009832700524f441f784ff0a5e15ec000804d01b5004e034800580fa005c01c802f002e000c08e80090b9e0064037800d003603bc01f812709fa00b400b811d0006003400d80ef007e049c27e8005011a00242e793f1000e050400981090c064cb465e4019802e00242e7806d002e0474001800d000a006c077803f024e017c71a815c8017005c001800b005e003401580e5023a006c077803f024e13f4018852f0a6215ec08483ef003100c6005803d002e00bc015808901ca0474001800d003603bc01f812709fa023417880090b9e001c0a0802d27e20cec009864b0af60424033840f003100b601781f102ba06642da802c805700bc076800b002e00bc01584fd09fe00b4018802901ce064c024818c8063005c017805c8057005c017805d005e005c014800b002e0d840158f6d0062064c02094f3019500c61c48000805700bc07385310a5e15ec005802f1c6a0fbc0aa801987c20032005c107002e000c00580190072000c00b81070016006401e8031005e00aa018c031005e02ca018d1c701960e748dc87690eda114c38485cf2772058c0b6817e803300f400c80330d9e00c2019c327035d00c6018810b000e02e200cc03d013a027c00c839d1092028c8dc876d02c6114c048400b802e00bc019803d0006002c038802f002e000c1c48001020e00f40228067009602cc0158042809700040d780e700b20fbc367872d246a47c43b384530b9e05fc0b1879d1a9101160178017020e0e2400089b900de014c0d740438012049c04585cf0e5a02d201dc0070255002e083803d025a1b3c01d800b238e032a005c12d007a0e24000800b0b52001c0a6400b870e005c0378389002e002c04a8028807704b401e86cf073a16a48dc80fd0eda1c2439684530b9e4ee40b18177023e007601780e6802f001c00b401b805e006c02b8066802f0e2c00b832701da000c00b83270242005c0b7801d0076050c1c88361018a02bc1788fe5007a0f2c9b193b901f607040218481006e03fc087819f028d010e00e8017064e05bc01d814307220d8406280af1fca458413c803d024a010c439806480871da4368900101f609e432e88730d96019c22983f710fa168a01dc0170006158c00b801d00760e441b080af04fa39a411382a305e602dc04b403b802e00f41b0803b04f2010c1c880af012e195c4ed40439cd20e44057403b801a51b407d803b223e045a01dc2270722340c04b401d81c6005e00b838b005e03ba00bc38f072203a400181871ce209e41b5814b002e04b403594a0802f061c006805700f1000e00e802f1bde000c059815d00de0e2c077915b024e001c07483a511fe057c0214003800e000c017805b00760d840a084a6800700bc02d830b06d6005c001801d000e050c0d7807b008a3f94033803d096a012a01dc05b06d600740a18017005e089c0d783610076025a02dc0171bde00bc00e80bb000206bc0768053836a064a00bc391020e37bc00b8192808b08b402d8673015200f2018c0070285000e01780ed003a014c1c5802f07de018c07780b3073a000c1fb806720a601140184003805e04541c580ef003a02cc99d8d8102ba049c13f800280c70e9c017805300f60e2c1f78063044e08b4340806680c700741b081470a52001c0d7832b028603048b08fe504f200f4054946d1f5e03d407d405380a6041c03983ef00c600bc03d4063805e02fc03a801d00ee165c2fa80ad00c604fa03bc07700fe02c404e4077821638d40734075811200240f885cf0c5a18bc2bd84c708a101ce1f789ca80a700bc0768053002f00bc0398e35002e039a039c02f00ba0472029c02f00a50176085802880a7493c0aa40438b9e024a020c00502b6047c545818c804300542d080610a72100c02e8072803f0d240bd400d805e010c00f802701ce003404380d70082133400f8cad1eb607a40b180210246014a010c00d005e008402094130051014e92f81c50379010e020800d01ae021c266801f004e00bc01081270ba218bc0f880890fb6019c1c8801a80830034043801f01ae00841b580150082114c042817b0b9e05ac816857b0ec5010600f800d010e035c00a80de804b104c8f5401f805e04fc010801f005e003406b84cd008203b4012810506c2010a022c3ef07ee03ca012c4ff094e4f4409e822707de019c01280110079010e017800d01ae01040218005299607a46b888708087001c310812f01b640b2012d2dd08ae0fbc1fb9049004a019a020c00d01ae00bc06385cf02b640b40218106803f00bc00f814500ce0fbc00680cd000e03a43de8172803f00840068621005e033400e80ab022a035c00f92dd007a0e44046801b00e9) (ReplayFast.packedGroup 3 0x26c08d80dd001f140c2f185b31d06114c09940038032003c009801100060e2c5a680bc8027002c008c38f000700bc00c8011073e000c002800700f604e409f83c3012e0c92008c00f0032000401391e70039000e0018017000e00441b080030712004c00740118002001c0fb400f8056003c1c48001002a00142d088230042018429c8119003e072c601400f8002006c00080150022006403380050002009c003802f00f6003c0aa80e7027e08b40148f4707860c92008c0670002001c017807b001e08b4008402b8002006e00a931e8033000c0964017805e029a009c143008d00462ce8e190a7204141f78051065d))) (q (ReplayFast.packedGroup 2 0x9c00782f10036005c00c80828037001400681ae80330014008800f05e2005c000802706c248d401d401780061b3c01a803c801f00340018001004e04c406a800f0219004e2818001004e00340018def004603447418d8f0079001e22980030002009c6cc803d28de1ad400380f6802300340018001004e) (q (ReplayFast.packedGroup 1 0x160178001000a00540128002800b000c0008027000a00340078def0fb6030c004800b00260004013800d1bde008c91a80071cd5003e00280110002) (ReplayFast.packedGroup 0 0x215e00140018a1b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38045 : (runProg 6 (evenMask 217) (s38045,get4 s38045 0) p38045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h58 h61 h64 h69 h76 h84 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z5302,Z799,Z799⟩,⟨(R u100 Z1739 100),Z5818,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2434,(R Z7537 u116 116),Z2434,Z2434⟩⟩,⟨⟨Z289,Z4295,Z289,Z289⟩,⟨Z1044,Z5399,Z1044,Z1044⟩,⟨Z1924,(R (R Z6817 u68 68) u119 119),Z1924,Z1924⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4707,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5490,Z1224,Z1224⟩,⟨(R u57 Z2091 57),Z6964,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨Z632,Z5048,Z632,Z632⟩,⟨Z1487,Z5743,Z1487,Z1487⟩,⟨Z2248,(R Z7281 u116 116),Z2248,Z2248⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5324,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5838,Z1763,Z1763⟩,⟨Z2454,Z7639,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z4351,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1075 u69 69),Z5415,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6871 u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2664 u116 116) u119 119)⟩,⟨⟨(R u76 Z478 76),Z4937,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),Z5506,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z7006,Z2131,Z2131⟩,Z3018⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5204,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 Z1562 32),Z5763,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7335,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5367,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1846 100),Z5856,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7701,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4581,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6896,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2764⟩,⟨⟨(R u76 Z523 76),Z4958,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1348 28),Z5558,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7062,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z707 7),Z5229,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1605,Z5782,Z1605,Z1605⟩,⟨Z2336,Z7380,Z2336,Z2336⟩,Z3445⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4243,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z5383,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,(R Z6716 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2548 121),Z7837,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z386 u68 68),Z4646,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1163 71),Z5474,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2061 100),Z6925,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2848⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5017,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5586,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2226,Z7193,Z2226,Z2226⟩,Z3211⟩,⟨⟨(R u71 Z746 71),Z5276,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5801,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2412,Z7454,Z2412,Z2412⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5823,Z1744,Z1744⟩,⟨Z2439,Z7572,Z2439,Z2439⟩⟩,⟨⟨(R Z294 u69 69),Z4305,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1053,Z5403,Z1053,Z1053⟩,⟨Z1937,(R Z6850 u68 68),Z1937,Z1937⟩,Z2620⟩,⟨⟨Z450,Z4722,Z450,Z450⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z6970 u119 119),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2941 57)⟩,⟨⟨Z641,Z5052,Z641,Z641⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5748,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u100 Z2270 100),Z7298,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3706,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z5330,Z871,Z871⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2472,(R Z7658 u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z319 71),Z4365,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R (R Z6879 u68 68) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2671⟩,⟨⟨(R u76 Z482 76),Z4943,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1290 28),Z5542,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2145,Z7019,Z2145,Z2145⟩,(R u57 Z3022 57)⟩,⟨⟨Z679,Z5208,Z679,Z679⟩,⟨Z1590,Z5770,Z1590,Z1590⟩,⟨(R u76 Z2287 76),Z7339,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5371,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z5861,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4591,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z5462,Z1129,Z1129⟩,⟨Z2032,(R Z6900 u119 119),Z2032,Z2032⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z531,Z4962,Z531,Z531⟩,⟨Z1379,Z5570,Z1379,Z1379⟩,⟨Z2195,Z7112,Z2195,Z2195⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z716 7),Z5259,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5786,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7390 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4254,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5387,Z969,Z969⟩,⟨Z1902,(R Z6756 u68 68),Z1902,Z1902⟩,Z2560⟩,⟨⟨(R u1 Z395 1),Z4667,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1177 u119 119),Z5478,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u100 Z2069 100),Z6929,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2878⟩,⟨⟨Z605,Z5024,Z605,Z605⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),Z5716,(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2233,Z7218,Z2233,Z2233⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z758,Z5283,Z758,Z758⟩,⟨(R u65 Z1703 65),Z5805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z7462,Z2418,Z2418⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),Z5316,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1751 100),Z5829,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2444,Z7612,Z2444,Z2444⟩⟩,⟨⟨(R Z298 u69 69),Z4311,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,Z5407,Z1060,Z1060⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6855 u68 68) u119 119),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R Z2635 u179 179)⟩,⟨⟨(R Z462 u12 12),Z4922,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1251 57),Z5498,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2115 121),Z6987,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R Z649 u69 69),Z5193,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5753,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2274,Z7316,Z2274,Z2274⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z5335,Z884,Z884⟩,⟨(R u100 Z1794 100),Z5847,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7673,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z327 71),Z4403,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5426,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨Z493,Z4947,Z493,Z493⟩,⟨(R u94 Z1319 94),Z5548,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7031,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u94 Z684 94),Z5215,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1595,Z5774,Z1595,Z1595⟩,⟨Z2310,Z7349,Z2310,Z2310⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z5375,Z917,Z917⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z5866,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨(R u57 Z2522 57),Z7782,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4611,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,Z6908,Z2050,Z2050⟩,Z2830⟩,⟨⟨(R u76 Z573 76),Z4976,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z5575,Z1386,Z1386⟩,⟨(R Z2210 u171 171),(R Z7144 u119 119),(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5791,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z7414,Z2402,Z2402⟩,Z3495⟩⟩,⟨⟨⟨Z261,Z4274,Z261,Z261⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5391,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1909,(R Z6773 u68 68),Z1909,Z1909⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z415 65),Z4685,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1197 32),Z5482,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2073 100),Z6937,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2897⟩,⟨⟨Z615,Z5038,Z615,Z615⟩,⟨Z1464,Z5733,Z1464,Z1464⟩,⟨Z2237,Z7244,Z2237,Z2237⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u32 Z774 32),Z5294,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1717,Z5809,Z1717,Z1717⟩,⟨Z2426,(R Z7481 u116 116),Z2426,Z2426⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5320,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨Z2450,(R Z7621 u116 116),Z2450,Z2450⟩⟩,⟨⟨(R u7 Z306 7),Z4331,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5411,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1963,(R Z6866 u68 68),Z1963,Z1963⟩,(R (R Z2660 u116 116) u119 119)⟩,⟨⟨(R u76 Z470 76),Z4932,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),Z5502,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z7002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z653,Z5200,Z653,Z653⟩,⟨(R u32 Z1555 32),Z5758,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u76 Z2278 76),Z7326,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5363,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1805,Z5852,Z1805,Z1805⟩,⟨Z2498,Z7682,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z331 71),Z4535,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5430,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R Z518 u12 12),Z4952,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,Z5553,Z1341,Z1341⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7035 u119 119),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u94 Z692 94),Z5219,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1601 u96 96),Z5778,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7366,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4210,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),Z5379,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,Z5870,Z1885,Z1885⟩,⟨(R u121 Z2541 121),(R Z7786 u119 119),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4619,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5470,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2056 u36 36),Z6919,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2834⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5008,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5581,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2215 u171 171),Z7182,(R Z2215 u171 171),(R Z2215 u171 171)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z5272,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1680 u161 161),Z5796,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2407,Z7439,Z2407,Z2407⟩,Z3503⟩⟩,⟨⟨⟨Z268,Z4286,Z268,Z268⟩,⟨Z1023,Z5395,Z1023,Z1023⟩,⟨(R Z1920 u69 69),(R Z6789 u68 68),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z5486,Z1212,Z1212⟩,⟨Z2080,(R Z6945 u119 119),Z2080,Z2080⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z623,Z5044,Z623,Z623⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5739,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2241,Z7261,Z2241,Z2241⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z788,Z5298,Z788,Z788⟩,⟨Z1731,Z5814,Z1731,Z1731⟩,⟨Z2430,Z7506,Z2430,Z2430⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),Z5303,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1740 100),Z5820,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2435,(R Z7538 u119 119),Z2435,Z2435⟩⟩,⟨⟨Z291,Z4298,Z291,Z291⟩,⟨Z1046,Z5400,Z1046,Z1046⟩,⟨Z1925,(R Z6823 u68 68),Z1925,Z1925⟩,Z2613⟩,⟨⟨Z436,Z4711,Z436,Z436⟩,⟨(R u84 Z1227 84),Z5491,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),Z6965,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z635,Z5049,Z635,Z635⟩,⟨Z1490,Z5744,Z1490,Z1490⟩,⟨Z2254,(R Z7282 u119 119),Z2254,Z2254⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5325,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5840,Z1765,Z1765⟩,⟨Z2459,Z7654,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z315 7),Z4361,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z5416,Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6872 u68 68) u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2665 u119 119)⟩,⟨⟨(R u76 Z479 76),Z4938,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5507,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R Z7007 u116 116),Z2136,Z2136⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5205,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u32 Z1563 32),Z5766,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u76 Z2284 76),Z7336,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5368,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1849 100),Z5857,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2505 u128 128),Z7702,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1116 94),Z5458,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2018 71),Z6897,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨(R u76 Z525 76),Z4959,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),Z5564,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2189,Z7076,Z2189,Z2189⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z710 7),Z5232,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5783,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2339,Z7384,Z2339,Z2339⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4246,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z950 84),Z5384,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,(R Z6725 u68 68),Z1898,Z1898⟩,⟨(R u121 Z2550 121),(R Z7839 u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z387,Z4647,Z387,Z387⟩,⟨(R u71 Z1167 71),Z5475,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2062 100),Z6926,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2849⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R u28 Z1398 28),Z5712,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2228,Z7196,Z2228,Z2228⟩,Z3228⟩,⟨⟨(R u71 Z748 71),Z5278,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z7455,Z2413,Z2413⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5311,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5825,Z1746,Z1746⟩,⟨Z2440,Z7599,Z2440,Z2440⟩⟩,⟨⟨(R Z295 u69 69),Z4306,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1054,Z5404,Z1054,Z1054⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6852 u68 68),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2623⟩,⟨⟨Z459,Z4727,Z459,Z459⟩,⟨(R u57 Z1242 57),Z5495,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6975,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z644,Z5054,Z644,Z644⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5750,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2271,Z7301,Z2271,Z2271⟩,Z3327⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3729,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z5332,Z873,Z873⟩,⟨(R Z1790 u36 36),Z5844,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7659 u119 119),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z320 71),Z4366,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5422,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2677⟩,⟨⟨Z484,Z4944,Z484,Z484⟩,⟨(R u28 Z1291 28),Z5544,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2151,(R Z7020 u116 116),Z2151,Z2151⟩,(R u57 Z3029 57)⟩,⟨⟨Z680,Z5211,Z680,Z680⟩,⟨Z1591,Z5771,Z1591,Z1591⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7340,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5372,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5862,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u57 Z2512 57),Z7773,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4594,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5463,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,Z6902,Z2038,Z2038⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨Z535,Z4963,Z535,Z535⟩,⟨Z1381,Z5571,Z1381,Z1381⟩,⟨Z2196,Z7139,Z2196,Z2196⟩,Z3069⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z5787,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7391 u119 119),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4255,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z5388,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1903,(R Z6758 u68 68),Z1903,Z1903⟩,Z2563⟩,⟨⟨(R u1 Z396 1),Z4671,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,Z5479,Z1182,Z1182⟩,⟨Z2070,(R Z6930 u116 116),Z2070,Z2070⟩,Z2884⟩,⟨⟨Z606,Z5025,Z606,Z606⟩,⟨Z1447,Z5718,Z1447,Z1447⟩,⟨Z2234,Z7221,Z2234,Z2234⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u32 Z768 32),Z5284,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1704 65),Z5806,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2420,Z7468,Z2420,Z2420⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5317,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),Z5830,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2446,Z7618,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z302 7),Z4315,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1062,Z5408,Z1062,Z1062⟩,⟨Z1951,(R Z6857 u68 68),Z1951,Z1951⟩,(R Z2637 u179 179)⟩,⟨⟨(R Z464 u12 12),Z4926,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1256,Z5499,Z1256,Z1256⟩,⟨(R u121 Z2117 121),Z6988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z650 u69 69),Z5197,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5754,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u76 Z2275 76),Z7320,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z5336,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1796 100),Z5848,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2485,Z7674,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z328 71),Z4411,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5427,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2719⟩,⟨⟨(R Z514 u12 12),Z4948,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1320 94),Z5549,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7032 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u94 Z686 94),Z5216,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1597,Z5775,Z1597,Z1597⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7350,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z5376,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R u57 Z2525 57),Z7783,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4613,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5467,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),Z6911,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2831⟩,⟨⟨(R u76 Z576 76),Z4977,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,Z5576,Z1387,Z1387⟩,⟨(R Z2212 u171 171),Z7158,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z725 7),Z5267,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5793,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2403,Z7417,Z2403,Z2403⟩,Z3498⟩⟩,⟨⟨⟨Z262,Z4278,Z262,Z262⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5392,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z1911,(R Z6775 u68 68),Z1911,Z1911⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z5483,Z1198,Z1198⟩,⟨(R u100 Z2074 100),Z6940,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z618,Z5040,Z618,Z618⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5734,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2238,(R Z7246 u116 116),Z2238,Z2238⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u32 Z778 32),Z5295,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1718,Z5810,Z1718,Z1718⟩,⟨Z2427,(R Z7482 u119 119),Z2427,Z2427⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5321,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5835,Z1756,Z1756⟩,⟨Z2451,(R Z7622 u119 119),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z308 7),Z4334,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u69 69),Z5412,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6868 u68 68) u119 119),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2661 u116 116) u119 119)⟩,⟨⟨Z473,Z4933,Z473,Z473⟩,⟨(R u121 Z1274 121),Z5503,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z7003,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨Z654,Z5201,Z654,Z654⟩,⟨(R u32 Z1556 32),Z5759,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u100 Z2279 100),Z7327,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z5364,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7683 u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4554,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1107 94),Z5454,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2007 71),Z6893,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R u28 Z1342 28),Z5554,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7036 u116 116) u119 119),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u94 Z695 94),Z5220,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1602 u96 96),Z5779,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7367,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4211,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5380,Z943,Z943⟩,⟨Z1888,Z5871,Z1888,Z1888⟩,⟨(R u121 Z2542 121),Z7791,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z6920,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2836⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5010,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1391 u92 92),Z5582,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2220,Z7184,Z2220,Z2220⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z5273,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z7441,Z2408,Z2408⟩,Z3505⟩⟩,⟨⟨⟨Z269,Z4287,Z269,Z269⟩,⟨Z1025,Z5396,Z1025,Z1025⟩,⟨(R Z1921 u69 69),(R Z6800 u68 68),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u65 Z427 65),Z4699,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),Z5487,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z6947,Z2083,Z2083⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z625,Z5045,Z625,Z625⟩,⟨(R u94 Z1475 94),Z5740,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2242,Z7262,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u76 Z791 76),Z5299,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1732,Z5815,Z1732,Z1732⟩,⟨Z2431,Z7508,Z2431,Z2431⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u96 96),Z5305,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1741 100),Z5821,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2437,Z7553,Z2437,Z2437⟩⟩,⟨⟨Z292,Z4301,Z292,Z292⟩,⟨Z1047,Z5401,Z1047,Z1047⟩,⟨Z1928,(R Z6835 u68 68),Z1928,Z1928⟩,Z2614⟩,⟨⟨Z440,Z4719,Z440,Z440⟩,⟨(R Z1232 u96 96),Z5492,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2097 57),Z6968,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2939 57)⟩,⟨⟨Z637,Z5050,Z637,Z637⟩,⟨(R Z1499 u125 125),Z5745,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7287,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5326,Z859,Z859⟩,⟨Z1777,Z5841,Z1777,Z1777⟩,⟨Z2461,Z7656,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z316 7),Z4362,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5417,Z1077,Z1077⟩,⟨Z1977,(R (R Z6873 u68 68) u119 119),Z1977,Z1977⟩,Z2667⟩,⟨⟨(R u76 Z480 76),Z4941,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1282,Z5508,Z1282,Z1282⟩,⟨Z2138,(R Z7008 u119 119),Z2138,Z2138⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5206,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1566,Z5768,Z1566,Z1566⟩,⟨(R u100 Z2285 100),Z7337,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z5369,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1855 100),Z5858,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7704 u119 119),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4583,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1119 94),Z5459,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2021 71),Z6898,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨(R u76 Z526 76),Z4960,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1358,Z5566,Z1358,Z1358⟩,⟨Z2190,Z7089,Z2190,Z2190⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z713 7),Z5233,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5784,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7388,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4251,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z5385,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z6742 u68 68),Z1899,Z1899⟩,⟨(R u121 Z2551 121),(R Z7845 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4655,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5476,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),Z6927,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2850⟩,⟨⟨Z602,Z5020,Z602,Z602⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5713,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2230,Z7209,Z2230,Z2230⟩,Z3231⟩,⟨⟨(R u71 Z749 71),Z5280,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2414,Z7458,Z2414,Z2414⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z5312,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1749 100),Z5826,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2441,Z7602,Z2441,Z2441⟩⟩,⟨⟨(R Z296 u69 69),Z4307,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1056,Z5405,Z1056,Z1056⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6853 u68 68),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2632⟩,⟨⟨Z460,Z4730,Z460,Z460⟩,⟨(R u57 Z1248 57),Z5496,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2105,Z6976,Z2105,Z2105⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z646 u69 69),Z5055,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5751,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u76 Z2272 76),Z7303,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z882,Z5333,Z882,Z882⟩,⟨Z1791,Z5845,Z1791,Z1791⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7661,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z321 71),Z4367,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5424,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6885,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨Z486,Z4945,Z486,Z486⟩,⟨(R u28 Z1302 28),Z5545,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7021 u119 119),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u94 Z681 94),Z5212,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1592,Z5772,Z1592,Z1592⟩,⟨Z2295,(R Z7342 u119 119),Z2295,Z2295⟩,Z3412⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4058,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z910,Z5373,Z910,Z910⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z5863,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u57 Z2518 57),(R Z7775 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4595,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5464,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,Z2826⟩,⟨⟨Z538,Z4964,Z538,Z538⟩,⟨Z1384,Z5572,Z1384,Z1384⟩,⟨Z2198,Z7141,Z2198,Z2198⟩,Z3071⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5788,Z1659,Z1659⟩,⟨(R Z2347 u125 125),Z7392,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4258,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5389,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨Z1905,(R Z6760 u68 68),Z1905,Z1905⟩,Z2576⟩,⟨⟨(R u1 Z398 1),Z4673,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1191 32),Z5480,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2071,(R Z6931 u119 119),Z2071,Z2071⟩,Z2885⟩,⟨⟨Z609,Z5027,Z609,Z609⟩,⟨Z1458,Z5723,Z1458,Z1458⟩,⟨Z2235,Z7232,Z2235,Z2235⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u32 Z772 32),Z5287,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1706,Z5807,Z1706,Z1706⟩,⟨Z2423,Z7474,Z2423,Z2423⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5318,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),Z5831,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2448,Z7619,Z2448,Z2448⟩⟩,⟨⟨(R u7 Z304 7),Z4329,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,Z5409,Z1064,Z1064⟩,⟨Z1954,(R (R Z6862 u68 68) u119 119),Z1954,Z1954⟩,Z2655⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),Z5500,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z6989,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z651 u69 69),Z5198,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R u100 Z2276 100),Z7321,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),Z5337,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1797 100),Z5850,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2487,(R Z7676 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,Z5428,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2731⟩,⟨⟨(R Z515 u12 12),Z4950,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u94 Z1331 94),Z5550,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2166,(R Z7033 u119 119),Z2166,Z2166⟩,(R u57 Z3034 57)⟩,⟨⟨Z689,Z5217,Z689,Z689⟩,⟨Z1598,Z5776,Z1598,Z1598⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7363,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5377,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1877,Z5868,Z1877,Z1877⟩,⟨(R u121 Z2535 121),Z7784,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5468,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z6913,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2832⟩,⟨⟨(R u76 Z579 76),Z4978,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1388 u92 92),Z5579,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2213 u171 171),Z7173,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z733 71),Z5268,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5794,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R Z7422 u119 119),Z2404,Z2404⟩,Z3500⟩⟩,⟨⟨⟨Z265,Z4282,Z265,Z265⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5393,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨Z1914,(R Z6784 u68 68),Z1914,Z1914⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z421 65),Z4687,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5484,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2075 100),Z6942,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z620,Z5042,Z620,Z620⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5736,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2239,Z7258,Z2239,Z2239⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z780 u12 12),Z5296,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1720,Z5811,Z1720,Z1720⟩,⟨Z2428,(R (R Z7488 u116 116) u119 119),Z2428,Z2428⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z5322,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5836,Z1757,Z1757⟩,⟨Z2452,(R Z7626 u119 119),Z2452,Z2452⟩⟩,⟨⟨(R u7 Z309 7),Z4342,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1073 u69 69),Z5413,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1973 u118 118),(R Z6869 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2662 u116 116) u119 119)⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨(R u121 Z1276 121),Z5504,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z7004,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨Z657,Z5202,Z657,Z657⟩,⟨(R u32 Z1557 32),Z5760,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u76 Z2281 76),Z7329,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z5365,Z897,Z897⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R Z2502 u110 110),(R Z7686 u119 119),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4562,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u94 Z1110 94),Z5455,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2010 71),Z6894,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z520 76),Z4956,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1346 28),Z5556,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2186 u122 122),Z7047,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z700 u110 110),Z5221,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1603 u96 96),Z5780,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2332,(R Z7368 u116 116),Z2332,Z2332⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4223,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z945 84),Z5381,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,Z5872,Z1893,Z1893⟩,⟨(R u121 Z2544 121),(R Z7793 u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4642,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5472,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6921,Z2058,Z2058⟩,Z2839⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5011,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨(R Z1392 u92 92),Z5584,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2222,Z7185,Z2222,Z2222⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z742 71),Z5274,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5799,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,(R Z7442 u116 116),Z2409,Z2409⟩,Z3506⟩⟩,⟨⟨⟨Z270,Z4290,Z270,Z270⟩,⟨Z1032,Z5397,Z1032,Z1032⟩,⟨(R Z1922 u69 69),(R Z6811 u68 68),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨(R u65 Z428 65),Z4702,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5488,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2086 57),Z6955,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z626,Z5046,Z626,Z626⟩,⟨(R u94 Z1476 94),Z5741,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2243,(R Z7264 u119 119),Z2243,Z2243⟩,Z3318⟩,⟨⟨(R u76 Z795 76),Z5300,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1734 u36 36),Z5816,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2432,Z7518,Z2432,Z2432⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5308,Z811,Z811⟩,⟨Z1743,Z5822,Z1743,Z1743⟩,⟨Z2438,Z7561,Z2438,Z2438⟩⟩,⟨⟨Z293,Z4303,Z293,Z293⟩,⟨Z1049,Z5402,Z1049,Z1049⟩,⟨Z1931,(R Z6849 u68 68),Z1931,Z1931⟩,Z2619⟩,⟨⟨Z447,Z4721,Z447,Z447⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨(R u57 Z2099 57),(R Z6969 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z638,Z5051,Z638,Z638⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5746,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2269,Z7295,Z2269,Z2269⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5329,Z864,Z864⟩,⟨(R Z1788 u36 36),Z5842,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2463,Z7657,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z317 7),Z4363,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5420,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z6878 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2668⟩,⟨⟨(R u76 Z481 76),Z4942,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,Z5540,Z1288,Z1288⟩,⟨Z2140,(R Z7015 u119 119),Z2140,Z2140⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5207,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1579,Z5769,Z1579,Z1579⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7338,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5370,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5860,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2507,Z7719,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z338 7),Z4590,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),Z5460,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z6899 u116 116),Z2030,Z2030⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨(R u76 Z529 76),Z4961,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1378,Z5569,Z1378,Z1378⟩,⟨Z2194,Z7101,Z2194,Z2194⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z714 7),Z5234,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1614 32),Z5785,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7389,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4253,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z961,Z5386,Z961,Z961⟩,⟨Z1900,(R Z6755 u68 68),Z1900,Z1900⟩,⟨Z2556,(R Z7850 u119 119),Z2556,Z2556⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5477,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2068 100),Z6928,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2851⟩,⟨⟨Z603,Z5023,Z603,Z603⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5715,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2232,Z7211,Z2232,Z2232⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z751 71),Z5281,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5804,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2415,(R Z7460 u119 119),Z2415,Z2415⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5313,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),Z5827,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2443,(R Z7604 u119 119),Z2443,Z2443⟩⟩,⟨⟨(R Z297 u69 69),Z4310,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1058,Z5406,Z1058,Z1058⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6854 u68 68) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z2634 u179 179)⟩,⟨⟨(R Z461 u12 12),Z4921,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1250 57),Z5497,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2112 121),Z6978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z647 u69 69),Z5056,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5752,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u100 Z2273 100),Z7314,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,Z5334,Z883,Z883⟩,⟨(R u100 Z1793 100),Z5846,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7667,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z322 71),Z4387,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5425,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6886,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z491,Z4946,Z491,Z491⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5546,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7028,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u57 Z3031 57)⟩,⟨⟨Z683,Z5213,Z683,Z683⟩,⟨Z1594,Z5773,Z1594,Z1594⟩,⟨Z2308,Z7348,Z2308,Z2308⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5374,Z915,Z915⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z5864,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨(R u57 Z2521 57),Z7776,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4603,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z5465,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2046,Z6906,Z2046,Z2046⟩,Z2827⟩,⟨⟨Z545,Z4965,Z545,Z545⟩,⟨Z1385,Z5574,Z1385,Z1385⟩,⟨Z2207,Z7142,Z2207,Z2207⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z722 7),Z5264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5790,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z7396 u119 119),Z2401,Z2401⟩,Z3491⟩⟩,⟨⟨⟨Z247,Z4259,Z247,Z247⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5390,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1908,(R Z6761 u68 68),Z1908,Z1908⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u1 Z405 1),Z4675,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1196 32),Z5481,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2072,Z6934,Z2072,Z2072⟩,Z2888⟩,⟨⟨Z611,Z5034,Z611,Z611⟩,⟨Z1461,Z5730,Z1461,Z1461⟩,⟨Z2236,Z7234,Z2236,Z2236⟩,Z3256⟩,⟨⟨Z773,Z5290,Z773,Z773⟩,⟨Z1712,Z5808,Z1712,Z1712⟩,⟨Z2425,(R Z7478 u119 119),Z2425,Z2425⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5319,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),Z5832,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2449,Z7620,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z305 7),Z4330,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,Z5410,Z1067,Z1067⟩,⟨Z1957,(R Z6863 u68 68),Z1957,Z1957⟩,Z2659⟩,⟨⟨(R u76 Z469 76),Z4931,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),Z5501,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z6990 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z652,Z5199,Z652,Z652⟩,⟨(R u32 Z1554 32),Z5756,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7323,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5338,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1799 100),Z5851,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2489,(R Z7677 u119 119),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z330 71),Z4419,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1104 94),Z5429,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1996 7),Z6890,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2735⟩,⟨⟨(R Z517 u12 12),Z4951,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5552,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2171,(R Z7034 u116 116),Z2171,Z2171⟩,(R u121 Z3045 121)⟩,⟨⟨(R u94 Z690 94),Z5218,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1600 u96 96),Z5777,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7364,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4115,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u20 20),Z5378,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,Z5869,Z1879,Z1879⟩,⟨(R u121 Z2538 121),(R Z7785 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4615,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R Z6916 u119 119),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2833⟩,⟨⟨(R u76 Z585 76),Z5007,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1389 u92 92),Z5580,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2214 u171 171),Z7179,(R Z2214 u171 171),(R Z2214 u171 171)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z5270,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5795,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2405,Z7428,Z2405,Z2405⟩,Z3501⟩⟩,⟨⟨⟨Z267,Z4285,Z267,Z267⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5394,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R Z1919 u69 69),(R Z6787 u68 68),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2596⟩,⟨⟨(R u65 Z422 65),Z4691,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5485,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,(R Z6944 u116 116),Z2076,Z2076⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5738,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2240,Z7259,Z2240,Z2240⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u76 Z785 76),Z5297,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1729,Z5812,Z1729,Z1729⟩,⟨Z2429,Z7495,Z2429,Z2429⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z5323,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5837,Z1758,Z1758⟩,⟨Z2453,Z7627,Z2453,Z2453⟩⟩,⟨⟨(R u7 Z310 7),Z4349,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1074 u69 69),Z5414,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6870 u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u76 Z477 76),Z4935,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z5505,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z7005,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z663,Z5203,Z663,Z663⟩,⟨(R u32 Z1560 32),Z5761,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u100 Z2282 100),Z7332,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,Z5366,Z899,Z899⟩,⟨(R u100 Z1845 100),Z5855,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7687 u116 116) u119 119),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨(R u94 Z1113 94),Z5456,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2012 71),Z6895,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u76 Z522 76),Z4957,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1347 28),Z5557,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7056,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨Z705,Z5225,Z705,Z705⟩,⟨(R Z1604 u96 96),Z5781,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2334,(R Z7369 u119 119),Z2334,Z2334⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4235,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z947 84),Z5382,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,(R Z6713 u68 68),Z1894,Z1894⟩,⟨(R u121 Z2547 121),Z7827,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4643,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5473,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z6924,Z2059,Z2059⟩,Z2847⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5016,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨Z1393,Z5585,Z1393,Z1393⟩,⟨Z2224,Z7191,Z2224,Z2224⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),Z5275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,(R Z7443 u119 119),Z2411,Z2411⟩,Z3517⟩⟩,⟨⟨⟨Z288,Z4294,Z288,Z288⟩,⟨Z1038,Z5398,Z1038,Z1038⟩,⟨(R Z1923 u69 69),(R Z6812 u68 68),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5489,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2089 57),Z6962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,⟨⟨Z629,Z5047,Z629,Z629⟩,⟨Z1485,Z5742,Z1485,Z1485⟩,⟨Z2245,Z7279,Z2245,Z2245⟩,Z3319⟩,⟨⟨(R u76 Z797 76),Z5301,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1735 u36 36),Z5817,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2433,Z7533,Z2433,Z2433⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38045 ok38045)
