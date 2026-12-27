import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s23300 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 963870381587218472) (lf 286725) (lf 286725)) (node (lf 1369129474381414440) (lf 1026932873280389196) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53332287348809) (lf 7231799293808627335180) (lf 53332287348809) (lf 53332287348809)) (lf 794689)) (node (node (lf 7527046286980775231620) (lf 1053936877918748716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 1035953267077333092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 8781343815899115896854) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 120407060603027) (lf 1026920777310011446) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681115941660810297348) (lf 1130488178931875862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 999903577189629984) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3252619)) (node (node (lf 1324087979945549858) (lf 112158239719488) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5167947789) (lf 1130507971886301232) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 8560172060188781084734) (lf 811059) (lf 811059)) (lf 85770363011100))) (node (node (node (lf 1597603) (lf 126450682822696) (lf 1597603) (lf 1597603)) (node (lf 12550840499) (lf 8486529211176512684116) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066955) (lf 6493992581253686394892) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 1812111379) (lf 819754092523339828) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 1103463281693196296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727093284) (lf 7010555464011580047382) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539277)) (node (node (lf 121506572230805) (lf 1008906380142968886) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 1130531059885998102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962059) (lf 8560118002699601379364) (lf 131407411962059) (lf 131407411962059)) (lf 116557292929064)) (node (node (lf 57727649128487) (lf 117656200593472) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 134705073340504) (lf 16040845519) (lf 16040845519)) (lf 1728691) (lf 1008892084880932892))) (node (node (node (lf 11074117765) (lf 1008922871206674472) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 8855446079352376918102) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 8560117989505461846028) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 12147925139) (lf 8265042163909842763828) (lf 12147925139) (lf 12147925139)) (node (lf 851282596235411612) (lf 137997836812296) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 128108608643239) (lf 8191237156723686408214) (lf 128108608643239) (lf 128108608643239)) (lf 3342681)) (node (node (lf 778263) (lf 900822188511789114) (lf 778263) (lf 778263)) (node (lf 5973286921) (lf 1130525562596212762) (lf 5973286921) (lf 5973286921)) (node (lf 62129856929895) (lf 882796792335859750) (lf 62129856929895) (lf 62129856929895)) (lf 112159514787904)) (node (node (lf 1342130966965346338) (lf 128651317035072) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14430134419) (lf 738665111585325064) (lf 14430134419) (lf 14430134419)) (lf 16577650871) (lf 8265105201110486532124))) (node (node (node (lf 1155211) (lf 125352379449384) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 1053962167626055770) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338137) (lf 8559982885914686996500) (lf 6510338137) (lf 6510338137)) (lf 3309873)) (node (node (lf 118209782145171) (lf 1026919679140855860) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 1130507969470382092) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 7453340374375221149722) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 55528894308389) (lf 1080966173204283450) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246156249423938) (lf 1103483074781839396) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1974385) (lf 882802289893998640) (lf 1974385) (lf 1974385)) (lf 1026943869671735392)) (node (node (lf 1062952877965025444) (lf 1008916275747618888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1098999269653250196) (lf 5682263784414951669772) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1941725) (lf 819754091852234792)))) (node (node (node (node (lf 1161964990027153412) (lf 100063611633704) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 132503030849709) (lf 1080976068808933452) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 6789095450437302304780) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 1433739) (lf 918828890037256236) (lf 1433739) (lf 1433739)) (node (lf 35737953558581) (lf 1080989263351119972) (lf 35737953558581) (lf 35737953558581)) (node (lf 15772475619) (lf 855766396733489174) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 981870491076804746) (lf 7822320307239519846454) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840311491) (lf 1103473178237517846) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 1071964470836232224) (lf 132506789388489) (lf 132506789388489)) (lf 3473785)) (node (node (lf 100617059360931) (lf 1008922871206674496) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 1103486374658949176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1044939574134636606) (lf 2007267) (lf 2007267)) (lf 810733702887145500))) (node (node (node (lf 1409359877) (lf 8456241192) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 8855473099850629562452) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675162) (lf 747674506776330252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 14161191059) (lf 918833285130879028) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 134699301470216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 8781442895090918227990) (lf 130307497435301) (lf 130307497435301)) (lf 3260753)) (node (node (lf 990895282651873428) (lf 1035927978309894198) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6912925769) (lf 1103472078994309146) (lf 6912925769) (lf 6912925769)) (node (lf 1126029664987136202) (lf 1071947978161602598) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 9060679720)) (node (node (lf 26940786647049) (lf 1053965465221333056) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890715720) (lf 5460866824533992112136) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 2007221) (lf 85769960554524))) (node (node (node (lf 13221798021) (lf 116556286296104) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 1035945570495938646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 8560172032700990390284) (lf 69825498701911) (lf 69825498701911)) (lf 3522857)) (node (node (lf 14295474325) (lf 7896161325630509187124) (lf 14295474325) (lf 14295474325)) (node (lf 69823350956087) (lf 1130534357481406472) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526567) (lf 1044917583902081046) (lf 131407143526567) (lf 131407143526567)) (lf 3473755)) (node (node (lf 2617548835) (lf 963872582892437562) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 16844668960) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648379043718709350) (lf 855785088431357994) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 125353654517824)) (node (node (lf 24741897609229) (lf 918844283200045128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 6789194527430081380360) (lf 1744981) (lf 1744981)) (lf 8120901689) (lf 8412724189696705167388))) (node (node (node (lf 42334217805837) (lf 126452293746728) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091735) (lf 8486529217773582450784) (lf 105015777091735) (lf 105015777091735)) (node (lf 794713) (lf 1044916484389994516) (lf 794713) (lf 794713)) (lf 3473717)) (node (node (lf 12416376969) (lf 1080962874669400116) (lf 12416376969) (lf 12416376969)) (node (lf 15235326147) (lf 1103509461450686476) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 1044919782925336602) (lf 57731273269289) (lf 57731273269289)) (lf 3441003)) (node (node (lf 125905692565667) (lf 963880277192015936) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206509461699) (lf 1103503965503078436) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584161841) (lf 7453340390867895566392) (lf 7584161841) (lf 7584161841)) (lf 126453166309478)) (node (node (lf 8707709976289488437388) (lf 1026930674257133640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401623) (lf 666609713483513868) (lf 5973401623) (lf 5973401623)) (lf 8523735135) (lf 954862082686615592)))) (node (node (node (node (lf 1597573) (lf 102263037575208) (lf 1597573) (lf 1597573)) (node (lf 1080961229026328720) (lf 8855401042256591503444) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900407449987498056) (lf 792710503452639244) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178761)) (node (node (lf 1695919) (lf 1008900882987483180) (lf 1695919) (lf 1695919)) (node (lf 66524816023607) (lf 1080990362460094566) (lf 66524816023607) (lf 66524816023607)) (node (lf 15772442787) (lf 999881586956828694) (lf 15772442787) (lf 15772442787)) (lf 3342663)) (node (node (lf 1286173) (lf 918834387595395126) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 1130507970141470742) (lf 125908377215173) (lf 125908377215173)) (node (lf 131957033566408) (lf 1071984262045827104) (lf 131957033566408) (lf 131957033566408)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 1080980466318344256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097464516) (lf 1103503966845255736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023651) (lf 999906875724726340) (lf 2023651) (lf 2023651)) (lf 8264961085922410414108))) (node (node (node (lf 2483134469) (lf 1035937872303685672) (lf 2483134469) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 1053958869091172436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832853205) (lf 7453232280287582666764) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 12013756563) (lf 1008905279020466228) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450842) (lf 134699301552136) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9003074083391570215076) (lf 7231979443291280621590) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 270363) (lf 900822184887844922) (lf 270363) (lf 270363)) (node (lf 179227241136194) (lf 1103483074110750746) (lf 179227241136194) (lf 179227241136194)) (node (lf 15906726061) (lf 7010591501604692099110) (lf 15906726061) (lf 15906726061)) (lf 98965375156276)) (node (node (lf 57728186064937) (lf 1035953265466703936) (lf 57728186064937) (lf 57728186064937)) (node (lf 5704933395) (lf 630578717441228808) (lf 5704933395) (lf 5704933395)) (lf 8121147447) (lf 900805695837372444))) (node (node (node (lf 1122313) (lf 117655797940264) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 117656200872022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025195727) (lf 675621310113693716) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 117110136348821) (lf 8265105214304626065460) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819316910) (lf 1130485979237498892) (lf 12819316910) (lf 12819316910)) (node (lf 1108013067185963174) (lf 8781695096670051434518) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3375461)) (node (node (lf 12013838499) (lf 981886981401952314) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 138002265882656) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090799) (lf 7010591507102250238000) (lf 132507192090799) (lf 132507192090799)) (lf 9329164352)) (node (node (lf 1351106279510409228) (lf 954873080219074632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531270608053633044) (lf 7231952413996934955016) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2056411) (lf 1026906485001322524))) (node (node (node (lf 95117487743109) (lf 8456699944) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015642841239) (lf 1026943868799320160) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101313244) (lf 8560117993903508357140) (lf 15101313244) (lf 15101313244)) (lf 3408183)) (node (node (lf 12349259924) (lf 7822257256844736544822) (lf 12349259924) (lf 12349259924)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 999895880608120864) (lf 66527500738633) (lf 66527500738633)) (lf 3285391)) (node (node (lf 125906229436549) (lf 109959216431168) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 1130504672680280102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1085498367919587504) (lf 882806687940509752) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9329164408)) (node (node (lf 12819226791) (lf 1080973869785677896) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145746) (lf 7231790286609372577804) (lf 135254830145746) (lf 135254830145746)) (lf 1040497) (lf 1026919677798285352)))) (node (node (node (node (lf 1335435) (lf 117653516058664) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 8412724220483030745172) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 999876089398689804) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293449)) (node (node (lf 11879456905) (lf 1053936879261270060) (lf 11879456905) (lf 11879456905)) (node (lf 66524279119913) (lf 128651317149802) (lf 66524279119913) (lf 66524279119913)) (node (lf 1603338648727339076) (lf 855766396733571094) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391821)) (node (node (lf 18143888187405) (lf 963870383869182006) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 137998776336406) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 6789194542823244169252) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819740903416971292)) (node (node (lf 22542605918217) (lf 1008923970718318656) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 134702925807678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056403) (lf 837755300651417628))) (node (node (node (lf 10000343173) (lf 1035940071326973992) (lf 10000343173) (lf 10000343173)) (node (lf 1387137825643986964) (lf 116556689244244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305037) (lf 7010591487311040937996) (lf 15101305037) (lf 15101305037)) (lf 3277089)) (node (node (lf 46732801187861) (lf 1080962874132135988) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 1130504670667014152) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 8560145016600784257046) (lf 7047274535) (lf 7047274535)) (lf 3539285)) (node (node (lf 221207) (lf 1080966172667019322) (lf 221207) (lf 221207)) (node (lf 4899512329) (lf 1130511268944838682) (lf 4899512329) (lf 4899512329)) (node (lf 15906676941) (lf 8191183122324250886182) (lf 15906676941) (lf 15906676941)) (lf 100064887291958)) (node (node (lf 89464347826477860678565896) (lf 1053968763756265536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14295916739) (lf 828737101985218568) (lf 14295916739) (lf 14295916739)) (lf 7986798647) (lf 8265096193911231774748))) (node (node (node (lf 145140367032329) (lf 1035951066443415592) (lf 145140367032329) (lf 145140367032329)) (node (lf 34638307680295) (lf 8855473103149164445786) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269373646) (lf 8781325800401094754324) (lf 123160269373646) (lf 123160269373646)) (lf 3522861)) (node (node (lf 1252047979033059346) (lf 981883682867068980) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 35738356228129) (lf 1103472078054785036) (lf 35738356228129) (lf 35738356228129)) (node (lf 62129454243941) (lf 1044919782924877850) (lf 62129454243941) (lf 62129454243941)) (lf 3539301)) (node (node (lf 1017911383462019235) (lf 1035930176930496570) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127556839309448) (lf 134705744511008) (lf 127556839309448) (lf 127556839309448)) (node (lf 1080995317913796782) (lf 7231979457584931782704) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1026937272601968724)) (node (node (lf 103915728511117) (lf 963880279876485192) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653364932) (lf 7231979435594699227144) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056381) (lf 1080949680932519964))) (node (node (node (lf 6346382602072256233604) (lf 837764096744439852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 1080987064327864416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1859683) (lf 6493947550754970746902) (lf 1859683) (lf 1859683)) (lf 3506491)) (node (node (lf 1269787) (lf 900819985864589366) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1103489670777962516) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642281) (lf 101160975794208) (lf 66528037642281) (lf 66528037642281)) (lf 3359091)) (node (node (lf 1026919682161262724) (lf 1008918473160097856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 138000520839210) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 999900278654959672) (lf 974947) (lf 974947)) (lf 1026906483658653724)) (node (node (lf 35737416605737) (lf 954875279644983372) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254830145686) (lf 8559955859918876213260) (lf 135254830145686) (lf 135254830145686)) (lf 991329) (lf 98964099989544))))) (node (node (node (node (node (lf 548869) (lf 1008906378532012072) (lf 548869) (lf 548869)) (node (lf 1369155862660481064) (lf 1035940072535146572) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 66526963769431) (lf 7453160222693544607756) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 1187979) (lf 94566053576748) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 1053967665184194660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 82466190917654) (lf 15772459235) (lf 15772459235)) (lf 3227973)) (node (node (lf 120409073885339) (lf 1035927976698970166) (lf 120409073885339) (lf 120409073885339)) (node (lf 112713432342723) (lf 134700240994326) (lf 112713432342723) (lf 112713432342723)) (node (lf 132506789404901) (lf 1044939574134423584) (lf 132506789404901) (lf 132506789404901)) (lf 3375481)) (node (node (lf 1324114368224616482) (lf 112158642372672) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1495237412451287052) (lf 1130514568956166192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 8781532989073698357310) (lf 679987) (lf 679987)) (lf 774704905868115996))) (node (node (node (lf 7158066364012550996100) (lf 128649974513704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170915) (lf 8855464092651374805076) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 6789140486433576091660) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 10134659219) (lf 819754096281436212) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 1103464381204840456) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474425509) (lf 792716003695263766) (lf 128108474425509) (lf 128108474425509)) (lf 3178833)) (node (node (lf 103914386186381) (lf 1026920778652483638) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412670170696942895236) (lf 1130534358420930582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234498250) (lf 7231979450987862016036) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 116557561364520)) (node (node (lf 31338833174537) (lf 119854821228608) (lf 31338833174537) (lf 31338833174537)) (node (lf 184724396539976) (lf 134705744511064) (lf 184724396539976) (lf 184724396539976)) (lf 9224480056518695862450) (lf 1026906483658850332))) (node (node (node (lf 13221601413) (lf 1026937269984591912) (lf 13221601413) (lf 13221601413)) (node (lf 103916265447589) (lf 1008923972329013334) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 7453340366678639755276) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 14295408787) (lf 900818889574252596) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 1103503963624030216) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726957799) (lf 8781532967083465801750) (lf 135805726957799) (lf 135805726957799)) (lf 3359067)) (node (node (lf 778303) (lf 918836586618650682) (lf 778303) (lf 778303)) (node (lf 7047028745) (lf 1130534358689366042) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574827) (lf 8560172046994641551398) (lf 69826572574827) (lf 69826572574827)) (lf 116557561364544)) (node (node (lf 1417261) (lf 131949449314368) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 6789149491433807593480) (lf 14698569923) (lf 14698569923)) (lf 135805122822326) (lf 963856090218020892))) (node (node (node (lf 1269899) (lf 125352782102568) (lf 1269899) (lf 1269899)) (node (lf 93696104703966975552176150) (lf 1080983765390327898) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332690018337) (lf 828743699054985236) (lf 53332690018337) (lf 53332690018337)) (lf 3326257)) (node (node (lf 963870385950048390) (lf 1035926878395613236) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 1103489670241091596) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 855768597501820954) (lf 62129454243881) (lf 62129454243881)) (lf 3228009)) (node (node (lf 55528894341157) (lf 102263038083130) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246157188948034) (lf 1103489671851704356) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 7584211049) (lf 8560289146082511536176) (lf 7584211049) (lf 7584211049)) (lf 123154631475296)) (node (node (lf 1062946280693858444) (lf 1008916276150272072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 666609712812425228) (lf 1761367) (lf 1761367)) (lf 1941693) (lf 98960341893160)))) (node (node (node (node (lf 1138821) (lf 100064014286888) (lf 1138821) (lf 1138821)) (node (lf 132503030833297) (lf 112158642733132) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 7010456379322219577356) (lf 66526426865737) (lf 66526426865737)) (lf 3326211)) (node (node (lf 1695883) (lf 954857687458938924) (lf 1695883) (lf 1695883)) (node (lf 31339772813353) (lf 125352782266468) (lf 31339772813353) (lf 31339772813353)) (node (lf 15504007363) (lf 882787994900365334) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 981886983818403978) (lf 8265042165009354391606) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125908377182403) (lf 137998775959574) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957033582820) (lf 1044946171204288544) (lf 131957033582820) (lf 131957033582820)) (lf 3506553)) (node (node (lf 127005875298467) (lf 1026937269984591936) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849485) (lf 1103489673193881656) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 1071961172301512766) (lf 2007251) (lf 2007251)) (lf 810733703289798684))) (node (node (node (lf 2483101701) (lf 954873077803057192) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 1035944470581657684) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 6789149493632830849036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227925)) (node (node (lf 10403111059) (lf 954862082686713908) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 137997836353544) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 7010591492808599076886) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293521)) (node (node (lf 990895282651873420) (lf 1053942376416755766) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 179226167279682) (lf 1130494776270176282) (lf 179226167279682) (lf 179226167279682)) (node (lf 1126030764498763978) (lf 6789194543922755797030) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 9329115176)) (node (node (lf 57727649128485) (lf 1080987063388209216) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 5682227753418909384712) (lf 1728595) (lf 1728595)) (lf 8523817079) (lf 85770363207708))) (node (node (node (lf 1122439) (lf 116556688949288) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759956) (lf 8855491115348650704982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338135) (lf 8560199054298754662412) (lf 6510338135) (lf 6510338135)) (lf 3162411)) (node (node (lf 12147925125) (lf 8265096207105371308084) (lf 12147925125) (lf 12147925125)) (node (lf 69823216705591) (lf 1103463281961631756) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 1071939182068957206) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 2885984291) (lf 963872583295090746) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 134702522892320) (lf 7047159881) (lf 7047159881)) (node (lf 1648386740367253606) (lf 909828284765110314) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 9060679744)) (node (node (lf 26941055082509) (lf 7896161336625625464904) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 7231916385199915925512) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313) (lf 8486511165991677591580))) (node (node (node (lf 1206988891270258692) (lf 128650914381864) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101717107859607) (lf 8634103170363527299168) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288929) (lf 6789149498030877360148) (lf 6510288929) (lf 6510288929)) (lf 3506485)) (node (node (lf 12416360585) (lf 1080962875072053300) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 1103512759985618956) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 828753594659684384) (lf 66528037642341) (lf 66528037642341)) (lf 3457387)) (node (node (lf 125906229436579) (lf 1008916274136809536) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314800843) (lf 1103509463061299236) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192074417) (lf 855785090176237624) (lf 132507192074417) (lf 132507192074417)) (lf 128652189565034)) (node (node (lf 11879702695) (lf 1035937873511891016) (lf 11879702695) (lf 11879702695)) (node (lf 6376054807) (lf 6493920523659648335884) (lf 6376054807) (lf 6376054807)) (lf 69826438225983) (lf 963869282075574312)))) (node (node (node (node (lf 1204359) (lf 109955995140136) (lf 1204359) (lf 1204359)) (node (lf 131953275027600) (lf 963886876543598676) (lf 131953275027600) (lf 131953275027600)) (node (lf 1794139) (lf 828739301008474124) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 927837190414745734) (lf 8855473077860397006892) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 66524279136297) (lf 126452293894246) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 1044917583901622294) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 18143888236565) (lf 8265096208204882935862) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 1103489670912180246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 6789149506826970382372) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 116556286296128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 1103509464403476536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 1044942872669519940) (lf 2023635) (lf 2023635)) (lf 819740902141902876))) (node (node (node (lf 4630618117) (lf 1080973869248479272) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 1053958869493825620) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 747674509863337996) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 14161240211) (lf 1026919677798383668) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 137997836435464) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041038983332) (lf 7453340372176197894166) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424597)) (node (node (lf 270359) (lf 954865381221597242) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 1103486372645683226) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 7231952430489609371686) (lf 16175177957) (lf 16175177957)) (lf 98965375615028)) (node (node (lf 57727649128457) (lf 1080989262411497536) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (lf 8523800679) (lf 918820093944234012))) (node (node (node (lf 145138219294724) (lf 1035947767908483112) (lf 145138219294724) (lf 145138219294724)) (node (lf 1499191) (lf 1008926171352268890) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 6493929535256949604372) (lf 123710025162959) (lf 123710025162959)) (lf 3326251)) (node (node (lf 117110136283269) (lf 8486466143189543338036) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819284142) (lf 1103466580496564236) (lf 12819284142) (lf 12819284142)) (node (lf 1108016365787996326) (lf 828746997589868570) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3391845)) (node (node (lf 15235063971) (lf 981886981804605498) (lf 15235063971) (lf 15235063971)) (node (lf 15570903236) (lf 16442392608) (lf 15570903236) (lf 15570903236)) (node (lf 132507192058063) (lf 828759094365454384) (lf 132507192058063) (lf 132507192058063)) (lf 1053952273296474184)) (node (node (lf 103915728511141) (lf 954873080621727816) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522401300) (lf 7453313342881852227592) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2056379) (lf 1035913684256079900))) (node (node (node (lf 95118293082253) (lf 810742499382820908) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617327796375) (lf 8855473106447699329120) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101313244) (lf 7453367392674450538516) (lf 15101313244) (lf 15101313244)) (lf 3424567)) (node (node (lf 101165137297544) (lf 8264979114614571089974) (lf 101165137297544) (lf 101165137297544)) (node (lf 46734412161093) (lf 1103473178103300116) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738601) (lf 1044931877552914464) (lf 66527500738601) (lf 66527500738601)) (lf 3309935)) (node (node (lf 810742502000967812) (lf 109959619084352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478226456714) (lf 1130507971215212582) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507124990128) (lf 8560172056890246201400) (lf 132507124990128) (lf 132507124990128)) (lf 85766202261532)) (node (node (lf 16040452263) (lf 1080973870188331080) (lf 16040452263) (lf 16040452263)) (node (lf 122060220809366) (lf 7453151215494289850380) (lf 122060220809366) (lf 122060220809366)) (lf 1040481) (lf 1035926877187244072)))) (node (node (node (node (lf 1597579) (lf 119852807749672) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 8855446078252865290324) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 1044912086343483404) (lf 122610379350219) (lf 122610379350219)) (lf 3326217)) (node (node (lf 96766755176584) (lf 1080958476622889004) (lf 96766755176584) (lf 96766755176584)) (node (lf 66524816023593) (lf 131949852033136) (lf 66524816023593) (lf 66524816023593)) (node (lf 1603338648727339044) (lf 1044917583901704214) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440973)) (node (node (lf 1279038238836817932) (lf 963870384271835190) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 1103503964563554326) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 792723700276658212) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85771235622940)) (node (node (lf 57727112241189) (lf 1026938369496236096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 1130525565012131902) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056371) (lf 837755301054070812))) (node (node (node (lf 11074084997) (lf 112158239719464) (lf 11074084997) (lf 11074084997)) (node (lf 1387139475112755220) (lf 981902374564741206) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15101304989) (lf 7231952416195958210572) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 10182836931262867980292) (lf 98964100087860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058221) (lf 1103489669972656136) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 8781505945485701529622) (lf 7449927719) (lf 7449927719)) (lf 3178841)) (node (node (lf 516123) (lf 102262634971194) (lf 516123) (lf 516123)) (node (lf 729161) (lf 1130514567479771162) (lf 729161) (lf 729161)) (node (lf 15906676909) (lf 8560118003799113007142) (lf 15906676909) (lf 15906676909)) (lf 102263910039610)) (node (node (lf 58827831877675) (lf 126451891093568) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 882780298318970888) (lf 14295916691) (lf 14295916691)) (lf 7986667575) (lf 8412670146501176623132))) (node (node (node (lf 13490004101) (lf 123153356161064) (lf 13490004101) (lf 13490004101)) (node (lf 30239992635415) (lf 1035947769116541018) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269340878) (lf 6789095454835348815892) (lf 123160269340878) (lf 123160269340878)) (lf 3178801)) (node (node (lf 12282159251) (lf 1008905280631341108) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 1103473177566429196) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 6789149501329412243482) (lf 66527500755045) (lf 66527500755045)) (lf 3359079)) (node (node (lf 1351717) (lf 1035930177333149754) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 138004279394336) (lf 1663051) (lf 1663051)) (node (lf 1080995317913600174) (lf 855780692129726512) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 116557293224020)) (node (node (lf 103915460010125) (lf 981894677983346760) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 855758701897170952) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2007277) (lf 85770363666460))) (node (node (node (lf 7526974222789667537028) (lf 918828887084367916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 123153759010912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 7010456384819777716246) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 50031738724379) (lf 954863182198341686) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412128261) (lf 134700107235348) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129453998121) (lf 1044936275599491104) (lf 62129453998121) (lf 62129453998121)) (lf 3391859)) (node (node (lf 8412526040113556504708) (lf 1035940071326974016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996997) (lf 134702522892330) (lf 5167996997) (lf 5167996997)) (node (lf 974931) (lf 1044936275599753272) (lf 974931) (lf 974931)) (lf 1035913683047612444)) (node (node (lf 62125695672361) (lf 981896877006602316) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 8781316788803793485836) (lf 53332287348821) (lf 53332287348821)) (lf 991297) (lf 98964502642728))))) (node (node (node (node (node (lf 548883) (lf 1026920777309929512) (lf 548883) (lf 548883)) (node (lf 1369155863667154988) (lf 1053954471044661324) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 66526426882121) (lf 8559964867118130970636) (lf 66526426882121) (lf 66526426882121)) (lf 3195139)) (node (node (lf 1433745) (lf 94566456229932) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 1053967665586847844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 792716001010778134) (lf 15369789635) (lf 15369789635)) (lf 3342661)) (node (node (lf 120409073868947) (lf 100063611715638) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 137998775877654) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608659657) (lf 107758045659168) (lf 128108608659657) (lf 128108608659657)) (lf 3408249)) (node (node (lf 10847144912192706764834) (lf 963886874261880896) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 121509793849541) (lf 1130525564072607792) (lf 121509793849541) (lf 121509793849541)) (node (lf 1666396739890462770) (lf 8560199081786545356862) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 774704906270769180))) (node (node (node (lf 1089541) (lf 131948912050216) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 1026937271326900308) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 7010501415318493364236) (lf 122610245001371) (lf 122610245001371)) (lf 3326221)) (node (node (lf 10403094675) (lf 819754096684089396) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 1130485978969063432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909316706469) (lf 8191147084731138834454) (lf 125909316706469) (lf 125909316706469)) (lf 3211601)) (node (node (lf 846763051944411276) (lf 1026920779055136822) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 134700509429786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1126030764565946594) (lf 8191237164420267802660) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 125353654517800)) (node (node (lf 57728185999399) (lf 119855223881792) (lf 57728185999399) (lf 57728185999399)) (node (lf 184725470281800) (lf 138004279394392) (lf 184725470281800) (lf 184725470281800)) (lf 2007269) (lf 1035913683047809052))) (node (node (node (lf 11074183301) (lf 1035944469373550632) (lf 11074183301) (lf 11074183301)) (node (lf 101716973625493) (lf 8486529212276024311894) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034775) (lf 8560145011103226118156) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 117110136283283) (lf 918833288083767348) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592315) (lf 1130531058946473992) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777063) (lf 8560199059796312801302) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 1297089473536073756) (lf 954865383637680186) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 5973286981) (lf 134701180551200) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574823) (lf 909818390100131878) (lf 69826572574823) (lf 69826572574823)) (lf 119856096297024)) (node (node (lf 26941055131685) (lf 131949851967552) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 747672310840082440) (lf 14698569875) (lf 14698569875)) (lf 8121032793) (lf 963856090620674076))) (node (node (node (lf 1663115) (lf 1080990361923141672) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 1080983765792981082) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 855765297221861396) (lf 794719) (lf 794719)) (lf 3375413)) (node (node (lf 10134659209) (lf 1053941276905127988) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1103492968776024076) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 8191210137324945391642) (lf 66527500755017) (lf 66527500755017)) (lf 3359083)) (node (node (lf 88255274378863047984037892) (lf 918844280247222336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813212455107) (lf 1103492970386636836) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584210993) (lf 8781695110963702595632) (lf 7584210993) (lf 7584210993)) (lf 125353654681700)) (node (node (lf 1062952877965025420) (lf 8486529204579442917448) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376071255) (lf 6051198665889813790732) (lf 6376071255) (lf 6376071255)) (lf 1810621) (lf 900818886352863272)))) (node (node (node (node (lf 1204357) (lf 102258876825640) (lf 1204357) (lf 1204357)) (node (lf 97318457409680) (lf 8265105231896812109908) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 693631314334793740) (lf 66526963769417) (lf 66526963769417)) (lf 3514795)) (node (node (lf 1433735) (lf 981879284820557868) (lf 1433735) (lf 1433735)) (node (lf 66524279136309) (lf 8855491124144743727206) (lf 66524279136309) (lf 66524279136309)) (node (lf 15504007331) (lf 909809593067241494) (lf 15504007331) (lf 15504007331)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 900819989085880374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747322053) (lf 1103483073842315286) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542600) (lf 127550328864800) (lf 128108541542600) (lf 128108541542600)) (lf 3539321)) (node (node (lf 127005875364007) (lf 1035944469373550656) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 1103492971728814136) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 8781695118660283990078) (lf 2007219) (lf 2007219)) (lf 6863008536317934354460))) (node (node (node (lf 4630585349) (lf 1008916274136809512) (lf 4630585349) (lf 4630585349)) (node (lf 12550824099) (lf 1035944470984310868) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 7010510422517748121612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326229)) (node (node (lf 12013723795) (lf 963869282075672628) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065261234) (lf 1103472077786349576) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9003074085041039229092) (lf 828744800714293270) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673)) (node (node (lf 8117414155484147122316) (lf 1080963974181027894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 179227241021506) (lf 137999044395034) (lf 179227241021506) (lf 179227241021506)) (node (lf 16175177963) (lf 7453277330577507614758) (lf 16175177963) (lf 16175177963)) (lf 94567329103916)) (node (node (lf 57727112224777) (lf 123153356161088) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 630578716770140168) (lf 5839167571) (lf 5839167571)) (lf 8121147495) (lf 8265042150715703230492))) (node (node (node (lf 1237127) (lf 1008923970718318632) (lf 1237127) (lf 1237127)) (node (lf 9002839869819446395028) (lf 1080981566367072342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451415) (lf 1044912086343942156) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 14295408773) (lf 954862085102796852) (lf 14295408773) (lf 14295408773)) (node (lf 105015844192430) (lf 1130484879725854732) (lf 105015844192430) (lf 105015844192430)) (node (lf 1108016365787996386) (lf 8560289131788860375062) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3318163)) (node (node (lf 2886000675) (lf 8634058113476532584506) (lf 2886000675) (lf 2886000675)) (node (lf 5973286921) (lf 138001460477984) (lf 5973286921) (lf 5973286921)) (node (lf 132507192090855) (lf 101160975794218) (lf 132507192090855) (lf 132507192090855)) (lf 9329115200)) (node (node (lf 1351106279510458404) (lf 8265096218100487585864) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1531272257522516036) (lf 792708307113869320) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 13872496543862660726840) (lf 1008892086491807772))) (node (node (node (lf 1207006483456303108) (lf 131949449314344) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 135802102669479) (lf 8855464099248444571744) (lf 135802102669479) (lf 135802102669479)) (node (lf 794657) (lf 7010555462912068419604) (lf 794657) (lf 794657)) (lf 3522869)) (node (node (lf 101165137297544) (lf 98964503199796) (lf 101165137297544) (lf 101165137297544)) (node (lf 15235375299) (lf 1103464382010146836) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 882802288551657504) (lf 62129454227529) (lf 62129454227529)) (lf 3162479)) (node (node (lf 125906229502117) (lf 1026930672914726976) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 1130500274633703462) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507057856689) (lf 8781505964177399201848) (lf 132507057856689) (lf 132507057856689)) (lf 131950456012912)) (node (node (lf 12819243183) (lf 1035937873914544200) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 6789068428839538032652) (lf 122609976631447) (lf 122609976631447)) (lf 14093884494345342271550) (lf 981883680853491752)))) (node (node (node (node (lf 1597575) (lf 112155286831144) (lf 1597575) (lf 1597575)) (node (lf 131953275011216) (lf 963886876946251860) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558297154224275530) (lf 855760899175350284) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227913)) (node (node (lf 9731940489) (lf 1035922480349102124) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 1080992561483350122) (lf 35737953542185) (lf 35737953542185)) (node (lf 57731139264581) (lf 1071939182068498454) (lf 57731139264581) (lf 57731139264581)) (lf 3244363)) (node (node (lf 18143888236557) (lf 954863184614424630) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 1130514567211335702) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 747687704002871332) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 1035927981531652230) (lf 116556688949312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062962225558880396) (lf 1103512762938409016) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1044957166320730200) (lf 2023603) (lf 2023603)) (lf 819740902544556060))) (node (node (node (lf 4630683653) (lf 109959216431144) (lf 4630683653) (lf 4630683653)) (node (lf 1387139475112869924) (lf 1080980466855444564) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853149) (lf 909804095509184524) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 1035926877187342388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 1130500272620437512) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 855766398478565398) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 516129) (lf 1008908577555349562) (lf 516129) (lf 516129)) (node (lf 598085) (lf 1130507970409906202) (lf 598085) (lf 598085)) (node (lf 16175177933) (lf 7453313359374526644262) (lf 16175177933) (lf 16175177933)) (lf 100064886784054)) (node (node (lf 57728185999369) (lf 125352379449408) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430150867) (lf 666607513789169672) (lf 14430150867) (lf 14430150867)) (lf 8523800663) (lf 918820094346887196))) (node (node (node (lf 145140366778372) (lf 119854821228584) (lf 145140366778372) (lf 145140366778372)) (node (lf 34638441930791) (lf 1026940569861783642) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008928926708973774) (lf 7010438369321756573716) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440941)) (node (node (lf 7822230220957683957892) (lf 963869284357554228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015844192430) (lf 134699569905676) (lf 105015844192430) (lf 105015844192430)) (node (lf 1108016365720846502) (lf 855768595756744730) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)) (node (node (lf 12013854883) (lf 8634112156672061128762) (lf 12013854883) (lf 12013854883)) (node (lf 13490487432) (lf 134705073340448) (lf 13490487432) (lf 13490487432)) (node (lf 132507192058031) (lf 8560118009296671146032) (lf 132507192058031) (lf 132507192058031)) (lf 112159515148364)) (node (node (lf 97318390243469) (lf 8265105225299742343240) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 828737104132898824) (lf 117112149942421) (lf 117112149942421)) (lf 2056429) (lf 1053928082765594652))) (node (node (node (lf 112711552868493) (lf 819749698234925100) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 1035951068054077536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843422) (lf 8560199058696801173524) (lf 1843422) (lf 1843422)) (lf 3391803)) (node (node (lf 12349259912) (lf 8486340043499488362550) (lf 12349259912) (lf 12349259912)) (node (lf 55530505183301) (lf 1103483073708097556) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139051561) (lf 1071953475719790624) (lf 57731139051561) (lf 57731139051561)) (lf 3342703)) (node (node (lf 1026919682631049378) (lf 954875276826345536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058123378647646346) (lf 1130514568285077542) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507124957360) (lf 909828285704781880) (lf 132507124957360) (lf 132507124957360)) (lf 900805692213231644)) (node (node (lf 16040583343) (lf 109959619477576) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 666609716570521612) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040449) (lf 1053941275965161512)))) (node (node (node (node (lf 1335443) (lf 123151745286184) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 1008922872817385556) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 1071933684510359564) (lf 122610379350171) (lf 122610379350171)) (lf 3195149)) (node (node (lf 1204243) (lf 1080958477025542188) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1103458883646619656) (lf 12416639157) (lf 12416639157)) (node (lf 13134550210374361710628) (lf 1071939182068580374) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3457357)) (node (node (lf 1279039888305586188) (lf 981884782378696758) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172896167502018) (lf 1130525562327777302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 7010591500505180471332) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98965375057960)) (node (node (lf 31339370061863) (lf 1080981565829988416) (lf 31339370061863) (lf 31339370061863)) (node (lf 14966972619) (lf 134703731114058) (lf 14966972619) (lf 14966972619)) (lf 1859795) (lf 918820090991345692))) (node (node (node (lf 13221568645) (lf 112158642372648) (lf 13221568645) (lf 13221568645)) (node (lf 101716973740197) (lf 981902374967394390) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832804045) (lf 7453313345080875483148) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 10182981046450943836164) (lf 98964502741044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685058205) (lf 1103492968507588616) (lf 12685058205) (lf 12685058205)) (node (lf 108203214782563847118798886) (lf 7453367393773962166294) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)) (node (node (lf 778267) (lf 102263037624378) (lf 778267) (lf 778267)) (node (lf 860233) (lf 134700509888538) (lf 860233) (lf 860233)) (node (lf 15906480301) (lf 8781478932684030279718) (lf 15906480301) (lf 15906480301)) (lf 102263910498362)) (node (node (lf 1342104577746755618) (lf 126452293746752) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698602707) (lf 74772696530952) (lf 14698602707) (lf 14698602707)) (lf 16577781975) (lf 954848890963263516))) (node (node (node (lf 13490069641) (lf 1035953265466703912) (lf 13490069641) (lf 13490069641)) (node (lf 65425170161703) (lf 1035947769519194202) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610177982670) (lf 7010456383720266088468) (lf 122610177982670) (lf 122610177982670)) (lf 3211569)) (node (node (lf 14429642899) (lf 1008905281033994292) (lf 14429642899) (lf 14429642899)) (node (lf 35737953509409) (lf 134699569987596) (lf 35737953509409) (lf 35737953509409)) (node (lf 57731273498697) (lf 7010591495007622332442) (lf 57731273498697) (lf 57731273498697)) (lf 3408231)) (node (node (lf 29140078370853) (lf 1053944575440011322) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 138004682096672) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 8191210149419573297200) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 116557561659476)) (node (node (lf 130303739076749) (lf 981894678385999944) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 882780299661443080) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2007261) (lf 94566053412904))) (node (node (node (lf 7527046280383705464964) (lf 954857684640202796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925158) (lf 8855473108646722584676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 8191048005539336503318) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 6107127827) (lf 963870381587300406) (lf 6107127827) (lf 6107127827)) (node (lf 97926090784102505085681668) (lf 1103509461987557396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500509225) (lf 909831583300042784) (lf 66527500509225) (lf 66527500509225)) (lf 3424627)) (node (node (lf 1026919682631049348) (lf 1053954470104891456) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5167996941) (lf 138001460477994) (lf 5167996941) (lf 5167996941)) (node (lf 974899) (lf 8781695115361749106744) (lf 974899) (lf 974899)) (lf 1080949679992406044)) (node (node (lf 62126769446957) (lf 1008918474770874444) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 675616912067182604) (lf 48934106603593) (lf 48934106603593)) (lf 925793) (lf 837769590141796392))))) (node (node (node (node (node (lf 548899) (lf 1035927976698888232) (lf 548899) (lf 548899)) (node (lf 1369155863667154984) (lf 1053954471447314508) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53332287332425) (lf 8781325796003048243212) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 1695889) (lf 900814491527741484) (lf 1695889) (lf 1695889)) (node (lf 1515577) (lf 1080989262948466788) (lf 1515577) (lf 1515577)) (node (lf 15369789603) (lf 828744798566613014) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 837755303000948874) (lf 100064014368822) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907571876035) (lf 1103472078725873686) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404873) (lf 999906875724562464) (lf 132506789404873) (lf 132506789404873)) (lf 3449251)) (node (node (lf 1324114369164140578) (lf 981901273039798336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 130305886871749) (lf 1130534360165761072) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 999903577189843006) (lf 2023669) (lf 2023669)) (lf 810733699129049116))) (node (node (node (lf 872488965) (lf 8053588008) (lf 872488965) (lf 872488965)) (node (lf 12550856883) (lf 8634112170965712289876) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 7231862344203410636812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 12013707411) (lf 900818886352961588) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 1130488177992351752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474179749) (lf 8560081966206000955414) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 990878240020267148) (lf 1035927977907241014) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 137999044313114) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1126030764565946570) (lf 828753594659717158) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 126452897726504)) (node (node (lf 57727112241161) (lf 1026943867054456896) (lf 57727112241161) (lf 57727112241161)) (node (lf 184725470445640) (lf 1103509466953613406) (lf 184725470445640) (lf 184725470445640)) (lf 2007253) (lf 1053928081825726492))) (node (node (node (lf 13221666949) (lf 1080980466318344232) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 1035945570093285462) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701915) (lf 882782498684698636) (lf 69825498701915) (lf 69825498701915)) (lf 3408169)) (node (node (lf 12147990677) (lf 918833288486420532) (lf 12147990677) (lf 12147990677)) (node (lf 69823350956091) (lf 1103512759717183496) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805324288167) (lf 999881586957287446) (lf 135805324288167) (lf 135805324288167)) (lf 3440987)) (node (node (lf 1335331) (lf 954865384040333370) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 134701314785312) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324327) (lf 855780690384781354) (lf 69826438324327) (lf 69826438324327)) (lf 123154631229504)) (node (node (lf 26941055131661) (lf 8456699968) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 1071931485487185928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121032761) (lf 981870488727535644))) (node (node (node (lf 1155085) (lf 126451891093544) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 119855224127578) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338081) (lf 81369766297620) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 12416376981) (lf 1053941277307781172) (lf 12416376981) (lf 12416376981)) (node (lf 14161584323) (lf 1103503963892465676) (lf 14161584323) (lf 14161584323)) (node (lf 66527500754985) (lf 8560199061995336056858) (lf 66527500754985) (lf 66527500754985)) (lf 3391851)) (node (node (lf 99517413499043) (lf 954873077803057216) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 134701180977188) (lf 120410282221763) (lf 120410282221763)) (node (lf 925801) (lf 7231979461982978293816) (lf 925801) (lf 925801)) (lf 126452897874022)) (node (node (lf 1062952877763625100) (lf 8855464086054305038408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232775720983) (lf 6124985642184786214924) (lf 52232775720983) (lf 52232775720983)) (lf 1126034063100707004) (lf 918833285130780712)))) (node (node (node (node (lf 1335429) (lf 102262634922024) (lf 1335429) (lf 1335429)) (node (lf 131953275027628) (lf 8412679184486756958292) (lf 131953275027628) (lf 131953275027628)) (node (lf 12691792317210438565960) (lf 8559982881516640485388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3383707)) (node (node (lf 1695879) (lf 1008900882584829996) (lf 1695879) (lf 1695879)) (node (lf 35737953558569) (lf 1053968764695822438) (lf 35737953558569) (lf 35737953558569)) (node (lf 15772442819) (lf 82469277925398) (lf 15772442819) (lf 15772442819)) (lf 3293511)) (node (node (lf 981886983751221386) (lf 900819989488533558) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840344261) (lf 1103486372377247766) (lf 125907840344261) (lf 125907840344261)) (node (lf 131957033582792) (lf 130849266401312) (lf 131957033582792) (lf 131957033582792)) (lf 3187075)) (node (node (lf 819750800901554310) (lf 1053958868151468096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 134702523154488) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 909834882774548548) (lf 2056439) (lf 2056439)) (lf 819740898383806492))) (node (node (node (lf 1409392645) (lf 1026930672914726952) (lf 1409392645) (lf 1409392645)) (node (lf 12550824083) (lf 8855491114249139077204) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 7231871351402665394188) (lf 15101305051) (lf 15101305051)) (lf 3162391)) (node (node (lf 14161207443) (lf 981883680853590068) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261210) (lf 1103473177297993736) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003056068993060733092) (lf 8560117995003019984918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375445)) (node (node (lf 990895282651824268) (lf 100064014827574) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 179227241136200) (lf 1130500273828397082) (lf 179227241136200) (lf 179227241136200)) (node (lf 15906726117) (lf 792724799788285990) (lf 15906726117) (lf 15906726117)) (lf 819754097556504628)) (node (node (lf 31339370061833) (lf 123153758814272) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107603027) (lf 6051162634893771505672) (lf 6107603027) (lf 6107603027)) (lf 8121147479) (lf 900805695434719260))) (node (node (node (lf 1368199) (lf 1035945568885194792) (lf 1368199) (lf 1368199)) (node (lf 9002857884217955877012) (lf 1080981566769725526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 1071933684510818316) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 14295670933) (lf 954862085505450036) (lf 14295670933) (lf 14295670933)) (node (lf 12819316918) (lf 1103464381473275916) (lf 12819316918) (lf 12819316918)) (node (lf 1071984270166999206) (lf 8781650060673777647638) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3514795)) (node (node (lf 11208532131) (lf 8855419042361449857082) (lf 11208532131) (lf 11208532131)) (node (lf 7047028745) (lf 134703328296992) (lf 7047028745) (lf 7047028745)) (node (lf 132507192090831) (lf 1044936275599491114) (lf 132507192090831) (lf 132507192090831)) (lf 9060728896)) (node (node (lf 1351104630041640972) (lf 8412670170690432434248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522515988) (lf 7010591485112017682440) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2056427) (lf 1008892086894460956))) (node (node (node (lf 1207006484530044932) (lf 131949851967528) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015642841255) (lf 1026943868396666976) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101313244) (lf 828743701202665492) (lf 15101313244) (lf 15101313244)) (lf 3359031)) (node (node (lf 10067542152) (lf 7379535399074901999670) (lf 10067542152) (lf 10067542152)) (node (lf 1017928978064244931) (lf 134700106776596) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129454227497) (lf 96762929217568) (lf 62129454227497) (lf 62129454227497)) (lf 3244399)) (node (node (lf 125905692565637) (lf 1080973869248479296) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1103483074916057126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124990184) (lf 7453367412465659838520) (lf 132507124990184) (lf 132507124990184)) (lf 9060728952)) (node (node (lf 16040468655) (lf 1053952272021405768) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (lf 1040505) (lf 1008905279020367912)))) (node (node (node (node (lf 1204363) (lf 116553870213160) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 981901275053113428) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 76971719786508) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260681)) (node (node (lf 11879456909) (lf 8855491092258906521644) (lf 11879456909) (lf 11879456909)) (node (lf 66524816023605) (lf 1080992561886003306) (lf 66524816023605) (lf 66524816023605)) (node (lf 57731139018789) (lf 6789149499130388987926) (lf 57731139018789) (lf 57731139018789)) (lf 3342667)) (node (node (lf 15944730714125) (lf 954863185017077814) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 134700241453078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 1071946878649974820) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707)) (node (node (lf 26940786663461) (lf 981902372551442496) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 1130514569895690302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056419) (lf 1071984262045827160) (lf 2056419) (lf 2056419)) (lf 837755296893321244))) (node (node (node (lf 9463472261) (lf 109959619084328) (lf 9463472261) (lf 9463472261)) (node (lf 1387139475112869908) (lf 1080980467258097748) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101305045) (lf 7231916387398939181068) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 1220629) (lf 1053941275965259828) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 1103483072902791176) (lf 12685107373) (lf 12685107373)) (node (lf 7449944167) (lf 8191210135125922136086) (lf 7449944167) (lf 7449944167)) (lf 3490133)) (node (node (lf 778273) (lf 1035930175722225722) (lf 778273) (lf 778273)) (node (lf 5973286981) (lf 1103489671180615706) (lf 5973286981) (lf 5973286981)) (node (lf 16175177901) (lf 828753596807315494) (lf 16175177901) (lf 16175177901)) (lf 100064887242806)) (node (node (lf 89464347826477860678582308) (lf 125352782102592) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14698586323) (lf 693629111553441800) (lf 14698586323) (lf 14698586323)) (lf 7986798679) (lf 7896161312436369653788))) (node (node (node (lf 1188989886728839172) (lf 1026943867054456872) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 34638441930775) (lf 8634112174264247173210) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160269373654) (lf 8559964871516177481748) (lf 123160269373654) (lf 123160269373654)) (lf 3457325)) (node (node (lf 1237015) (lf 963869284760207412) (lf 1237015) (lf 1237015)) (node (lf 35738356228145) (lf 137998104789004) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 84668301180954) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 15235080355) (lf 8855473085556978401338) (lf 15235080355) (lf 15235080355)) (node (lf 15570903176) (lf 138003608223776) (lf 15570903176) (lf 15570903176)) (node (lf 1080995317913796814) (lf 8781478938181588418608) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1026937272333533268)) (node (node (lf 130304007577765) (lf 963880279473832008) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 8560117987306438590472) (lf 121510330671253) (lf 121510330671253)) (lf 2056413) (lf 1080949680529866780))) (node (node (node (lf 112711552966797) (lf 819749698637578284) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 1080987063925211232) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843420) (lf 693636808134836246) (lf 1843420) (lf 1843420)) (lf 3440955)) (node (node (lf 12349243528) (lf 837769594302578742) (lf 12349243528) (lf 12349243528)) (node (lf 55531042054213) (lf 1130507970007253012) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 855785088431357984) (lf 66528037642313) (lf 66528037642313)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 963882476215304256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 134701315194918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506990739632) (lf 8560199078488010473528) (lf 132506990739632) (lf 132506990739632)) (lf 1008892084880736284)) (node (node (lf 1450033) (lf 954875279242330188) (lf 1450033) (lf 1450033)) (node (lf 135254360342678) (lf 8191020978444014092300) (lf 135254360342678) (lf 135254360342678)) (lf 991345) (lf 1080962874132037672)))) (node (node (node (node (lf 1597587) (lf 125351036977192) (lf 1597587) (lf 1597587)) (node (lf 12282405043) (lf 1008922873220038740) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 6125057699778824273932) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 1543675923) (lf 94566456688684) (lf 1543675923) (lf 1543675923)) (node (lf 12416630964) (lf 1130480481410842632) (lf 12416630964) (lf 12416630964)) (node (lf 1603336999258325028) (lf 6789194535126662774806) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490125)) (node (node (lf 86322065875085) (lf 981884782781349942) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 1103509462121775126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245323) (lf 828752497295687716) (lf 131407546245323) (lf 131407546245323)) (lf 9328656424)) (node (node (lf 26940786663433) (lf 117655797940288) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1130534361910591562) (lf 16040714443) (lf 16040714443)) (lf 1859763) (lf 963856087936139292))) (node (node (node (lf 10000375941) (lf 963886874261880872) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 8412724221582542372950) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832803997) (lf 828739303156154380) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 10537312403) (lf 7822320306140008218676) (lf 10537312403) (lf 10537312403)) (node (lf 12684992669) (lf 134699301928968) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777123) (lf 882787996242837526) (lf 131407277777123) (lf 131407277777123)) (lf 3277145)) (node (node (lf 516119) (lf 900822188109135930) (lf 516119) (lf 516119)) (node (lf 598025) (lf 137999044771866) (lf 598025) (lf 598025)) (node (lf 1957999) (lf 855775194571587622) (lf 1957999) (lf 1957999)) (lf 102263910547514)) (node (node (lf 1342130966025822242) (lf 128650914381888) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14430134467) (lf 6789140484234552836104) (lf 14430134467) (lf 14430134467)) (lf 16577781943) (lf 954848891365916700))) (node (node (node (lf 900799099506311300) (lf 1080989262411497512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855654) (lf 8855491117547673960538) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 693635712381304852) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 14429905047) (lf 8855464075059188760628) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 1103483073171226636) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 828746999737548826) (lf 57731273498665) (lf 57731273498665)) (lf 3424615)) (node (node (lf 55528357437477) (lf 1053944575842664506) (lf 55528357437477) (lf 55528357437477)) (node (lf 1486237360156401730) (lf 1103473179177041956) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1076488969238724782) (lf 8781505959779352690736) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 119856096542810)) (node (node (lf 846773498580074636) (lf 8412724213885960978504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002017000365523092) (lf 5534689831825006821388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007229) (lf 94566456066088))) (node (node (node (lf 7527046286980976582794) (lf 1035922479140831276) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651925142) (lf 1035953266674679908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 8559982887014198624278) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 6107389979) (lf 1008906378532094006) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 1130531059751780372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820872) (lf 104459510726688) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506547)) (node (node (lf 56628540153895) (lf 1080976068271767616) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 16442392618) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 882809986475393086) (lf 811091) (lf 811091)) (lf 85769960357916)) (node (node (lf 62126769446953) (lf 1008918475173527628) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 6493929530858903093260) (lf 66526426882133) (lf 66526426882133)) (lf 925761) (lf 100059853537320))))))
set_option maxRecDepth 524288 in
private def p23300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c2ea85cf160215cc26a813d16ba29642b28b6d170a2de425d839d14ae145444e4a598ba2173c5328a5f0a8e2962580c0910ba60e841688e7a88cb11941d34a5d94ba07ac5804e1b867e174422e845907c6117c70d4b9f85c6397a580c13b16012dce387861100b129762e98df502762dcc73d89550ba2387c22e84591ca20f8c22f8b5d0ba2165c2c785cf067e2e7c25d84d50d0e297452b870f0a8639e270fc95507420e745ae8b9709760b8c7378e1f0d121a4e38886929d0b01941b94b9f867e2e7a741c20b0125387e72f8b7c973f0cac19782df05c62e0c70f8b9e9cf704ec09e8b9a9cef0cfc735c05500060caa734c5d50b9e39ea70dc1f31c352e0619f8e1b03ea2df45b98b81029a067c734832b05be0b8c5c18b969cd3173c343868f0e1e1b343518645074e060c2b084b50aad2c0607c85d302622c045a68b5784ea0b524aac95516ae17446cf84589c37173c2ad855f0ac2257e25a895e970717442e78b7580ca0dda4afc32f1b460e9a44ecb8316ea387c0cf889c92ab04ec5ab839d012203e42e9895512be2e5c16a82751601257e07f8b5707422d7473585cf0ba6145470d895e92ab04ec5ab8e6b073a02442e980ff1cd22d5c1d0858f0b2e135409d8b5d0122173c2e9851512aa12ec73b4e6b827602447354e81809e07ac0494e7f868e0e8a73ec0870122083273dc1f30ab6157c26285769cf31a8c1d34e518b2e163c2e781ef1ca12d5e09e813116ad39de1688b729ceb0b9404b839a9ccf399c1bb4e738ac20e92738c02700dd39be1718e6d867e0cb2735c5d305a22df2734c2d1172d399e00a80929ccb00ac02a4e6386f20e8a730ce291c4e2d0a72fc51506c5397630a86a68df71c4c37d85848ffb0b1c3fe4e5b833200ac0294e598c2a197a72bc33f005a015272ac2db040d394e23383a69ca3157c2ad856b09a1393e0e1820c9c9b07bc2af46838e021a0a348c67b0d21392e2b582129c9317bc3d84e4783de15ba722cdfd1601390e5bc82a11701384e0a78e129c8317bc5444e3f829e05ca71ec06b1c77015471cc6150c3d37960278de49c6f17542b74e359bb20294097489983d60832440c8990bea220233ac7130ce91946356867b0c49188e32886cd0c4538ce04b81d504191e9e3d385fb0fa92a36030809703aa2a32473c8e50bde239a306c60d0d6d37960f58de49c5338cc71a85cf1c511b1638986c49c6b38cc2e789c09c6717ec2e78e318bea2a62588cb3502fa2c42358c7130d6138be10d82369c5b17542b94a978bee2a5a715c21b046938a62f789be95ef17ec54c4ae180c617442e9802700522b8457b80a5023e0432713cb2d0a2a2cea449cdd51c1e2d740fb85970b1e17542b9856509aa224a710c3a108b1182604a860896a31e142f78782960b2d440998b1496033884580813116092d265a4813102662cb40be8b0a8c971c3c3254ddd9bba227a712c14d0976061a321c7010c85185638086149c4726fc2f789c09c4304cc09c8b269c3f12ec5ba461d8e22187270ec4bb1655386e2f7895c9c2b126c6fbc5851bee1b42546c04100f119060a68897037e1904326c7110c9918fe2a18a5c8c13018401b80788c0718fc32286030c1218443478e1500ad1a2e380868a92af1914366868e913b174c2e885cf0aca2a3452c89570376080c32d86030c7e225c07f8b2a912f05340c1417d80c605f2449c5cf1126225c2a3889c8cbb1874388865c9c3315944ce46618c12198270bc139027a2c7270ac003065918be387862e9c2707c40278267031d38460b08a3e9bf737ec31f4e0f8ba637fa706c1f10501382e387863e9c131764703c5d503c9381604882d09c071c3c3434e018ba637d60f682d096bb37d45ae4dff83e20b426fec5d30ba2042e031810a9bf71c3c30846298e2218a26fcc29d02e937de38b86f89b6701946d94def8c121912373c7130dcd05f62e985d11bdd05d60ba800f02f937d62e985d1026204cc5a18b231be7018c6f74df1829a06026f7c0ab021d37b62f787de9bd7174c6f4c08505a9379e02781f11bcb053c0c74de3809e07c40a781909bc302141684ddf8bde37762fd88849bb7004401081729bb3174c2e88dd780c6043a6eac5d31ba707d41684dd18b4e0c3421e83d89b9f05540ab85a28c1b18343854dcd81be0a02333c7130ccd372e2d4821f049537266da80228cdf1c5c3374dc78b4e0ed421f80c907b51c5638a87170cc91bf62d38221019e092a365c3af079d1b0e37e85848d671c1c359460f8c1e1b0c20a46798d961b3c33c4dc58d5e370e38b86c2855f174c1574dc187fa36fe1d683cc9b7b003400f831e82a305446dc4dbb8c7e1c3c32d42b18ba60adc1584db98ba60ac2318c6f10c6136de15a82210491023e045808f004536d60a881530b4536ce1ce83769b6315bc2bb81ef1b5f0e840494dad81520f1a6d5c439072d36a621c839a9b37282c6cd889e9b4f012c04c805e9b4b012c1a8805e9b471a1c38786a29b4303040b3802287f307bc2ae43f387f2164c1f94d9f8bae11da6cec17102d6008a369c7130da5366e29e8d998872179a520c35d0831286e0598108942316742c984d1099a07cc0c748039006286c1ff8a409007100c2048a1087770ee41dd8022854b087416182a490033664148829b1006100c4004d999b320a4c47e840311fd366640c84031039) (q (ReplayFast.packedGroup 6 0x113c21342e9829a0ba25bec033070201ba52ec52f14b929662488a5896f3178c2b74b73887e179a5b6c2bd04912d5e21c8390969b1b0c363841496930ebc20a4b438292396c6fd81809683087c1244b3f809a024a59dc1ed04192ce602a8e3900d92cae16882d305722caa59ac1ef04192cbe09d813119f92cb61698b2b844e36e2593c53703cd2c8e1da8dd0963b11ac1d14b1585c20caa588c54f01252c2e024831e96030a0c1914ae18306001c19646ff87421bfa564c1f51b5d2976241852892af01ac05d862b0c3d1c5e29685288e270e04036471198ea0d44639470f847a05e2383c08505a51c061e580bc8dff07d42ae46f986f20e9237bc2e10659078e29881e083bf078c2f181de8deb05cc0a985288de707d416946f18c2a0162311c53103c90ba60358623037d0a0e17482e70b4507760ee8a5c84f709ec2ca82828ddb255c19646e3819636821b9c04b06e50cc602583308d871c1c36146df8e0e1b7a339c7070ce51a6638986988c0f1c0430346cf8e021b8a35ec7010d7918ae380862a8cfb1c3c376466d8cfa19b232cc67d0cb1192633e86488c6f19f431b46b78d9e1ada34fc6cf0d3d18d636786348dd71bdc37546e18dee1b8234ec6f70d391b5637b86d48c171c5c30546e58e2e1b9236dc7170db519ee33d86f48d8319ec36046ad8cf61ab2342c67b0d091b3636686f28c7b1b3431e46bf8de21afa31cc6f10c711a0638886808c771c4431d45858dfe1612305c6f90b09002630580088c0f181c00446fd856a1bf2562c0491b490dbe032836e81030184040407d80c201f2256c5a5095909362d4824c849f16a4127418f809e063a1b8c06506e10dd603283748a4b173c2924193809e064a0c8c04f03210656027819487b7169c1ed44298ba210a2294c5cf0a5110ae2e8842a884f174421340e3809a038a03dc06100f501e6030807880ff018403f44ab8b4a12aa259c5a5096512be2d284ae8963169425843e18b4e0f821eec5a707b90f662d383d887bf169c1ef45278b9e149a295c5cf0a55148e2e7852280bf012c02f424b8b52092a128c5a904a109262d482488567174c15942ad8ba60ab250dc063143504260318108820f018c083410d80c60432216c5d108592b062d48db6957300ec6d3410f821e2b2255ac10f15812ace0878ab89557043c55a4aa7821e2aaa552c10f15492a7e0878a9e94cb043c5534a5f821e2b1252ec1db0bcd296624780228caf1bdc32b41278a5a15da092c1270bca049252bc53d03c1277622c845b077a10aa34bc67b0d2d254e2e98df50c09227608781c71565181630289530c0a175c23b859902fa03e42e8858f07ee115c44e4955803e0c924a9cb4d01f204cc588494d8a1215ba3cbc02106491e360a781768d0f026431fc1eb042518163028b35026a2c9a302c13b02622d321d8c04b0076017a1bbc0e907ed0dce01b83318a0e017a12ec0e9050909663c682c90f2d043e2e982591bfe09642e885cf0ba60dcc032825d021e007c702837684bb18fc596825d0c7e2cbc595819f06622d7470e8897067e180a1b9c37302fa0cc45ae8e2916921454582437384b2174c6e98a5e8663174c6e9825884bb380412cc63f04b22c440998b4c84b3096431f85d10b9e097403283b10c0a22741ce845d17060dcc19883e305be0de40be8b2f16860cfc19586870e1e1a8c19f86458aca0e92302c39f1cd10ec62e8825d04b218fc44e839d08ba2e0c19883e305be0b940be8b39165e2cac19f802d033e254c02b425d84ba38a452f817d14b909764a6825d02fa0cc631f85d10b1e166444e83f708b909764a682590c7e2cec73482e304b218fc5978b2b033e296459f85d108ba0f8c1a0832b16e61a1a12cc63f1c5217442e785d312aa096459a8b1116ba018c087801f04ba14545cb8377073a05045cd425d96fa09664aa85d70ba217542e789dd04b207ac52b8a5f00ca0dcc1bb8e751d0109664aa89dd0c7e17442e78a5908ba0f8c532806506e60ddc1bc801f05be0b946ec8b3916862cac70e802d06720cc434386890d1e1c3c38886cd0cfe181432282ff05fa18fc714847d165a053444b8e250012069c0cc825d04b20ec470a4a6593ba174452c845d12aa163c2cc8a5f02fa0fda52bc5d90bae17442e98a5694bf18fc73049dd92aa27740be8e2914b20e7452ec13f16462c5428a8b0a93bb18fc7148b431c4e0e7444e49558c7e17642eb85d10ba607bc4ee8b3500c637f40878013014a257c31f8b11166a2b841cf83a1172e2e6c171895494b318fc44e4a5780c637f40878013014a257e4af809293bb253431f8e511c3622724afc097025d255619f83eb00aa254e195894f9c0618424a6c63f0742227609f8143163a05f45a046dd8df61b7231fca5d12aa17442cb858f0baa173c4a78573113a383c5ae84d512a629645b684bb0c7e295a44eca5d0baa253c2b9889d067e25542e8894d1cf62d7422e84590aca254c1f1845f12bd254e2b28a58929f227419f8a5d12aa17442ea85cf129e07d42ad855f0aee141c4ee85ef13b5253e52e889d1cd2174409d8e7b08ba11641f1845f1701227652e89550ba217542e7889d14ca383c2b9894d027639ec5ae8b7d073a15945cb851514bd25362e885cf0ba6390c5c3894d12a6150c4a74a65913a02442e983a11cf62d5c70b489d94ba255407c85d10b2e) (ReplayFast.packedGroup 6 0x1342152c1bb05493c6615c81089beb1ae4336823a8c1b18341e64bb784761d542504b4383322d0a5dac48109592ece2ce859107ed134e288850f090212c2267c4d30b22133a5d6c53d00ee0e6a1afc2e306bd2eae0b08e2a800f001c5da8ba9022a2eca003c007175a045c5db40078232044c5d54001800e00046fa4f178a6612aa78ac47b09313c4e70a806c99fb0b8467e4f11832e06645e64d499a923ada72cce590405237e15f88de9e1f0ad42f34d19833e066468c4f0d9d42092273bc48109a10dfe2ef837e8c2f185c3468e768c07180c0c14f0b85c20cdc19540158022005400d802107760f72784c087010a157a783c3891e0b0b941b744238846375a781cdcf031d3c061df8eff85da168a77ec09500bd3bee15f812b1b4202946eb4521873e148417683708d931bac364470d8dca199224ac6650cda182c38684950b993be602781910032024a77bc3b51deb17042d14ef385ee1c6e23e84988af715ec2be871a9de30a7475e4c6589023192777c69f0dad3a9625684ab00923a92775c4830a493a8e11280c5049d39c618383150045255600689549c73057c0fc81d09c5f010c0404daf9a4e34d428a8d3c9a9711f424d8d499d461b62671c0610a7605b40f34ce19a9e31040e38d5498cb14142554c6382be128262ec37d06f6300262dc019031d16162c28c158d6e0f32605c441072d2f4e2a685708ec7318c62d811517d91d7e24d87558daa19a23a3c219046d1d162de83f68e8710dc746474182be1cee23e849a8e73167c12747378bf217bc3b1473586ba105237ac06500c610c437a471b879e1c6611b866d0d711bd61db842a824b049433944bf897e168a339c74d0bea1dc21bfcdaf03cd0b360af8eb6824b049439d8e390e720b1c39a4125824a2f4a130ceef19b90496092871b01120b3438c81250e76005c071806500c209843a28b8108620dfc07386731dde0a4437a467380c6338c66e82910e6d0dfe030806305f71d7c6a542618b62087406b806500c2018c07d8c0b19c20a9c33b86730d66098414882fb0e8e10dc21c8e2f0e861d0405b83af06fe0f423a3c06100c6302c3a38cd5023231740678d490e851c6600b80e30eaa1c643a2475f9de2319408b8c148e8b17ec3a246758cea19c238cc75f024a1cec044806100c60b3471787190e6a03ec39c82c71a9538be7178e3985860b2c3a84e2f8e3603ec03080631a973bcc66a4d4980c2018c1d78409079e335c08c8c0c8ebf022416a80e7024a1d7c5e9c5fb0e691d7e3af871b8bf61c6a3afceeb0de91d560328063077a10aa39fc02700aa38e473841258e5e049239bc74308121d1a397c5fb0deb17bc3a842fb85f61cd414b872e85f70a441468730824b049439d808905f6178c15f82bd059a1bd2092c06100c6039c09246f580ca018400587370e9a1cb439982c30512352461c81bb03921dac37a8d1c85f71cec00b80e31b8e04440308063024a04ac05b80c701ce039422084350eaa1d7c39b875d0e660bec145872a85f70ebc03280611c5e19ac35b83d105e60be417d876514ba1dac1ae8c3d17a6352c0dd8e3c8e771cfc39d4ef398ba04646054ef1822604545f74eed822e305a39fc5f50e7d3bae03082911dda3bac777cc39022a33da776c06319ba3bae16182c90e7d3ba66378cdf022e30fa773c1eb1dcb053c0c84ee385ce0ed41928505063d364625d832e98870dec1c08c429a0f3644230846b1a0d36466c884671a093b86620802f18e13b7e2fd89bc9daf17dc76b4edd8aea3b6e76c8edb0be217d44e14edb953617fc4e34ed98bee17bc76bc5fb13893b5623e849e9da7018c6dc4ed186fa0dec5f84ecf867e3764197465d804e0df4036403180621972380c0350e013b3615582ce9d9707b41694ec98092008a763c48b1d8b16fc2d1455b810e02142ad4ec3896e0cb232ec37d039601bc32e82029d8315941034ebf8156038a75ec21f057a092a10ac09700f9083e10a8085041d237e2208077025d1fde3fb88df0ff213bc47048df89f213ac3f847f791d21fdc27988de9d7707b416a43f987420fe275cc43708ed3ade23d849a9d6b10ec2384eb3818e092a758c4370bcd3abe21b83d89d5b0ef42144eab814a041a6e8c3b71ba13aa61db83d89d4f14b42f343278a6615da18ec31d00220c9a752c2e5063d3a8e33682349d43167c2584e9f8d921a741c14e9d88620edc1ed4e9b844236e274cc6b10da612642bf83cc9d2f05b41274e958a1212aa749c5c104fd3a461da83dc9d1f167425684ab00920b9c18f4e8d876a0f6a745c21f04993a2618b84b09d0f170406f827e9d07120c29143f58b82037c1fa4e7b890e008a73cc6c70d660f3a340c6810d4939d62438485004539861db84269cbf08247414e5b856e179a728c0d1049d390e06483da823702e408d4e2788fa147270fc3af0831387600681729c3710cc21546dd8dba12f270bc04300f533967428b7505ca36a263ec245008a05e20a1c1430272385a0a1c14318f605046724143827e04ec0a18c7c9c2f04f409d8cb69c2b18743444e05828605046504e019aba04fc6524dff85c60d0c6fac32d1bb3253c02b4db7823201aa6d7c5a90b4a05e26d2c4890a45368621d812e99fb00b419c832d18eb253c02a4c73806e01ea5cdc0ab020d2e5e2b184b70a912e1e04c8b85807a36925c0c3bd085e))) (q (ReplayFast.packedGroup 6 0x25f23cec533150a17cc7a98a6a8d3714dc440446982063d5c46e879d12f21a6c0b182f919ae2d4436b86b708d217d42f98f530f4111a629a8f5308d21f3a38ccf790fb50f4e38c83d28d37040c29985e10d3525e60818d250bea17cc4bc4ddf875a182a4bcc5351ea625e2692c5351ea627fc300898296a302e42c18ed494e317ec4c1479d820614dc2f0879d0bde11bc20f479d8a6e1e7444247df82c21f7a3cec5370bc218043ce48dd82063d4c46e49fd896612b418c8e7a934f086411a49259c8e15da447ce4d0aed1ed62df828087eb0ef41fa41039f52040a3cec46f11211e1e2788ef28dcb141c2b746a187063bbc24f411b85f201a408d463787063bbc38d45e983ee14fc2b9411d80820202081cf650c6e04743d381031f9a040c31b811d0d421e1c5a8835b0f3a1f6c2fa87a308fa058c17c8f2519ae0dc4368802100220b94372817b1a4a17a428b479d8f6a17d43ce47878c6e3de2350c78b0bea1e1a31bc43505723d5208ec11d15ed18d61758efe823b040c7e6811c883f227c2f9888e846f140c7d984cf0aea3cfc6f2411d9c4e040c1ad8ddf0c6e04742f98237085e107c0348fbf14dd107e2f989fc846f040c713863706b6377c3508fb8823b18dc1ad81031c4e377c05c89a70bca10bc20f8db9042e089c50580691f7e29c44928fcf046e19ac31a846d02393f3e1458862934f18dc1ad81031c4e377c50586a180d23efc34dc46f134d18de0818e2706b6377c31b85f50206220a31bc103113d046e05c83830d361a84359863707a2046c1d580f90851377e2fd85ef1bbe260c03489b71f7f058c17c8fbe9f9b0bb4792837085db008400882ec9e4b02440438f249f9711fc2a385169f9301a41c142398cda08e27e3ca8b0be629ba792c20d1ee50bb617682e51e493f1625884ad0a120c7a7d8c04100f5040e7b28fa915ee040c7ca8e271f6216947e280b91f773eec7bcc5fb1ef13f167e38fb91f9217d44da82f91f8a05844134fc995160be47e2816110e13f1e2fd85ef130626dc17c8fc31f8b335c2c1c6d70db219b435b858304713f0e0b088288b07160c1e84fc18b5e26827dfccd71dde0e0a234c6010be61eac4c180b905f211a27dec28b104d26a62fc89a888d311a41e94fbb8fb617d43d44fb9930217d45054fb7852e0a644114fb5853220527d9c4810a0612b23f3c29b0fcd3ec62178e5a9f5f0be46df4fad8b7a13327d5c5d3044e3b1a6bfc3351afd3dbe1a9803d06ad040e21a81031edd3ea62198f9e965b04245964fa787fe1f027d2c1f50ae5396e2e98e5a9f4713f4272885c9f43113420a4f9f88de3e527cecf9d0bea17bc4d14f9d934a17ec53342a98cf20aa2711ce231f293d967cd85f51ec93e6e4ca85fb1471388e21c846e95ef388c2fa8af69f2b3e547ccc5f90bf617bc4d74f959f2a17d47cbc60114f53e564e385f31359389e7138f938bf63cea713c8ed0bea22ea375c6eb1c4d3e4600881789f1f037c1f94f8d87a23e2e35b86d69f130bb417284aa9f0f0f040114f85861e31927c1c0ab02113e0638286670d6208dc2c183ce944f28bc2a28a269eff0a54144880a94e7150c2a38a729453150c2a38a289397100c20689ca9efb008c1178f7b8782168a70fc3af1c3e37141e64f798bde1eaa7bbc295052e21aa7bac5870bcd3dce1cf8572934f269c2fa860114e1269e4db85f3134d3dae2fa85fb12c53d7e7af89950be226427afc5f50bfe28da516c541145926264c485f50c02287a4c4c9890be6265228ec6c30dd214722fec5fd0bfe18047b545fd8bfa17cc2f889aa8bfb27142fe89ae91bb3d7c46e85f511613dc617b8dc09edf10a42c585d11cb53db618c816f09612a5e54b85f10bde2a5254bca97153123ae47585f10bee23b24d4c5fb13513dae53c85f513553da620384090f5d37d66fa83d29ecf18044ca8f658bde264a7b1c5ef136d3d7e30085f3117923ae47585ef11d1275e203840907f6275a5aacf5f08c211ac5aa4f6188120fec46a4f5f96a6119c5d04f5d880e10244614f4991763cee2f788bc9df710ec77d437f8bb60dfa77bc0611e7534660d18d189c0b169c77b4db7805e36da700ce051c013c7e29a85769c7b009c71e415582aa3d22759c2bd1d652eb60178f1e888311045d64f5b8a623baa1b9c09506e53d3e1108f4e9d0714bc7414f3189823cc2671c2bb19c53bc60638ef09dfb00dc77e4f598976180a7abc5e30bc23d5608184290b4236e27a9c5e108dd3d460a7818e9e9f0ad415642cd89be0b327a6c1eb0329191e36986469e97007400681789e9309940c94185829e064a000c00103093d1e2cf84d09e8b120c29784ac9e8716841404e3f807638fa301c0010c05061e0a681869ddb011406a4cd785f23b52606cc0d1dda335a7a0c43707b513de2db85af0b6a2a4a276c4ed09ed3cfe2df848109993cf604c821289f713dc4f484f9105d13de27d84f710c1108e05984229e77012c04a8ac89e730d3423583a698e702546394f37876e10a279ac48d00453cce1ce842508b1156610685370425155e2ab80910ab13cc62c885890b2e16746e78f2f83d60642796c04300f1060e25d81829e5711040974f29875e0f32793c42502113c960b984b09e470f1c2d14c0d8232044c606460d8c1a1732790c61d00d53c7e08c806c9e3b16741ef4bbb866a2eea78dc04f0b7a) (q (ReplayFast.packedGroup 6 0x1492833c4830a6641962a685248397347c61f81cb1aa52f4e299850317a52cd66f08b3a913b3c2459a4893913a224a389c0330e2538d6110824a9c3b007470e412b9c6a04aa831c2e5004541861ba848520bf0b94258505d801e00847e2505b8a6615ba490c5ef1241244e28a81be92130bac1b7440d922610344844fed8b4a3dfc2d2903f1fd941665ea8d53033e34da82bc867052a238a82ac0df18163a4c829c1f10321272e4e5842aa0a3047c07b504f83ea157a820d041113d41364b182c3125d412e1f98400a093120c29985289eff087c77a480b85360a444054bb9867e2ee24d6c435078a04044d68b2d9fba10aa4d6c435135a10a41b88101011d242e8038b2d142d2426484890b081224327abc5bf0452168a751cf7f1d4523be16388ee9a330a5c3f249ed93da139c41b4bbf927a06ec4e048119016204416188288ffb40d43fe87fe926724cc5df8d191a25235646a89d790a20a544cf48e59eae23923f5c7eb115a22ae14c88188fd3275c455829b0fd105760ae8e2aa08f0a04822c0af0b45410e6a98d1f038a3532820ca990376258a81fc5c11ef540e61118225004508a61149038a07b3c242b9503b853e036c0774e7b88ee3e52499ce7b1265365e6cb8d890bd6365281cc22b004540de2af8574a06b0b24165880ca06707cc0c84dd59baa18123f5c2970fd540b60bf8d309d4724ec16589049477112451d481d9d46093c11180228fdf20743f74e7b8352065c5e149d593aa39ec4388295138d40ae2e083c10456168a490d02d205624827eac43b1f2937367ea8992981717046e6407780ee302a818c5a104f923064608914a05f1024478502d93ea28e42038a7aa057102c20489e29abb271c4b9840b132933e66b58d5305b633e2678c2d705b233ba5e4cbc905ae0b746804bc99aba0b6467849339a5634645e448fb92660b2c47d4fd590920a544664f7f85920b1c47b40a7814e02a42d14efb8a62173c2f349d59faa23b24d6c435084d22c63fd8f7f105120764ea89ad053220723f7c8db0fde0a6c4584073812601cc77d502990da0a544e14a498b5a2922813c1ef04250a263f08288914714c415f85cf1fb10a2614488a311760a3c3fc4fd98876179a3f0cfd90fc140964b9840513410d966d58ce506ca36ca811c967080a26127c5cf8b1481408648285f5125d407e0b181610fb929d61cf8a74906713c427984eb1065407638285cca037141c1a946478432191a80cc4f31049265e1d783ad132d405e17c8fb893e727cc2fa896e941317c45045015910617d444f501393ea40462fa8970a01f3e54806c43b08ed402e0af8870a013021c22e5007875e0ecc50946c98d92290279ac5bd0b46122c79a428d8b620a32246c48d004540160108176a007268c14a88549f3f0bc47cf4ddf9bbe1b427f1c3bf1d8d12567f186d0851b0864146860b0b0a12543818235092e17327fbc4db09e621627d0c6d30d621cec80183ce9f173fdc76a47df82c61f7a733cf8b19ad183e30786d094f30d747d04a7580ca399a539ca7314ea29e23efc7df10e5400e05b815b049d073e0e790018cb21b62323c1631a9506e632381b89fff05fc25e4ffd873a11527fdc6c90a2d3fe61e88f8b0e353ade26e8eb69fef370c3684ff585f23ca47f9cf8b0941305617c8c149b1f0bcc6c7837d188d3fc60f98f029fdf021c22d4fed877e36727f5c3bf05dd3fa61ce8e849fcf0efc2d14fe59b86105a7f1cdc31d89281e10c815d140d3f8673884aa9fbf099c1564a758a8229d27eec39d06e13f6e1798dc09d2b14cc74a4fb38a663eca7e6c53309653d7634e86b49c3f0d7470f4ec5875e290250fc00f00420c7a450c0df08011f8e2d284811d891f863f0829105261f8a3f0c7e105362282490ca1f081a274a460c921080e243245fc8bf1186236c20388cc917f23047ae840d117d2306460840b1195244e489840b12153ef67ec82899f9a0a247de4fd9852e0a6414687fe93af0a5c14c881693ab0a5c14a885a93970e7422d440193aa275c4e58400943b34342338d9493c33f3c15649d5943a27544f04a1d941a287420289cc93ab0ffc20589d493c327841fe8a428803284c20089d09faf16ac2d885ad12513f5645e829b0ff53f4e03182ae9fa311842358d009b0f33fc2338d869f9f08b41178022825b018c030812c9f9b202414a89049f3f10fc7cf4fbf876a0f627c2c5391f093e861d98fa09f530b941ba4f9f81920f827bbc5371cb53d5e7bb89be9eab03ac1ab4ea988623aa27a9c31707b112362df848d0b453bfe01f809700f1111e226844714851fae14d87ea8f43089c3d080a51b713bce0818f951ddf10dc2374e998b3e0ab273dc297053220a2726c2f107bd391e21883b707b23a7417280470641388e29984810a0612aa692c98300d22212374c75f04751b7e37486df09790bb629982ec982b1c6c60a86d68f3b179421d879c96a30be45a84b2d875a28ea542c5f90bf60ffc4cc4a6b85f2387a081c1030bc23e7a503c28b0469040e0818f9512fb3ad47dd4979951617d44da48dd85f23a62440c15b00ce079a3d3c1170705040e71181028f43089c3cec1091b711a6e14b881e820704440818e8506ea024400f8f2508d30adc08dc109165a0aba081c10302363d4c4c4411b82060d6c7ab84690f4e14d42f088e70d361e7408d8a070bea) (ReplayFast.packedGroup 6 0x19fa394c5a50e521f423add0b306fa3c4a3acc5ef153d1d5e2d389888e5316942d387bb08121f22390c5f514a1101e2ee84070e421ca4428840908ee2132394c72314a2437c2f98a428e4717742d2840909e611dc51f47218b4e438450944078e42101c394840b08121d5c39084d70b4a16a43ac875b01721fdc3f8872309b61fca3adc4d70b4a1de427584db0efa1c8c3bd47598fca02e43ba47578bba11dc26b85a5105a215c3ab8ff68e53101c39084d7016e16942d487f90e561ca405c877f0eb213643ad85870bb6162c0438db107e11d6e394872b0bb624942ed87610aed1d6639085a90ff202e43bf84d7016e1d643abc0b70bba16242c385df0b160fdc1f884cd0eae1342203c40709ae1c8426f84f309ea13bc3ad80b70b0e176c2d4858b0eba24942b785770e461da4471876701721f4c3b083a107e11d862ee85df12bd1c8e2ed856f0b123c6c1ab855300ba1c8a3aec4d70b4a16242c3858b0eda13641ab83f707e21334268805d01be0e840f98c5a8e4716242c3858b07ee133426880df0e451d6e05b85a9118602e43d787598bba177c2d4812f1dfa03dc077857181be0a7a2aac5550ae11c8e2aa8c5a880f1c842ee85a50e46102c203847714dd1c8e39187588eaf0e840f98757025e02541ab47598b4a177423b8fc68e471c8420484f90bba1694391847713bd1c8e2c5858707e20fdc26b87228eaf013406f8c5a8e4701342ee85a50bb60d5c23b8a6d0ec201746d8472189ae16942c485870b4e176c2c587210e461d64512875709ce13f427c8a21139e438c511472389ae16242c385a70bb6162c26f84f309ea13bc515875b0eba27448718a348e43135c2d285890b0e169c2ed858b0e42210c391884909d613c426d884710562114871c4cd07e20e842aa80930aee02641ab50e18b4a169c50784f3107d437e2ee8476a15f00d485747c18b4e16a43e088d1017228327ffc5b91ffd437672c8f4d0ae12dce2d382bf16e53c0e0b0828b0432352a5bac1f11e051086175842116e940fe05380229ea700fc0404bb58a7605b45da4d618a7612b2666c3471ac126e621e8f52926f40fc0114909877a242243fc87f137206ec49b413d827204f46664c7d829e31f286dc3b520e943662d385d10862179a86bc42f08760422843c5e10bca0792832c037210d183e1d7847d05f212641ae860e99a71d0c21b804707b11cd61d9873498cf122483244e198ce138408b8cd2a1ab14e425950a3887e0f7a6d2c54d1b4940c62ef85dd0251319e08c84e098bf164c8184903937a24dc16589029827053c13a81f1031d30262dc817f21452a1e21e83e094fb2fd462f811518cd138660981131811136627084d890cb046408b8cd889b32a1c430886d09b2219a270ca7d10ca217c270885c90cb136c275886494fb139c27984f914f92a1e86a8a8709c629fa86ac4df09de2a42869c4f5150d1d4e28a875298b7316c04950d1836601620cac195032209b46e750cf873a109478250cd873a3c12865c413021131ee09a8c7aa1930fa420750c785c60cb2846c02700a90a9e10e82a68d0b1a143124d87807605e40b9853b09551f2e07480e3211a3d2a3c8cfd11b0d1dde3c8877702fe1f2a534ca691442102453f50c59e623b9c2584b1d86762c72775c52f1dd5430e2f185769cb307cc0ca474781721d1a3cbce5900ad05ee024879702f543060c58172a17f40e401180c1049542f615a824ea0ab09242f184ac915f0a7410f88af20a942ee06783dc9d7b034475e426384be04fc1314f73873a0dba6aec5a91ab9148e7b9854f0a4542e62f283daa0ab0a7482a46798cf2105a458c8b121720a2c14a8906a17322f414788a480131a4400450b79b9e064a85ac3e91e1542ce171832aa16302ac79350af85c20cdc1e582fc9e6f10c479b50ad89124272855c149030542a61888e94a14f086c30550a5842e182a851c21d0586097a850c2b70559427e74c909d8a62149284dc53306223192672ce850a6a339284cc17902ee425e15d821f053a092a832c52d20c941e621c84769c8710fc7214f6d8a7a3db2744c5391d11078e15b81e28a3310bc28c4e358a7641e21cac2b51c690e4e1ca85e107251bb61e58300830712ec3768182a12b1ad436a8c62a1270afc7ec50918576179a847c047063d423607280e3044a092a447c88f0add0e6603080650731422e07083f6a07f08a481f50898b26165405a5087812a01f2842c485061612aa811d023132533c66788d5b05ba33fa841c9bd08fe2702840c59f0b2209fa83fc2d104f941f626585a2a0f70ebc1e848c18b7e1342206c40d118141e624381690959294e25c8830947708ac6eb4447888e28ec529504da09a271a83bcd3103322f3a83ac5c101be0fda7f3c48720b929262e08fe689ef13dc524502392e20ff44cf4d19a0460a6c68c5023914e0a644094fb58bde2752462c8c5052a20ea454cfb51151236680188d8915f053c605481b915e0a6440d4d5d843e3b1a54fc5fb1ab925a62a88524839b06ec0e6470da0460ffc20589688a33113c756415d83760574386851891272aac4498a9ea0e7174c15c8fd8a0e3032474e506f86522942836c30b07720f7a7bdc5bd1ef54176299905ca0bf14cc258804720bd418e0329062a0bf14cc82f8fc4a0d7020c044820c89cb13f427288689deb0ef477a506983de)))) (q (q (ReplayFast.packedGroup 6 0x1dde1b78e8500420b7c63381910eee0cb2469c1c30412236c01682f10bba14dc2b0839b11a60d1c1bf80550c361ab47298ae711be0e845068ae506de10940988ad2941b0dec1d248df8b1214947ee83a506f62b92469c1c3067200b446948db805a2d14719834715aa234e71d8b7c8f832bb46db8ace8c5f16942ef85a90a6e397c1d4c0611426079a009c5a50b523d2c3e080a3014a004c58381391651004e2d385a511be2554006801f064617743e085a911a611dc1998379053e094c0518013013a158446d8e650eae184430d862f0d5a0364581846b0751237e3e080a50146237c59b81391625237e2d488d3053e094c3e080a3002602742ee88db06923994308861b0c5e1ab423b875701b22c0c2b08f3891b71f0405280a3167a04e458b48d38f82028c009805101e91f063e0801300a216a42d28f4b16ce233406d80f3162e094c09f8b431732099c5bb48cd8b520a7c1448b8e8f83161c2c587c110bb03741fb47c1802615842d485a51e961f0422f885d15e200ac42d485d8052216e1a683a71cba01523e0c0510f8121665b08af5108b1d5c00447c18b5216947a588450eae2d1423587ef20762d82009c5a90b4a3d2c006801d0bba082c1048ab100be0ccc009856b0a0e2e1c0c8885907ce039406e80db01560a2423b8b4b20622d845c78af508d61d5c3e048598b5216947a585dd0b0e162c07580e908ee0fdc3bc8b1702662d4a3bcc8450eae0fa458347578b4e16a43ab877907f6100c46647798eae16a446d87788eaf16943ab877907fe29bc0b0885a8eaf16942d383fb08061d5a422c5a50012101c5788aef08d6176a1f3c5870b160fdc2d2858d0b520a041448b6117162e545c78b0d16de0b841f484bb2156234c0b08a448027082c0098017041214dc2b783e70e47154c04943eb96aa0fac1f483e516350fae2d38a0d109a1c8c52143e78a6e08241058ab10ade004c00b801d0b0e16340c883eb18b6036c1428281163e2b240758ba715fa2e8c1f380088eef12e45af43eb841200740c888450a6e082c0068ab1109e017c2d285870b1a169c86f835312aa1ddc14080eb09722c245bb8af307d60022427c5a9053e0a2425c8b6e908b16a42d28f4b108a082400e819104160034558805f0b0e169c2c590df06a62d9c4aa8a690eee0fdc58383e9109d211686f8209003a0644105800d1562017c2d285a70a6e0d4c4aa88450eef16a407280db01d202ac46f828916622d2c5b78b8f15ea044c2358776908b21742c385a70b160fdc42783eb16122c5c0cd884510b2102443343eb8026005c1f583e91b622e82427ca4709e6213a42ec5a50b4e2174534819b16ed2ac600685a5003e169c558833306460cd455d4abd8b520a7c1448ab6956316a42d28f4b155a082c006801f0026005c2d382090a6e15845618e110ad62ac435283a506f20c9455d837b15792ac65638013002e070c3268ab1029606fc28a8abd957a0e740494ac3955204dc56148db87fe236a708c013002e36c26fbc6510749364e77381e698b716a414f828917250dfe010801106fd2d6620e810a953f0ebc73c8414950b0b1c16488f293c702c408348ef859223ba4a3c917128e0b0c4ca494b9296246c16189a092d725ac4b9860113c525ae2fa85f312d529f619e83350676364a536c099144700f402f4a219d4a0c721c2c3850836433250cc72f0ce504b606882bd087e04b221ec29d1d150f3e1d683ff079d0c5e29c83168733303453e4317887a0c5c1cc4a13801600640bc4a0f86ba3fec20a49fd8b2a167c26649df80c6089c15849d78b2a3d1a4e7c42f085527362ba85590add2626345832c92bf018c4a7c2b7055d238e03182b51d35234629c89fc919716442ca90549193008400f8230917f14e425548ab887a0c5c78e8e8890af007c1e181071c35211e0f680929087019452e4841856e078c41fc1e7105b025c03d482b8bc215ba3fbc40300111f962fb899c8fa30be438d47c983a2400424f47bb902613c440f47ad8bde26823bec9d7052e22aa203c5a70b52101c464475d813e03623abca2502c22122203cf6111a1002605b800901ee16a4203829e8ae305843bf4407816e002407780df080e15c42048601133d15c605b800901de037c2b884068bb7384442645718bba11dc5428a42880f02dc00480ef01ee437c20385a71ecd101e2d385a90ae22832004c00921be1d5a004c0b70bba177c1e585db080e1d7400485dd0b5211dc1bb47618b520dda3aecb5906a22d3a1bbc46b0fdd0026203800907960ddc3be840700120f2c1bb875d06a22e2c074813316251d7605b85dd0bbe176e77e812f08ee169c2d488bf01723da43e6840b0eb90dde2ee85870b4e162c5a58b59169e03a41a884770ec100262c3858b0012176c3d6837716951eb686f800908d61de22edc5a50b4e16a441f8a0f02c22322004d0df080e00242ed8b6101d204cc58345db880e176c3becb9301d21dee0998b1e8bb71dec2d485a502ea177c2ed8efd157207923bdc33306a21dec0748b8b08d6103c78586bb9c061aea3bdc5870b4e162c1fb846b141900262d285870b4e16a42c58b4b16b22d14074803b160605e404f814707ee10041a88b4f006a42d417080088ef316942d385a9143221040b088ca8eeb253c859476d88f61d9e6fb84988ec30fdc200475d939a02e43d6467f9c06) (q (ReplayFast.packedGroup 6 0x130e26184e11d8206c40d081ab17da2f9c5f28e130a032f8c09a8bee89c313840d881a103562fb45f38be51c262f8c16d8bee89c3159425b833d09c21a9c37783a70be6152a270c565096e0cf436785fb0a01130e25b833d0aca197c32d86630d1619f43568ec3065e2e5c2a58645074e0b7c17184490a260de45f98fdd17ed12fe2b08f3c892f0cec5fa418397c604c409b813517c22fdc5f78ebf07da0fbc5668acb03062dd45f341839d7e2fa40748ba917ea0d041f181830de62fea0c1c1831b22000c63a4183897605340268acd1596060c19681990d1e1a445f28def0c3638941298cfd00aa2f8c5f88025026204dc09a8be117ee2fbc03180ab1d7e0fbc1f68db51d9a0a0c011440d898612fa203c335067e2f721f5c4751f290f9e270876286ff240c4ad82c312510dde48182c9058e23d21b9c46119210d1e751904c86073a8c18182c7150a0b24817430391f6102447f82cb12690ba64c987a9017222ea150c2291d250a161d98a0e830f261c4ba8735130904be6788cf880a700840ab905d0649004e1be8df700d5002602980091552004c004812f01d22bbc5a988db160504be0978009169504be00980090b52437c577818716a5004e00485dd0b0e16342d4858b01d6039423b8b4b16a60a24140812f168a0fdc522400980a616a40098253053e0a2455e800901ca0c0a004c5a90026094c144829f15ea014c55e85dd0b4a177c0998b0d119a11dc004885907c61f2a097c03b0335004e2ee847705d20a14097801301ca0d1c466827505410d1e1a3805b03361d8442c43478b4e228420642a1826a2e62009c5dd08ee0ba4142812f0026161c2c685a70b520824078803901aa0d1c08f82b106e609fc14488cd16f62cc45c4846b054223ca1b9c0f1023e2caa1a3c19b11bd0a1614280f485d304bc02985dd0b4a161c2d4858b053e09ac1748abf01de31f455684770eae11ac1fb85db080d0ba6075812f0b520a7c135834715f6161c2c583f705d10d1e2d4812f053e09ac1a380eb0b520a7c135800907c60ba62ee85a708ee100402d8779033716942d4814f02f104be029812f155e2ddc0cd80eb01d22bcc46d8b088337014c5578b770b0e16342d48b6f05120a0407290df15e6061e0c387ee825f066c097828580a62af406f85a70b52070c2b08abf21be1004199846b0fde0e9c55b86a501ce18745508db7108a2a740ea8aac825f066c2d480e501d2437c0978afb06ee2bd2097c19b01ca437c07480530b52082409787ef0b5206e62f989d4830f169c2d480090fee0fec6e6412f971e17742ef81f7038621145b08e33025e2b7c5bd81191b6e00bc17487290c3e190c6f8818709be06e439d419b850a066c0e18561068e0dcc0df86a50c3a04cc3e043738b0e16342d480eb05020a24181c13316190a16029837e837f11ac19d83a6833706fc2c6858903aa056402980130bba161c2d4858b038613441b983e7053e0a143bd830303362ab477b847707ee0fac5b3430386fe01842ee85870b16012c01b8efd01d63bdc011847706a60fdc18182e50ef212e441c8b9d084e2dfc320835d10a50f9e2c3858909a216342d482810512316c4278b610336201a1b9c5370add06fe0df856b03aa014c2c3858d05022af477e8373170e0ccc1f341bf8ad60754029837f170e06fa1bfc133154506fe2ee85a50b12161c2c584d50a1a11dc0df83f70ef20d1e0998b16837f03ac1aa40538b520dfc029829f04a606fc1338269068e2d0c0998b08868f014c2d4829f037e099c129837f16862d1a0dfca4300a216a4029837f053e06fc1a380ef0b4e004c39f811f092e2c0c09c8b24892f290c02885a900a60dfc14f81bf068e03bc2d380130e7e047c09a8b0f02722cca1a3c25301ce09ac5a18af2837f16a4029829f04a60dfc02885dd016e03bc13581bf08ee21120dfcb4316ed040e007807a80a7437c5348b4b06fe2dec0a58053035a06645c98b6f0ad6013c5ca81030c220cfc73241038386192c0df81370a2a18bc5c8839d1719014e5348b4b06fe290c5bd814b0056004c10585370386014c309861b0c761ab40b283470206125c08f81311661125e02880f6868f15841bc833f0749040e2ee85890b4e16a42c585611c2e01ec5c58011092e2e4c2b58525068e040c5068b8c94d3290c02880130b4e16a4534873f01ed29be17c83ad1ff129a62d4837f0512290c028858d0412414407a82b101be29145a9813505a22e62522c7570efa101a521c37f02b6237e2ef8b2691b70fa4004477780920c92081cfdd06ea040c08384288e7f00fc06a46f986f6283428a86a50d260d821bfc33f0df2004c2d385a903861ddc46d837f169e2b8c71e811102323bb457c437f8b4a16a40248179029e169c1bf832506f2004c0e1856111be3bb439f8acb0052015430d86ad0749237e2d285a706fe0c941bc85a90386044471e8add15b639cc35386150c8601640d381a315d22b7c2b5829f15d6094c71248db8b4e16a45a28b6315b238f4088811915e2234e02380d48eef1be40ea8b6300862d1400985a70b5215843bb805500522bc406a811f11bd1dde30d86ad1e722d9a37cc2090386158401688db11a607541a380550c2a186c35386f9141a2d9237cc1d5041214dc2b086910d5a394c5b4839d14861be42c48e850eee14942b58b6a9487109446fc1311651) (ReplayFast.packedGroup 6 0x15ac5fd816503462fb40cc8be50ada2b34565866317ee06b42f381d3048605d46ed8eeb094e0e6c7ee41ad83422ea43318bf7011a0e1415541ab811a0244109856103562fcc1ce8838835706845d48e6f0d161a9c5fa81bf17c505960d085db175105266f281e6828f0cfc02b408d809a2fe43798bfb011a12ec5f340fd83320524015805702ca18f430c408d896a01345fc8be9011a2fec0f58ef903422ea47738be5005606440a384e10cc62fdc1fc839d0ada2fcc1718e7d0386364c28f82b7057e193c32981070c0e1a5c5f080fd173d02360f58e4a809b013425a8497097201360d08ba90356013c5f381a70e4e06ac04685bf009e135c4eb804d050206841338ba8811b06ac0d6808d05a506b602687cb17dd06ae50c81a1175213845668acb0356069c0d681b517ce2f945f68de5029e09b4132865b055733f45f841ab83422ea40d58be717d2225c705861100b206841a78ba883570aac0d58a1909ae3a044fe81a117520d0c50c84e1159a2b2c15c8be51bca053c2df865b17e21bdc0168dd885570aac24bc80717cd11966e78190857306842328ba8855706845d483430c0506ae50c81a1175207bc049834f073e2fcc73786910c360aac15c8dff00562f9477381ab17cd0ae60d08ba9034e06b45f38ee717c90aae50c81a117520e7c5f98e6f0d22186c1d08bf7069e06ac5f384cb00aa06845d484e1159a2b2c016802b17e22f946f2814f0cb609cc3ab41ab83421d8c5d441a18096286415c8bfb0b1206ac0d08beb03de1c8c32141a18356162425a82b917f60aac5fc8a1900960cf42b481a103e6024c1cf849717e6156e35382e3131106ae1558bf917c6021404c8beb0ab62f9c35181ab17ca1b347a846a38b120ae45fd855b17ce132c26482ab17f202645f58569067a12d45f18acd159619ec5ef884f0c5e1a9c355868b0cc20cbc72a83e30d462fba2adc2ab17f202645f58087010a28643b0855a8b130aac5fc8a190b122f9c3bc8085010e02643b08beb0ab7213c2ad477985562fe42c48be709720ae45fd8a1917c6012c3bc81a117d607bc42c809317e60cf41d082e317ee0cb46d18e5283432f9c50c804b034217cc04941a185562fe40d084b905722fec5f181f517d22fbc44b8dbb1ca91de61558bf90ac2190c2b48bea8c870ae48138bfa8b130ae45fd8be30d9a396215cc2ab17f212dc5fa82ab17f20cf42b18be3037e1a9c345832d065e0b8c1f183e917e60ae45ef455b867a12e431786a70d16190c57042ab97c61de44298be309c22b345658137026a04c45fb8bef17c20fbc2ad8bf3073a1624212836f1bae0aac7804859873e07bc32f485397c6156c5f982b997c604dc0988bf717c20e7415c842508a9213e5f1846b17e91bde19a86f6892f2f8c1cf83a117e62fdc2ad849708ce18bc5fc45f397ce17cc422cbfb074220e63318bf6900f3d343668be28de3067c37846ef8dde1fde709818504d72fbc13587cb827e2f7a3e0c48309611dee0f984c51df113865f184e10ef304cc5ef44e1815613823b1c1a700b11d860d081a717d6197c5d4475782822f7a39fc4c920f918fe09a8be28a3f06445f4814712250fe61fc863f17cd0fe625a84bb07f22fea244c3351629099e129851f0c22382c2448bdf0e7e099c5f3473f8686069c25c80008913014428f86111c0612241a184d704d62f9c1ab81a714a5147e19f90d100b239945f581a717ca2f9c6f2826b04ce2f7a244cba9067e12d4736800300aa186c3568e6f17e60b7c1978cfd17e2135c5fa835717c62c741f281bf06f22fdc2b18fdd219a2fec244851f1d3a2882133c267027e2fba33ec2bb1b951196015834f00ae186c35686110cfa380c2328bfb0ac612dc1d38ecf1cde2fcc1ce8bf70892152a232c02b069e015c30d86ad07422fdc2b384648e53013c13985a3050602bc1dd83c68de707bc72546ef8be62f9a366c133026a2f7c13a8bee8d4709d407180ad208919ee0998be28cc704dc5f1455d896a12e42ae856b17f1197e025809901250ae685884251b420ae46f94181830237ec02c465b85063b22320c2d7027e2fb41358bde8ab7125c171804b0c822fac32d86950d4e04d409b813302622fbc5fb8bdf17c2156c0df8bf48ab7018c2b0856517f62b242ad851306c6104c7c18df31c420ae46d0464185c6012c04c8b871da219045fb8135026604c45f78bdf17c2018c5fa8ac9163a2fec353868b21660cb41f184bb1d7e09d45f34641970e3b4423383a30d4e1a2c320465b8d1642cc1f18643026a04cc0988bef17be2f8475f80e904a609d45f68be7033a37c45f44645810a021c2ae4641a1660f945fa463b97d606a42b28203038a2fa2225c44b074d18be2b483a6840f17cc5f3814f0cfa1a8c33d86630dde1a2c19f83a7089612d477281f117de04fc5ef8207032609ac5f64207835e0b5c103444b867e39bc1978bf30896161c5fb4421873a10822f9c4bb0aca2fd45f181bf06761a9c355868b0d9a0cb4197854905be0b8c1f2851317e62fdc1ce858906e1177e0cf85db867e3d622c4c13302622f7c5f080ab084a42c46eb82b91e55161e2c486ef0cfa1a2c351832d0c8a0b841bc858717e116262b285490a26176c196868b0d4e0e9c22f8f330b11176e16f8db3084a16265f0813b02722fbc5ef81f104ea0b4a2c3d0cd084a13865f0813117c5))) (q (ReplayFast.packedGroup 6 0xe4234ac3b301f61a52558c56b1dd52abe2f18fb30a06074c2bb4aad873e3c1224ec4df09392aa614a8baa92d303ec4b44aa392d219d633a88de954319e47ca4a9d8cf23e624a0c8ef12812a661cf836e950f17d42fd892e8edf17d42fd876e950b0b440f68fa4896712cc2554a69803e004406a496d89e613f44b644b39cea05bc2594a539c6a3f82153c0fb075e0a9a33cc5e508ed0a9e33c82a6948b17045224209841215ca522c3f7148707040f887ca9373022411489b892b7241c2f7890484b30964165c95b05961eaa51dcbbd01d2323a4ebcdbd11a526e62e08e0d05411e3e2f78ea285970b2c3c749ad876a3aba4bacea3153525a616182a692b70b1c1618794926b15a42b18cf49253167c232491b9aa215946b649038b3e08ac7f047e7852e1f9a47fc0dd1765077e70b81de91eb041c21548f38b6216ac48d48e59c6226fa42bc44714cd033606180cd004512f62d984bc86cf0d9c42b48df851e3022291c52d0a45213e00e884e834314f40d045e98a6617a2162c5bd0589236e01d878c90b3019442c48939c12224a466c53516ad22ee2188e60916f14b46d248a1876a334a44bc5071c6d21be115904690a714cc7e2484f801a26b2095c5d902551f7e11987de8f3b10bc3ce48458b523dfa41cc5d11de92076296896889ef16ac27b480789e23e8a3fbd08702e904862128ffc808b01146e4408d814a048404647f5884a36ca3e5c5931e851f062998553046d101e19d840688830d44220477b819e3a323bcc1911dce121c25646f38a661bca3b1c65703a11d86066831307b91d5e0c581588ea716f41da83f08e4f14f472d472388f63ffa387c5a71d611bce28485768de30bc471146ef91ca3edc3fa829b116d15162a28a910a8e2a522a2c5430a8a2a3a374ca931536150454c46df853a42fc0658dca897b11fc2a384bc8d9b265405c87aa8d930c3c74a46bb889e11d2351ce1d1dd9119613f828103e2119234bc53309591a561ae86c90a2d1a3e07d82a68d0b11ec1b1467b843e3fb2331c52f0f81194e10e86fa8c9f372c5a080cb0f19193601982fd0d0a01b2321ca590e2d19062f7886e8c7f17c4438463d898a396231dc4db1a91186662e8cbc8c0f011c5804603817237d22f9c5091e8917a628484ac8bbf0cac35d840e8b130b0c16589728b0f135c13484d88adb0be47fc448d843e3574246455d814a04222a5c03f00f515260b084f30dd106b62f085e5035a14ae750824e8a3f16a481c85138c0a168a280c52903ce0e7c78344e1888e29ea265c01d001a05da261c531056e079a0dbc5e9036d125e29a8d988897173c75344338a9a42b21fcc55116210d8e17c8498869f087c14e80cb04990d0e10f829d1d0d04a615f81288557037c133818b031a0ae415583bf07ed0ae610f829d1d0e2b0416842ab853a0ae415542c58916133215cc045007603ca155c02301824262134c4ad0bc62d02133c21f053a302a12ac2bb1d2d081e78c82ac840714dc2bb42018ac615946b141c5844e28ea0e0c5930b4209fa0decfcb08fe1b7a0d9c3b5137106b6185831b07ae20720d0c5d10866060e2d4909083030c3454341658a7612c20a6c2bd1ca1051e31580bc81ff0ffc7d740778a6214a202cc53d00ed015e2cf859104f9000600081a101dd013611090bc804b02140c740018002037c0d0818301ed000600080250342026a000c4e101c6094c0d08ba9067e18fc5f7827504d22f9c5f681a300b218447058001004a021c04284bb0aba2fea012cbe9004a2f9c0d08ba9009a067c19f8603096a177c5fd85f3029a015c5f781f50cf62f7c59f806300ca2f845f982e3209e1bc4289864f0d2a070407f8362811b10740844057804a2f9c0a681a117520cfc026802517ce067c0c0813f17be00945f3825304aa0232012c04d03422ea40b281f303e22fec5f48bef0aca0cfc02b8be5040e009425a854b0a9217ac28a8bf70b0e2fca012c1a1175201340b281f317f62fa40f88bef067e015c5f284c317f20094135818517e200b40a381af0fee2fb20d5c5330ae5051e0d08147175100960b281f317f601345f481f117de02240d08ba90666015c5f281b303422ea40d584b5030a00940a3c1470c3219043308ec0804b06140a7804f03422ea42708025005a008c5f883070f1a05e4377867c8357130c5fc8565035606b20d9c1a1175201340b28be903e22fbc199805717ca053c044804f09c22b3456581b3035e2fe45f681bd04ce131c10141bd83420d5202bc02b035207140a580570c2218643258661037a0b14100426b894e1432133c04f03422ea42708acd159606a40d78be517da053c0c2826d04070124253870f0cb50596027804d02ca2fe450c8093098621120b2c04d03422ea40b284b5098a2fec2b281ab035a06a40d78be517da384c1358f50835b06845d48147004a000c016802b1cda2fc45f2868f094e053c33081770386080a0d5c56503422ea419f86110c36380c356844a82cb01340fb81a117523b945f2802b0352051c30c86610c76211477c404d97d601345f4408d83062fb2026c16517e606845d4833f035601345fc808d17ce3cc40f58ef90ef63a0429582130a0e1d4c5fd408d811a06845d48e6f0d1219340268bf9029a1bcc5fd8501122607b4727416582ca084c0f6850082cb06ac0328e8117ce06845d4804d17f2) (q (ReplayFast.packedGroup 6 0x1d1425a8a1900b2008c16f8305066609b4216880308be0e9c05ac9890d4d016601d817905760d444fe804b1422030405a841d12aa14f40f28389018210744aa80590342042a20ece431d3a042a12bc09d029e0d440258a11031e07cc0488de71bca004c21683510622124c3a284b50666095c20e84bf08be1454252856909fd145622f85630a2a13fe31786a70d9e171427f451587d2321225fc57508b6200c2b48e00883b1d142ba841d0ad2158c252cd5f027e32a220eca4f0bde293212bc63306a20c442ba874504ae200c23a851308ba107423b442d885a33fc09f8c8e885b04cc159c135196909b649a82578ad2158c0998ca8813b0d440098a19029e00ec0258c1301ca03a404e82571bca063c0c28a11012207cc2ba89fd05660e1c25283110c6609b47d6812f0a26116c401842d126a12fc2e582d917923f44270451388ea273c22e44bf926a246c16d85631aad0e1e0a7878d02f20aec125426d894a0c447758fad04da0e1c4e185f1138d0e1e27c85ef138909b641387ff104a205c411881910520ffc81a85431b15095e84c80db1ce107f643687dd03fa209a100c18f03e63b720e3c19b029e426407884a50952240c738826d0166144a09ece1301e104e64d990191385027650c814f0076012c07480ab1ce21e340bc82bb1b96092c0c78185009f07cc4fe401384ae00ec0a7801303e63d4484c8311060e053c0099033096a04e41c3833304ae0274027806300c2022c734813d18ae33146538c9b18fe3014863802f038e045c7908688827b00ec00b81f31ea2053c81984b50336304c06f82730e7e0f1c2098063027a2cbc673413d80c2018c86386890d260d7c1be8c450276303a027c4a9060e004c0f98f51029e40cc264809d0076066c02589031ce2013c60980af0c0a3d5a027ce71060e40cc26481f3164240ac0278add18fe04f40edc3a108b9004e09c8387013a095c01d819b029e012c2ba801315b6064482980890c0a426425283111dd639c481580db199233146538cd1193614542b28a9514960ffc517401382720e1c1998257013a053c01d804b031e379c0c28a1101120214048860513fa12fc34885e30bca076c75982bb11b62b5403c8ab7094a39c47d6801307b615d407884770156277421587cf100620041008ac709c1004e6578d55188231c46a78d771dc202ac2b28865038e004a0edc3330076012c0b981790386076c7388289195e35546208d7d18e235dc77080ab10ca1594009469193fa15d401d804b049605cc0bc90ad094a0c1c254830f062239c47d681e518e6213c22e8eb5051235546be8d7b0d0f159440144bf9bce03a447e8c92870f095c0a7803b05ca12fc343818f030a0244319878d02f242b415d837107120e1c0f2463385ca18ca343c2e504ae053c01d8adb0322024484c8633861e3bac1b844bf85ca00ec025814f20c601940cd81f3073e3d4473482290f360c3c56c413984ae053c01d804b01323b9c6f281eb1132426456d81d7060e0c3c09c825395be0e7c5c14139807604e46f28257029e426404c889903863b9c56d84c903aa07ac0cd84bf00960ccc5ad8c691836342c56e802f10ca004a09ccde504ae00ec0a79099061e0c1c04c889903863b9c56d84b503aa0ccc04e82f10d0e15842a98c6706e204e40df83a71ca633246ca845f01be116a09cc3330d4e1a94345861d218e1c446db8c4a81b315941d3409d826602746f3813f1a05027612982570666053c01d804b0272064482990330112024484c8307061e3bac7388371013a18cc06c83e90eb918ce31986910eba0fa4859813f1b091d7609f8d88827304cc19984b5027218cc348832f07d2343209ccadb0992094c12b803b0336053c025813921322b843ae83e9174a2b746744ae195fe2b746304adf80ca0e7c1b78903009d2b7618380631ce202cc7ab4adb95b6095e12b813315b902a605480c10fc605e256ecadd04ae00ec0cd814f00962b7c0728cb904ee09bc57180a515c12b8e590865b00c62b860988c7e95bf04d412b4add84ae379c072813311fb04d465c46318fca267a12bc14f0096343407280eb192633ec1f486311bca379c0c28a1119e6340c3a282d704ae23f2318cd0d01ca324c1f480eb19f600ec0cd814f009618c4797819120a640cc6798a451a0634442ba82d71c3118c61298b5b066612d42df832f0d1a18c409c80d919b20274031865b1ce209040bc4adb9e7e2b660a7803b21312b5656a8d8d026a344256ac8db029e379c79f905295a7372c2f184aa94a7053c01d804b12be0adc7a789e1055a05e400f8485044e14ec5298024959f0f546d64a779dda234c258438f871e385a51ac077073e4272401c80314ee29341fd8a3495972b2c566c139026604fc66a4acb959604c409d8c88959731ec63b4a1d822e09624ffc2b70c45081e10382b2809f013c0118191031e0f143f1479b873e40cc78283c50e7d0b2e2448e1516f9096612c82cb0f35127623d8161093922ee24784910199224677988ba8f9f365c6268a1d11221f3c03489fe958f118450e4025804a017a561c04b007240fa55fc03d06492af64fa83fd14a1255e01781c70142045c4ab4abb8b46092c054865a8dd3087c6e585a307aa2c022a2c5450dd10e5e21c8577072e025c55b44b38a7614242598e351ce1108e2118eab16b20f6a55bc3971e5a) (ReplayFast.packedGroup 6 0x16fc04380831572066c0258c1301ca03a413980df025e426418184a71c46117416b82eb08ea0b6468742eb85d604d46c542eb88ea0b662b2896f13560cd468342d799de04d46ad41c5829e00ec009802500be021477285bf0336304c709826f05b203c209fc3030b46077406bc3bb080202ce8048474815b0cd44b2404f88ea1002009c0ad0282013c0568013029e02cc0c2819120a603ac06b8a43011200ec099813f15960b5c68080a5084a0712059c0b30a0e3b6a16cc0650b460bac56142079a120e0460e41c5838a081c6eb42d781d6035c840804b05de008c0528aca8483238c16842018b820fdc5d985990b420772027c01306a6053c0278185007642642848eda81530d74535404f809e053c00980a9038e0904100804f029e004c05481c71c2602b406b80b484af07e40ff889a84830a746f2423d8b5e23ca037c37d0746194403740a98076053c28290990151077652489368153013c0a7803b0a0a05e411e84c1098e384c0cd804b031e3d3c044830303ba02a46eb41dd809e384c56680ac809f00ec027805d06623b6a0ebc5f7104901663c7894a809f004c0a7803b038e016410f804f031d031e1d28a3a816b16fc10240ad815a02ce0098352815b053c056818503220244063845f03ae02cc2e0845b016a32442358cc682ab03341ee40b383ae031c22f814f015a0644048808920a6061401d819b009608140bc84a3016607740aa830308b1077622f8091148a116a059c14f007602b40c2905303ae08140bc8509018e3cbc1f981dd016a02cc3c882db1921081610f829d04fd07760a7903320a63cbc0ee850b1dd608142a2899f138e11246674205880618c20eecccb196a331c65185650bd627120ebc0c708be053c05681850076039484c85090bf904a61d98986818f053c0568191012202240c2803b0336012c063909909461424094827904e6037c181845d08ea17f2094c0ad030a00ec0a780c72132124c81990531e5e004c19981d703ba04d409486830d4e036409a8cba83bb04d465041d7815a061401d814f018e426481984931e5e004c1998c8518a2323c64a8c8b006a0b841e580d90d020c02094cc55196a32c401a82e10dd9040600f8f26818f053c0568191030a40cc8298f2f00260ccc07280eb148a04040948c85191232546488c83190e322c2b282d705c2036437c86ab191a19841028acb0386029479380c71c7d04a609481d705b20b6c64f41d799560b746504129826a328465d8cb1193232dc2b280d905c21aa437c863919662b2c0a280a502223c9a080c44308ea04041f28999026e321464482d7190d04061598c8e816b110c094846306e502ce642846b194502b60a7803b0336004c02e84c70662141426084c50f1a05e40568101031a17f410f82bb03860ccc23a8d9f0b4602d40eb8e33215a36a4210809d016628246cd40b5857602d40308143a10e11da05acd9f08be3bc425a804b0dbe0b7c09e907918e6027405a83a2820302b401d8505029e05e426284c100ba0cc426380130336012c6f2818f1bce3d3c044809104ae0d9c08080c1018e09040838143060602fc0ee43038ba20e1a094c467191d0406025803b029e004c2828179031e02241b380ad04ae13146f38de500ba0cc4080844308ea04a422184751e9e10b42308303128e252c1ff8a7a8287110c0a14101809600ec0a780130a0a05e40c7808902020d9e1dd90ba8203012c01d814f015a063c044825701220e2c05f838b08be053c0c780891bce00ec28281791e9e37940568233098a130426384b50666066c02585d10202038c2d1851f13c60b7c1b38c7307862ffc6508c79143a314a1e1c3c318b2301c640895719390f0e05a80d88717012c01d814f015a063c0448257012237942828179098a130402e8331098e066c0ee85d101e208f41c3c5a301c70f1407142578e8a0efc7c341dd88aa331c6528687199d04060a7818f011200ec2828179015a1e3426084c70336012c0804129994232d43438cba820310d42e880f1025208f408085a301c70f0c01140ad829e00ec28281790f1a131426084c70026066c02580e501d242641ca83871bca063c09285a1015a40e4856809101c63fac1f8825703ba1104742841b084a04a20eec59b18e60e2c0ee441d883a248c402829b1201107620e8861051e26d220ec2930522207a12bd0871cf5071e01d81790902361a09ec2eb1ab902ce2fd85f712fd02a600f80b30a3d027662e86190702300a02cc3870496178c6324013829e012c1a88013143201640c290331e5e15d426c8e710076414c04e80a9159502fe22e8474815302940e34059813a0d4450c814f0076012c02c8257061e39c40548c73017e107409e81c6883b02fc09e8aca874b0b6c65a426d8efe0a543d44253a05223a2095c8c5130102a601d814f00960d440098a1900b2068412b84c9033604ac2b380a882572b742eb812b1bf902a6025803b029e01641a88a190342063412b84a9060e0c3c12982291ce212d404e833304da03c4054841d160a0df42ad83a4883b2b440998ad684db02747098aca84af012c01d8351143201640d084c90b7e02740cd814f0f1a05e484c82bb04820a747788e45157506862df814f1e7e13343c6817909160aec36f405986a2053c0c781f304ae379c01d878d14a602746f2801300760d442ba804b1422))))) (q (q (q (ReplayFast.packedGroup 6 0x18ce50c84d70a6e0cc42bb46318d361fc2317c9b109ce207a2fec021002205da103c2070bf9133626685eb8bd617bc2fe46199e6e0e742e545fd90c6139c54045eb8bde081e26d84f310d107464038207100e07422e5c3b70862156e47a80a50855109e2ce84268a7b169c2d185d707b5147e2d385d1076e168a282c953112513361f585050a7a13342ad85530a3d156e28285eb031a135c2ad85cb0a7917ae26b85050a7a133c2e5c3eb099a147e22d851d08b9097612e827c899b16fc26b80df0a3e3e3c3a283bd1c4213322d7c5ef0b1317ec414458586ba25da2b3c5ef0bf620a427989b68a7b17ec29e40c581a603122adc087139913060f084c103c913362ce84cc8a8714d42b7453d92da1eea190c8a1064226b2267c553099d141628284f309d619021fac44f07e9147e06f8a1909ae1d142ce8f8f1182114c0c6809300ba0d5a062c0c50045147621784768a2b0c1406645058bee390217fc2bb043e425c14e82ff049110b615b909e877f0efc21644ff89da404a27dc5ef121e0a4c41b44ed8bde17ec4b944e9819e3a7216cc43905b10b0e16188f90586162449842c392820b0c477890e89930874154c1bb0551131e0f28db5098301040bc44bf837614720e8c1d113c90aa61ae83b301f60aa420c44b381f62902254c0cf08791296252837d06f630ea252cd6f070230f224ec3870b45123621f847688db04242ae84cb0099119e04b807e815b1d5424e4073815a01ca100c0ad04010c0e056830281c702b407141dd815a07720aac0ad02a9118e05688ba808b02b402240cd815a033222ac0ad0965112605689b8888302b436f4435815a190a155c0ad055510b60568f34835b02b40d64421815a12321fcc0ad07f1106e056865a854302b415043f7815a211a1e2c0ad1ce90f0e0568f7c877702b44f043a5815a418a1c9c0ad0cf50e2e0569038845302b41144387815a3f3a1b9c0ad11a10d9e0568e70866302b472f432f815a2b22180c0ad1b610bfe05686e285d702b46ce4093815a024a011c0ad00450b8605683ba816b16a405a42dd9fca1b4216cc53d03050b5e0d4909c856701fc04b85728547237480e422b81f62a8a019c2cd02be07e401986d8840f13cc26d883083a3139c41740a988fa0d741d782f901523ebc2c286b505461baa0e6c35b14d5000605c8a770001071e74c8076838b020471780410cc506a60568a58834314d46d440d181a205342d090a2833707dc03481d0828314fc507413f89be3c52097c42f089502b63b780ac81b314dc0c140ad815a1d3a06bc3ff1b7d031e0d48bc4816b0ad424b40ad8bde1d2a053c0a7015a29fc27a89ea815b13a426f89e8814f20d443084dd10cd02762cf85950b3616842688ff113f901ce2d380a707aa0112028c487029e12b2027c03900bd012e620811919f500ce32c81cc804b009441984fb13ce13f442f4025804a27c4869886c804b13b427d84ef106900562f787848027053c01d8013004a017c0428ee50b7e021c0418ab90336012c00a84c91cd200cc10f8ef10606168c50d804f00a20ad46dc40518076017c6f080b4809f012c01d814f0336004c55c805f010e00547348083004a021477284c90066087c0ee85bf06060a7426280e50e522b4c84c40338076053c009805f010a3b9400a8ab902f213140e384a902e63bf40198073009e25bc2fb8970809f17ec2ff89f08067053c0098ab90076017c0428ee5002a13140e3804b0336009404185bf0992021c73480510066013a039caaf03c9013e19e8cc902663432019c013157200ec02f8087002a39a40428ee5099213140a780250b7e020c0cd804b009e05cc0bc81c709520144100803301c60c0c7ab82650456421407888d321261002019c04b0076053c0cd8013004a017c04180851dca16fc00a84c91572021c73484c5009e071c028820102f212a40b9803304ca089c114822b01e2421477680730801014613980df06061ca2027c5bf0106012c10f813e8067035c2d14015829e00ec009802500be021477285bf096a021c0418ab91dfa066c02581a10982027402880150402013c0568033191604dc660813508ba32c4137830280670cec37b80330d162ffc5fe86a708d60362056cc070066330a027c33b02660fa40a0832f0d161a9c05683a3009e081a056c45f08b630640198d06809f03641d18ced0702304200ac03b00263bf40a780251572017c0428ee50b7e130404e80870106066c02580e504e6036c06f83030046117400a804e80a300ec0098efd029e009455c805f010a3b942df804b010606842608051013b066c0a784a70f1a05e484c8c7d0576381c374405180a200ec009805f010a3b9425a8ab91dfa027405680c7066a1bdc34586a7189e305c23680d8818f02b40098efd188d02b6009803b00be021477284b500a200cc0998d0480671bdc0198689092618743c681c316f902760998cee80a3012c01d801300be02147728083029e00940d08ab9025e328c025803b0026017c0428ee50106053c0128051034100ce1c08033066a0b8437b867f05fd0146097803b0026017c0428ee50982053c01285bf01063bf40cd80511632332c6478565018e03ac5618cad05ba0acc13781c505060e4c04e80ad197d031e0a7909901e2129c7118e13018e32fc19a896e825f00ec009805f010a3b94260814f004a) (q (ReplayFast.packedGroup 6 0x7de23a851d2011063e14481291f32069c00a85b1053e3ae40c7870d0b9a1c1438486670d621b8414681f713090a367b28dbf05e2388c14687470cfe229a0c7c5ef031e061e0c38f64851b1dcc25e87a483ef1bb4456418f8a1235ea094c129030317bc1e941298ca206040c785b1002a11f42fb81291322267437483ad07fe1c143818653051a154a094c1a71f32063c0c081290bde16c400a8f65072e11f436984990e760d8c3c382f109da07dc4bb83ff062d04a62fb85b1002a0aec0948991133a1ba41ff8566825317bc2d880151eca04a41cbc7050b9a061e1ff89a08253197c09482bb08fa005436986fb0e76085c0ad8187049d07de29a8da90c120d520c3c0b70d8a1ac400a865f025241e423a8443030e15b43714129932e04a20c0c18f1f3216c400a8437019e0f6c1f083ab05e206040fb821d0df210720fbc2870dfa07da0c0c651019e16c421b83e10bde0bc400a871b0da21b546e187090b9a409406784e9030210dc1ed83ab1dde110c7ce83970b0a10521cbcf9d0e6a260a0c7c2890e22069c0c788b30f46262c39f80b90cd61adc1cb418f8e220054713847d0432352c0b08817031e206239fc8b30f461d1c4c54729856e08b2388ceb91f311be623e876684ab167c12a46f792ce0ca44c6437f99c60dfa376c7470f3d08b611683738aba36e213fc27f05d60dca375c53b03051ba62e683ff0fc9134e29c84d321a91b8e1e789768dbf0edc5968f368c8f17bc71386510c8e2212367c161134d15f611a857d0b991aae1c58248897b05fc25e87aa8d130c2c1c5467f865222d232fc5d1085e036232bc19f1aa10c5e18b815f10fa0a8c43d4317902e0a8c40a42bd8bde260a0e8c5a9057903167448317018a22aa053c1d1014d014e0a7805286e709fc1b941498a12052228ac6f50a29071e15b81c68c5f0b9c567427f890a09fa280c5010a490aae2de82aa8787174c1e14549853215220dec547037910862d4842087ef01841fb461983d61de2029c00f00a5180e298884087773f4c1dd458d8bde09ca201c67f0812100c3db45678e0a1c0c2a9c47d075a42947d044cf8a6e1c3a1b8c5cb06e23aac30c44cd85060c4e0238324829b3ecc76d412d8b460a0c1ea908e81a304b40688313029909060448240880b10144ec83ff13a51016202840b142911560ad82451c9a1282094c12913090e5e4cd83cf131508560678742802b005476c41d583aa0852146c2b51271063e1ff83ad051905261888fcc82071b2c1e78a3c802b069c00a8103010e18ca081c397020613347c2856682070054079858d09ae0e5c04885370aa6133c2ba8b79031e040c0a4437f88aa0aec1bf458d8c6600521bfc16d0bd60304127437786ee0dfa04ec58d0139061e0c3898e8bd7167c11182250b8f0d9c74a401589ae00542e383270a661aa22e3c0150bd5136e31784db09e62082259c3af0965139e7568b9b07e50f06125831386260c141c54307977e221200ac015034f40347cc401581e628642b38015078213347118315060e0e2c2998fb302d61a243e081a7056a36e4082845d07d5069e26685671f0a28642f780f3002a3ecc0b58e231c5e1f0429984d70aee139c492865f0bf616bc57b8273127a22140dd8bb1034e30a21e9c80b10520a4c483429181f6387a0fbc293052220320cdc5fb02e717bc4834015899a135c2b3909b1f0a388c7d982f1062a056c0b9814f0d9e03cc0cd8ded03ee0a4c00a85ef10e5005600a85ef1115005600a821907a507de2f78876833714cc26b86ab0b8e0a4c2f785c503361e2c46388cf11ae15dc0348dbf03ee1d8c35a419b940e19a433586570d6e066c3df8dbf0f89066e30189f9033615da2e3c0f30bde171c2e289170f2a180c45246cf8b7a39da355c5ef0b8e17143c087fb0c06212a34dc283064912fe10e84be8cf73d741c143d38b8a0f4a330c66103c10f4e05c83d289fb033c02644e58b963a72266c5af09fa13b21e0cfb302d6388c50c84810b4a16f426684e5059e18142d183c1083513962e98fb31c46012424085a50b7a139232dc4971f29155621788f489cf37942aa818e89cb0a0c1e144cd8b52135c04e427f861222fa057c0af04fd12b61e0867a81e703cc76c40c5890a121c0624269853a09a2079c397099a135c07985bf1f661a0434d42bd857a3f621cbc5ef0b12139c76f42738bf634947bc426f85c203347a040f39f323ae4266900f1f32135c1cb854309ca133429984d71d1e388c2408bb513ae12b419384cd09ae3cfc7d985bf1cee004c2d28a19041603cc137832f1d8e175c23940f38b7e39dc30287e304ca09cc07945438a6616942a18f1f0872196c355839f111e3d140e9844a8d5736ac6ea81d9092d196e2d28aaf092e134632d8604872f13348078f9909ca169450c84d70b7e388c7d98049072e007c18482e71bb638bc7d58e770842004c3028b3511250e5e7118fb3009212042df85330b4a286426b84d1095a08a40c585431e3e0e5c181854d0aa62a3467246a99cfa223a34dc4d706ad1a4681985248d13286426b8367078a12aa343c54f1e091a060098e768cff3e9c3dc467b8b82422a256c5331e2e2c2c25646619f620792272c5ef09ca27b232dc5330ba62a1232cc47f141d19462fd8f6286b338bc8328358816b174c05a46438bde26f228ace9d0a2a3aa2320c42f0bcd) (ReplayFast.packedGroup 6 0xf1a019c8891406281441d89810066250a0fdc2571386095c0fd45bb940229541ae8a828a83057c4da44e38182032c011446d84420ad42368db8896726044df835d1345075602081d4892b0ebc24a431386261ddc127449585f21d9a0fdc1fb1105082629b8208845708ac49388f70f26244448e84df01f612543e8422b88fa16ec11584e3043a12cc36189bb0cee1dba271c9591292254426f8c1507ca183a259c21d08fe194c36186710d8e237c4d184b30f5108ae4a187b31406260411589fa889f035c2dd890b089e0aa4347847f09c6246447b8793125a244434a891c89c711fc3b9821d0a821b0c27186748d1f1d74548454182fe11fc36e86c30a8219d633b868e889f035c22745bb8b7624642db89268b7716e42dd8a468b8f210c3448662897f030425f44c9936a209c2648992897f05ac25f40518a5e064c25c80508553035c49589bf05521f52264c4c91105119e23387dc899324144dd899f127608742dc847b1bbe0b3225fc3c50b8d119e42a886b0efe2144404880f099220ea154c78f12b90a963e387b30f861e643e987930faa401c1ae85b7097d0a463c681f90f0e119c148821d0f1e0a9433a82a8852324344888919123a24ac17983fd05211e3e530822b151d119e4ac88f712a2250c4ae817f06ba01a4696846718611e363ee8875112a21e43c1822b11191e2e3e687bd07f61f0a3c3ca17122a28ac424822b12891e16265842a897f11fc25f47818652267a3bcd06f13e91d3e3a784b08ee724ec2ff89608d1f1f5c4b08975125a1a3c531438b8a72167c1c583190961164e0978f9487bb405c7b243c1876a3a341ee85e50781156e2c985950b2209242f185e50962156c50f83a485530aa44ac476f92b21f4c52d8969124d0aa63e98a4714b6280c15488948b970dc431a85ca8edb0be47c5476391061ea44828981133e24ec4d184c9137d1d762ff89ba8d2b150434a475588f60d8a3a7c2831e451d2e2f785fb20491d1e2f785fb1f3a2bdc1ae898288330ecc20c40578482015a39fc3f90a491cd620384ec8e1b008c1b684348e1342e46e546fb86a20f6237cc2f90ed9106607d84188def26b47b246f19c8e1392376c70f1f291ba619f8bba8dcf24f410e890686c70be47c68362811b02346dc46e39ab20f2c63646e185a60ab2344c31b0d110166161805906520dda36fc33b1afd026e04d80928d970244169469d8d3a28a4513448f891e1c5a34eca37145a28ca33fc9bb0bea2a4a335c5ef2021183641f81e08c1318243068a248ccb19444bc464781ae25e2320cfbb0bea220c03489808c7f0d1c205863d928e23ec16382c911e1183617982f71401182617a82f713ed161639681bb0e7915b62e886408acf0cfc5ed44e1874a1c5a223c3af0ad910a64e58428888b111c2708857088a29422a9cefd04a207a401c8da68a570bac84285e120d9146e28d834d068a2f2a28dcccd179905f6098813314ca05f455243db87b621aa1ffc04907fd145e19a833f17b113a63d885ef0f5d0efe7bd83bf0045139e3028e091bd63ec225ec63d0ae511c619d8470897318f477544b7897212dc69e4499866a350223ccc671dd61432238c33f17a9113e31f886c8857149429380650351031e0638f111782067c68d40c79a5e031c68a441d894e101a20ad0d708ed06be41b85ef1069068e6898c2b0392349a0ced059035e06740d18bcc835f2f140d78d2e87ff4014191433d867a0f8619f8bd687b720ec1ae885487570cfc19a8bd085ab024416a43a99a7a12e46be439785ee3fcc7b8437f8bde20f218bc3b70dbe0b9421540d78336035c57b427380c2079a12ac6cb1e5202dc178852a81af035c83c8f98834341e47ca40d79db217ec06b8f990342095480686bb042a16c400a85ef07b63d947ce827313060ebc1ae83d3062e25cc20582f30c190c5e29985090aee0d646258e7d1d09068676c85fb01ae3e640d3839704aa16c400a8317034217bc7b288b1117a3e741398fbb130608643a383af06ba19a4332869d0c160e0c37890828343035c7cc8255034e0e5c4d68e2f1f5217bc7ce8273130622c41ae81a0862f17bc458864684ab17ec12a428d8a6e0ea212acedb01ae3e6400a8255062e0eac806816d051a14ec83085ef06fe3ecc7f389bd03263d944c18f9d0b5e13b40bf835d081635121d5cedb002a035c7cc8255062e17bc2d8900f072e1f847b288bd1ef21b347ce82190e8e0ebc332866b0c161adc84186f107a10c5e1d58edb0bde0c5c32f83db8bde3d944db8f7913063e743e882f9075e0d7436886d70ada370c34f87a71d890f3e20582a2875717bc45e89b71e0616ba1cbc42f1702113c77984e6862f10ec2388f65136e260c221844f0c1e3e72146c42f089e0a3456084e6851b10bc22784e707e6039c02642559f323b6c29b84370b4e2a84387822d9eee0b3c30241a1853e30f206bc5fb01ad063e77e8b8703d104a606482b71da608b406640d79db217bc1e985ef0e223e64094818f051a1c340d385b1002a173406b89a10e0a1b9c35885ef0a6616c47b283ad1b7e0f3c17880b71c4613b412a8317016a06844668a8d06b615cc29f85170a3611fc43f43178e0a1ac47ed832912f5095629984b1009a11e4329893c81af05b47d989a102da1c1435886f701ae0f3c17880b704aa0592146c5330a120dfc2bb8925041a))) (q (ReplayFast.packedGroup 6 0x52437a8105078a008c34b81ad02b10416082831682b3089c1db851f02b2062413c819501e908c602c90db0061081e1da815483af120c29785290d0e3baa089c059153a198c241852f022614a45568eea80b301640cbc0511f6901660cb8059030f17bc2fd8186832f3b6c02c803101be065c3ac405980a2005402c4197976617a20c7c6cd117901667138f6500b23de20b2c5fb11720a640eb414d8b3a165c49440fd89ca3a7475482e506e103362f785f711d63d7c02c87d8818b037c5d94031a01e00c202cc0b90af63e042e6403180622a840a680d71e8a198c18785cf0b4a196c28740318062035c2978f450cc6014424980591542031425c80cd062a1832066c289053e2a8407b82cf0386088c0c7823c818b2a8406b852f01f9016606b8663006203dc0288f450906173c2d280c5019a01641de8aa102ca287c6de82310b4616f42c9850e82cb2a8406680d7022714bc86c405980a2035c01880c50cc603dc14f82891db23ecc16780591ad5033602880d70062031433180f7059e03344eb8dbd021a0a7c1448d6b18de337c0b282590586044c77e8bb882cb0b3c6b58ee904b103f62e786ec81ef180c02184c2818b070c7a2866309260ccc1a8829f051212e468f8d3701fa2f52018c0571f2a41e406b8f451db2142401880c5032e147449040c5818a033606b8ed91086120c297866306160592062ce9d0862035c331831b0616120c76c884300a2169422582c1019a0e1c062403180a2035c7a28ed90a12198c0188fe713ae36f40cb829f0cc6210c386803d01ed065e76c80d70cc6081c2a78f0514b900c602880d70cc614bc24188430b9e1694185831b00623e541db870f0d760b042e1849c8063014406b80311db10596294836f010e1cfa018c6631e8a38bc25c8289053e1584103854f0ad63c146a98d1f187e34dc6ba8197006101460288ce31db2097c2cf85eb02ca1a243ac825106120e2a128c25f043e0144671859f02ca1a2476c85eb01ae35842cd85a51f6616842ca90b70a760aec128823f20be154c741856b0bde113a128cf9500a20aec12882871db2197c2f78ed91f66097c10f8fd7002a173438286b100a2338c2cf81650d1214ec15d826304aa3e72131c5fb1329097e02882bb0492097c14e80d684bf3e5476c86630906014415d853b0cbe140211ecbcf1a62347419d80fc84570a745a042238c7e0b0a028d00f00a103167a284b902b1014602880579f663b62028c05100ae0a74560405780a2031402b85e91db506b65c3903d144504b619489a0818b014414e805704d2143c062843d069e03040d08051168217640d6821f0b4a287c717812d20be13842ad85ef0e8e17ec2c68307186901fe03f8f090565015e2438485053a10f41a780c109c6022402b42079d0614bc2b98e7d1e0906b62548050830326b47ca40c5895e12c4299850e80a30144062804d1582088415a85d30b4a035c24186631e8a14bc25c80c101ce032c0ac83a509c63a0c14182e7081a170c1f9808d0bcd03160288033018a005406b8663061e17bc2fd85af03363b6c7b284ed07a61b9c2d88fb3081617344de870302fe19bc0c0825e8327102c794418186ee05fc13140519086035a019c03300a217ec2f780d70ca216bc7dd819b1db63e544c18885030214b410a899505f2318c36886d70db61a7c7e4835b0a4e22dc29f8723137901462fd85ef00660b3c06b85af0336163476d81c51e8a3ecc2f984b9137a25cc0bf8c2d00a218fc6194181840e13cc27c8c671511005626b8f450029014606781ad0ef500ce0c081930066014421086410bea088c1ee89b4806706040c980331db617ac7d981fd8bea19ac3c0867e8327060401985a10fb6282c44f806903262a2c14881fd14720be4111c2cf068e30947178d2283fb033c4e38f411f2d064e0c080330446167c3ed8a0b113e01a4438892f059e0d1c4e385ff153614cc7d984b103262a4c717817f185906060c08051045607f2112c52d0a9a1b920fec5ef047a081c1e986511eca17ec0c381fc80a300cc2d080cf00a1060601982a9044a088c06b86631e8a0d9c26b818105e217bc11e84050b9a1c1435884ed1eca17ec6e089a088cf41dc68e42a98b8e035a019c03301820aa2019c03305523d4c23382cf068e053426484210c823092264c7db1416227c14880691849119e1158032889f0f4c499858888430a442fa88270a82220a148ca8b2016227a115c0d718ce3b6a0fec2a3130501467a08f94806716a42e181fd0ba20aa41488051099a08ac167864701ae00cc1a384c91eca0a9417c8d230bea057c44f422b83fa08ac76d42a58bea21c2115c5a91f2a066633c812e82af34a468b8199178d01462e181fd05520a442d482cf00a2035c1a3822b1fce032c32940518b8607f415485a900a2032c0ab42918ba216a4069851f0352172a115c20f0aae07ec2a28d5e83fb0a4415485c30b520a9476d80cb0456173c0d481fc854b033c15442918552170c2d480cf0842035c227876308ce14cc7f3878d20c2064c15282910de6142435444218b9e1082154c6711f2908ae06b86471eca242c233822b055119c633c824e878f07e46a341fd8b460f1c31a871683f707ec0fe44218a5e120c3a74157878a056418140e381c61082044c157078a02240c84653878a0c0a12bc94306ba254200bc0170036) (q (ReplayFast.packedGroup 6 0x3b6c08180bf01eb3d9457b821b1f7102fe21c849702ea2a3478f82791c5902d605985bf1f2a016c10f8493050e09b42fe84cb0cf2193c220827d02a602d4168879d08ed02d62df82688167016c7788f95043e002c143826d02b602cc33e82bb02ce02dc06780bf1db614dc32f890b016a03fc07a81a909ae24941b982d106ae039413d41a983f606d47dc40b58a6e059c15d8ef1043e16a421c82d9016a05d40db80f5151a09f413a81f51c5902fe0d48eda816709b402d8f950b52002c160824701960b34059809108ee10bc05f4175892e11bc29a85d106c902ce059855f074211d2059c49302ea11dc2f08573085e02cc10642cd8926132c2fe85cf1db614b40978497086a2a643c242c180b60ae61438f95054b087c33c824a81ff03fc7b24275843e41fa136c05b041f0a1c5508b4083f728c45478755140905d626c8174836b3d9453782a882eb142c0fd820f02e906c6152882682eb155c0ba41a584ea03b20bac5451ac9016e005805b00bb1cac39982950e99016e7138f95201a069426b8f9502ea01744ea800b050e3b6c2fa853720f219e486f88270ade04142b684df0a7e400c33f822500b61bbc3be847d032d069600589d51f2a17d44138161058105d600589d5060e002c4ea85f50cd6209c0b082cd001627542fa882702c219ac02e8edb0a6e3e5413684930b4e10dc72d893b20f2041486d86f105ea1df480184a1089a03ec1d982dc80bb002c13689d51f2a124c0ba901f05720bbc18a84d720f20d64082806900ba17d4413405d836206940da8c21183e2ebc73e805d1d010c5680f89d50bea0b0675c8f6505d241e408282f905810bbe00589d505de0c1e2fa866b09ea209a177c00b203e27542fa866b02e60b367b282e905ee0b062c184a085731f7414a8882856702e442440fd9ba203f2155c369060a0bba10dce6704a905de1ae8b4d0436389a07fc67f055205dc07f866a85531c844cf417793ea294454980ff89ba0e5a00cca0b05f228e200bc7791525002e07f800b0032005c24981770552016403280611de208ac01985e31b550aa639b80ff892603fc7da82938686099c0f8825f05563b9207fc1a101fd0a462d58fc081ff03cc3888fb51de200cc0ad85ef0bf63d944c189a105f23fcc07f41a98cbe02cc0d440e38ba2038a09ec06103c9044e089829705361fca07ad0331dce15ca00bc493002e3ed412f88af06860904155405b81be1d142c587cb0316080402d80f48207173c09e88b6802f3e647da8ed90cbe0a1c33e80cf0206018c032808b002e144a081cf991f6a3b6432f80b3057608ac143867d01e606a432f815b019e02dc2e482910bde040a148c6b50daa0a2e39d8af6835314dc33e80c1019606a439f4279898a3ddc13c41038206265414d884a850b0a6c3f642798b7e09f46e984d484d307d426a41c185a20702118cc67014d08660d38010836f163c7ba419b8bde1f7a0c9c0211f2100460d08010830b26f441482cd110904b627685ef0bf604b44de4011892600447ca413985ee064a008c251002213ac27884f30271004676d80d70b9e0044019815b0a5a061415d865f0e1e17ec2f785af03363e747b283d31fea0be420584a112e61b4436c82250db619240db89bc830b00cc08e85fd0b1a3ae40cd85b10bde0f4c2d785fb01ae3d943bb82f9054631242058973044a08c40c28218836f05fc0db81ac84c701a410cc17f185d078e11082b102b2062600f8108802317ec3f085ef0066056c79d817501ae066c76d8219086618ec4de400983c60044004812e80230624301859f00220562019c01500661942018c03103cd065e22682848067065c01982bd05360dfa019c5ef032e00cc13184a913a9098e2fd85ef032e0a1c01980f313aa2d0412f8f65134220a415d82f901fe4254442425f86860ae40f8826684ab0be41e84197832e09462fd82bc8313130c30182b12142078c0c4800d0212435c51a845106d6109a11ec0691c71065e0cb80330bf617bc2d7829d04560d3c15d80810b1a22140af8c22832f05cc01980f30bde3e4c2fd8f650d9a0be44148161176d05ce75c8f94806716bc0198293033500ce2fd82bd0bf605cc2d784f30bde00cc11981610432065c14f8d210c7619a436a84a105ea13b4118cedb0a0e26f2019c5af09e617bc3d581730b62035c2e788bd0ea23b6c7ca852d046225cc11289bd08f608f401986e70576197c38789a5092a265211ec5a904420ad4026844b011b023423a423181ae14b427985cf06660bd411882bb0e1e0f3c4ca42318ea200546928033110a013427e815f1ea60c7461341398bf6035c26d8139044a204a0decc731c2e0d520d6c4df0e45065e14586ce82570d443404105820a04aa0cac5b30379062604b83f682b301dc51a836e82930be425040578aea049c784401580ae0052070c0e108c900560d380148227208414c88b4820b1f9c4544015832e005202cc05905360a5c38e40598e620a6438f4031807e183200acedb002a01640a4803121b61d2a00acf950bde08c402c8113002a04140ac84f70b9a1c1436281890e8e17ec7ce8f791342106449e418986160dc474e410580b217bc0ac810514e1056629984b10b3a3aba082c11300b210dc2d28f77002a08c427b85cd0e0a1a6417881050e8e16341c1410582260164185831b0a66174c21b85a50062) (ReplayFast.packedGroup 6 0x45604a8c2b19d634dc0ee82011a6604541bc837d1a6a0b9404e81e4822b33ac04a8c2b1a6e07740be8b1d0d4e1a9434586930c3a2eb4635811500060cac090c3e901ca325a08ac095185633ac5d68c6b00da048408881150826157466d420199d602546158381163a1a9c3458683216a42bc64b80e518d507f666d81fba19e34d2090cbad00da0d7c052402d99d6025c6958095178605f40168cfd00aa12d4308861b0d5a04842b085651a7a1bfc0f8c1351a610486701848907c633ac0be8a0d074e34d422f812103cb04c466d41dd9a72076609b8cea82fb0cec69b40a598d634d403ac111022a336c0528f2680b301d429d85a51b56076402c40758b2e403c29d80751ac212ac187817d151a3bf41938aab14be15a44f9834b156905f62ec80cd14da0792066c5050c0901d62ec807512a6295a03ac5d70a76129c1cd8075201e05b42cb859b0b1e173c29d80cd02fa3bf4009825d1f0a1b240ee80d70a8907762cb85cf1dfa3e14364855716b903362eb84a7072207747078b5d151a15cc2e785d709ae165c2c7859909aa38a40be8efd0df641e434e854514e605bc20480cc82fb05f455341dd8ba2173c0fa8a74838316e42d9892e8373088410f82cf036f0d1c19d856683670884370405b8442016a0d2c00b09f5031e19d80c6813b10947b9401b803602741df419f869e017a0c6d0cd08dd062600a901282cb142427f414382ca05c40c48e85156203dc2d0900f07d641d422b90091f62050a0c5c9f512e20b1c49f418982ca1424253808707621cd4203901282e30bb41b785331e4903de29980f7034a0a7c0e1817102ca03dc2538509201e158414480d703120ec47d8818d1562067c1d582c2831305c406b85cf02ca0a240e180f7094e142480785030a6615842d28085010e082c1b7801f08d2232431a85c307c606246b3819f059631cc61c418995420214043836f003e11a410582c3075631cc0f2417182ca03dc25381710312021c1b78e8505da0a7c0c5419f9ace34c45e78d51005a0ce40cf879683170a24284900f031631cc0c6834719ba04c467b41a59bb63c941b7418b8756404a0c4c0f702ca14241d884a70a060a7c14483ab121a27d441a897113d60b2481640f782ca403c299801520c2198c7828087073e2e140c480f7053e0a241a38d6d1a622f3c23385da831314cc83086631e4a3c120b8d00f0a6605c483081d70cc505c625181710312062a0c6c2b70a663bac2b581e4831705641ba41719c3a042209dcd6b0276337a0b7c00b051105ae074835682d3100c3c54165829a3e520a9c42f084a11ca0a6c5330ade14841cf8f171e0a169433c856c825b1424299812d09622e1c2b9412d957215ca051c9eb13ea151c4f7404581460a0c0224127824e40da089cd5b1a7e067c5ed41058b3617641274103846a389a078ce7d0a4501de158859f00ed02b60568aa881c70dec73f40e1872a05440bc40d38ffa2042065c6e103e23d3a02ecf4d0979016e37081ed1e9d016629c8d98800f0cfc003401788ae11146bc400b80b2005c471800b048201744218ce30e5e41ac395874d0ee21cf4396805b058e0f1a02ec7250e920a6c3b2405980b2005a02dc5850ed5016602c805c802f016c00b80cb01a6174c1a18267031a0b42069c01700b6087c2d480cb1fc60a1c1a182670316138c071824c8197005c02d80bf915e097a057c0af0b82087c2d483b51c0a034c6e780e0815f087c2d4824d049605ac0b885d901c2077200bc05b050e005c76d80bf0196140c05785d30c0a2cd419340af802e16fc05f848100b6087c2d48edb1f66388c024816b06060a1c3f1841b0c5e21bc05780e38026069200bc05b017e038c0788171002e12fc76d4017825a005a078c20f00b5038e15c805a802f07f400b40cb857605b45a040bf8016199202dcedb0372016c05f800b019614ec28480b58406082c180847480b7403c07180b5017e002c065853b050e016c0788503020503c606f848121b60704255405b81be12042df85a503663db402d816901e229a41e1844905a20a82071c00b0372032c05a848101c602fc29d85a503f6040c7d98e230a0627540b4816f0a8605340828dbd063e06dc5108e8f1fb63eac45b86af0aaa1bbc6e18a7902a502d605f800b019614ec143811301be031486d80b48227044c071832903f5040e0b285f113a9032e0658102837306e43f741fb8fd623520e0c9d701e106de3f48dcc82a7054c46c41138226415c4dd416582ca094a0dad053055903862d2859d0b2e12142e0822901c2008a0d4c53b090e05a4258417594860702057c0af0b4502fe7da80be82a7206c14b8284829b10dc13782e106160f6205fd00f017d016e7d980df0b4a134c18c805b1816062c10040bf829a054c05f8eda829b054c2d2828702ea170406f90db029a3b6c29980b482eb3e540a98edb0352038c0ba88d4835314cc2d284750cf21bcc2b681919cfa11720bac3290cfd014e2998619218a014c0c841538016040e43088e1052a26d207fc5331299038e68c883511860a544b840cb8c620a6c14c88b2817f16fc71185031f6639dc02490c0816b12b453b80f08167053c348405b86120c64114400b80b6002c339405b80b6124c149805b1de23e5410f85a900160a1c05980b50cfa0aec17f80b70182032c0678b410042122c0ad80e31216)))) (q (q (ReplayFast.packedGroup 6 0x4ac0524035925e0a3c4e3402b805619fa017c003005712ec1d4402987320962001c00319d5009e1d0904e800704dc0f88d371a72001469a800318d600ac013846b185601841978d3d005e2f0c014804f069a015442d8d330c22186c2b280430c961ab46958e6300fa07540e18d271a26052c489402f9a6e001469a800318d600d4699837b005e00f201acd37005634e40138c2b00c20cbc69e817d000a34d417180371a760d4401a403d86f642ba01bc563006e3b0a01ac027006900de34586a7037d00d677e8c2a800b33ac00281e4805b0afc77d4005800a30ac03280030056076469c839d084a024c01681111e4e042c00e800d003e02c41ca807b00f21fd4850838d056e0cbc0f68f5b098100b669b80051856076469c839d084a3c1c699800318d600b464b809f0e02189c70190b4805b076469c8005185642c482880051856076469c90b119d6048c2128df301560e747838d330056019469b8037005a0de41c680350fea0eec197842a806b0d140018c6b079600d416f82fd005f1a0c0fd402d800a30ac01b8d3703b234e4675846b084a02ac1ce8f071a660d140018c6b079601948328f731d0a0b7c16b85df07c6076a002c00318d600146754027800631ac002c119000a01d40028bc30262009c675400582620014024800318d60484017802b158a34ec02f833319d634dc235802d0ac615a469e8d2b10b207bc69a806f042100b6098802b000a01240018c6b00be34dc6758333005e041c01681dc800b019c0d1800318d600bc035861f0d1602f469d8131017600f403680a119b6018c002802b00be0ccc675832d026a04dc25b8d31065e34e205ec0bb026200ac5c240bb823e2f0c03a8e3c80db04c40018c6b005e051c17280e300da2f0c59c908d1c7a0de430981c30c5202f405d83c90466047c024817b063e129c1ab411f80ce068a036c1311a6e051c071800318d600bc0368379023e02f431686c103fa34e41f28461081d07f6172809d041d047e0368379026200f469b814705ca019401583c9063e2afc1a88d3b03fa0f9469c839d1fba14bc241809320d234ac2b4811e83fb04840a3813105ca01b41bc803d07920c7c1a881fd1a76080c2b185691a7a34ac0f78f3c840704c469b80e3074e1a9c35e85c5082107f61068d3680db34dc0018c6b005e01b431286ad163a33aa0a3cd370262000c635802f005634d41be806d0c3e18ac05e8147178607f41998a2283fb000c635802f1a6e34d41be806d0c4a1ab41d183fb0eb5051e1a68b38826334cc09883451a6d04c6699800318d634dc08ac7130c3e18ac1e58701000a0452090c00318d600bc69b81211a660d141e58713022a187c0028146824334dc2b0800318d600bc19d81dd06fa34d4172811f99d6041e0018c6b005e0cec0ee837d1a6a0de4098813719b6027469c4027800631ac08c802681c70ccc0158a2300e902961938ab90d2d013e72b8e5d01c5000e69b804f1a660cdc083800308be048408f83a317861a9c072868b216a325a027c003040605f40278d35070a11d2027c04f178603940528c96809f041c0158203071e30ac846861b0d5a013a06ac2eb01a9013e001845f03fa013c1d1420388ee000a0fec1070056152c69b800308be0d34731411f820e000c22f81211cae397473f4107a01a000a013c027026e34e203acbc3069a34da001cd37041a000a027c37d1855000e675800301ca04cc64b400399d6076469c82031a66013c1998bc3023e000c615908d004e186c3568075020e34d2001c02b00c2152c1bc83891a6a0e8c35386a50c2a1a4c02a800306c236bc19781f0823f2f0c67581d91a72080c699804f066604440138c2b023e0792013c027211a184c30e806d0cba04c41bc81fc840733ac178804f0266325c072835483f71a9c58e412180560de41c0854b1855013e0908d331a6e013c5e1834912d5048609081fb080234da0fdc3e31a6e080c5e181fb06f233ac1a08b1d0d4e1a2c30a8e6a83f70484015908f05ca34d40fd8c2b1c2e047c107c1e519d5080e023802b00bd013e015804e824334dc19d896b1a6e080c1aa8121040634cc1998d3707921224107868c8407080c1998d37079200ac18683d5060a0d445e1821b1856390c2a5421ba11a186c356821b07ca34e46758131163a336c1be809d1a69086e30b820f8d7e103c106c46b19d5080e10183b51a760ccc69b83c906a60d5c18880e519d6325c3a2846b09b243242b082018d7a0802101cd3b066634dc1e4835306ae0c440728ceb192e11ac1f490c9147e213435e84ef04031a9c1d341fb86821dd4846406f838601ba0eecdf700d904561c0864c820f0df41d1404596da2b04083402d86fa0b9469a402b805a00ac0528045192d02960998cea808b09c4383402d83e233aa015cceb03e207ec0528c2b005a34cc0218d37022a2f0c675846b012e34ac0ee817d16de2dc4015805510b6186c2b085650ad21ab469e8d3b07461bfc1bc8ee3081900ae0fd802d1a6633ac08a8bc303ba020c5b78b71005200ac6358d130266325c1f783ed008907ee0ee80872012147422d402d814a30ac01681dc814b33ac08a8bc3004e34dc0ee817d08d6015430d86ad0262336c0528d3304020de41be81fa840305f41d140a5822a2f0c69b802702fa015430d86ad0c26187423581dd07021c4c0718bad0149) (q (ReplayFast.packedGroup 6 0x1450c804f0036114c299888f09ae001c44e806d0cfe00d423b85e50002000c00290791432013c00d8007113a110c2298533111e403c03f806d0cfe00540878037001a12c4786859f1766039c127400d800e001450c804f1d7241e400184530a66006c447900f00fe2274036867f0886005408780010bca00dc2848dbd001a07b408d8a84801b001475c9079113a114c299888f00f2142402a81b102ae0034820806f0cd500de7f484a709460194765805b068e3ee46218d828003110c00184531432013c002853320f2006c447900f00fe001c44e806d0cfe005475c850902de389c23b8037094e128c00040378bca001483c867f113a01e401b805503da3b2c256811a806f06c40ab904115ee17d480a847f02ba24ea00ad00f0a1202641d8812d00be2cec06288ff0b3e2ecc01c8036800f41e429980051432013c00d8453111e403c03f85090006110c2b9903d209e001c1d88a2300be005425880c511fe00e433f859f176600de23b81c102121e740748347049a0bec01e40078a6615cc83c80051432013c00d84530abe07cc4478509000e00540d880c70311001e2299079000a2864027801b0a6615cc827888f201e01fc28484a7135a00dc70e8eed02ca042437480070a2e146c03582db0f5100de25184a71baa413c0328f4f01ae0d1c28b9012803716f471184811f66140c83c8533060215dc04b8099006e0d5c00d8743210a01ca00dc0490902169418f8e8f143e376c422801a809f114c00285330662013c81e85030aed013e22983311542403c83c85330cc1000e001808b08ba000c29f85330ae614fc29982370a7e403c00285330b4a254c02780d720d62a842f3882b19c61c3c03a404f8ed21dc42a3876a800714fc83c80050a66016403684d10ade135c281867f00f6018c03e8053000600d601a804e80a7140c299805d03d602bc029400380b214fc036807b0a6615bc28180030cfd01f629f805900da018c03d85330ade140c33f816f00fa000e25d800280fb140c83c853300ba07ac86d805280f714fc02c806d0a6615bc28180ff000a01ec051806f8a6615bc07f84770bca01bc04c83b101d61ce4096406f853a3b2c23b85e500fa039c03781b9049d01f623b85e5053a03bc11f808d036d01ee29f85330ade0a7c75c8063201e01d2031c53f00b201b4299856f0a0619fc07f800500c6028a03cc1eb00a501d629984ad01be031453b812d01dd01be55c841c80db03fc83c801500da075455c80cc80db41e400a85330b4a01b40e985e71056129c83c801515721cd2036d079002a2ae40028e7d01ae416c25184a700ca01ae00280d720f20054807845d135a1a8c06f80ee80cb0e4c22e40598a7e06aa02ac5e5055a0abc11790d68083095c4ae40358362002c01a828f02fe26fc2598194807712947dc4029803e110c00285a508ba39f41ce8f7700b2239423f82a90052282c5338963076605da014c47f0a8e3e740cb8fb8803f16cc2db8a50801b11c40c58466800b41e42418843003e148c0028055008200ec40e809a800310dc2038000800b007c379802900be00140fb40019392221c3d7806913a214cc0068001118500a600f86f3005213fa031c329055100a623b801f0a6615cc21b842f003e1bcc2038aad091e0c7a00fcab1029a4122002ca5d000a054c28c4005803e00142418029146a05c2014c53306de2ac47c4401f803e120c42185330e7d007e5e990490906148c0148533000a0214093805d0d761c1c07b400d801a007c70e8852807b1e0c3c987db0f121dfc2f68715140d00a62d285330052120c2e782270b82168c524883902b203c4484852880533bac2998483005215442a79067007a0fd42e084b10166001442185cf0b4a412448485a3012637840a1403d890614cc01484b120ce02cc00285a515420b3c09780f70a5100a60eb85a503310016241853320920014284856f1d2a1aec5564005807a01540b6904906b614cc83384830166173c421839303a204740a684a7135a001423a851d0216110c01483470446034c161863d04b20ddc2f78c0d09322a7c0bf891e80530b3c0b6811d0dbe13a417d80eb04c20694027893f13a20a9c4ed40058b9e00f402a848310860e4c82482cf029a129c00280d30a2e06ba002c5330b9e074401e805502da047424188430726419c0599049059e05342538ab10a4626b42d28005048a090c097836f003e043403182230051018e089851705f639247b28971110e07e43714005859e06741118517000a06944b8828f121900160028657179d015633c84830a6612c42d2812f03ad00f629985cf0442015415a803d011a013201ec2b5044236e40318509007a173c2998055085e07447c183f280c7173c241853300aa10bc0eb84aa807b173c11084830a66074402a842f03c6071421b82b51b72105401e80631b7a019412885ef0bf625cc4ca840b1b1d019629985cf03a2142424188430726088415a8db9007a3a0c2b58055085e140c05984a703c6071421b867f1f7201942fa889f14721f6c43889f505e601a40fc8c3680cb220c482897113261ea441382f304c5018e2e7853300aa10bc0e88483086e12ac6de810880c329c4505403f807e010402640558b523c3a015c02b0005013e00590208087021c048808b0ab20c04109403d8202027201bc5031c463ecc240858f019a) (ReplayFast.packedGroup 6 0x13fc32884f11f3a00d47b2840b02721adc38585ef0052241c2d885cc806b19447cc848d002100be0258eda800b00740024023803a0ad42e980010ada074423640218bde00a200ec5dd1cf5006e438815f1515005e0008ed8802717bc2fd85f9135e03cc00580130bf60a4402485cc80273b6400085fb0bde26dc00990db132a102c06f84ed201a005c4de847b017e006a009d0db0bf603cc00585ef0b9a16b44de8ed9000226dc00985c1000216a4007821f0a0e406c83c8ba51ede1a6a00dcf951db640342fd8001136e389c0c785491051005e000874520f2406c17387770065004e7138fc3006d003e007901309da003e14e800b001e0eac00b800f043e004c00d82a501ca1ed453e850d0002143a00dc059002e004c1338fef1de2087c007800b00360e541258de10bca09ec62f83df1736100409d401b81ca033c82583351ae1005e007821f00162db474582491582178c2f2802f1dfa0164072839b1bc212a40608477006605d40228e93080210a400b400f843e16a4005800f053a008400e834f087a08ac25480e50bb22c042df850d00350076007802100460072017c00b08e1008e14e805901ca004c0429097072a0b441ff8c5f0e11008600780db01be3bc414e821f0016007477e805901ca020c042843d072a092c16884a71736179409d852b07ce11dc0b4401d80160a74238401b9196029c1f0400f843e002c14e801b0b7e003c00e8de100b20084124826b06790086007801d1bc20164005829d003616fc2e08ef105762cd4796833d053a002c286850f04d6014400084a9083e10040e5401d803616fc2e08ef1053a002c01082bb003a1434287826b00a2000421e84a9083e100468f8d4d2086072477f8c3e803b008414e827b003616fc2c8800b003a29b401c80132186161a010c29d04f6006c2df821f0016092413580130679003e00d85bf053a087c15a800f004206d413d4021803616fc14e8ac104d6014c0058277005e007402c8a6d00ae191200ec29d00160cf2007c021001d006e14e821f0b52081414082410036174c15a8ac10506053c220401b840a0a7410f8281048216a40058de100b203b455980cf008e181c0608283063e00d4175802304fe168c00d804b0a1d003e00e800f11c60ad414e8ef10dfa0e5401e832280bf16bc0d8404f809e3602025c0011f2900e601c8cfb01323bf46bd833b035e012c0728133195d012e67d846b1aaa31046388ce1009636dc31086250c721ab40a281ff037d00e677e805f007201940258c7080cb288c6b9805f007231c477e8c41066a04546bd406385661fe202ec2f91d3e3b1202dc1cf19ad01661d8819e807f00fc040405584ca3f7a029c67f0bf6190c33f40418b3a0edc1dc815880770884065403781e6002c2e6857d0af21d7a018c03103020f5c7ca8edb21b62a842d3822d099d00c63a18f94804f131c0f0400796462a841da8dc7004e3efc7488ea9217617840038037007604f40298207035200c402087f680a717845508059032607a4020c055037900ee1da87611646371c41680271d223aa400380372176436c1aa80eb01ae05bc01d40379fd20d5407283f2800f0ed401390bb1d523a445918aa100563b6c003828d08c6081c01b8331004e2c8c5508fbf0bc2371c31180550cc100ae0108040804f0ed43b08dc71646436c18280270a6200ac218804100a60fcc7b98bb30a51014e06e8f8300460e9403b8124808314c4248805c8057016c013c3b51b8e2c8c01387611542183429b8eda804f009c18283b50ec22a841dd806314320c141da87610b4e00ac6da885d004500ae6e3802b01ba030c844842307e500ae2de8b231b8e03f47d490db004e2864182831105e20ed43b0802302ce035c33f834702de0a7c7138d6907b616ec25980ad0081009e0138dc71646436c3838ecb03bd009e1828311076a1d846e3806321b6169c01385bd0e8a1d4c6da80dd0a2a008c047812508b2014c3a14027a1b600ac01387431d3a0192013c311076a1d846e390db004e0b3c029c0cf0e5205e2013c3d7004e0c446e385a701fa3ddc285402b804e0c1418890db076a0fcc1f885950056033c16781291122142a015c0dd060a0ed43b08dc721b62a8474e82cf1da6014c011402786220ed43b08dc71646436c550806b004e3a3474e85e100560fcc7c180e11bd23aec330402b9d3a1d0c1da87611b8e436c550845901160b541e081791e96014a013c06b21b6033c6f1835701ca0fcc013816f01ae00aa035cf5521b61d0c74e806502d60fca032c6cb08b1018e59190db15420ed42ea858f0b2e166c29e86051bd6371c031854b03cd018e30285d31d76139a02ec525153214a202dcaa10b4e3bea02cc4851fd5015604a835480a704240a8404f8a2214342a68478809305cc0c3403d81aa1aaa01bc3b9055500d62408088803f16b400f402980160f4a012c00b1f79006e2d08756802b07d4104400d84620092003c4832151001621c872680031474000400395ee3ee41ae8f9c800311d4000800d0a06142450c8003088641e4002853303b6001c036867f0552005421b890b0652006a00ac00103b6005422e8091001a140c2998007143201b433f85a51eee00a416886050dd5006e33f89ef139219644ed400d80022864299800c802b00042998191000d00368048300800f076c2b94001a0f2))) (q (q (ReplayFast.packedGroup 6 0xc4c75f895b185e096c600402380be403c02586651eca006c036806b0042000c0408f95005214b40114029875a057c03482f900de00ac57b8029003e11da015c1bb00b500a645b822506b619ec016401b8bea0066807805f1bba1c6403080691f3601040fc860100660004332801b003208f43e486550afe11ec23e800301021acc1e6805315ee08940284025801600da006c0b90049001676d80051f2a002c01440059db600147a7803b01f200bc332800d15ee3b6c0158039006a012400180751eca01fc12a8dc5148100e676d82b70ba600e201ac0770bea00d201dcedb000a253a006cedb000a00ac216854f12be0fe4198800d13fd00e62678f94801b428411782b7055e071c03890cb001a0e1a01ac0131f35005615a80550075000e00180151f2900c601780030cc900b67b2808700b20f3200fcfd500a600c401a803d0072017c17c83af08f6179426f813f06c61b447dd8003010202dc6e180fb003e105c37c844d042e0874125829d005900f67ca843900fd00e67ca84371ec900d60058f948057015c7ca4025875a0f4200ac0010cc9004e01580b90e3100361b68f9c801710bc7ce40098ba23e72003c3af08fa183c50784d70a7e20aa001cedb1f2a003457b80131f3a068403f8003000e3ae47b24007800e002476a86d708fa1a8435b86d11b863e545a4907b0016110c08b897c80271aec7ca400d800e3e5435d800c800f3e5400384ff05e20bdc37b400d801a3d947ca90791f2a10dc4d68007092606342478320801b3e7429680091f2a001c27f800d1c4e004c05c8fbb004a00d400a86d90cda38ac018cf6b00dd005675b8c6700a5004e2c1907b001f127c35c8581047100361e4852d1f2a001c249800f00be003463380530a1a437483c831d1a8605fc03140099f2a001c27f849302b600542e78edb002602145508031003a00e403d831d001200f4713800f001a01e4167804e802b3b6c0ad8013010a0054713803d82c2017a00ac5371f2a2a8401e8f9d00623d941d7800709fe0bdc57b805f09ea3fe405b8105007201fc0018b2700ce18da003cf951db6124c35d8f9d002a3d941d7907900fe001c0298c670a0e0d4c57b84751ede0c9423e844302820b12003cedb002a3d9400386bb1f3a41e403f833307c6010a031ca8712b5010e02f84df1fea117c2b0820100e5005610a8edb0d763e740038e27008641e475c8f65075e0052021c0b70e863d9405c8027a01a3eea00acf6500fe0be42c18083093e089423d8052800f3b6c00380850027057c02f40079f2a1aec7ce8013002a1b440ad85371542001c1398f65075e017c0b08e27004e141c029847b008601042d9860b042e093c05b8363002d010e7ca853702b62a8413980270a0e014c02f81611c4e005436886db0bea010c2b9853f035a097c01640438a6e2a84139847508a60cc2013c5370169004e7ca8493002500562498edb002a3e54009c47508a618cc042815f003617d4009401582e63d9476d80151f2a005e83c807e802b1a143e8801180a6319c57b400b875e1db2002cf95000a14dc01a82b700520054000803d03c2002c1b9879d1e96425c0d9400b856e174c2d085950442009a002c20b0a6e0adc01e8035002a0b4c4ef8093002214dc15b803d1f3a00d400280010cca174c2678089002e002c713401789ae010c23a4011856e1e8484b400b95ee01940058161002e00440318446811314dc15b803d006a001400084691e960022032caf71f763d945a8807e8017002c032401b8016006a001c00b0005018e0058062810f002c811401980160062042c00b2029020e00580f48103002c154407f80163ee203ec00b157901ee005860880f3002c1a3407780160ba203ac00b200d01ce005841080df002c49d406d80162602035c00b1105010600589c68067002c53d402d801624ba015c00b11d9008600587a8802f002c41d40138016209a008c84900173e5400b86510016068403580110b3a0ee41db8159043203cc00987050da60684010803302b60a2a010c02b002201ac00580210a6e06840208a968057086400987050da603cc0358f9f0e35008600580110b322dcc035401180160044015806b01e6004c38286d3004200b40d0803302b612841788eaf1f3100b621f80d108aa3af2015c06b034200ac01980c9005a01b403581a1005600cc00987050da603cc85182f10e36239c0b085fb104500b603581a1005600cc21f802d001500ae00987050da603cc03581a10016124c0ad819314261284178806d00560552036c0f300261c1436984a105e201ac757873b135100ae754802a80d7002c035801181ae3e6400e801080d73d9407980130e0a1b4c035815b029217ec0d082bc80d706840d380328017069c005819b00d63e4a005c06b0022004c38286670da603cc005849b0b02040a035c01100261c1436980f300d617ec2f7888513821d04414406b8042004400987050da617ec76c82250bde0612032c5710f11016617984fe80af10ec0148eda80a30ff427f4049800a3e52023c163047501163d6899e8043003c010401d803a228a013c01d004d00b600e802c807b00742b64039803a125a01bc01d089500d600e9072805300747bb40218bde00840258ed6804317ec3288011005241c401084ff0ca23d94205803509e2068415182bc806b16ac2d889068053) (ReplayFast.packedGroup 3 0x3dac00c8af70036002400580d88037068403f82bb1cf60d747ca80010cca0be40018081075a14dc21d8fbb01f63e2c440805c80333e54000866500060aec0028037004a007400f8fbb044a22dc07d807d0399001e00a8f65034201fc7ca80010cca000c04082bb000a0104037800715ee00dc012801d003e3eec11288b701f6021c0e640078b6a0004332853708fa001c0c180090152065c028853f0a8e225c02940078016113400340158342017c8078019009619947b2801b00da01ac01082f900d2057c00180811f2a16d41d68029007e0ad4110802315ee020c23e8cd7016e1b4402683950c1617f46dc80151bf2)) (q (ReplayFast.packedGroup 2 0x2aa402f40038012001c7b280411e92002c037800301023e541d685b50002199400686af214e11ec23e8010801b3e540018081001a009a005cf65000a00c402283ad00d6001c7a480091f2a0004332900f02c601dc2c1800f07a100267b28f950002199417c8016800f00540028f951eca068403f80070bea) (ReplayFast.packedGroup 1 0x1731db6000c00480071c4e3e547b285f5001a00044ea86b90cca19b40058f6b000a403c0428013008d002e7ca80010cca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23300 : (runProg 6 (evenMask 217) (s23300,get4 s23300 0) p23300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h35 h40 h64 h76 h80 h84 h85 h96 h99 h104 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23300 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5093 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1203 u8 8) u23 23),(R Z5741 u124 124),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2247,Z6909,Z2247,Z2247⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z298,(R Z5243 u96 96),Z298,Z298⟩,⟨Z1391,(R Z5856 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z7187,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨Z632,(R Z5437 u96 96),Z632,Z632⟩,⟨Z1736,Z6172,Z1736,Z1736⟩,⟨Z2691,(R Z7458 u80 80),Z2691,Z2691⟩,Z3854⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5606 u96 96) u124 124),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u40 Z1937 40),Z6500,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2946 57),Z7774,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5122 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1268 121),Z5774,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2332,Z6948,Z2332,Z2332⟩,Z3376⟩,⟨⟨(R u1 Z392 1),(R Z5314 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5958,Z1461,Z1461⟩,⟨(R (R Z2586 u54 54) u58 58),Z7239,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3679⟩,⟨⟨Z685,(R Z5492 u124 124),Z685,Z685⟩,⟨Z1761,Z6228,Z1761,Z1761⟩,⟨Z2757,Z7529,Z2757,Z2757⟩,(R Z4150 u84 84)⟩,⟨⟨Z977,(R (R Z5624 u96 96) u127 127),Z977,Z977⟩,⟨(R u71 Z2023 71),(R Z6690 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121),(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5799,Z1322,Z1322⟩,⟨(R u126 Z2394 126),Z6999,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩,⟨⟨(R u76 Z469 76),Z5356,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1547 u96 96),(R Z6016 u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2643,Z7269,Z2643,Z2643⟩,Z3732⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5531 u127 127),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u35 Z1827 35),Z6284,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2826,(R Z7608 u108 108),Z2826,Z2826⟩,(R Z4428 u96 96)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5649 u96 96) u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u121 Z2125 121),(R Z6802 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3060 121),Z5022⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5181 u84 84) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1364,(R Z5833 u124 124),Z1364,Z1364⟩,⟨(R u40 Z2459 40),Z7066,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3550⟩,⟨⟨Z535,(R Z5406 u124 124),Z535,Z535⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6068,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2671,Z7364,Z2671,Z2671⟩,Z3789⟩,⟨⟨Z879,(R Z5584 u124 124),Z879,Z879⟩,⟨(R (R Z1894 u5 5) u39 39),Z6362,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2878,(R Z7708 u108 108),Z2878,Z2878⟩,Z4652⟩,⟨⟨(R Z1124 u85 85),(R Z5691 u124 124),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z2188 u108 108),Z6885,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3207 126),(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5100 u84 84) u124 124),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1212,(R Z5750 u124 124),Z1212,Z1212⟩,⟨Z2254,Z6922,Z2254,Z2254⟩,Z3326⟩,⟨⟨(R u71 Z325 71),(R Z5266 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1395,(R Z5861 u127 127),Z1395,Z1395⟩,⟨(R u121 Z2544 121),(R Z7193 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨(R Z647 u79 79),Z5444,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1744,Z6182,Z1744,Z1744⟩,⟨Z2704,(R Z7467 u80 80),Z2704,Z2704⟩,Z3862⟩,⟨⟨Z954,(R Z5610 u96 96),Z954,Z954⟩,⟨Z1957,Z6534,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7792 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5126 u84 84) u96 96) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),Z5780,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2344,(R Z6959 u85 85),Z2344,Z2344⟩,Z3413⟩,⟨⟨(R u65 Z422 65),(R Z5341 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5970 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,Z7247,Z2605,Z2605⟩,Z3692⟩,⟨⟨(R Z701 u80 80),(R Z5502 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u35 Z1773 35),Z6238,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2770 u85 85),(R Z7577 u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z982,(R Z5634 u96 96),Z982,Z982⟩,⟨(R u40 (R Z2056 u8 8) 40),Z6713,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5155 u84 84) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1336,(R Z5810 u127 127),Z1336,Z1336⟩,⟨Z2407,Z7014,Z2407,Z2407⟩,Z3515⟩,⟨⟨(R u76 Z479 76),Z5373,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1560,Z6028,Z1560,Z1560⟩,⟨Z2652,(R Z7288 u108 108),Z2652,Z2652⟩,Z3738⟩,⟨⟨(R u1 Z814 1),(R Z5557 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R (R Z6304 u80 80) u85 85),Z1833,Z1833⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z7643 u85 85),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4448 u96 96)⟩,⟨⟨Z1082,(R Z5661 u124 124),Z1082,Z1082⟩,⟨Z2136,Z6829,Z2136,Z2136⟩,(R u64 Z3090 64),Z5036⟩⟩,⟨⟨⟨Z267,(R (R Z5186 u84 84) u127 127),Z267,Z267⟩,⟨Z1373,Z5838,Z1373,Z1373⟩,⟨(R u64 (R u40 Z2471 40) 64),(R Z7080 u80 80),(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3568⟩,⟨⟨(R u76 Z580 76),(R Z5415 u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1695 65),Z6094,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,(R Z7393 u108 108),Z2676,Z2676⟩,Z3805⟩,⟨⟨Z897,(R Z5589 u96 96),Z897,Z897⟩,⟨Z1909,Z6390,Z1909,Z1909⟩,⟨(R u40 Z2897 40),Z7735,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4704 u124 124)⟩,⟨⟨Z1128,(R Z5696 u124 124),Z1128,Z1128⟩,⟨(R u35 Z2198 35),(R Z6889 u85 85),(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u64 Z3219 64),(R Z5078 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5114 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1231 u84 84),Z5758,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2267 u12 12),(R Z6935 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3351⟩,⟨⟨(R u71 Z332 71),(R Z5297 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1401,(R Z5866 u124 124),Z1401,Z1401⟩,⟨(R u121 Z2551 121),(R Z7199 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩,⟨⟨Z652,(R Z5462 u124 124),Z652,Z652⟩,⟨Z1752,Z6200,Z1752,Z1752⟩,⟨(R (R Z2718 u84 84) u124 124),(R Z7488 u80 80),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,Z3868⟩,⟨⟨(R Z966 u84 84),(R Z5614 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u104 104),Z6558,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2955 121),(R Z7812 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4959⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5133 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1282,(R Z5784 u124 124),Z1282,Z1282⟩,⟨(R u126 Z2380 126),Z6965,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5345 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1498 u85 85),(R Z5982 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2611,Z7257,Z2611,Z2611⟩,Z3708⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5509 u96 96),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),Z6254,(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨(R u126 Z2807 126),Z7588,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4264 u96 96)⟩,⟨⟨Z988,(R Z5638 u96 96),Z988,Z988⟩,⟨(R u57 Z2093 57),(R Z6719 u85 85),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3022 57),(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5163 u84 84) u124 124),Z141,Z141⟩,⟨Z1340,(R (R Z5816 u124 124) u127 127),Z1340,Z1340⟩,⟨Z2429,(R Z7038 u80 80),Z2429,Z2429⟩,Z3524⟩,⟨⟨Z485,Z5383,Z485,Z485⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6036,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2663 u99 99),Z7292,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3775⟩,⟨⟨(R u65 Z845 65),(R Z5564 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,(R Z6328 u80 80),Z1860,Z1860⟩,⟨Z2855,Z7688,Z2855,Z2855⟩,(R (R Z4468 u96 96) u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5670 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6840,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z3156 121) 126),(R Z5045 u124 124)⟩⟩,⟨⟨⟨Z285,(R (R (R Z5192 u84 84) u124 124) u127 127),Z285,Z285⟩,⟨Z1379,(R Z5842 u127 127),Z1379,Z1379⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7135,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3574⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5421,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨Z2680,(R Z7441 u80 80),Z2680,Z2680⟩,Z3823⟩,⟨⟨Z910,(R (R Z5596 u96 96) u124 124),Z910,Z910⟩,⟨Z1920,Z6412,Z1920,Z1920⟩,⟨(R Z2926 u128 128),(R Z7744 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z5705 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6893,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R u64 (R u62 Z3266 62) 64),(R Z5082 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5118 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),Z5768,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6943 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3357⟩,⟨⟨(R u71 Z366 71),(R Z5309 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1409,(R (R Z5871 u124 124) u127 127),Z1409,Z1409⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7229 u85 85),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3672⟩,⟨⟨Z663,(R Z5479 u124 124),Z663,Z663⟩,⟨Z1757,(R Z6220 u108 108),Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z7512,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4064⟩,⟨⟨Z973,(R Z5618 u96 96),Z973,Z973⟩,⟨Z1975,(R Z6586 u108 108),Z1975,Z1975⟩,(R u121 Z2959 121),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5143 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5788 u124 124) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6992,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3472⟩,⟨⟨Z459,(R Z5349 u96 96),Z459,Z459⟩,⟨(R u126 Z1536 126),Z5992,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u35 Z2623 35),Z7263,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3715⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5518 u96 96),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u35 Z1822 35),Z6264,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u126 Z2815 126),Z7594,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4368 u127 127)⟩,⟨⟨Z996,(R Z5643 u96 96),Z996,Z996⟩,⟨(R u121 Z2117 121),(R Z6783 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57),Z5014⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5173 u84 84),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1352,Z5829,Z1352,Z1352⟩,⟨(R (R Z2451 u79 79) u127 127),Z7052,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3534⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5395 u124 124),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1612,Z6046,Z1612,Z1612⟩,⟨Z2667,(R Z7305 u80 80),Z2667,Z2667⟩,Z3783⟩,⟨⟨(R Z859 u85 85),(R Z5579 u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6342 u80 80),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2873 u127 127),Z7697,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4568⟩,⟨⟨Z1116,(R Z5679 u127 127),Z1116,Z1116⟩,⟨(R Z2183 u108 108),Z6848,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 Z3199 126),(R Z5055 u127 127)⟩⟩,⟨⟨⟨Z294,(R Z5233 u124 124),Z294,Z294⟩,⟨Z1387,(R Z5851 u127 127),Z1387,Z1387⟩,⟨Z2507,Z7177,Z2507,Z2507⟩,Z3595⟩,⟨⟨Z599,(R Z5431 u96 96),Z599,Z599⟩,⟨Z1729,Z6138,Z1729,Z1729⟩,⟨Z2684,(R (R Z7449 u80 80) u108 108),Z2684,Z2684⟩,Z3833⟩,⟨⟨(R Z914 u84 84),(R Z5601 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1924,(R Z6452 u85 85),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7763 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4915 u84 84)⟩,⟨⟨Z1193,(R Z5716 u127 127),Z1193,Z1193⟩,⟨(R (R Z2240 u99 99) u108 108),Z6899,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5086 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5095 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5745 u124 124),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2248,Z6911,Z2248,Z2248⟩,Z3318⟩,⟨⟨(R u71 Z318 71),(R (R Z5245 u96 96) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,(R Z5858 u124 124),Z1392,Z1392⟩,⟨(R u121 Z2538 121),(R (R Z7190 u80 80) u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩,⟨⟨Z635,(R Z5438 u96 96),Z635,Z635⟩,⟨Z1739,(R Z6174 u80 80),Z1739,Z1739⟩,⟨Z2693,(R Z7459 u80 80),Z2693,Z2693⟩,Z3858⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R Z5607 u96 96) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6512,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7775,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5123 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1270 121),Z5776,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z6949,Z2334,Z2334⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R Z5325 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,Z5962,Z1464,Z1464⟩,⟨Z2590,(R Z7244 u108 108),Z2590,Z2590⟩,Z3689⟩,⟨⟨Z686,(R Z5497 u124 124),Z686,Z686⟩,⟨Z1762,Z6232,Z1762,Z1762⟩,⟨Z2766,Z7531,Z2766,Z2766⟩,(R Z4152 u84 84)⟩,⟨⟨Z978,(R (R Z5630 u96 96) u124 124),Z978,Z978⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),(R Z6694 u108 108),(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,(R u121 Z2964 121),(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1325,(R Z5800 u124 124),Z1325,Z1325⟩,⟨Z2401,Z7003,Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u76 Z470 76),(R Z5361 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1554,Z6018,Z1554,Z1554⟩,⟨Z2644,Z7271,Z2644,Z2644⟩,Z3733⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5540 u124 124),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u35 Z1828 35),Z6292,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2827,Z7610,Z2827,Z2827⟩,(R Z4432 u96 96)⟩,⟨⟨Z1076,(R (R Z5650 u96 96) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6808,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3069 u124 124) u127 127),(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5182 u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1365,(R Z5835 u124 124),Z1365,Z1365⟩,⟨Z2461,(R Z7072 u80 80),Z2461,Z2461⟩,Z3551⟩,⟨⟨(R Z545 u79 79),(R Z5410 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6070,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2673,(R Z7366 u108 108),Z2673,Z2673⟩,Z3795⟩,⟨⟨Z882,(R (R Z5586 u124 124) u127 127),Z882,Z882⟩,⟨(R (R Z1897 u5 5) u39 39),Z6370,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u40 Z2884 40),Z7730,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R Z4672 u127 127)⟩,⟨⟨(R Z1125 u85 85),(R Z5692 u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2189,(R Z6886 u80 80),Z2189,Z2189⟩,(R u126 Z3208 126),(R (R Z5075 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5101 u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1224,(R (R Z5752 u124 124) u127 127),Z1224,Z1224⟩,⟨Z2256,Z6923,Z2256,Z2256⟩,Z3327⟩,⟨⟨(R u71 Z326 71),(R Z5276 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1396,(R (R Z5862 u124 124) u127 127),Z1396,Z1396⟩,⟨(R u121 Z2547 121),(R Z7194 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R Z649 u79 79),Z5447,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1746,(R Z6188 u85 85),Z1746,Z1746⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7477 u80 80),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3863⟩,⟨⟨Z958,(R Z5611 u96 96),Z958,Z958⟩,⟨Z1959,Z6538,Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7793 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5128 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R Z5781 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z6961,Z2346,Z2346⟩,Z3415⟩,⟨⟨(R u65 Z424 65),(R Z5342 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5972 u80 80),Z1485,Z1485⟩,⟨Z2607,Z7248,Z2607,Z2607⟩,Z3694⟩,⟨⟨(R Z702 u80 80),(R Z5504 u124 124),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),Z6244,(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨(R Z2771 u85 85),Z7578,(R Z2771 u85 85),(R Z2771 u85 85)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z983,(R Z5635 u96 96),Z983,Z983⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,(R u57 Z3019 57),(R (R Z4990 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5156 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1337,Z5811,Z1337,Z1337⟩,⟨(R u15 Z2408 15),Z7025,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3517⟩,⟨⟨(R u76 Z480 76),Z5375,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1566,Z6030,Z1566,Z1566⟩,⟨Z2657,(R Z7289 u108 108),Z2657,Z2657⟩,Z3739⟩,⟨⟨(R u1 Z817 1),(R Z5558 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1835 40),(R Z6310 u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2850 u23 23) u39 39),(R Z7646 u85 85),(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z1088,Z5663,Z1088,Z1088⟩,⟨Z2151,Z6831,Z2151,Z2151⟩,Z3091,Z5037⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5188 u84 84) u124 124),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1375,Z5839,Z1375,Z1375⟩,⟨(R u40 Z2472 40),Z7097,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3569⟩,⟨⟨(R u76 Z586 76),(R Z5416 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),Z6098,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,(R Z7413 u80 80),Z2677,Z2677⟩,Z3806⟩,⟨⟨Z899,(R Z5591 u96 96),Z899,Z899⟩,⟨Z1911,Z6394,Z1911,Z1911⟩,⟨Z2911,(R Z7737 u108 108),Z2911,Z2911⟩,(R Z4716 u124 124)⟩,⟨⟨(R u71 Z1161 71),(R Z5700 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u35 Z2207 35),Z6890,(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3231,(R Z5079 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5115 u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5759 u124 124),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2295,(R Z6936 u80 80),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5304,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1403,(R (R Z5868 u124 124) u127 127),Z1403,Z1403⟩,⟨Z2560,(R Z7200 u80 80),Z2560,Z2560⟩,Z3663⟩,⟨⟨Z653,Z5466,Z653,Z653⟩,⟨Z1753,Z6202,Z1753,Z1753⟩,⟨Z2719,Z7491,Z2719,Z2719⟩,Z3875⟩,⟨⟨(R Z967 u84 84),(R (R Z5615 u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1972 u104 104),Z6562,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7813 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5135 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1288,(R Z5785 u127 127),Z1288,Z1288⟩,⟨(R u126 Z2382 126),(R Z6967 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3430⟩,⟨⟨(R u65 Z431 65),(R Z5346 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1499 u85 85),(R Z5984 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2612,Z7259,Z2612,Z2612⟩,Z3710⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5511 u96 96),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,⟨(R u126 Z2809 126),Z7589,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4308 u124 124)⟩,⟨⟨Z989,(R Z5640 u96 96),Z989,Z989⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3029 57),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5167 u84 84),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1341,(R Z5821 u124 124),Z1341,Z1341⟩,⟨Z2432,Z7042,Z2432,Z2432⟩,Z3525⟩,⟨⟨Z486,Z5385,Z486,Z486⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6038,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R Z2664 u99 99),(R Z7297 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R Z5565 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z6334 u80 80) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2857,(R Z7693 u108 108),Z2857,Z2857⟩,Z4500⟩,⟨⟨Z1113,(R Z5671 u127 127),Z1113,Z1113⟩,⟨(R (R Z2162 u46 46) u58 58),Z6842,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5049 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5207 u127 127),Z287,Z287⟩,⟨Z1381,Z5844,Z1381,Z1381⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7146,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3575⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5424,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨Z2681,(R Z7442 u80 80),Z2681,Z2681⟩,Z3824⟩,⟨⟨(R Z911 u84 84),(R (R Z5597 u96 96) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1921,Z6416,Z1921,Z1921⟩,⟨(R (R Z2928 u104 104) u128 128),Z7746,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R u71 Z1174 71),(R Z5706 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6895,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5083 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5119 u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),Z5771,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,(R Z6944 u80 80),Z2323,Z2323⟩,Z3359⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5310 u124 124),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1412,(R (R Z5872 u124 124) u127 127),Z1412,Z1412⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7236 u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5480 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z6222,Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7518 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4072 u96 96)⟩,⟨⟨Z974,(R Z5619 u96 96),Z974,Z974⟩,⟨(R Z1976 u104 104),Z6592,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2960 121),(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5146 u84 84) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5794 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2390 126),Z6993,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3489⟩,⟨⟨(R Z461 u12 12),(R (R Z5350 u96 96) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1544 126),Z5998,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u35 Z2632 35),Z7264,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3725⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5519 u96 96) u124 124),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u40 (R u35 Z1823 35) 40),Z6272,(R u40 (R u35 Z1823 35) 40),(R u40 (R u35 Z1823 35) 40)⟩,⟨(R u126 Z2816 126),Z7595,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4372 u96 96)⟩,⟨⟨Z1032,(R (R Z5645 u96 96) u124 124),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z6785 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57),Z5015⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5176 u84 84) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1355,(R Z5830 u124 124),Z1355,Z1355⟩,⟨(R (R Z2452 u79 79) u127 127),Z7058,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3545⟩,⟨⟨(R u76 Z522 76),(R Z5401 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1614,Z6050,Z1614,Z1614⟩,⟨Z2668,Z7322,Z2668,Z2668⟩,Z3784⟩,⟨⟨Z864,(R Z5580 u127 127),Z864,Z864⟩,⟨Z1871,(R Z6344 u80 80),Z1871,Z1871⟩,⟨(R Z2875 u127 127),(R Z7701 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4582 u124 124)⟩,⟨⟨Z1119,(R Z5685 u124 124),Z1119,Z1119⟩,⟨(R Z2185 u108 108),(R Z6852 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3204 126),(R (R Z5056 u124 124) u127 127)⟩⟩,⟨⟨⟨Z295,(R Z5236 u96 96),Z295,Z295⟩,⟨Z1388,(R (R Z5852 u124 124) u127 127),Z1388,Z1388⟩,⟨(R u57 Z2509 57),Z7179,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨Z609,(R Z5433 u96 96),Z609,Z609⟩,⟨Z1730,(R Z6154 u108 108),Z1730,Z1730⟩,⟨Z2685,(R Z7451 u80 80),Z2685,Z2685⟩,Z3835⟩,⟨⟨Z915,(R Z5603 u96 96),Z915,Z915⟩,⟨(R u40 Z1925 40),(R Z6454 u85 85),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2940 57),(R Z7764 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4916 u84 84)⟩,⟨⟨Z1195,(R Z5730 u124 124),Z1195,Z1195⟩,⟨Z2243,Z6900,Z2243,Z2243⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5087 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5096 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5748 u124 124),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2250,Z6915,Z2250,Z2250⟩,Z3319⟩,⟨⟨(R u71 Z321 71),(R (R Z5246 u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R Z5859 u127 127),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z7191 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩,⟨⟨Z644,(R (R Z5441 u96 96) u124 124),Z644,Z644⟩,⟨Z1740,(R Z6176 u80 80),Z1740,Z1740⟩,⟨Z2695,(R (R Z7464 u80 80) u108 108),Z2695,Z2695⟩,Z3859⟩,⟨⟨(R Z941 u3 3),(R Z5608 u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1955,Z6524,Z1955,Z1955⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7785,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5124 u84 84) u96 96),Z35,Z35⟩,⟨(R u121 Z1271 121),(R Z5777 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6950,Z2336,Z2336⟩,Z3380⟩,⟨⟨(R u65 Z418 65),(R Z5326 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5964,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2596,Z7245,Z2596,Z2596⟩,Z3690⟩,⟨⟨(R Z699 u80 80),(R Z5498 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1763,(R Z6234 u80 80),Z1763,Z1763⟩,⟨(R Z2767 u85 85),Z7543,(R Z2767 u85 85),(R Z2767 u85 85)⟩,(R Z4168 u84 84)⟩,⟨⟨Z979,(R (R Z5631 u96 96) u127 127),Z979,Z979⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z6696 u108 108),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4986 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5152 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z5802,Z1328,Z1328⟩,⟨Z2402,Z7007,Z2402,Z2402⟩,Z3505⟩,⟨⟨Z476,(R Z5371 u124 124),Z476,Z476⟩,⟨(R u15 Z1556 15),Z6024,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2646,Z7281,Z2646,Z2646⟩,Z3735⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5549 u124 124),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u40 Z1829 40),(R Z6294 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2830,(R Z7619 u108 108),Z2830,Z2830⟩,(R Z4440 u96 96)⟩,⟨⟨Z1077,(R (R Z5651 u96 96) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6814 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3088 64),(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5184 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,(R Z5836 u127 127),Z1369,Z1369⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z7073 u80 80),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3563⟩,⟨⟨(R u76 Z574 76),(R Z5413 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),Z6078,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z7367,Z2674,Z2674⟩,Z3801⟩,⟨⟨Z887,(R Z5587 u96 96),Z887,Z887⟩,⟨Z1898,Z6378,Z1898,Z1898⟩,⟨(R u40 Z2888 40),Z7732,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4688 u124 124)⟩,⟨⟨(R Z1126 u85 85),Z5693,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u35 Z2194 35),Z6887,(R u35 Z2194 35),(R u35 Z2194 35)⟩,(R u126 Z3209 126),(R Z5076 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5102 u84 84) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5754,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2259,(R Z6928 u108 108),Z2259,Z2259⟩,Z3337⟩,⟨⟨(R u71 Z328 71),(R Z5290 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1398,Z5863,Z1398,Z1398⟩,⟨(R u121 Z2548 121),(R Z7196 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩,⟨⟨Z650,(R Z5452 u124 124),Z650,Z650⟩,⟨Z1749,Z6194,Z1749,Z1749⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z7484 u80 80) u108 108),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3864⟩,⟨⟨Z961,(R Z5612 u96 96),Z961,Z961⟩,⟨Z1960,Z6546,Z1960,Z1960⟩,⟨(R u121 Z2953 121),Z7796,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4952⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5131 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1279 121),(R Z5782 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,Z6962,Z2347,Z2347⟩,Z3420⟩,⟨⟨(R u65 Z427 65),(R Z5343 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u85 85),Z5974,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2608,(R Z7253 u108 108),Z2608,Z2608⟩,Z3696⟩,⟨⟨Z703,(R Z5506 u124 124),Z703,Z703⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R Z6248 u85 85),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨(R u126 Z2800 126),Z7582,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4248 u124 124)⟩,⟨⟨Z986,(R (R Z5636 u96 96) u124 124),Z986,Z986⟩,⟨(R u57 Z2086 57),(R Z6716 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57),Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5158 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1338,(R Z5814 u124 124),Z1338,Z1338⟩,⟨Z2413,(R Z7032 u108 108),Z2413,Z2413⟩,Z3519⟩,⟨⟨(R u76 Z481 76),(R Z5380 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6032,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2660 u99 99),Z7290,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3756⟩,⟨⟨(R u1 Z823 1),Z5562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1836 40),(R Z6316 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2852,(R (R Z7648 u85 85) u108 108),Z2852,Z2852⟩,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5665,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6835 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3095 u58 58),(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5190 u84 84) u124 124),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1376,Z5840,Z1376,Z1376⟩,⟨(R u64 (R u40 Z2474 40) 64),Z7119,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3570⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5417 u124 124) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1704 65),Z6102,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,(R Z7436 u80 80),Z2678,Z2678⟩,Z3818⟩,⟨⟨Z908,(R Z5592 u96 96),Z908,Z908⟩,⟨Z1914,Z6408,Z1914,Z1914⟩,⟨Z2917,Z7740,Z2917,Z2917⟩,(R Z4722 u124 124)⟩,⟨⟨(R u71 Z1163 71),(R Z5701 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,Z6891,Z2228,Z2228⟩,(R Z3237 u61 61),(R Z5080 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5116 u84 84) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5760 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6937 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u71 Z361 71),(R Z5305 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1405,(R Z5869 u124 124),Z1405,Z1405⟩,⟨Z2563,(R Z7201 u80 80),Z2563,Z2563⟩,Z3665⟩,⟨⟨Z654,(R Z5471 u124 124),Z654,Z654⟩,⟨Z1754,Z6212,Z1754,Z1754⟩,⟨Z2735,(R Z7497 u108 108),Z2735,Z2735⟩,Z3880⟩,⟨⟨(R Z968 u84 84),(R (R Z5616 u96 96) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1973 u104 104),Z6566,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7849 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5136 u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5786 u124 124),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6976 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨Z436,(R Z5347 u96 96),Z436,Z436⟩,⟨(R u126 Z1533 126),Z5988,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2613,(R Z7261 u108 108),Z2613,Z2613⟩,Z3712⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5514 u96 96),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u40 (R u35 Z1819 35) 40),Z6260,(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨(R u126 Z2812 126),Z7591,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4320 u96 96)⟩,⟨⟨Z990,(R (R Z5641 u96 96) u124 124),Z990,Z990⟩,⟨(R u121 Z2112 121),(R Z6733 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3030 57),(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5170 u84 84) u124 124),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1346,(R Z5826 u124 124),Z1346,Z1346⟩,⟨(R Z2449 u79 79),Z7044,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3530⟩,⟨⟨Z491,(R Z5388 u124 124),Z491,Z491⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6042 u80 80),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2665 u99 99),(R Z7298 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3780⟩,⟨⟨(R u65 Z851 65),Z5577,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6338 u80 80),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2858,Z7695,Z2858,Z2858⟩,(R Z4548 u124 124)⟩,⟨⟨Z1114,Z5673,Z1114,Z1114⟩,⟨Z2171,(R Z6844 u108 108),Z2171,Z2171⟩,(R u126 Z3197 126),(R Z5052 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5220 u124 124),Z289,Z289⟩,⟨Z1384,(R Z5846 u127 127),Z1384,Z1384⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),Z7161,(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u108 108) u128 128)⟩,Z3591⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z5426,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1724,Z6130,Z1724,Z1724⟩,⟨Z2682,(R Z7443 u80 80),Z2682,Z2682⟩,Z3825⟩,⟨⟨(R Z912 u84 84),(R Z5598 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1922,Z6428,Z1922,Z1922⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7755 u108 108),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4909 u84 84)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5707 u124 124) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),(R Z6897 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 (R u62 Z3268 62) 64),(R Z5084 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5120 u84 84) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R Z5772 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,(R Z6945 u80 80),Z2325,Z2325⟩,Z3373⟩,⟨⟨Z387,(R Z5311 u127 127),Z387,Z387⟩,⟨(R u76 Z1423 76),Z5954,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2584 u58 58),(R Z7237 u85 85),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3675⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5486 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1759,Z6224,Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),Z7522,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4128 u84 84)⟩,⟨⟨Z975,(R Z5622 u96 96),Z975,Z975⟩,⟨(R u71 Z2018 71),(R Z6658 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5147 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R Z5795 u127 127),Z1316,Z1316⟩,⟨(R u126 Z2391 126),Z6995,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3495⟩,⟨⟨(R Z462 u12 12),(R (R Z5351 u96 96) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1545 126),Z6006,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2635,Z7266,Z2635,Z2635⟩,Z3727⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R Z5520 u96 96) u127 127),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u40 (R u35 Z1824 35) 40),(R Z6278 u108 108),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R u126 Z2818 126),Z7596,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4416 u124 124)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5646 u96 96) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2121 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3058 121),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5178 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1359,(R Z5831 u127 127),Z1359,Z1359⟩,⟨(R (R Z2453 u79 79) u127 127),Z7059,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3546⟩,⟨⟨(R u76 Z523 76),(R Z5402 u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1623,(R Z6054 u85 85),Z1623,Z1623⟩,⟨Z2669,Z7353,Z2669,Z2669⟩,Z3786⟩,⟨⟨Z875,(R Z5582 u124 124),Z875,Z875⟩,⟨Z1879,(R Z6348 u80 80),Z1879,Z1879⟩,⟨(R Z2876 u127 127),Z7702,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4584 u124 124)⟩,⟨⟨Z1121,(R Z5686 u127 127),Z1121,Z1121⟩,⟨(R Z2186 u108 108),(R Z6859 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3205 126),(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨Z296,(R Z5237 u96 96),Z296,Z296⟩,⟨Z1389,Z5854,Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z7185,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R u15 Z612 15),(R Z5434 u96 96),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1734,Z6162,Z1734,Z1734⟩,⟨Z2686,(R Z7455 u80 80),Z2686,Z2686⟩,Z3837⟩,⟨⟨(R Z916 u84 84),(R Z5604 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 Z1928 40),(R Z6460 u85 85),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2941 57),Z7768,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4918 u84 84)⟩,⟨⟨Z1197,(R Z5736 u124 124),Z1197,Z1197⟩,⟨Z2244,(R Z6902 u80 80),Z2244,Z2244⟩,(R u64 (R u62 Z3278 62) 64),(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5097 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1207 u8 8) u23 23),(R Z5749 u127 127),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨Z2253,Z6916,Z2253,Z2253⟩,Z3321⟩,⟨⟨(R u71 Z322 71),(R Z5256 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1394,(R Z5860 u124 124),Z1394,Z1394⟩,⟨(R u121 Z2542 121),(R Z7192 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R Z646 u79 79),(R (R Z5442 u96 96) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1741,Z6178,Z1741,Z1741⟩,⟨Z2698,(R Z7465 u80 80),Z2698,Z2698⟩,Z3861⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5609 u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z7791 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1274 121),Z5779,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2342,Z6951,Z2342,Z2342⟩,Z3412⟩,⟨⟨(R u65 Z421 65),(R Z5340 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5968,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2602,Z7246,Z2602,Z2602⟩,Z3691⟩,⟨⟨(R Z700 u80 80),(R Z5501 u124 124),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1764,(R Z6236 u80 80),Z1764,Z1764⟩,⟨(R Z2769 u85 85),(R Z7568 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R Z4170 u84 84)⟩,⟨⟨Z980,(R Z5632 u96 96),Z980,Z980⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z6702,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5154 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1331,(R Z5809 u124 124),Z1331,Z1331⟩,⟨Z2404,(R Z7012 u108 108),Z2404,Z2404⟩,Z3509⟩,⟨⟨(R u76 Z478 76),(R Z5372 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1557,Z6026,Z1557,Z1557⟩,⟨Z2648,(R Z7287 u108 108),Z2648,Z2648⟩,Z3737⟩,⟨⟨Z811,(R Z5550 u127 127),Z811,Z811⟩,⟨(R u40 Z1831 40),(R Z6298 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2836,(R Z7634 u85 85),Z2836,Z2836⟩,(R Z4444 u96 96)⟩,⟨⟨Z1079,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1079,Z1079⟩,⟨Z2131,(R Z6828 u85 85),Z2131,Z2131⟩,(R u64 Z3089 64),(R Z5034 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5185 u84 84) u124 124),Z247,Z247⟩,⟨Z1372,(R (R Z5837 u124 124) u127 127),Z1372,Z1372⟩,⟨(R u40 Z2463 40),(R (R Z7078 u80 80) u108 108),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3564⟩,⟨⟨(R u76 Z575 76),(R Z5414 u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1694 65),Z6090,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2675,Z7386,Z2675,Z2675⟩,Z3803⟩,⟨⟨Z895,(R Z5588 u96 96),Z895,Z895⟩,⟨Z1902,(R Z6386 u108 108),Z1902,Z1902⟩,⟨(R u64 (R u40 Z2895 40) 64),Z7733,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩,(R Z4702 u124 124)⟩,⟨⟨(R Z1127 u85 85),Z5695,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2196,Z6888,Z2196,Z2196⟩,(R (R u126 Z3210 126) u128 128),(R Z5077 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5113 u84 84) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5755,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2264 u12 12),Z6930,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3341⟩,⟨⟨(R u71 Z329 71),(R Z5296 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1399,(R Z5864 u124 124),Z1399,Z1399⟩,⟨(R u121 Z2550 121),(R (R Z7198 u80 80) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩,⟨⟨(R Z651 u79 79),(R Z5453 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1750,Z6198,Z1750,Z1750⟩,⟨(R (R Z2717 u84 84) u124 124),(R (R Z7485 u80 80) u108 108),(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,Z3866⟩,⟨⟨(R Z964 u84 84),(R Z5613 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R Z6554 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R Z7804 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5132 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1280 121),Z5783,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z6963,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3422⟩,⟨⟨(R u65 Z428 65),(R Z5344 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1497 u85 85),Z5978,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2610,Z7255,Z2610,Z2610⟩,Z3707⟩,⟨⟨(R Z704 u80 80),(R (R Z5508 u124 124) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),Z6252,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨(R u126 Z2803 126),(R Z7584 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4256⟩,⟨⟨Z987,(R (R Z5637 u96 96) u127 127),Z987,Z987⟩,⟨(R u57 Z2089 57),Z6717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57),(R Z5000 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5160 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1339,(R Z5815 u127 127),Z1339,Z1339⟩,⟨Z2428,(R Z7033 u108 108),Z2428,Z2428⟩,Z3521⟩,⟨⟨(R u76 Z482 76),(R Z5381 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6034,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2662 u99 99),Z7291,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),Z5563,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1837 40),(R Z6318 u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2854,(R Z7650 u85 85),Z2854,Z2854⟩,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5666,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6839,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5191 u84 84) u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1378,(R Z5841 u124 124),Z1378,Z1378⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7133 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3572⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z5419,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R Z1706 u99 99),(R Z6110 u80 80),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2679,(R (R Z7440 u80 80) u108 108),Z2679,Z2679⟩,Z3821⟩,⟨⟨Z909,(R Z5595 u96 96),Z909,Z909⟩,⟨Z1919,Z6410,Z1919,Z1919⟩,⟨(R (R Z2925 u104 104) u128 128),Z7742,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z5703 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,(R u64 (R u62 Z3265 62) 64),(R Z5081 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5117 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,(R Z5766 u124 124),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6942 u80 80) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u71 Z363 71),Z5307,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1407,(R Z5870 u127 127),Z1407,Z1407⟩,⟨Z2576,Z7217,Z2576,Z2576⟩,Z3670⟩,⟨⟨Z657,(R Z5472 u127 127),Z657,Z657⟩,⟨Z1755,(R Z6218 u108 108),Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7511 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩,⟨⟨Z971,(R Z5617 u96 96),Z971,Z971⟩,⟨(R Z1974 u104 104),Z6580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2958 121),(R Z7851 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5137 u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5787 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6984,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458⟩,⟨⟨Z440,(R Z5348 u96 96),Z440,Z440⟩,⟨(R u126 Z1535 126),Z5990,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u35 Z2619 35),Z7262,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3713⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5516 u96 96),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u35 Z1820 35),Z6262,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u126 Z2813 126),(R Z7593 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4364 u124 124)⟩,⟨⟨Z992,(R (R Z5642 u96 96) u127 127),Z992,Z992⟩,⟨(R u121 Z2115 121),(R Z6764 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3032 57),Z5012⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5172 u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1347,Z5828,Z1347,Z1347⟩,⟨(R (R Z2450 u79 79) u127 127),Z7051,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3531⟩,⟨⟨Z493,(R Z5389 u127 127),Z493,Z493⟩,⟨Z1611,(R Z6044 u80 80),Z1611,Z1611⟩,⟨Z2666,(R (R Z7303 u80 80) u108 108),Z2666,Z2666⟩,Z3782⟩,⟨⟨(R u65 Z853 65),Z5578,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6340 u80 80),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2872 u127 127),Z7696,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4566⟩,⟨⟨Z1115,(R Z5678 u124 124),Z1115,Z1115⟩,⟨Z2180,Z6846,Z2180,Z2180⟩,(R u126 Z3198 126),(R Z5054 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5221 u127 127),Z293,Z293⟩,⟨Z1385,(R Z5850 u124 124),Z1385,Z1385⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R Z7173 u80 80),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u128 128)⟩,Z3593⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z5429 u124 124),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1726,Z6136,Z1726,Z1726⟩,⟨Z2683,(R Z7444 u80 80),Z2683,Z2683⟩,Z3830⟩,⟨⟨(R Z913 u84 84),(R Z5599 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,(R Z6434 u108 108),Z1923,Z1923⟩,⟨(R (R Z2930 u104 104) u128 128),Z7757,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R Z4914 u84 84)⟩,⟨⟨Z1182,(R Z5715 u124 124),Z1182,Z1182⟩,⟨(R (R Z2239 u99 99) u108 108),Z6898,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5085 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5121 u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1265 121),(R Z5773 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,Z6946,Z2330,Z2330⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R (R Z5312 u124 124) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z5956,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7238,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z683,(R Z5487 u127 127),Z683,Z683⟩,⟨Z1760,Z6226,Z1760,Z1760⟩,⟨Z2748,(R Z7527 u108 108),Z2748,Z2748⟩,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨Z976,(R (R Z5623 u96 96) u124 124),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6672,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2962 121),(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5148 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z5796,Z1317,Z1317⟩,⟨(R u126 Z2393 126),(R Z6997 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3498⟩,⟨⟨(R u76 Z467 76),Z5353,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1546 126),(R Z6014 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2640,(R Z7268 u108 108),Z2640,Z2640⟩,Z3729⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5530 u124 124),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u40 (R u35 Z1825 35) 40),(R Z6280 u108 108),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨Z2825,(R Z7601 u108 108),Z2825,Z2825⟩,(R Z4420 u127 127)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5648 u96 96) u124 124),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2123 121),Z6796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3059 121),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5180 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1363,Z5832,Z1363,Z1363⟩,⟨Z2454,(R Z7064 u108 108),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u76 Z529 76),Z5405,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1659,Z6062,Z1659,Z1659⟩,⟨Z2670,(R Z7358 u108 108),Z2670,Z2670⟩,Z3787⟩,⟨⟨Z877,(R Z5583 u127 127),Z877,Z877⟩,⟨(R (R Z1893 u5 5) u39 39),Z6350,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R Z2877 u127 127),Z7704,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4644 u124 124)⟩,⟨⟨(R Z1123 u85 85),Z5687,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2187,Z6884,Z2187,Z2187⟩,(R u126 Z3206 126),(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨Z297,(R Z5242 u96 96),Z297,Z297⟩,⟨Z1390,(R Z5855 u124 124),Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z7186,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R u15 Z615 15),(R Z5436 u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1735,Z6164,Z1735,Z1735⟩,⟨Z2687,(R (R Z7457 u80 80) u108 108),Z2687,Z2687⟩,Z3840⟩,⟨⟨Z926,(R Z5605 u96 96),Z926,Z926⟩,⟨Z1931,(R (R Z6478 u85 85) u108 108),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z7772 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z1200,(R Z5737 u127 127),Z1200,Z1200⟩,⟨Z2245,Z6906,Z2245,Z2245⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z5089 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23300 ok23300)
