import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s19644 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139646433034298) (lf 155653) (lf 155653)) (node (lf 846773498580074636) (lf 828753600296828940) (lf 846773498580074636) (lf 846773498580074636)) (lf 6510321749) (lf 3391829)) (node (node (lf 1269899) (lf 1026932873280389196) (lf 1269899) (lf 1269899)) (node (lf 34638576050203) (lf 936849887629803542) (lf 34638576050203) (lf 34638576050203)) (lf 15973761226) (lf 9328607272)) (node (node (lf 1252030385236402182) (lf 134701181567012) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 125907840311491) (lf 936849888569327652) (lf 125907840311491) (lf 125907840311491)) (lf 17114783975) (lf 94564442800168)) (node (node (lf 15235113123) (lf 828744803935240200) (lf 15235113123) (lf 15235113123)) (lf 7449731143) (lf 3293455) (lf 94564443029548))) (node (node (node (lf 1597575) (lf 126451891093562) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 891800697082265620) (lf 11745452199) (lf 11745452199)) (lf 14967070879) (lf 3514795)) (node (node (lf 1187975) (lf 1144040757645852756) (lf 1187975) (lf 1187975)) (node (lf 140200686117039) (lf 828752501724708890) (lf 140200686117039) (lf 140200686117039)) (lf 1958063) (lf 981884783653765174)) (node (node (lf 1515669) (lf 1103492970386636836) (lf 1515669) (lf 1515669)) (node (lf 40136939708425) (lf 891813893100847152) (lf 40136939708425) (lf 40136939708425)) (lf 2105589) (lf 6442926120)) (node (node (lf 125355869642884) (lf 909815094786473992) (lf 125355869642884) (lf 125355869642884)) (lf 53331750363153) (lf 3457321) (lf 1026915281094344748))) (node (node (node (lf 4630683653) (lf 105561170116672) (lf 4630683653) (lf 4630683653)) (node (lf 12953460909) (lf 7305676346494193844244) (lf 12953460909) (lf 12953460909)) (lf 15504007363) (lf 3424627)) (node (node (lf 3288473613) (lf 1103489669972656136) (lf 3288473613) (lf 3288473613)) (node (lf 106115691421857) (lf 101166211137574) (lf 106115691421857) (lf 106115691421857)) (lf 1712305) (lf 105562176651328)) (node (node (lf 156136825372684) (lf 134704134553680) (lf 156136825372684) (lf 156136825372684)) (node (lf 44535388921925) (lf 936859785516154954) (lf 44535388921925) (lf 44535388921925)) (lf 1153061708850118878) (lf 6443139112)) (node (node (lf 26940786663433) (lf 891813890416492552) (lf 26940786663433) (lf 26940786663433)) (lf 12544200348022960848916) (lf 3522871) (lf 1026920777310076982))) (node (node (node (lf 1122439) (lf 126450683084872) (lf 1122439) (lf 1122439)) (node (lf 1499191) (lf 6051225692985136201750) (lf 1499191) (lf 1499191)) (lf 65427854647335) (lf 3506557)) (node (node (lf 1543675923) (lf 1103472078591655956) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 909834887606386756) (lf 5033730115) (lf 5033730115)) (lf 2007219) (lf 1144034161448697946)) (node (node (lf 14966841503) (lf 5682227753418909384712) (lf 14966841503) (lf 14966841503)) (lf 121510062301325) (lf 3383707) (lf 819749695819005996)) (node (node (lf 59926672416805) (lf 6125012663782550487052) (lf 59926672416805) (lf 59926672416805)) (lf 104576584825608357357961242) (lf 3260743) (lf 1026920777310273590)))) (node (node (node (node (lf 548875) (lf 112158239719482) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 855785093665898508) (lf 4228259887) (lf 4228259887)) (lf 761941) (lf 3359067)) (node (node (lf 5167751181) (lf 1144026463994839116) (lf 5167751181) (lf 5167751181)) (node (lf 12953559213) (lf 7674737329858134196246) (lf 12953559213) (lf 12953559213)) (lf 7315693645) (lf 125353654517800)) (node (node (lf 1237139) (lf 134702926397502) (lf 1237139) (lf 1237139)) (node (lf 1026932878448541828) (lf 855785095410728998) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577781943) (lf 100059450884136)) (node (node (lf 55528357437477) (lf 720660611901636616) (lf 55528357437477) (lf 55528357437477)) (lf 14966989007) (lf 3227927) (lf 9371864818334892130348))) (node (node (node (lf 1335443) (lf 1144019866924679232) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 6125057704176870785044) (lf 16040452263) (lf 16040452263)) (lf 1144036915530023070) (lf 3457381)) (node (node (lf 1302667) (lf 1035947769116541018) (lf 1302667) (lf 1302667)) (node (lf 864796144030826654) (lf 6494019610548032061466) (lf 864796144030826654) (lf 864796144030826654)) (lf 17114718439) (lf 100064887242806)) (node (node (lf 1515657) (lf 1103489671985922086) (lf 1515657) (lf 1515657)) (node (lf 1477224663142154248) (lf 7674737344151785357360) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2007229) (lf 918839882200645672)) (node (node (lf 56628540153895) (lf 828752500516749320) (lf 56628540153895) (lf 56628540153895)) (lf 14027448525) (lf 3211569) (lf 100060390441014))) (node (node (node (lf 13221568645) (lf 112158239719496) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 855785094202769428) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3424633)) (node (node (lf 5436219409) (lf 134700912967692) (lf 5436219409) (lf 5436219409)) (node (lf 106115557171377) (lf 101166479573034) (lf 106115557171377) (lf 106115557171377)) (lf 974931) (lf 105562445381696)) (node (node (lf 2080595991) (lf 1103490773510832196) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 7674755370644922777670) (lf 44535388872717) (lf 44535388872717)) (lf 2105599) (lf 1026940568519524392)) (node (node (lf 1333091880732491784) (lf 1071957875511640072) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1728663) (lf 3506491) (lf 918834385179476022))) (node (node (node (lf 1122313) (lf 126451891093576) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 792721505414152214) (lf 105015777091763) (lf 105015777091763)) (lf 16040911047) (lf 3408255)) (node (node (lf 14161191059) (lf 1103473178237517846) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 936857584882286662) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 9329115232)) (node (node (lf 1335331) (lf 5534689829625983565832) (lf 1335331) (lf 1335331)) (lf 990906280989769868) (lf 3260681) (lf 819749698234925100)) (node (node (lf 103915728511147) (lf 738678309214519308) (lf 103915728511147) (lf 103915728511147)) (lf 121510733439179) (lf 3162443) (lf 9371972910223507357750)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682986554) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 7231799298206673846292) (lf 7449468971) (lf 7449468971)) (lf 1826911) (lf 3162463)) (node (node (lf 918813498284261508) (lf 1144034160575987796) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823350956091) (lf 101165808435226) (lf 69823350956091) (lf 69823350956091)) (lf 1957999) (lf 819749699509993516)) (node (node (lf 10805764245) (lf 134704134357072) (lf 10805764245) (lf 10805764245)) (node (lf 1630279) (lf 936849888703545382) (lf 1630279) (lf 1630279)) (lf 25233924214) (lf 100061195714600)) (node (node (lf 88255274378863047984037892) (lf 738678308946083848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14966972615) (lf 3391773) (lf 1035922479140995116))) (node (node (node (lf 872488965) (lf 981890277923520576) (lf 872488965) (lf 872488965)) (node (lf 26941055115281) (lf 6494001592850987663380) (lf 26941055115281) (lf 26941055115281)) (lf 193520556802128) (lf 3178861)) (node (node (lf 1433735) (lf 139646433427552) (lf 1433735) (lf 1433735)) (node (lf 9371810785588483047582) (lf 936849887898239002) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203773452495) (lf 5637619723)) (node (node (lf 6107389979) (lf 134702523875376) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 999903583229689918) (lf 120410416455883) (lf 120410416455883)) (lf 69826438225983) (lf 1144019866924613672)) (node (node (lf 88859811084653856798556166) (lf 7674593206973476683784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107603027) (lf 3391797) (lf 1026920777309962294))) (node (node (node (lf 11074183301) (lf 126450682986568) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 936849887495585812) (lf 3959873587) (lf 3959873587)) (lf 13134568224772871192612) (lf 3539321)) (node (node (lf 14026940557) (lf 1103478675124649996) (lf 14026940557) (lf 14026940557)) (node (lf 141300197695649) (lf 936845490254381104) (lf 141300197695649) (lf 141300197695649)) (lf 1007667) (lf 9060679752)) (node (node (lf 6375596055) (lf 1103512763743715396) (lf 6375596055) (lf 6375596055)) (lf 114912724082885) (lf 3195139) (lf 8053850152)) (node (node (lf 11745468587) (lf 8191291192222633558024) (lf 11745468587) (lf 11745468587)) (lf 2023623) (lf 3408193) (lf 9371864823832450269238))) (node (node (node (lf 79791760605864921497911300) (lf 1026932871938080844) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322647) (lf 999887088273571862) (lf 135802505322647) (lf 135802505322647)) (lf 127008828350631) (lf 9060024331)) (node (node (lf 1220629) (lf 1103490770423824406) (lf 1220629) (lf 1220629)) (node (lf 15235342531) (lf 828753601907441700) (lf 15235342531) (lf 15235342531)) (lf 2007269) (lf 139647305891960)) (node (node (lf 11208532131) (lf 6493920521460625080328) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 3195149) (lf 1026915279751823404)) (node (node (lf 103915460059277) (lf 101165808320524) (lf 103915460059277) (lf 103915460059277)) (lf 999920078253867162) (lf 3342667) (lf 105557948629050)))) (node (node (node (node (lf 1335429) (lf 119854821228602) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 792721505279934484) (lf 11879702699) (lf 11879702699)) (lf 12913153249393756454942) (lf 3375457)) (node (node (lf 385055) (lf 139646433230932) (lf 385055) (lf 385055)) (node (lf 69823216705583) (lf 999887088542007322) (lf 69823216705583) (lf 69823216705583)) (lf 13503584176538181550126) (lf 94567329103916)) (node (node (lf 1515671) (lf 1103478676735262756) (lf 1515671) (lf 1515671)) (node (lf 12027736546106338197510) (lf 7674728331454972461094) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007675) (lf 105557411708968)) (node (node (lf 125355869642914) (lf 101165808287752) (lf 125355869642914) (lf 125355869642914)) (lf 1712209) (lf 3195173) (lf 981879284820557868))) (node (node (node (lf 1409392645) (lf 105561170018368) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681310224) (lf 7453232284685629177876) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1876195) (lf 3285391)) (node (node (lf 1695919) (lf 1103464381204840456) (lf 1695919) (lf 1695919)) (node (lf 21475369022) (lf 855774099891798052) (lf 21475369022) (lf 21475369022)) (lf 1958065) (lf 125353654517818)) (node (node (lf 119857170497674) (lf 1103496269726875696) (lf 119857170497674) (lf 119857170497674)) (node (lf 14698537163) (lf 1071964475802632260) (lf 14698537163) (lf 14698537163)) (lf 14093884496544365527102) (lf 981896874993221672)) (node (node (lf 1035927981531652230) (lf 7305703361494888349704) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14698569923) (lf 3522869) (lf 8043645207327418089526))) (node (node (node (lf 73735) (lf 1026940568519524424) (lf 73735) (lf 73735)) (node (lf 20669939748) (lf 7453367392674450538516) (lf 20669939748) (lf 20669939748)) (lf 1099004218327990436) (lf 3391869)) (node (node (lf 11879587985) (lf 1103490769752735756) (lf 11879587985) (lf 11879587985)) (node (lf 9445602264933595480224) (lf 114361558630480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13651140118577370775602) (lf 125353654517844)) (node (node (lf 14966595743) (lf 1103512764146368586) (lf 14966595743) (lf 14966595743)) (lf 112713566560397) (lf 3318163) (lf 126451891093544)) (node (node (lf 26941055131685) (lf 7231790286609372577804) (lf 26941055131685) (lf 26941055131685)) (lf 1108007568218308758) (lf 3547567) (lf 1035927976699134006))) (node (node (node (lf 221195) (lf 9371927886321861476428) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 828759098526138390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1884388) (lf 9060384779)) (node (node (lf 1237015) (lf 134700913082394) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 7010555471708161441828) (lf 46734412161093) (lf 46734412161093)) (lf 8121147447) (lf 94562832187432)) (node (node (lf 11476983971) (lf 7453151213295266594824) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3162383) (lf 8412580083304722071596)) (node (node (lf 846773498580123812) (lf 909815095054909452) (lf 846773498580123812) (lf 846773498580123812)) (lf 1810525) (lf 3244369) (lf 105561169854522))))) (node (node (node (node (node (lf 548869) (lf 112155823800378) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 7674611223571009454092) (lf 1433647) (lf 1433647)) (lf 6510321741) (lf 3424597)) (node (node (lf 1400971) (lf 9371972922318135263308) (lf 1400971) (lf 1400971)) (node (lf 11585104751532957909034) (lf 1071957876451164182) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15973761194) (lf 9060384808)) (node (node (lf 10256632915856606773254) (lf 134701315784742) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311429) (lf 1071957877390688292) (lf 125907840311429) (lf 125907840311429)) (lf 2089207) (lf 1026915279751708712)) (node (node (lf 1351717) (lf 7231799291609604079624) (lf 1351717) (lf 1351717)) (lf 7449862223) (lf 3326223) (lf 94566053642284))) (node (node (node (lf 1204363) (lf 139646433427514) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 909815095591780372) (lf 12819226795) (lf 12819226795)) (lf 140202699612367) (lf 3539297)) (node (node (lf 1302673) (lf 139646433427540) (lf 1302673) (lf 1302673)) (node (lf 140200686117023) (lf 7010501423015074758682) (lf 140200686117023) (lf 140200686117023)) (lf 17114718439) (lf 100064618610742)) (node (node (lf 12416458889) (lf 1103496268921569316) (lf 12416458889) (lf 12416458889)) (node (lf 44535120453641) (lf 936849889374634032) (lf 44535120453641) (lf 44535120453641)) (lf 2105565) (lf 125351036928040)) (node (node (lf 1368103) (lf 936836692550746120) (lf 1368103) (lf 1368103)) (lf 101553310987325458780586000) (lf 3195179) (lf 9371972904725949218860))) (node (node (node (lf 4630814725) (lf 1144019866924875840) (lf 4630814725) (lf 4630814725)) (node (lf 11879686289) (lf 828759098391920660) (lf 11879686289) (lf 11879686289)) (lf 15504007331) (lf 3252619)) (node (node (lf 5435957261) (lf 1103490769484300296) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389089) (lf 882796797167697958) (lf 106115691389089) (lf 106115691389089)) (lf 140753461969072) (lf 105562445086784)) (node (node (lf 1279072873453092876) (lf 134705074077790) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 44535388921869) (lf 999913478834339920) (lf 44535388921869) (lf 44535388921869)) (lf 1153061708850118846) (lf 125351037141032)) (node (node (lf 26940786647049) (lf 909828288926007304) (lf 26940786647049) (lf 26940786647049)) (lf 1531274456545656852) (lf 3359035) (lf 1035927976699035702))) (node (node (node (lf 1237127) (lf 8053850184) (lf 1237127) (lf 1237127)) (node (lf 34638307581975) (lf 6272586621870053474326) (lf 34638307581975) (lf 34638307581975)) (lf 13208400238163494748198) (lf 3539325)) (node (node (lf 1812127763) (lf 134702523645972) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 936856485370658884) (lf 5033746499) (lf 5033746499)) (lf 2023651) (lf 125353654517856)) (node (node (lf 12953329823) (lf 720652915320127496) (lf 12953329823) (lf 12953329823)) (lf 121509793800333) (lf 3178761) (lf 8043600165833586163756)) (node (node (lf 59926672416781) (lf 6272586616372495335436) (lf 59926672416781) (lf 59926672416781)) (lf 104576584825608357357895706) (lf 3293511) (lf 100063611977782)))) (node (node (node (node (lf 286739) (lf 119852807913530) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 891813890684928012) (lf 7449485359) (lf 7449485359)) (lf 761933) (lf 3391835)) (node (node (lf 81000834017446539126980612) (lf 119853210615892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886450348) (lf 738678310154043418) (lf 12886450348) (lf 12886450348)) (lf 7315693613) (lf 9060679720)) (node (node (lf 12282224791) (lf 134703329050692) (lf 12282224791) (lf 12282224791)) (node (lf 125357547602052) (lf 882806693175001126) (lf 125357547602052) (lf 125357547602052)) (lf 2023607) (lf 864791188308672552)) (node (node (lf 2751766533) (lf 6272586614173472079880) (lf 2751766533) (lf 2751766533)) (lf 13893198023) (lf 3277079) (lf 981879282807242796))) (node (node (node (lf 1597587) (lf 918839882737614912) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 6493992585651732906004) (lf 16040583343) (lf 16040583343)) (lf 1585320401457348688) (lf 3506533)) (node (node (lf 1433739) (lf 1144034160576233562) (lf 1433739) (lf 1433739)) (node (lf 1144019871287656622) (lf 7010528444612839030810) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16040911055) (lf 1144014370239397942)) (node (node (lf 828750302433935496) (lf 1103496269055787046) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1663051) (lf 882809992917844030) (lf 1663051) (lf 1663051)) (lf 1810621) (lf 105558753935400)) (node (node (lf 56628540137507) (lf 828753600028393480) (lf 56628540137507) (lf 56628540137507)) (lf 14027432081) (lf 3244337) (lf 918834384642457654))) (node (node (node (lf 10000375941) (lf 119852807913544) (lf 10000375941) (lf 10000375941)) (node (lf 450611) (lf 882806691967041556) (lf 450611) (lf 450611)) (lf 59930162274341) (lf 3449251)) (node (node (lf 9731940489) (lf 1103472078054785036) (lf 9731940489) (lf 9731940489)) (node (lf 106115557171361) (lf 101166882226224) (lf 106115557171361) (lf 106115557171361)) (lf 974899) (lf 1144019867797536832)) (node (node (lf 4228112411) (lf 1103492972534120516) (lf 4228112411) (lf 4228112411)) (node (lf 59928820162573) (lf 8191264204709729747014) (lf 59928820162573) (lf 59928820162573)) (lf 17249067201) (lf 119854821228584)) (node (node (lf 1400875) (lf 8191237149027105013768) (lf 1400875) (lf 1400875)) (lf 1827015) (lf 3522875) (lf 8412634131997808754742))) (node (node (node (lf 40134926016521) (lf 1144040757645852744) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802505339063) (lf 882793497961725974) (lf 135802505339063) (lf 135802505339063)) (lf 16040911015) (lf 3441023)) (node (node (lf 10403111059) (lf 1103478675795738646) (lf 10403111059) (lf 10403111059)) (node (lf 15235326147) (lf 999907979665588294) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 139647037456480)) (node (node (lf 2617548835) (lf 720657313366704136) (lf 2617548835) (lf 2617548835)) (lf 990904631520952460) (lf 3293449) (lf 9371765739143089799212)) (node (node (lf 97318390292621) (lf 747685508469276684) (lf 97318390292621) (lf 97318390292621)) (lf 122610245066955) (lf 3195211) (lf 1035927977907241014)))) (node (node (node (node (lf 1106053) (lf 8053751866) (lf 1106053) (lf 1106053)) (node (lf 4228243495) (lf 738678309751390228) (lf 4228243495) (lf 4228243495)) (lf 69825498701915) (lf 3277151)) (node (node (lf 918828891447050372) (lf 125351037239380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 69823350956087) (lf 855771900465889306) (lf 69823350956087) (lf 69823350956087)) (lf 1648378493358686254) (lf 94567328596012)) (node (node (lf 12416376981) (lf 134705073881182) (lf 12416376981) (lf 12416376981)) (node (lf 56629748359235) (lf 999900283486847014) (lf 56629748359235) (lf 56629748359235)) (lf 3080313) (lf 1026920777309929512)) (node (node (lf 125905692565667) (lf 747685508200841224) (lf 125905692565667) (lf 125905692565667)) (lf 16040714439) (lf 3440925) (lf 94566053740588))) (node (node (node (lf 1409359877) (lf 105559559405632) (lf 1409359877) (lf 1409359877)) (node (lf 35737416572945) (lf 828753600833699860) (lf 35737416572945) (lf 35737416572945)) (lf 1859683) (lf 3195245)) (node (node (lf 1695879) (lf 1035953266674679908) (lf 1695879) (lf 1695879)) (node (lf 1144019320927797406) (lf 747687708834709540) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140203773452463) (lf 9328820282)) (node (node (lf 120407194820755) (lf 1103489672657010736) (lf 120407194820755) (lf 120407194820755)) (node (lf 13893214411) (lf 891820490707484740) (lf 13893214411) (lf 13893214411)) (lf 14093884496544902529118) (lf 5637734440)) (node (node (lf 88859811120682653817520134) (lf 828755799051681800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1794259) (lf 3424565) (lf 100063611666486))) (node (node (node (lf 13221666949) (lf 8053751880) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 1071957876316946452) (lf 12282388643) (lf 12282388643)) (lf 15369789637) (lf 3187075)) (node (node (lf 10805715081) (lf 134702523580428) (lf 10805715081) (lf 10805715081)) (node (lf 7121298999747529801888) (lf 104465953980478) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 811091) (lf 9329115208)) (node (node (lf 6375858207) (lf 1103496271203270726) (lf 6375858207) (lf 6375858207)) (lf 121510062301387) (lf 3227907) (lf 139646433230888)) (node (node (lf 11611234467) (lf 720657313635139596) (lf 11611234467) (lf 11611234467)) (lf 1630359) (lf 3440961) (lf 981884780365381686))) (node (node (node (lf 79174032212100) (lf 112158239785036) (lf 79174032212100) (lf 79174032212100)) (node (lf 7010591510958326464662) (lf 6272631657866327261206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805189808295) (lf 100064618266635)) (node (node (lf 172051) (lf 1103492969447112726) (lf 172051) (lf 172051)) (node (lf 14161633475) (lf 6494019616045590200356) (lf 14161633475) (lf 14161633475)) (lf 2023543) (lf 819749693805658152)) (node (node (lf 11476967587) (lf 828743704423596040) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3244301) (lf 94566053527596)) (node (node (lf 97318390243469) (lf 855771899526365196) (lf 97318390243469) (lf 97318390243469)) (lf 999920078253801626) (lf 3391821) (lf 918839882200645690)))) (node (node (node (node (lf 1597573) (lf 8053850170) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 101165808386068) (lf 11879702695) (lf 11879702695)) (lf 12913288357382577569822) (lf 3408225)) (node (node (lf 647199) (lf 125352379449428) (lf 647199) (lf 647199)) (node (lf 106115691372719) (lf 6125057707475405668378) (lf 106115691372719) (lf 106115691372719)) (lf 1958119) (lf 100064886734902)) (node (node (lf 12416458901) (lf 134702523777060) (lf 12416458901) (lf 12416458901)) (node (lf 15503843527) (lf 7674737338654227218470) (lf 15503843527) (lf 15503843527)) (lf 1007725) (lf 112155286781992)) (node (node (lf 1026915284114751620) (lf 855771899257929736) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535523156041) (lf 3162407) (lf 9371927868729675431980))) (node (node (node (lf 2483134469) (lf 1144019866924777536) (lf 2483134469) (lf 2483134469)) (node (lf 11879702701) (lf 7674593213570546450452) (lf 11879702701) (lf 11879702701)) (lf 15369789635) (lf 3309935)) (node (node (lf 7600842271574581133446) (lf 134700912934920) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 175926223028272) (lf 891802896910827556) (lf 175926223028272) (lf 175926223028272)) (lf 17248936145) (lf 126453166161978)) (node (node (lf 981871590588432522) (lf 134702926594110) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14698504387) (lf 936857586492899398) (lf 14698504387) (lf 14698504387)) (lf 140204310388959) (lf 1026932871938015272)) (node (node (lf 8486322024707295297670) (lf 7674638242969750470664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14698569875) (lf 3359031) (lf 864791190456238134))) (node (node (node (lf 188423) (lf 1035947767908483144) (lf 188423) (lf 188423)) (node (lf 20669939732) (lf 7674728321559367811092) (lf 20669939732) (lf 20669939732)) (lf 1892455) (lf 3416479)) (node (node (lf 14027071633) (lf 1103496267310956556) (lf 14027071633) (lf 14027071633)) (node (lf 9445602264933327044768) (lf 882809991307231294) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023669) (lf 8053751819)) (node (node (lf 10671579287) (lf 1103503968455868496) (lf 10671579287) (lf 10671579287)) (lf 121509793849485) (lf 3326211) (lf 139646433427496)) (node (node (lf 26941055131661) (lf 5682272791614206427148) (lf 26941055131661) (lf 26941055131661)) (lf 1794139) (lf 3162439) (lf 100063611879478))) (node (node (node (lf 352267) (lf 1026932871938179148) (lf 352267) (lf 352267)) (node (lf 9076653868811560468630) (lf 855785094336987158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040878283) (lf 119855827861515)) (node (node (lf 10256632915856606773254) (lf 1103472078994309146) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505183301) (lf 855785095276511268) (lf 55530505183301) (lf 55530505183301)) (lf 8523800679) (lf 918828887084204072)) (node (node (lf 12013854883) (lf 7674512142180183867400) (lf 12013854883) (lf 12013854883)) (lf 6375989323) (lf 3211535) (lf 864785694508711980)) (node (node (lf 792728653582860428) (lf 936836692819181580) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510321755) (lf 3293521) (lf 5637734458))))) (node (node (node (node (node (lf 155659) (lf 112156629106746) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 828759097855049740) (lf 3288719403) (lf 3288719403)) (lf 794717) (lf 3490133)) (node (node (lf 1663115) (lf 1035940072535146572) (lf 1663115) (lf 1663115)) (node (lf 11585104751532957909018) (lf 7305793441184017317910) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15973564586) (lf 9328820264)) (node (node (lf 10671546515) (lf 134701986873392) (lf 10671546515) (lf 10671546515)) (node (lf 125358017388738) (lf 828755801064947750) (lf 125358017388738) (lf 125358017388738)) (lf 17114783927) (lf 94566053412904)) (node (node (lf 2751766563) (lf 7305586267904576503816) (lf 2751766563) (lf 2751766563)) (lf 14027448523) (lf 3162391) (lf 918828887621337132))) (node (node (node (lf 1335435) (lf 105558754000960) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 936836693356052500) (lf 16040452267) (lf 16040452267)) (lf 17114587343) (lf 3391845)) (node (node (lf 1433745) (lf 119854821277786) (lf 1433745) (lf 1433745)) (node (lf 140200551833775) (lf 6272640667264605274138) (lf 140200551833775) (lf 140200551833775)) (lf 17114718415) (lf 100064887046198)) (node (node (lf 1319049) (lf 1103512761596231716) (lf 1319049) (lf 1319049)) (node (lf 44535120437257) (lf 7305793455477668479024) (lf 44535120437257) (lf 44535120437257)) (lf 2105533) (lf 8053538856)) (node (node (lf 30239321546787) (lf 999887087334047752) (lf 30239321546787) (lf 30239321546787)) (lf 12396576851988690042896) (lf 3244331) (lf 1035922480349102124))) (node (node (node (lf 9463472261) (lf 1035933475465379904) (lf 9463472261) (lf 9463472261)) (node (lf 12953460881) (lf 7231916391796985692180) (lf 12953460881) (lf 12953460881)) (lf 1859779) (lf 3375481)) (node (node (lf 3288473609) (lf 1103496267042521096) (lf 3288473609) (lf 3288473609)) (node (lf 106115691323553) (lf 891803996422455334) (lf 106115691323553) (lf 106115691323553)) (lf 1007735) (lf 981890281211904064)) (node (node (lf 156136825323532) (lf 134706147819630) (lf 156136825323532) (lf 156136825323532)) (node (lf 42336231399437) (lf 8191246189211708604484) (lf 42336231399437) (lf 42336231399437)) (lf 1153061708849987774) (lf 8053751848)) (node (node (lf 1333091880732508196) (lf 936849886690279432) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1827027) (lf 3391803) (lf 100063611781174))) (node (node (node (lf 1368199) (lf 125352379449416) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578662) (lf 738678309885607958) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007367) (lf 3359103)) (node (node (lf 10403094675) (lf 1103489670777962516) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 999906880153960516) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 126452897726560)) (node (node (lf 12953329809) (lf 828739306377019400) (lf 12953329809) (lf 12953329809)) (lf 990906280989769924) (lf 3211529) (lf 819749696624312364)) (node (node (lf 59926403915789) (lf 6493947545257412608012) (lf 59926403915789) (lf 59926403915789)) (lf 104576584816600607743361050) (lf 3342663) (lf 1144014369366736950)))) (node (node (node (node (lf 548883) (lf 6443139130) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 936849886958714892) (lf 3154468903) (lf 3154468903)) (lf 14832853197) (lf 3440987)) (node (node (lf 112711552868493) (lf 1026940568519524436) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564735) (lf 747685509408800794) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 9329115176)) (node (node (lf 1499287) (lf 134703463268422) (lf 1499287) (lf 1499287)) (node (lf 1026932878448541828) (lf 891813892429758502) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 25233924214) (lf 100060390408232)) (node (node (lf 6778331173) (lf 828747002958528520) (lf 6778331173) (lf 6778331173)) (lf 14966972619) (lf 3326231) (lf 94564443127852))) (node (node (node (lf 1597603) (lf 8412634137495366893632) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 7305649324896429572116) (lf 1450033) (lf 1450033)) (lf 193520556818524) (lf 3539301)) (node (node (lf 1695883) (lf 125352379449440) (lf 1695883) (lf 1695883)) (node (lf 1144019871287656606) (lf 855785094605422618) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040911023) (lf 112155286781959)) (node (node (lf 1269787) (lf 1103512761730449446) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 891817192172601406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140753864720572) (lf 1026926274868150312)) (node (node (lf 56628540203047) (lf 7231871349203642138632) (lf 56628540203047) (lf 56628540203047)) (lf 114912791199888) (lf 3309873) (lf 100061195747382))) (node (node (node (lf 11074117765) (lf 6443139144) (lf 11074117765) (lf 11074117765)) (node (lf 483379) (lf 891813891221798932) (lf 483379) (lf 483379)) (lf 1603340847750594628) (lf 3473785)) (node (node (lf 10805715085) (lf 738667312957390860) (lf 10805715085) (lf 10805715085)) (node (lf 106115288670369) (lf 882802294725836848) (lf 106115288670369) (lf 106115288670369)) (lf 1007715) (lf 9060384840)) (node (node (lf 6375596059) (lf 1103496271069052996) (lf 6375596059) (lf 6375596059)) (node (lf 59928551661581) (lf 8191291226307494019142) (lf 59928551661581) (lf 59928551661581)) (lf 2105537) (lf 1144034160575987752)) (node (node (lf 10994466657705893576714) (lf 7674737322161552801800) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 2023647) (lf 3350935) (lf 8486421108292781178934))) (node (node (node (lf 9740061023700435124228) (lf 139646433427528) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015642841255) (lf 891800697216483350) (lf 105015642841255) (lf 105015642841255)) (lf 16577781959) (lf 3506559)) (node (node (lf 12013756563) (lf 134702523662358) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 936859783905542218) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 125353654681700)) (node (node (lf 2885984291) (lf 6051198663690790535176) (lf 2885984291) (lf 2885984291)) (lf 990906280989720716) (lf 3326217) (lf 94562832302124)) (node (node (lf 103915460059301) (lf 765699906978791436) (lf 103915460059301) (lf 103915460059301)) (lf 122610245001371) (lf 3244363) (lf 9371981917422762115126)))) (node (node (node (node (lf 1138821) (lf 139646433132602) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 747685509006147604) (lf 7449468967) (lf 7449468967)) (lf 69825498701903) (lf 3318163)) (node (node (lf 253969) (lf 126450683084884) (lf 253969) (lf 253969)) (node (lf 69823350956079) (lf 882793498230161434) (lf 69823350956079) (lf 69823350956079)) (lf 1648386740299874350) (lf 94563637493767)) (node (node (lf 12416458903) (lf 134706147623022) (lf 12416458903) (lf 12416458903)) (node (lf 12027628456416746422278) (lf 1071957877524906022) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1040507) (lf 100063611633704)) (node (node (lf 125905692565637) (lf 765699906710355976) (lf 125905692565637) (lf 125905692565637)) (lf 16040845519) (lf 3490077) (lf 1144008871808499756))) (node (node (node (lf 2483101701) (lf 1026926274868314176) (lf 2483101701) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 7231871355800711905300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6913040483) (lf 3309933)) (node (node (lf 1433759) (lf 1144039658134372452) (lf 1433759) (lf 1433759)) (node (lf 1581121) (lf 765702107344224292) (lf 1581121) (lf 1581121)) (lf 2105583) (lf 119856096297018)) (node (node (lf 86871821664394) (lf 1103490772168654896) (lf 86871821664394) (lf 86871821664394)) (node (lf 13758980291) (lf 936856486981271620) (lf 13758980291) (lf 13758980291)) (lf 14093884496544902529086) (lf 8053653544)) (node (node (lf 819750800901554310) (lf 828759097586614280) (lf 819750800901554310) (lf 819750800901554310)) (lf 1728707) (lf 3473717) (lf 864791188845625398))) (node (node (node (lf 13221798021) (lf 139646433132616) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 7305766418486741418004) (lf 12282388627) (lf 12282388627)) (lf 15369789605) (lf 3219847)) (node (node (lf 11879456905) (lf 101164466003980) (lf 11879456905) (lf 11879456905)) (node (lf 9445602264933595545776) (lf 107764488863812) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 811059) (lf 112159515148364)) (node (node (lf 10805829787) (lf 1103512763877933126) (lf 10805829787) (lf 10805829787)) (lf 114912724082829) (lf 3252619) (lf 125352379449384)) (node (node (lf 783720904639398026) (lf 6124985642184786214924) (lf 783720904639398026) (lf 783720904639398026)) (lf 2023575) (lf 3506497) (lf 100062001266742))) (node (node (node (lf 1138699) (lf 1144026463994544204) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 828752501456273430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870067985174806694) (lf 9328607239)) (node (node (lf 696341) (lf 1103496267982045206) (lf 696341) (lf 696341)) (node (lf 15235375299) (lf 7010528450110397169700) (lf 15235375299) (lf 15235375299)) (lf 8523817079) (lf 94561892663336)) (node (node (lf 12013838499) (lf 7231790284410349322248) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 3293453) (lf 1144008871808286764)) (node (node (lf 103915728511117) (lf 882793497290637324) (lf 103915728511117) (lf 103915728511117)) (lf 990912328639266970) (lf 3178833) (lf 105558753935418)))) (node (node (node (node (lf 1204359) (lf 139646433230906) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 855771900063236116) (lf 12819243183) (lf 12819243183)) (lf 14967070927) (lf 3440993)) (node (node (lf 81605370723245044590002182) (lf 1144039658134208596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115691372703) (lf 6272631660065350516762) (lf 106115691372703) (lf 106115691372703)) (lf 2089199) (lf 864791193341919286)) (node (node (lf 1319061) (lf 1103489671851704356) (lf 1319061) (lf 1319061)) (node (lf 1035941177349128326) (lf 891813892698193962) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 893021) (lf 5637619752)) (node (node (lf 125355399856260) (lf 882793497022201864) (lf 125355399856260) (lf 125355399856260)) (lf 53331750412361) (lf 3309863) (lf 1026915279752134700))) (node (node (node (lf 4630618117) (lf 981890278326222912) (lf 4630618117) (lf 4630618117)) (node (lf 12953460911) (lf 8781397857995132813332) (lf 12953460911) (lf 12953460911)) (lf 15369789603) (lf 3342703)) (node (node (lf 1187857) (lf 1103472077786349576) (lf 1187857) (lf 1187857)) (node (lf 21475369008) (lf 936838893184614436) (lf 21475369008) (lf 21475369008)) (lf 2105553) (lf 8053538827)) (node (node (lf 1812111373) (lf 134703329247300) (lf 1812111373) (lf 1812111373)) (node (lf 8043708269824413548682) (lf 999907981276201030) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204310257855) (lf 112158239719464)) (node (node (lf 26940786663461) (lf 855785093397463048) (lf 26940786663461) (lf 26940786663461)) (lf 1531274456545771588) (lf 3408183) (lf 864791192066850870))) (node (node (node (lf 319495) (lf 119854821228616) (lf 319495) (lf 319495)) (node (lf 169328146415636) (lf 8781532965983954173972) (lf 169328146415636) (lf 169328146415636)) (lf 56631493189671) (lf 3441021)) (node (node (lf 14027202705) (lf 1103512759985618956) (lf 14027202705) (lf 14027202705)) (node (lf 9445602263833815416992) (lf 936853186835775550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2007267) (lf 9329115220)) (node (node (lf 12819095707) (lf 1103512764549021776) (lf 12819095707) (lf 12819095707)) (lf 121510062301381) (lf 3449251) (lf 819749694074175532)) (node (node (lf 24741897609229) (lf 720658413146783756) (lf 24741897609229) (lf 24741897609229)) (lf 52232909840411) (lf 3211591) (lf 1144014369366638646))) (node (node (node (lf 614411) (lf 112158239883340) (lf 614411) (lf 614411)) (node (lf 12953526455) (lf 882806692101259286) (lf 12953526455) (lf 12953526455)) (lf 16040878251) (lf 126452897726475)) (node (node (lf 1252017190627065862) (lf 1103489671180615706) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55531042054213) (lf 891813892295540772) (lf 55531042054213) (lf 55531042054213)) (lf 8523800631) (lf 94563637493800)) (node (node (lf 15235080355) (lf 8781316786604770230280) (lf 15235080355) (lf 15235080355)) (lf 7449731147) (lf 3244303) (lf 94563637723180)) (node (node (lf 846773498580123788) (lf 828752500785184780) (lf 846773498580123788) (lf 846773498580123788)) (lf 6241869909) (lf 3342673) (lf 125351037042746))))) (node (node (node (node (node (lf 286731) (lf 1026932871938015290) (lf 286731) (lf 286731)) (node (lf 3288719399) (lf 7010555458514021908492) (lf 3288719399) (lf 3288719399)) (lf 6241820749) (lf 3539285)) (node (node (lf 1155085) (lf 9371981929517390020684) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 7674728322658879438870) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15168258218) (lf 9060483112)) (node (node (lf 12282159251) (lf 16443179168) (lf 12282159251) (lf 12282159251)) (node (lf 112163408068740) (lf 828759099599880230) (lf 112163408068740) (lf 112163408068740)) (lf 2023655) (lf 1144008871808172072)) (node (node (lf 3020234789) (lf 7674521149379438624776) (lf 3020234789) (lf 3020234789)) (lf 14027448519) (lf 3211543) (lf 918828890037256236))) (node (node (node (lf 1597579) (lf 105561169920064) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1071944682177413140) (lf 12819226791) (lf 12819226791)) (lf 17114587295) (lf 3424613)) (node (node (lf 1695889) (lf 1026940569861783642) (lf 1695889) (lf 1695889)) (node (lf 140200551833759) (lf 828753601236353050) (lf 140200551833759) (lf 140200551833759)) (lf 17114718383) (lf 1026920779927552054)) (node (node (lf 1515681) (lf 134702523793446) (lf 1515681) (lf 1515681)) (node (lf 1477224663142154308) (lf 7674728336952530599984) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 2007261) (lf 139646432919592)) (node (node (lf 30239724216359) (lf 1071944681372106760) (lf 30239724216359) (lf 30239724216359)) (lf 12396644407632502259728) (lf 3326251) (lf 1144008871808794668))) (node (node (node (lf 11074084997) (lf 1144019866925072448) (lf 11074084997) (lf 11074084997)) (node (lf 864788446912544912) (lf 7305703368091958116372) (lf 864788446912544912) (lf 864788446912544912)) (lf 1859747) (lf 3408249)) (node (node (lf 5435957257) (lf 1103512759717183496) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744801) (lf 936839992696242214) (lf 141300197744801) (lf 141300197744801)) (lf 974947) (lf 105562176749632)) (node (node (lf 1302559) (lf 1103512763341062206) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 8191291225207982391364) (lf 59928820162629) (lf 59928820162629)) (lf 1153061708313116862) (lf 139646433132584)) (node (node (lf 1333088032240467976) (lf 999900281473581064) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1728711) (lf 3440955) (lf 1144014369366540342))) (node (node (node (lf 1630343) (lf 1144039658134208584) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 747685509140365334) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007335) (lf 3383707)) (node (node (lf 12013707411) (lf 134700913049622) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1071964474192019524) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 9060679776)) (node (node (lf 105563922088080) (lf 7231754255613330292744) (lf 105563922088080) (lf 105563922088080)) (lf 936861435992506508) (lf 3227913) (lf 8412535047308448284716)) (node (node (lf 97318390292645) (lf 7010456379322219577356) (lf 97318390292645) (lf 97318390292645)) (lf 122610379350219) (lf 3457353) (lf 1026920778652483638)))) (node (node (node (node (lf 548899) (lf 125351037141050) (lf 548899) (lf 548899)) (node (lf 4228243499) (lf 6124994653782087483412) (lf 4228243499) (lf 4228243499)) (lf 14832845004) (lf 3490139)) (node (node (lf 774698310208405636) (lf 119854821228628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35738356244535) (lf 765699907918315546) (lf 35738356244535) (lf 35738356244535)) (lf 1639370194458083372) (lf 139647037456424)) (node (node (lf 12282224791) (lf 134703731703882) (lf 12282224791) (lf 12282224791)) (node (lf 125358017388676) (lf 909828290939273254) (lf 125358017388676) (lf 125358017388676)) (lf 25233924214) (lf 918834384642424872)) (node (node (lf 6778363941) (lf 7453178234893030866952) (lf 6778363941) (lf 6778363941)) (lf 16040714443) (lf 3375389) (lf 1026915279752036396))) (node (node (node (lf 7158066364012550996100) (lf 918839885153534016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 7674584206371291693076) (lf 35737416605737) (lf 35737416605737)) (lf 1585320401457348688) (lf 3457383)) (node (node (lf 1302663) (lf 126451891093600) (lf 1302663) (lf 1302663)) (node (lf 1144019871287591070) (lf 909828290133966874) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17114718415) (lf 112159514787898)) (node (node (lf 3959644179) (lf 1103512761998884906) (lf 3959644179) (lf 3959644179)) (node (lf 12175202411205714526218) (lf 936853188446388286) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2089087) (lf 105561169854504)) (node (node (lf 88858040197222780681601030) (lf 7305658325498614562824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728595) (lf 3375413) (lf 100062001053750))) (node (node (node (lf 13221601413) (lf 125351037141064) (lf 13221601413) (lf 13221601413)) (node (lf 417811) (lf 909828289731313684) (lf 417811) (lf 417811)) (lf 1603340847750594596) (lf 3506553)) (node (node (lf 11879456909) (lf 1103473177566429196) (lf 11879456909) (lf 11879456909)) (node (lf 141300197695665) (lf 891809493980594224) (lf 141300197695665) (lf 141300197695665)) (lf 1007699) (lf 9060483144)) (node (node (lf 4228112407) (lf 1103503967650562116) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939109294114947140) (lf 8191291228506517274698) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3162371) (lf 125351037239336)) (node (node (lf 10994520702000933650442) (lf 8191246156226359771144) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1826967) (lf 3375425) (lf 918834387595395126))) (node (node (node (lf 9740205138888510980100) (lf 112156629172300) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015642841239) (lf 936836693490270230) (lf 105015642841239) (lf 105015642841239)) (lf 15503777959) (lf 3539327)) (node (node (lf 7748434236364146507923) (lf 1103489670912180246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 6272640672762163413028) (lf 14161600707) (lf 14161600707)) (lf 1108019663920054450) (lf 126453166309478)) (node (node (lf 2886000675) (lf 6124985639985762959368) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3178765) (lf 94563637608492)) (node (node (lf 95119232770189) (lf 792721504743063564) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253867210) (lf 3293515) (lf 1144014369366933558)))) (node (node (node (node (lf 1204357) (lf 119853210615866) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 765699907515662356) (lf 7449600047) (lf 7449600047)) (lf 69825498701855) (lf 3342687)) (node (node (lf 253963) (lf 8053850196) (lf 253963) (lf 253963)) (node (lf 69823216705591) (lf 891800697484918810) (lf 69823216705591) (lf 69823216705591)) (lf 13503584176538181550126) (lf 94567328809004)) (node (node (lf 1319063) (lf 1103473179177041956) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 7305793449980110340134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007707) (lf 1144014369366392872)) (node (node (lf 94569074278532) (lf 792721504474628104) (lf 94569074278532) (lf 94569074278532)) (lf 8781650092566125297862) (lf 3522845) (lf 8412697176895033917484))) (node (node (node (lf 4630585349) (lf 1035933474257272896) (lf 4630585349) (lf 4630585349)) (node (lf 11215908654132681342992) (lf 7305658332095684329492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15504023779) (lf 3162479)) (node (node (lf 1695903) (lf 1144040757646000230) (lf 1695903) (lf 1695903)) (node (lf 175926223028272) (lf 792723705108496420) (lf 175926223028272) (lf 175926223028272)) (lf 1958097) (lf 9328918586)) (node (node (lf 119857371897994) (lf 1103492971191943216) (lf 119857371897994) (lf 119857371897994)) (node (lf 14698520779) (lf 999906881764573252) (lf 14698520779) (lf 14698520779)) (lf 14093884496544902398014) (lf 112155823800360)) (node (node (lf 1035923583015338118) (lf 7231916385199915925512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728659) (lf 3506485) (lf 864791189650931766))) (node (node (node (lf 1105927) (lf 119853210615880) (lf 1105927) (lf 1105927)) (node (lf 100067571941522) (lf 7305793440084505690132) (lf 100067571941522) (lf 100067571941522)) (lf 15369543845) (lf 3375485)) (node (node (lf 14026940553) (lf 1103489670241091596) (lf 14026940553) (lf 14026940553)) (node (lf 9445602264933595545760) (lf 108864000491590) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 679987) (lf 9328918612)) (node (node (lf 12819112095) (lf 1103496271471706186) (lf 12819112095) (lf 12819112095)) (lf 121509793849541) (lf 3293443) (lf 1144039658134208552)) (node (node (lf 1417261) (lf 828743704692031500) (lf 1417261) (lf 1417261)) (lf 14967005383) (lf 3522881) (lf 1026920777310175286))) (node (node (node (lf 106507) (lf 981896877006602316) (lf 106507) (lf 106507)) (node (lf 9076626847213796245654) (lf 828753600967917590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892581) (lf 112159246352395)) (node (node (lf 10000416900) (lf 1103512760656707606) (lf 10000416900) (lf 10000416900)) (node (lf 1613893) (lf 828759099465662500) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 864785690750451752)) (node (node (lf 15235063971) (lf 7305577260705321746440) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3326221) (lf 864785692092792876)) (node (node (lf 103915460010125) (lf 891800696545394700) (lf 103915460010125) (lf 103915460010125)) (lf 999919527894007962) (lf 3211601) (lf 105559559241786)))) (node (node (node (node (lf 1335431) (lf 125352379449402) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 882793497827508244) (lf 16040468655) (lf 16040468655)) (lf 17114587355) (lf 3490145)) (node (node (lf 1187979) (lf 126451891093588) (lf 1187979) (lf 1187979)) (node (lf 140200686117047) (lf 6493992588950267789338) (lf 140200686117047) (lf 140200686117047)) (lf 1958095) (lf 100064886947894)) (node (node (lf 1220745) (lf 1103490771363348516) (lf 1220745) (lf 1220745)) (node (lf 44535120453701) (lf 882806693846089776) (lf 44535120453701) (lf 44535120453701)) (lf 208915397443676) (lf 119852807700520)) (node (node (lf 1026915284114751620) (lf 891800696276959240) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53331750395977) (lf 3326247) (lf 94566053838892))) (node (node (node (lf 2483200005) (lf 981890279936835648) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766673) (lf 7231889370199221420052) (lf 106114751766673) (lf 106114751766673)) (lf 1892579) (lf 3482023)) (node (node (lf 1140957193) (lf 134702523547656) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 792724804620124198) (lf 106115691421881) (lf 106115691421881)) (lf 2105521) (lf 9329115194)) (node (node (lf 156136825372692) (lf 134703463465030) (lf 156136825372692) (lf 156136825372692)) (node (lf 1679437) (lf 1071965575314260038) (lf 1679437) (lf 1679437)) (lf 140203773386943) (lf 119852807913512)) (node (node (lf 22542605918217) (lf 882806691161735176) (lf 22542605918217) (lf 22542605918217)) (lf 1531274456545771540) (lf 3424567) (lf 100061195862070))) (node (node (node (lf 581639) (lf 125351037239368) (lf 581639) (lf 581639)) (node (lf 20669825044) (lf 7674737328758622568468) (lf 20669825044) (lf 20669825044)) (lf 61029808136231) (lf 3473789)) (node (node (lf 1204243) (lf 134700913033236) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 891820489096872004) (lf 4765294659) (lf 4765294659)) (lf 2007251) (lf 119856096542810)) (node (node (lf 14966579355) (lf 5460866824533992112136) (lf 14966579355) (lf 14966579355)) (lf 114912724033677) (lf 3547567) (lf 7527091331768779194412)) (node (node (lf 26941055082509) (lf 6051225687487578062860) (lf 26941055082509) (lf 26941055082509)) (lf 104576584825608357357961290) (lf 3227975) (lf 981884782378696758))) (node (node (node (lf 1155211) (lf 1144026463994642508) (lf 1155211) (lf 1155211)) (node (lf 12886417590) (lf 891813891356016662) (lf 12886417590) (lf 12886417590)) (lf 16040681643) (lf 100064886702120)) (node (node (lf 1252030384766599174) (lf 1103492969715548186) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 55531042086981) (lf 909828290805055524) (lf 55531042086981) (lf 55531042086981)) (lf 7986798647) (lf 981879282806915112)) (node (node (lf 12013887651) (lf 720658412878348296) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 3260687) (lf 981879282807144492)) (node (node (lf 846771849111306380) (lf 7010501415318493364236) (lf 846771849111306380) (lf 846771849111306380)) (lf 761947) (lf 3375445) (lf 8053653562))))))
set_option maxRecDepth 524288 in
private def p19644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f161158540973b075c0474b718a061502071c14901c603f25aec62708a1198e28f86618bae0ae2174c2eb05d213ba32fc14d0b39196e06d83ac84f3142c13d427384e6139c13c465980ee2f1229bc5150a6d11b6033846c8cab0324607465385da2dc2325c2131799190e0338c128c7f01dc603463d8a322f2a31dc51917a10ab628a82ac8c6f14545ce407180b201c2036c05900d901be02c806e87c7145c1f143df8a2e0f7a0d7c05d035d022e03b808a839b01ec0e6431780be0c5a197c07d065d0c5602f83148633017c18c41b380ba06ca0d8c05d036103fe02d80fe8203016c08040fb80b603ea196c07d0659073e03d81ce8a67145429942838a320a0a1f2c51707c90f8628b83e08c67145c5ae42878a320a1a142c519050914d628a85348a73145429c44d98c961362310c65b0cb117ce32d85f28b23196c2c845538c86154a2cec6530b39153e329854e8bd3194c31b45d98ca617a22ebc5d90bad172e2ec85ca8b7317642dc45978bb2165a30fc6210c3d183e310860e8c0b188430245958c421652317c63f0c5d179e31f85e68c5318fc31445cd8b9a18f230bc5cd0c2d17f62e685fc8c2b185431946398c2a18ea309c6390c25156e32a855a8aa319542a845998caa166228fc6630a3d1976330851e8cb3196428f46358cbe147a318c65d0a3d123e318848e8c6718d4247455b8c66123a008c55b0021155e2ab80108aa7154c00845518aa200422a7c54f00212efe071805b177d2f9e0328be696ff020c5bf4b7581062dd219ec0850679024e03f8092836b01940da41bb80ca06ea0dbc065036d06e603281b883ab020c0ea4b6181062d8218ec0670639024603f8090811f01fc047445989e2116209ac081026904e604081389847035c5e04b5180ca2d42610c445005d2f260628bc8983f0a240fc4c1d8a5a13742434c1b885230661d983f485b7148c29582d485a70b6c29282d28be317342f8457f82e2067204ec09d0afe18e43098418982f0e242614c158afe0272609c0dd070e02ea608c0dd071202ea5e2cbc50115303e19183a4980b176c2b14579813a30142bc45dd8bba17ae32a85ea981b020c10c80ba9817090c05d4bcd829601e407182631799302619f83a4980f00c40454581813a160430a863b092d301632985f50749300e1d580ba9803034410045838b0602722cec579013915d62ba859c8e130a443844bff80b206fc01a806c97fb159c2d54bfb82e607f22f2c5cd0bc92f165e2809c97f301340f78bf782e6065a2bdc57b01392fd65f482bc97e709040fe4bf18ace15ca5e3c65b178d2fbe11782bc97db175c2ec86510a252fae33485c58cb617122d8c6470cb616c42e745778bfa17342bb45758c2a15d25f4cbdb0ba52f9e10d81b497cb143c5f1c51f0c8e196c32c4be18b6a168631f85a097bf093412d85b90bb219445cf460b8cb6182a324c5d30a23192c324851097bb13d45ca4bdb8c9619225ecc58101392f5e2d6825a8c03196c30045cf849a096a2e1c2b70b9e170a5eac24d04b12f4e0ae82b297a3094414b8284979f0e542144bb981962ee25e5c24d1795159e3218566979301740e08bc881fb016c07e4bcd80b6040a5e5c25902fa0a12333c6670b852e9e12c85ad974e143a2b8c5710b5a08d25e4c03300d92f1e2d882588ac319542b845378ac214da2d1c6550b452f0e02e8bc2978b15e4329856e977301fc5dc457d8afa02722efc6430bbd2f0e0b781b09783011c03945ad8caa16a22c4c085070a02ea2aac6430b11040e04e857d0aaa16240814237813a160411b85598ab216b22c2c6530b092ee6022808e976b016c5dc4ba380da02745d185628b372ed42cd4bbf829203ea5dec6530b35176e32985da9777028c1234bb981c62ede04e857d0aaa162407e4bb58ca6158a0d0c5590b3906660cc8019034104de04081369747194c2bc4b5b814602941594665803600b40cb45618cca158432bc6570a3d04ee040813a855b13d45ad42ab855a02d4155464187fa19022e0c5490946150a2afc55f0b812e565d185c282fb2e542e1417b82f605f42774bb389ea2ea45d8cba30cc92ebe202842c975b13dc2864bab826204fa5d4c4f50b652e9e3238ba58cb616c25d1c5610c8a14425d0c39909852e7e27a85108b9f15842e74b9d89fa14da5cdc2b904ce173c2ddc6670b752e66300865b0c3516ce28a85368abb16cc15c855d0ba52e5e3328b958cce16ba5c9c25b02ef147c0bb85b29723092c12d464187620efa26cc64109b12e3e1d584c2971b164c301c64b0c052e2e30786210b912e262ff86098cce18225c3c0d9048d16fe2ae85bf04cd2e1626c860d0c9619025c1c64b0b652e06122823d01752dfe11181d486cb103419b836496fb10ac5bdc6490c9618725bcc4fd052609925bbc01700560c1a5bac17303da07525b4c2ed16d12dce2a582890a59162e31c858a96e3019c1c5846d863a119423684ee8c4f147c31381778c9619720bac17502ee13ba5b7c39501751846329861096db0284057816696d702d40b3407380c201ca5b4c08507160cf25b2c08505ce2d925b3c06705ca0c725b2c351070a0cf25b1c51f056e196432d85d096c305e40ea4b5f8a1e113c32386258cb618925aec3fb07c12d6e287853516b319145abc6670cc92d5627c851096a71464128828f05052d460bc82210375) (ReplayFast.packedGroup 6 0x48c34482d113ca16f462282ca85a302ac01281b5010602045318aa515522aac4c58263038219fa0ecc1dd03b2281a165c2cb05a214b2344c2cb05a20b0c16680ab004a06d40eb808500fe005404181970d4a27b41408c270d12278a352c5190cfe1a943538405030e27fe0bb8bd493db075c00a8025032e020c13386890d7f13c429642c98592153435f46f18a1a1b1650e86468d6b27940cb85bc859301fc041808105921bc436286b513cb01fc04081dd03b22792362c2bf19861b1435546f1857e0b240eb8015004a065c2de86f119861b1614086c493c727fc0ed8af88d13061c0c786888d57020c35589e3027a285a4f1c07f010627b2378c08315691afe04280831839099e57a8a7304c62bba08ac1110d7e1aa413381310dbe1b741288085010203d412d85af16ae331c1d986f107ee0a5c08a49df877e1b8612d86c98b72181a35ac9e303be2aa22dec07f010602044ef8a9d03b62a7a133c5bd04ce1a340c3863c8b7b099c35480ab004a02042de81b50d1a061c2df45bd83ae0054012819684cf1aa434c8267052e1bc42de8bf28d6701fc04181fe8b7f2a6c1318a6084cf0a2403f80830c7a060c0ff41118d9202ac05486b304ce1ad408882b30a96331c28186a90dbe09441ff8131050a172430785bf099213fc1f086ef0822128c2a045bf8d661ad413380a90d52094405581110566331c2df86de822700c40364111822629240888ad28d931ad43704115882218da089c11502261b1235ac2670d661ad4354828f0d911ad614682670d6632dc1e783d50a8a1ad265bc54b0d692fce144807f002a020c0128b730d9731140ff46b58d520a5c378469d8c6a18a422642678d6a099c146808501061a743658a8f89721212365c52b0a460b6c08a82d88d57020c0408a8e8d3b1acc1338cbf0d961aac148869c8d970a3c14b86ca8d4307fc00a8025033916f629582d780fe020c5f94267815202ac35986b50dc20b5c1598cb7049a331c1fc80f90a32188428f85bd0b960a1409882670d41331e04280810766107c1fb4cb78d6a1acc3708cb701f209444f94cbf810a020c6194cb78a5601fc04186a717e61a4216bccb70a56148c089811105ad32de3628115149301fc0408a4884cf13e41334a938ba228765d28bd48dc302a405582a9013e059c362811315a51b1603f80810d8a2a4a2dfc0f90b7d1ad635981190d6a045c65b46b587aa0f3c65f86b301f21a8435a854d04a227cc14682970a8a1b824f9c4f9198d1b1650e813d13e51ad635986a101f21ad43624cc985c6325265bc131196d331e133850d0abf157c32845bf82620a142df85c68d4f0214041848b0d4d33161268b929987008c00a80f69983104c1f04cbf810a020460c4b9b806201bc5f8863e8d4f309c35346b589f209441478b9a8d671a6c04280810d7e13e41e483cf07ee1adc35986b5080a0ec428686470c0203d41df4cbd89b219aa65dc28904820b72634cc690c61321e64383bc997312742614aad8a1a191c3128621099a113a524caad141204f45244cb781022a4265ac22102f206da0f2cba50c42079412f417f82fe0604277454f80ba05ac2a74cb386fa0b8c658c45f063132be03e837b0b3932b606089629957057409a4ca989f614d2653c0d9194b055c05d4ca381b2056405d4ca18432079c64fc17303a92f8e5f18b54993b0e4c2a04a3d840e082c51e4c9b8c3e197264cc0c706e22eda64bc083044602ea64ac5510ac9324e2e882b8976f016c5db423f847e0a2404681fc992308140b681d903990c3e1c5830e991f057411182a88c3b100430e842a991b2e0c2e94b59852e2d545ac85b2991710d4227466d8c3e19b2187c2ed06390c16182801b061d3226027835905ce0c1a643c6050cb9321607a83c29907104c1fd842c99031804312844d09a60ef263cc40d09ea10e419b83ef18f2120263fc4910a6531f60868c7b8a160f6213ac50b04e931e624884110a6531de285810d04e931d626b825a98e710441f84c7188721202637c40d066e0fba636c3b118d71834634c603077d319e11182ae98cb191c2864c638a9a14b230ec61b0c3a18045ed83bf09921432630c25b0996143262fc3b307e1302e11d8c0a8bc70ff42f14c5d894e02ea62dcbe90571050e07a814298b30cdc26e84808b1f199c2c74c578a3e13142864c558a32195c1268667050d314e24e854297a709341434b95972a0a1a2f1c3b107c906861118bd2800f01742f185df034215f400381b098a301f41be859c989f01fc06680ba989b005c0cb4c4b881a0fd2624c04f0121311e06d8166988b13c40ce4c43887e1202602c03706420c5c602806e988301140484c3f803a04ea61ec41d07660fba0adc15b01d604d261dc5030a85308606a8b4f809201ca5a5c14f04c603ea01ec0c3007a0d24045449988be12625a4c44718410bc6178837506fe2d22178cb4f06e62d2a0fac1f50a590bbe17882ef09dd06be0b58bff0b3606ba61cc4f1033130de164852c895f12bc2a04c3583ea023a619c49d090930c6108857c985f02e41d64c2d82c20aa25b7c16116dd30ae16f83149853127c05d427180aa0c1a137c27104de13ba5b7c22b16dd309e21c8486984b09341414c1397aa05f41414c0f897a14b2603c1f70a592f4606883610121125631c8494978b2f141544bcd8ace01c25e5c39316cd)) (q (ReplayFast.packedGroup 6 0x23922bac0b301420eb425b867b00ca28d452e845f042a0e0419f85750bde29622bac065146a130452281c1018a297410a833f0162007c1a98355181e27642d481d5147e076c5e185750c7d19ee19f84c106a20d7c1ae8c0f13aa049c33d45a9815e02840eb828902ce286406281c1040e08d42d485610c7e274a4eac0af014201940318057003a28c45078a3913aa031451e83790062288c0eb82890cb204d40b381491519288e058801f03aa121233dca270cf6288a4fbc00b01660284033806508a629445268a33075a0c8419f8a4b06a212dc5278a530cf70de433d49e38a26278c32746ed96761b761908b348d6b1ba4376461d8d1618743414007800e002418c459980ce019458684c10dc5114e00e801301ed002e033845d0016114c526811d15ad114e005806708ba01844e089fd00c629fc0328b0d073e0e8405780f101c2114c2b185650ad616142b0855916962cb42cc8a0b0dba1ad409546dd80ce019458680a100262c8437182070ce32e7411a459980c2019c4e080af003e18fc0eb8ad716fe1ad458e81db1641114e0308067138201945868bff15fa0f1622b86dc83e7115c0f9819a835f2a5c09e89f680172a3c192845d073a0e84033802100260484005830b035d002e005832500ce06be0938ade8017019c032812700162b120d3c40d08c1002e093845708a6019c031800b14d90646338859c8017049c278844900ce06bc1e281d71482019c02b85630aca16142cc80fd02020014000800b01c2167451681a703210f1603383c50ac629065ff8aba878b019c02b801f0b0a03f4080800501c2098c2ce8a55041a2dfc52041af824e019c00e801f01322aec57581bf079a0f140d784ef04c2095a550c4f50a652a7e21f8474953b0cdc2404a9b8c3e2eba547c45d00c2019c53ac127133d279609389928cfb0a445d4467b842a117c2f7c2e30bdd117618f832300c211744df8061063e0c8c093899c8cf30b8c196445d86460e741cf83a100ca018c0308a7508ba26ac4e389810cee292420f8461131a192e0a48bb488bb0e841ce832314ea140c0108013061611dc22984f1024e27941e2841f09de0924230806500c601844c9897f131211740a4864b176a266c10a853f134d11860578c3e88bb01f403c867d0cf219ec2f1845d08c2145c1d88b8494eb018453a89c7024e269253ac0b3015e10a41e2802100260c1c19b80af003a04d46254a73978e191a531c18d17a916c62d8851294c325ac52bc963027a262233bc06100ee01f433b896506b2270a524c215040e272425c89b4943b27f44e04a0780ce281c50bc323064a295a503c06700c225d64bb831f12e927f61918325166527b616f8c048b03160412c49e797fa08d24f2c0611349278e30f8405085527862eb866e93bf2e9412d49db81c22eda4c5c6c90b9d1bb6032806113562c1c0e18af08dd307040df8af68dc7019c03089c103822c8236ec013003e0672365c5290d95000e2b485e106460c54001806e800f081c00346d982d608540d846d587462f342fc439387260c7235dc549095d1ae61ac86b785ce0cf235ac0d90d5f0b140b346ab8a0a150a352c20b018215f22f7c32f092618e42f7469f80b605445ec45cd876a0bd42774331881a0cc461e459f819601ca118c05f08be01f40b78231036217342cf42318462169e0e685a70b9b1734249423184620b2616484928d37316c2894699894614042a046938a1613ba346c10d0a1619fa340c4c90996277a33fc3b307de0c3c1ec467582ae325a297c33706d510be21c81d109050b2e1fd841307bd099e14982b883bb013c04941d9967227241908b3e824726ac58583211619045616880748223104421740ab880a2f9203ac11502461a4c34d81110156027c03f8015004a06d434081d9034e06a435d807308ee1ae40cd8189135227f405f8a7501022a840428aff0d7619d434d80ab015201d41318afb0566052429784a305962c0a0ecc693010a01fc00a8083004a2c145008b0f03b607745838af10982066c22b836716222c2c1a086ae8247048c33f86990d3e044405580a9010a01fc00a8083004a02043528369081a1b7c0988c27197e1bb40cd82b3036a1a340c481d904cd1a9e14685c18a021702352c085010612dc242467f822a048c36a86dd0dd202b404f8027002a19fc369469f82461aa2344cc9b085919fe1d68307073e0be459a41238cfe048c28c808501061b5c2048c270dc6122c28f85b9031e2f52091c1230d3e19fc09184050a321a242458be28d1302140418c270db1048e33f811502450b5e31086470a25048e20281230c0a146403f8023002a03d407b83bf099214344eb81e50c8d048e28c864f0cba2d543534115822a048c34482d68d2f096c348c5b90ca22d52344c2d10cff1a4412884f90d2e03d45eb45bf9706096a2dec07f002a020c012819d03fd160631485b485af048c34982d185120b5a091c11502461a6c168868109f2021404186b7080a309c35c818915590b4604280830916309c35c42cb86fa1602164c63917b1048e091812719861aaa161c2970559048e0428083151e048a0ecc1d903ba16fc55141d993b6278413189e68247048c2958523015602a40ec82d9197e0aca0ecc1d700fe005401282c305920a040ec819713c50b260eb8015004a1ad2091c111002a009416482cd0586) (ReplayFast.packedGroup 6 0x19dc19f8306834f025c030800b01e2271403289ab00ce018c4e3845d0dce069c3518273051a2ecc375853f0a7a272413b845f09d611d437241a78dce01844e38063130201944d5806704c6069c4de41af812e018400580f1138a001c031898101c201944d58067169626f415d89c708ba1b9c0d3cbb30dd614fc29e89c908be2a7c37240f1812e06bc078858d0bca002c03089bf05be01944d58067096e07641c08cb081e302cc05083ad00c2025c07880a100ca26ac0318981000e03845a589bd117e02bc2c18965034e0d4c60782c102cd160e1b08c0f05822db20d3c00b00c2025c4e1837900fa0cfc0d789bf05be018c4c08065135622fc02b80870ad60dac2958a490982069c4da898d018205242bd41af80c2018c04b8981001606ac19f835113860de4171856b0b0e06bc0a48231131915ae2f5832e835f025c030800700c615644c041ab816602841d64097812e031405f800b06460c840d58b23163e25cc50241ab8982025c05f800b0646028403380130dda25045068191097e30d429641918042004c1b18306812f002c191806700ca025c0d586ed16222ffc0c841ab800e025c005832100ca06ac5858bc909822c7a0d5c0070066025c03684c1078a1ad204bc1af012e06ac003800b064602bc00e8583145e15aa2c1c0af003a0d642b5ca0d027a04d455841ab800e002c1918063150203840328b110ac600cc5a0807d05c6153c0c8c3c51601025e0d785630bd2002c0328063012e29dc25b84c11506064453c40978ac616140038033001602cc05080e1075a0d4407e80ff012e026c0a481ab04622aba0d5c33f0ac617642ed856500ca015c171832d063215441ed81ab08c22a9a2acc0e101f903c6030800701e2018c09542bb82a203f20d7c00b064201945858323166a158c2f4806700c212dc26081d9163e06461c0845f0416124a005c007015e028403380650b0606bc3388b0d001627f459d84b70b32130459f8b21041603145e4856b0ab208e415a81668017160c3388067000e00cc0d7806314fe25e459d80c700ca2c3402b800b167a05441ba82bb16421b8c1038bc90322158a15dc6710b06001c031806714fe038401981af12f22cec063800b167a05441ba82bb015e028435742bb80c6019c53f8065161a015c1398b2d0426098c3398102801719c40338583000e00cc0d7806314fe25e459d8065161a104400586e712fa0aec146826304e61a8a15dc06716422cb416286c717da0aea4bec583000e019c3388033035e25e459d8411001601945078b0c92f3019c0578973096e282c2cc84c1167e02fc0368b21041615ac2ac8239056a311a4b9c0a100260d7c0484671824e06be2c1800700ce2b5c3388acf035e28bc033890d03ea0d841b18adf064a2ba20d7c067015e00740d74671800e019c057801d035e001c2c1806700ca2b145e4856b0ab2081c0e080c50142004c33846e380ce01943718b0c92bf0a445d945ef816202bc15441a7834e303a2d4c0670026007c622891e835f04d40d7458380c2019c53a89c088a701ec0b78550846302bc00e8134800f001c1188061024e257a118c0b3014216a41d6800708a617bc033806500c6018402b8013117e27044d58981137e0dfc0a882df096e130452481d9136a117c18c85e50b0625945e88355181e270c516823103e226ca2d4c00708a6019c03085a9138226fc18f89c48b53114c00381210b5125ae033806112d326744d1831f133d257e090896a8b0701dc10380c10b051a1e18f89868b530184503897a800f001c2d48067024e048451045a9800e28f22bac1df0115001e19183210bde0dfc229806700ca018402b868702a215d43768b0b096e13040ec8b1f08be03140e08007000115d62298321064604842d4857514b5185e20c86170b191a1e0318a7d02422842229c02100260c1c229812113b217bc343845312d2257a0fac0b101420b3c12384bf03e925a651382f70aea25a2167c2cf186d25a60938a2492bf01841bf806312f625a44b9835106be05444bc895f00c201944b78057096e13044be89711966177c35249d98d0e114c191806113b125ce03b807d12be0d644bc468788a6019c343812714411a1e09084528d0716e412f445380c2114c4b982f7078a130435a86830d161a1c2898401143125ce4b98a51023a2b624b9ca3d00c20c8c229c45312e528f60338453149928ee27684e707b1000606281c1040e16745db8563000201b251cc325129128de1068bc2946b077c31f8bf100d928be0508013012128b60508013011d289e010801309e20c2a4fbc5ad0b9d278e56f832315c527560df8b008bdf114c2f749778c8e2e945c845ef8bde275403389f714be019c0308977140e019451b83c513c628b2511c1d7056a0a2a50cc6470c020f0a4fbc5ef13aa0184033897700ca28dc2608a0f148d27564ea83210bde27dc2d480650aea13045198a43141f070434349f786420c8c52d89f7078a28ba4fbc0651476278e0df868693ab01844f145ef80c217bc4ea89e392e62766093896a800b17842ef858b0afa001407e49d58bde0184090811d133119ee1f6813a8bdf17bc09089f68c3b2e9412f45ef801617bc0328067146e297c2608a47038218722f7c9f7001617ba30ec9e30d1517be19085a90aea296c0328a3b078a28bc0df861c8b53008400984f10616))) (q (q (ReplayFast.packedGroup 6 0x4c45e9497989fa0a4c29a49778a9615024b9c0f517bd25ae0be8c2492cb146466249638a0211d24b0cb970a6917662868647174a18042ec46ed83060bdc22c46eb94e6144a373c55d17211b965ed85128dc7188431886471706318236acc6d0d691b365cf80f5031a1b1e30e86468d6b0ec416546af876e13ba2bcc0c90af11a962098bb28c93192415e46198c121862306cb830c191a8e00d819c8d2f2dec289468f97a605f45ea45c38b863092345c97716a919ee12580f50d2d19de62d8b548ce70c0c0ca84588b7f16fc2e3467182aa02ea32ac24100c918fe07a825e8c6b03d42f8c3c30d92097a2f7c0070d99039607280f682cf05540b345d998ea0efa2cfc24d1729166628a84f517c9163606386d48b0713f45ac4003818e000a2bac0770d4915c61bb86548aa300ec2ba452f881a14ba2a7c21d194d018e1b88062803f057c00f453f82be19ea24cc54d197511860628cac88a70a4c31b415982b2311a221c0bf0c7d0a7e2a5829e878b152434c432d808a167a170c22116c10b3e03c807b17a50afe28c8634853f0a7c35542638312122c6454231843606e20f9c029002e06720ecc39502c214fc21441b1883e317a0d5c05101ed064607a884e8207227c17f88848197032c62040f188ae05cc0cd40b387fe2eaa050c443005d015e27a805680cb1534261406385c20d04196406188d20e4a00fc38d07da10a2009c445066a1202008c033018a01b2005c5df0629001e008801f0016018c0308127000e0c844bf4007803e049c03180610022002c003897f024e018c1918a6f0066018c05980a100ca0eb4093833f01e225cc53389dd09820f1405f8a6914ca070c0ef8207002503c6031812714d502c618f89d0815f0ff41d883bc80af2ec429940218ad617da009c5710ae9004600f81910022018403289e48023002c003801f032203c405780b1024e00840098307067e0dcc070806100ae268403e82e3078a264401f816b002217c419740b1824e01844d180b1024e130408141a7993610c2081c06500c2264c0438061132e2684656820706f2040c0a4814f1312266c00e8caa8207015c043807701c2018400e810304c6266c6558a568163049c03080b112e6258a058c12700c2268a057c0f10042004c18380f1034e064400f812700c20cfc1ab8359035606c44d1800701e2289c0c8801f024e030c01c82cf016202bc0508061003a091c0eb808b04fe04d42b982610aaa12620d8c191003e049c0308962835703c41ac833f034e064400f81270016001c0578061003a268c4cb896306e603240d581510292269433d8988835700e403080651326081c02b865903be0f144c841a786a206aa078c191003e049c003800b034e06c40ec81f301e107d626f84db07b107ce0f98061117608c415f8525016602c405780a1075a12dc1aa89a7070207d423085ef07da0abc1358540846302cc05083ad06a6303a0f9c06103e60b7c1188381096e269a0f9c061133903c60058191036207640d3801f024e001c03080f103e60de4171899d04630384032806100ae01044c989971336081c0a78b4b04c6040c2c38cad0aa2114c0b5899517f226420f9c061134103c60c8801f024e01844d0801f001606440938007016202bc050806100260de417181f3057e03c41188091067e0aa4130856b0b0e12665df898881e3049c057801d026a03c222ec19708b107ce00f81910362049c00380b3014201840f983ad06d610342308a5683eb01840328993132e262465682070292276a0f9c0b3014201841d683611176303a0ecc07900ee02bc030801d03b204d44b041d980f201f40508061002608c40488355131d06c60c8801f024e25aa0d7c5490a81069e0c8801f024e13044b54191803e049c0058007064206440d38973035e130456641af80ca25cc56180b30142015c0628bc9040e158c1d684b706aa2b9c570823118a2052454a41a78322002c19080070066007c0938065034e2b0c4f583c5035602fc559833f09822afc0e18a34834f06442608191003e002c00381a703560d4409381b1006603844f781af078a2ada0d8c03301c22f242b181b113f20f1403e82e30a9e27a20d8c0e11792158c2c28b4b006600740d7813d078a2ae46558a8a834f002c1908007003e049c0708acd1792070410385630b0a17a434582bb16962ecc5728adb0d1e14fc5738381093106460058007003e049c0c883210646069c01980e100ce01944f18ac7036227ec1e281af157906c60d883c5157906c60328ac70066015c0b58a2f06b207d45768ad100fa0b8c64a8bc8835f05ac0df8077017e2ffc2b18585177a153c07e8313013206c20c8c0070016007c19183210066049c070806700ca015c010801313c62b1c0c883c5060e27ec55e835700ee02fc5ff816b19922bb20d3ca27129903c60308a56812f1524296401f8016001c03180610026007c04b898101c203c44e2831f06e626fc0d3815103b226d40d78039007e25940f989a8835f160c22e8061012e001c031898101c203c44e2800b06e60c7c4df81a702a206bc2c380651356015c1e289a902d6154417189c306b225940618a49176d160e030809701e22714005831f137e14f60108013060d117604b8061001603c44e2831f137e01dc33b8965067e28ba0ecc06100c6260403289ab0042004c10380c9176e) (ReplayFast.packedGroup 6 0x322e28184270a89157e14b84f91776157c5cf4c87872a0e346214bbb83522eea538c149029a29c24d1c0c50192268a4bfc14912fd293e27a848b149d2a862098aa098ef1dc40c686f496b30a5c1288282952310fc5ac49f1952227c263ac49b18851b3e27f81a90d9d2aae2098b570c122aac2994a958812188247cc8f9027a23224faca95027a27d2548c13d152131b60c681870ecd314601a8c5098bb00d40374c5782fe0752184c38d0d6d0bae175830896ff05fc5bf4c51838601b2626c03100dd311e12882849883057c09a417982f208840da4c3f866e312a26ac2290371110626a84c70881135626a850e987b10242ec49e7818a279c038419f80aa067a61bc4050d1130d665e85b2983b140c2a0841f18370e3419e4c0593b2127c2404bf9893e120a0b1c163053a0b4a2c0c289048216025fac055164d2fce0a88558858f0de41718314830307540c0848085830b1c160852c97db10e42414bc7978e17425f3c49d09052f6653f842c97a310042ec4bcd851e2efa5e4c32b09012f1e2e28bbe978703d45c84bbf849a0a125ddc25104c92ed620483c28d9f09441478264800f001c3674bb1893a31c2001c37300050bc620882f0946b102451a455181821542002c05b00092956192803700dd192e03c864a94a7294c0f2c51b03c6079452a4a538c4218c42e88b8314a60af2336c42b0cda16ca259c5010966150a5c6c0f50b9d12962528c5c81670efc5c680b285470a8c15080ba954b2a945494bab882618da5d0c48305c211d25cec07f010a0daa5cbc081010a0fd257fcae315fd2e5613584ee970b0a442ae4b7b87620f025bcc38507592c7658e8846887b2c240df89bc803310f400c4b6d8872116254fc50b153d2d862488961852225845ea4b5f894208642614b47849a2d1a0c5c18b17a92d6624d8482969b072c61246af8a0e1aba117c291045d2c9e0428b26968f0a441424b4195c61a4e1d986929673306c1f9421f81722ce210cc219043e120a59fc21903a92a8e0518aa2967b02d45dd4b39814e091a59ac0a501720eb42614b3382ba04ea594c02918992c9e173802e96430b9c4ec833c80330064016899a963f090410042f186f60bc2179c2f306791b561fd86d48abb157412c4b1d90460a3c3f74a9385220ae2117ca93045d05ce21c8c71090e05cc57e4aeb867631c24ddc9bb164e0c845944acd8e6a1d441cf873c936b2b34575471985221ea2385c03300dd1c2638c87090e1526a657e8c708dd326d44d486e915e107160c381c49607061c5ea4b0190720a44409474d8e8e02bc3a642af814a028c1574aff8a161aba57ec4870942075257bc7ed17c92b8e1298af687930f541e484ee936b2b8c4da4af784aa00ba577c38907591c6614982970e312bb611481b6800301740004ae788062b9a575c7f9052e1ef2573c39f08612b9608b867504e52b8e0e181bd13550ede28583b704aa13ba570c41100ad14e629c8ca91152104c4574adf849a1baa56dcbd510292b66086827295a30a4414149b5960e1ba44da4acf8fea0a5c3db4acd85260a443d9410f821e31ea563c83f082621024b5cbd5052225aa562c24d04961eba362c6c5173d2a1e0d48b78950b1d440d488ae93072a1c4c183231509293e0c78a4e9587029405182b0957b063c3d24abb8fda143255cc21d05612ad614982b6951f2a3c32b49e193c214d22c0c54d05b111062c0844e8143141c27784410141136612584fd09b12ac62a48542955f15243554aad8d920f02507c18f141d29060c68a40955713243194aa985fa02ba552cc8d04b52a8e05b83ac953f0ed42774a9788ee227a547c60907c104461cc8110950709f463b4a8187c229fe20885448ddb10441e2443388661bb253ecb7d0a1929e61d8863284f3043413c4307803200b41834a758992321a535ca6b0b72096426884cb17c929ce1d88cc08fb313e427b87d8845f08bc15b4a6f914a0ec444b47ed89ea13e427b87ec94db01f464c4a6b8ca2315a534c4f1012d299e5cb825a94cb061c12c4a5d83062e9a52cc18713c9295e3108a558ba20af2524ca490289294e0ef825e8dc71b8c26284d117ad293e26a8b9e8b03132c2c049d1968e2d3419089d08d8f1b1c2894a498b26165c5c1851f09a2096a523c405027d1c060c7818d0e011c160c7818d0e09291620283ff1149290e1cf842a9483063c37f488789ea13dc443474f830e1d3a51fc405081621ea51ec405081621fa51ac3ff080a222a517c491045a130a516cb7d173d289e5fa8b9e944b122c31046f7831e063437b4a21836a11d250cc0550615284620489a68dc31b841e14a0f831a1c1a505c01917cd281e2da8629191527ee202889489ab191c5d2825909aa2d7a4cfc99f16a927e61cc8491098527be026809293cb092c12c46838d06147a17ac02d00360bd222ec22d17410bd617a82e708b9266e18384588c5b1024202840b10dd024602680908c5718ac31685b90c0a266c12e49dd845a07e2373c2930dcd266e26b83c08d0303d4340899a93b7060c12c49d9870a0e3c26149c7831a322a4e1c087040126ce63a83c0934f03d42ecc6810bb1269607a8c6893431f4c14988908c4f189c227499f849629ca13bc12704ed26762e7825b04961ec24cdc6c70a19265612486ea931f13242d949878a0613ba368c0070da12606149867692fb)) (q (ReplayFast.packedGroup 6 0x2e9a09cc1350272057c1f74635881218d2414c49d053d1fde5e285448f770a3c14b8828899b0e1419e444d8c6213342264789893a1bc62818ab08db326d43f746b990ee12343cc41ff890e07fc1c786b88d9700b40ea822500251aee223856e8d431a8435d8997037e2afa35dc1c3037a264a350cab713220704559419b8052005c0cd464382c2170231cc18d0de118462508c288bd3148c1b645a983f60804295847f06d1169e0af813a8b372bb424142d584820b52175cc7105d612021e1c40901ea262c1e1457f89222fb22b7c337090d023e04780d106c915962048405112d153e1ba81530b3914fe1158ca48a770ccc621453993a6049c4eb4071864601c224bc2e500c1124e31c849288e714ec277447188e211cc277446f8a82138c240421786ee085c2be4005800a0c5220cc31f18550e6e0628c5080e3031c038439181920e9a1b7ca0b00e5084610885a68637152405d84a5182e1aea18bc53509ea14e213bc48b04ed0b7e44e85d9116909de2448788842b32f441a41f387a20f1c27741b3936a2c720b5c7bb052e1fda0aac0f51071046e2a48c8a81ff27c450d40fb81f62bcc1048af481f708141078af8803b007403f88bb024e007445f807f82520494483406989e215fa011c47508f1007603f801d11a6049c464401d81f6031c0118069006a01bc2b2856103ae2e6c01e833f01fe008c0eb80fb018e01a401a806f0aca158401e8b9b0ac614a40c181ff00b200740aa816b01ee046c029890a82d7008c0eb80fb018e2e6c19f8069006a01bc2b28561007a13c418288e482ab01dc093890f11f214fc655891312120dd40a9847f0b3a085c48a40ff89e20c1449e40fb89820b7a011c4c105be13c423c84b900d2031c19180fb004613c423c8bff01fe11bc084c93f020b049c48640ff924e049c481402386460c9427881d70ac61594308856108860cfc1cf839b06860c144a5894907162da403383cb00460f6c4a78147083103ee22d88dd11b211bc46781bf17fe166c36c40ef952211e2034c0ef03ce01a2077c0fb00fe232c07f80bf0482075c5cd833f01de13c412183430692248448e82e7061a014c470813d02ce23ea07fc07f119602fc03b852903fe016429384f1048608b40eb8479098212e40d98925064a0c8c1bb891d123e16a4182846f067e0da448b8443071608542b78c0d028e1672010c0210749026602784f1013103ee11681b281df12e448084dd03ce120a06fc05301ed02661738cb680ff07ac034c4dd0972120a011c4f10a52090c6058c0d00fe1a8200ec01d0242007408e8906803b08ec014801d09c2137c08280ef02ba136c12080ff00d20554095827f04f606dc0af846f18f9007608484f103e603fc11d801d0046302c13b83170056005c04c892306de13c426d84df061624741928a550ada17f41d2834112420e341c583d88133138426f80ef0482037c27880ff047600740118c0b04ee0c5c015801700520e44185836f09e208b425c84790a9e02642b18c5d17fe2954191892908de252204cc4f108f2116c1b785850bd205ac321831b08b6137426d8a2104c203ec04c8151029e125c5d986cb064628e2365c4f110ca063439a464388b6254449689ed08de25520b5cbbd0b0a06fc5a5816b0db228dc1308947191e24ba2a7c45b11ee23bc3658a5508de158c4748bbd037e1b621c8c0ff047600740118c0b04ee0c5c015801711ea153c2b1836f00b213c4185894d097211e44ae845b13da254c1c5839108de255c4ad892b02a20854657454f81fe00ac00b84f118ba2ffc495830b08f211bc4a6832112a50c5e06382df9222049c4a04277803a008c26d84df0c86304408483d881ff005c121807301fd041e0c6875081ff03fc26088c481ff005c01584f1061609dc45d8241118212e4463837719be041c45c826101be13c423c845b0a9e230c16f83170bc2162c07f454f820e007401184db09c211bc13d831b0a9d09de45d8241002e337c083802b09e2136c270830b08f2230418f88c308de09da66fc27f117d33762bb83a4921f0d0c4874cdb976e0014006831498d70ec463583de8f5f0a4414987ae99b310a405480ba98cb03b409a471985261c625c5c7dd102a0a3c41d472d8dee1cb2184c35707ce0c220cfc30b005a067a59cc0f518c92a9620484050dad2a2e27d8c7e815302b4054808501022ce21f2cb8b07c9284e1268aa493d327a4545813d1425335e202851914ad27ae09e89ea99ab0214041848699a700b4015825699a31014204880c999f10144194ccd8a3a323240bc3ff080a205a41ec40507fe20f2665c083010a309a4f0c41f16e1093e14889e1152503ce12780f304b533262028620998f0a445e38a9299872fc422148f1882231ba475c33309011b2e47588f111de031c4f64025804a020c00a807f0d9601d2660c4890881246607080fe91d723d426088ea8367248c260891882d705ac0df81b2997b0a44407479d86b231223a7c7010e9e1e72136c48b04d932ee0b08c96996f0d641864cb386be3122658c14f0ab132b60638a54994f03d44294c9b884a1aea64cc0f5112d320607a889e96a7063436249dd887e12a424142b7851e2d4c15b81cb13b931962048b9298270934609426d831e11020dacc8118c905ee277847502f6089c13681b4992b04c431e4c8d831a110257fcaff005d) (q (ReplayFast.packedGroup 6 0x50414481b1042616620a0c141080a14ac1d9806707e210444af852b00ce30640a0840b066e20120a0c1b10b31019e0d8812d00ce10440d381410b320a2420284091066334433e8beb168d050610a814108bb10142048898828308542f8806708220a2410a81b10a3205043448842828304b40d8851913fe060c62a81cb0cba16540a08a57010e07ee11681fa834f019c20882150362069c4588823068f101428c8688834f019c208812d051206c428a827b198e2104202824d034d09ee61b881a83e705542e7417f9046228c099c51904f5019e09983b30a560fbc0ad83d905da0e2c033812d036219fc232806102fe144c32385c503e616646688bd30396120a0f9c2150be208540d883b30a562e5c28c82d7147a14bc4cb8c8d080a1d4a0bfc2890a520ecc23682150492018409681b10a4a15940bf81a78a2a195c3338b3910722d1c409417f9162211c41184050a32335c22e81a682670ecc295815b07b214a41a381330cfe10fc0f9825702fe2a42329c6530f661b645df46538ca618ec5e688468ca7208c13387f8868f0ecc29583ef02b60f642948346886f063441a42ef84260a44668427b881203d466242138812333a0f6caed04f507a6177846c836307b410981e9084206c42948479076610fc61f8c650d2507b621b821303d210440f6888110fa21cc42482fd13ae2eba21bc437042611e221bc1e90a5610440d8821503da0ecc1448529087e0edc349813904920cdc238868d09ea257c5eb80f51005084e0f4852b036208540f682890a52084c1d9833708720edc09c4213886e21cc07a8212886f11c436784110ca610dc443850d0c8a193c5ab861f0cfa2ebc43f46538d26144c32986470ca2060c30085d708b22a4c17b88fb10e91b9e40483c310e51b3e50888028d1b284443a4653849226544448809170a20ba238ca1110550d365ee8b4683d30d340d883b30a560fbc19b8c5f02b631ec28585250cfe126c548847103d2319455184c288e314a4238827a8a7b28443a1434d83620ecc2958c5f02b631ec1f7852902ba0d1e6328652850323e45cf8154842b0ecc29585290a4a107c4f0828113d906c6144852b0a4a0d1c20f821503610d1e28e82890a7a0d1c1a6828f05222e2c07a85d90db10d36144853d049a0d1c28e83b30a560ae42e885d5174a171430f825b177e04b41f88411085a03d444c834d0fa916fe4818b9e868f0a2429e824d0d1a211c3de8155136a16fc20883468b7f0a240aa87bd049a14ac62f812d0b7e311a346c2890a7a14ac1d9868d14221eda346c4f90a1a27dc323864511f217145ab82970c76264c31b453d8a3a14f43fa80f50bb21fe229ec51d0a7a03d42ec868d104514f629e87ac8d1b1b9c3d685d90f6517c640a8a11104514f640a898110250d364648452868f299c31b42299786203a10ac5030a8a05743fb4213901220bc5098888841f084c1078b0483772d440dd822917d907b610a853d03da0d1c28e89a6868f14a421c8b6d030627c2140c47b07dd07b610a853d08ee0a2429282811072227c409899116da228c0c181ed09f62d845f64281842a0a043ff843905f22092140c53d042a11dc28e852b0a5214944c88b6d0306301c0f68bed092212dc07a88e10be216bc2db8347069a0be45ab85951406050c434886d050232a229ec215067e0ecc144852b0a4a0bdc5bb83070a7a04e45fa8b2708ee012421c8991061e1b3c3468811104b14a407a88fb0c0e16e412d8b9104921a4c3d94811842a14ac14486cf07861a3621c8a97114613ec144883910260a443a288c9051214ac29a85b309221044241868d03d232d413f86e88d9f0ecc50885130c8a193c32885bb0c3e175c36787f5102a1c74408882518be056c63d87ad04962a1a412c411175e2032367c82515261d1c45086cf0fba1a342088baf113120963958825106e20ec2af87b70d1a1044461883293e3267c2898647174a2f5412c87ad04921a4a4f6c3b3083e06c42818545130e25760ae8c6485bf274c33f421589120a24292899105be257410a80f51135257607a8834842b122407a889d042a316c5cf42df8912147416f851d091225745ef889b115a219417c839f0862275e5cc88fa93a70f3c0ad8c5e932f284444e4993825a31ca4c8c49d13c125764078a11103d256e2128c9c827304e41fa495587fa31aa26cc51509b1050e2048142929f10140a0467986f219e220cc37308310dbe2a48c5281ab03541b7494b817e31324a3c241183d058e13e8162927b140c64d492f81a232ca496c12715c91a062048680924b0a2458f492187fa29ca30bc6170ab1245e0668c489223287459d490f844e06e20dac40305fe06d2486ca7517c913fe27f8bba853f128c14f466d882619b2462c241118a2c7a484c3ff02622a3a33bc28f0ced240e5f48a9285ab0a242a682d491f703d45da419f80aa067a0d6c0f5081204fa080c0bf006201b42b185850bb601dc02c815106fe0aec5d1800d020206b418c48f981ea20ea47bcb29035523a666982ee91c3093412e457986ee15e246ec2970ee5234e20f88cf876631ba1d2c3730749232e2b784e9187d232633788c78bae2a4a462c19917f60672461c403148514be278867316810e761ce84151459023e21c856f16da14bc02681ef011d1296151811b094922d623584d4896312c42a0487789ee) (ReplayFast.packedGroup 6 0x7ee1c6854903f6122c140878083f707ec1d886830c622f6c5d68b5508de1a0c32e861f093a0f842a483c50a8214143e1446f8d0621843768908871b152442f82818262195c140431b86361b420fdcca703f50c6e0038549093a32fc40b8823071a130c1d583531866120423781d109c60c6c0b0836e904700ec2964817800e32fc24e854909b6137400e836f0a822f9c60284c302c2088c601481188222eb41e2885a900b31d423c438d800e090c23c83c50b8231d4548838d19751fde0e5868e8ea710fc5d046d994221ffa356cc330d5a2f9a368c47902f7001c1e285c102c2128c2808549087e31d45488c8716d20bcc19e8c9712c62e840bd801b048601a42948c010985139621f8c75190e2da419e802d144112be271836e85e7139417983eb095d0b7614482dc8127024c0ee804d16d91b262a489908d8f001c5a446c1881a14b2356c445183515fe0e5857e8d0714643ff8a110a321fea2f7c321163110060c1899e800f1b4400385ef0802269a33fca3112e206fc515467986422ba204ac09500dd06d624481b48ce32a742748c6e8cc7126c23c411b854e046a252c4a505461bc232fc3430885020604086708cb3196450680c91409196606080c31645002601d8200800b336c00480048aef13bc1f5c3eb071a0bca1b8c37106860e8c2bb808a8c672a7c57f43bb87760ee401743a781f229c40a88a9883570ddc1d340df8356037c22c461986c631220cec04d0339083628a8519104505be0b7820d039917764bf8988888f111c0e984828b63102407a86828a7f01e432f42db8a560b6c16e81650a7d04461b2811118dd16a618784848a8b138c24144cb95c62e520e4c07b040a15f20d8c6790bba0b1a0d6cbe1039105f60be8881091a1e820bec48b09121e1a0aac4b917d9019e19b8c42807700ec0338155035a206c5228897114a04c429280f5171a05f42d785b70fc6182433385950a1606c20d6c03b00ce055429285a901ea06b440c86190b6e2e9430f85d114260ae4455828d0a060f842a241ad8b5203d42658155035a04c401d85a901ea14945c887b30a16190430386010bae186c15c828d0b6106b62d480f50076019c0d685931706180c3208619971a20622ecc4fb082616ca2d8cbaf190610442a288228b53055401d8067111e204c098867f198e0a343c488a282ab00ec033828902aa1fe2265c6c90c810d2e2e2860b050a135c31942e58b8e180c32041fb8762146463441f18c3e320a0becb9102fa2f320d8cbbf168e291c14688b1114a29bc540414b865631d20a0c1f103ee11646448486827f140c172895b063900ee01d81fb0b6100ee0fd803b00ce205c2ec880c807700ec033881703f60a240a0403b80ce205c0fd803b057a19242e884cb13bd00ee0d88209045a1b8c29281d70a261b1c323864f0306164430f813f028a2ebc218814b010e00ec060839906ea0d2c32c86ad0b52130a2cfc719100113262a2861f07c310445d7434d8952310a140ca790c322eba10ac0d3178107ee14481fb042a03d43db850b0cc6019c41881310d861b041a6852905020ebc264843907c21b6427782e715c619cc60d8b6918f90f8661381cb0b3d0a0614481fb01ea08543db850b0cc6019c4188131106620f429287f70c36191c14087530b92183c1f08411093a15023a9c131177e0a343a9842c85030a2414047f78b8a182c5df83e1051a1d4e20884130a8a20ea36cc45903062b7a1a6c0f5051207ec0338663106a20c4098872b031a2d4c31e867d107507ee07a834d00ce28d433182150a4a16fc0fd87d31122142c289869b0c9e0a3430f8bd883f7198c1a68131049a144c37586470ca2060c2c885c50bae253c14382bd010e07ea1a6c66300ce0d3407a813111150d3607a866300ce28d436c828d069a093410a852511161f5444c850b0a8a10443a085130dd6191c0c685c50c16224c14383e30dcb072c1958c268db32efc37285c68cff2f1c15c467d851a1e22331c0f50512198c10a83470cfa019c405880d0a4a144c327869b0c3e0a3464186ab04f519f6248806710160a24331880d042a0d1c28585250a261914327869b16ae187c1468aa1175e29fc13d421589f2143c10a82890cc619442eb82b904ce0a343c4827a8cc703d43fa421581ea0a2433b852500ce13e4286864f0c3e20f44198831085a320c10a8657893a10445b8438f871e0cf2329cbc30e39157e07a888e83f7072c0fd453783a21212236c27b04bd119607a895482ab20e441f815502fd0d1e07a87ac84f703d440a4215907623e40bf41f396ee037a089c0bf022506c615c85d10ba62e945ed8c6082ff262c32040b387fa0ec407a80b2828317643fa41338a322f8a033c0670a16141c27982890362050410a81330a2a085429584050c42195c2e8866702fe14dc2088c5f025a2bdc329417f8a2a2bdc4da414180ce142c0d882150a0e04cc28a8ac502822ce4406414180ce142c56281b1042a141c09985151672019c28581b1042a141c0998897112a1f542af8740826704cc40e8899158a146459c413382fe04cc28c85f08267101457b406783620ecc295806707e210440a0821503e62074099889883e70d1c2f841a78a320a3c331414180ce050429583b307e20a240d884110a2a159413d81a7052214dc2648689134a225a0d3c5150aca18c45c181f28283))))) (q (q (q (ReplayFast.packedGroup 6 0x2db413f88d50fda1434323860116ee07740bc82f7087218b443c8739043e1ba402482ea843f12fc25c821e8e731ce42468a110df91ce639b80af0e71235624e854913c2087a43ccaf70b32145c46a887901121e6a288c4c50a21262e20883e71315264625a84bf18e23224100498b80ae12446384731991231c238bc6510bae191c2e287170e4e0adc39842eb860e0baa4c4c83b17de1e5210fcc711312130c10f86b6931312dc5b28c708e3f1c74057871e8ebf1224245875e930b122424586fa900f201c24687708e4313d428a8b9f17ca191c3818a2509121bea0aacb3f02a91c0e381848d0e7510f621e8afa8c2f054430b41d597da31c40ea80b90d6d1ab60e981fe87b304641ec44b3893a152428184b30f1106d638e8721036a1c6a259c7190d5a1502150c54b054212ca11dc0a50476088c3e181fd06c2130a34cc50109520d3434c8b72930713ac273871903a22f9a488cc9f0032075234cc3e712ed15de280843f0d3215dc1a648879376244444348f18766261a464c4051159220e11689c29087102c44247e591e225d238cc549093a1c641b7454793ea287a09dcb330276057c2a34719985a1502038c03500e11b1e308848284ef09dc44140839192020c3638719005d1ebe421897482d71f943d7816a92ff072c09688ca9107220c24687a292d318c4267897e8cf325a44f183250cf10e5e4d0883086670ccc1cb4979861e2f2c2404843805204e21c9c30f072600b44c1481d933225e456a46cb888a1b2c4b747e5903a210c14787e4930711144ba497f8a2a145c448497b8faa0a4c419487190e212242458784910325ec440889a90e31e3c24688708f5b2e2c567829105261eb2440c2f905fa22024bdc2fb05fa21ca4bcc32115ad0e4e18e8393061e02e4210497595fa1202175c6ed15fa0baa4b8c3570a5918ce66a863292df0cd4243487b91260be443d496d85f60bf443749638e82104c39f495f82c20aca357c0a3056506fe0df8a60814310fc35780a1005d256e187839318e1253e50b8a5b0642297a496c37f06ea2732488c32506462c92486c97512f506f64b681bd12dd2146015830a837f27a40df885091e32fe419e417982f222d45f646dd91e226aa343c9830dba1a1c4c2490995222fb423c48f1961a0c8c58840b1939602c44e748c98906121404286c68473081c11c48a586a62de211cc0c5038201b611c8bfd00d917be2f788a4918b16643a348a5936226b418f89ae8bdf17bc1928323162d17be2f78b1a914300cc0188538910f26dc18f89b88dbb0c941908a888d2f244434b86dd13891a5e4fe831f137d189634b8ae6889b143c3238bdb0c4a11321e0c4d3078121fe3ca8a590e8d21d61968c21040121560c689e4884f06e426a82270de110962138424835707ec42a40c9819206aa0aec15d026d219e0fd886683ff07fc2414579841615e2434c51913fd2186205888290bf14940fc485b881227ea42cc24b1021215e2138b708f6b0a243da894690a328544f58a8c909f102420287d4909b102420587c88f8310243e0482d881620b2425c4050812224a41ec409080a1d02408c40901ea1b823fdc0cd03f9133e48684cf07791c2638485348f8f0acc16c47c38f6a07e20dbccb5036d129e0468368854b0a942538aae8f83102c39b41b7836e086c0fc47bb89e210e41db459b82c210a214ec82b091a1dda139ccb50b35042e13e829d021609ca3dac09103f91c361d583a901751ad6508878e88430604242410f8766108408745a9851223120cec1f9033a07f22a2c01d16790fee27a83fb082629f21fec29d01750ed64bc8a2f156902861da80a08697092c52e414b852e2eac2098131069619a207ec0fd03f621b443287c50ffe218c429829704a2052c42e81fb10da0a5c42983b3080a2f0c1fe85af16ae23c431b43fd90ca1a0c42484891021052e27e86831756104c1d88669186a182c21a86b5029621a20b7c3fd07622ab42e7412f876630fa07ec7b50e1a13e45cf86470c8a17142dd87bb052e09442c182ad13e60994208863b16b203e4097854501fa1024202884c81fb05443418a2502de16942aa80fc8a8b17145ac81cb0c7612443e183b3152215142d483d88f771c343da8b9f0c8e2e945e187fa8f6b1c340fd867b10a91ea60e589468e1b07ec3e387c10e1a1ea238cc33b09011c365a9870c895b12ac25680ba8b3f167c3da859f0f761fc22cfc59f051e1c643e34825974a2c0a356c2230d59208e1228b8e9023147c2dc8a630e691f0e098885885bf107c16f46f9814a2daa212c425017512c62818425096112960c786f8810324f42524007800e02021ddc007077518ce003863285b7001c16d44cb800e132a050c007014114be003852e8c23001c30844a5800e12922c4c0070b111e060038bf48eff001c66c42a3800e0a8a376c007164d1b66003892c8da3001c5714675800e19d2353c00719451a260038c968cbb001c6054657800e313a2d8c00716dd12be0038b808177001c05d402f800e00ba237c48b031e16c216fc50305bd07ee36481fa87c328443fd438d8756091418dc49d00c907ee18d81fb10961fec42788530efa04c40c7824d10ee18f435388508503001c1688241093a205c0328b7307560ea41a982a3095e12020fdc6d9063628d434181fb10b221743bf88570916332432388110d11) (ReplayFast.packedGroup 6 0x1664161889c856f0b5c0998083147e269c099808310e21f5c01d84f90a1e191c32885c50bae0adc40742d781fe020c099882d05ad0ba601d828a85af269c41a41ff8ba2174c288862082670b5c31681ff026603fc346850506de0a344d3869b10550b5e0ff80ff173e19442eb82d715261b3a172c0f504be112c4d942d7905625cc3f941ff8816122464682e505fe1c7428c82d682670bac17482f3026603fc13f818d191a246c0ff854913061eac2bb824d10ee1f3217dc45b08f10bce17582e905e604cc3e842f385d20bac5cf8647174a21541748b530f550bae2448c8d05d30ba438780ff0e5219dc38d42e98816122417282ff05f61c443418be285cb113426384c50d390b6e125851517250b0e07a86e285631534411429d888a25ba10fc49b09c9086629182da828310e40a041e58a3a0792108c2410f69077607a82e4836b05941694133831a267a07fc1b501fe127449282d10caa034404040ff836a20a407f8083042207743e0813282f71b240bd421183fe3232099c26d0dea04cc37941ff83fe1a443af40ff836a20a40418a3f01fe077439181330e2503fe0418a3f01fe13e43e5876718da1ec4246886881ff020c1088a3f17ca03fc28c87708423201c287824d0c8e2e945328218834b069410841b5836a087c346829d04e728443a3421f836a020c4cb41b5843e06d42cc8c8d0f8106d610f8489173e191c5d284f5056209cc5c681b484e70634340421f973e191c2e28083043e24940658947039609cc13e82c284e7251c0e582d504e60a346128722858728444078b590fad0ac64018b530e6d0abe05286af05b10aae55089f907f509de24882c284e724944a382410a9a0b5424c86e9019a19d465a84671809087e0418273043e09dc1368c8d0e0d0a762448c8c843f09cc041821f191a1b344384273810609cc3d18757030e09dc4308a6a84e7020c35a808304e62e7c3238ba509ea145451f8be510e2061c31f42738e761d0c2038720843f1f0439042198f1e2f0c3b341ff90aa1d7a0f9c96d10f507764c2870283ab2844438408388ee020a0dfc0c306e103b62488bc8815720544be88908107020c5b680ab0872332c01d8991003209cc4bc88750d7e103c36483b3021e31f420e898b06121974243820103a2195c50886a10e8d02ae5b680ed11aa02ac5b682f7087203b40418979051a10e466584f10a1604340df84ed18f62dfc15785b117d906fe285869309de0ebc31685130c8e2f6c3008969077a1a6c14e40ab8156020c09ac50506dd02ae5b68439003225e41398b6d08722ddc1758049003607cc00c82f70126020c56c81d5021e04d409381bf015506ee277816b85e612020aac0a501720eb403240ed810603b423b8b6d03e606ec5bb83070872332c04182730a9a0774175815512ea01246028b21021605ac4e9812a82d7153432d816502d50776207808308722db4183897912ea0c241f48c7c837709f4041416b8c22130a076c43916da13c44928917009e12642c0899b04d209ac17440ab8f82144c07686470c0221e2041c1bb03fe1f2438884770fb2020c5b6816b03ba1d8424681870112233405587d483ff11dc0dd87d90a1a191c0418b6d02d607fc10c840b05ee10e42f98ba50a9a166443f849d02261204195834f07322d7c48842198e6e0ed43c241ff8376020c5b6816b0e720ed43c2877d0c4a1e320ddc67b109a269a0b5c54d05120904492894703a23124497891701460c6c3e34113893a2fb207fc50f0c8e2e9452c8a65109a13445f240ed8b320b5c28c872681430a34612408381fe020c050803b16da13c44c886c0814303fc041827f01da2db401d887502f210e433982f7199613c40ff86ad0556072c0b580a10492144c32381130b8a180421e82830e3d05ae0bc827f16da13c43f689910a1a14b41ab82b118e103b65b6803b060210e43398ccb09e203b428181ff03a21c62089cb6d0c8e180417b88fb0f5903b619b8a9d0ade074c01783bb189631bc07684728203330c089408384322db407f82ab087213c410f83b300760c1c5bb825709de13cc2838979037609fc28689910c9e14b430f82b118e2020c64483e70092080411683c90c9211c40b58b09087a26f45968a091662040453d416b8b3e2b9c0b542b18c8a2d5c24884b904020cb437487090e2d087e07f8b6d09e200ec4c8840f0a5908662598b6d087213c41838b7704ae23c208fc15f017503fe23b843909e2087c07f8a9d081a12d4145852c81ff2db410f84cf04fe0bdc55d86470c8a19445d286010c162d5c2eb84530f3623ec0bc83e316da10e407f86e9167a086415887ad087903fe51a8bb9169e047c56180ff025a0e5a1f1c6f9170e049437443978fca1244638832b15a614c41f183968fcb2d5c18b8397155625ea3cdca3513120ef405784d714ca1e6a229c74d11f61cac388896308a5133e278849d18e20d5c1458096876b061c4cf41d5887225d40ea847f0fc9087e5b682f711aa1fb428686470ca218042eb821f076a18b4267859913110ed63e084cf1189087e10f8b6d04fe006446a87ed0a1a19442eb864516ae191c3008b7702f20bdc43c89930106012437484bf09820ed24c9cb6d05ee23543f6850d0c8e180443c86510bae19145ab84b7096a0ed65088989053a0ed43b0848d0f9121e628e8c850e731bf42468736843f)) (q (ReplayFast.packedGroup 6 0x37c109828919a220f412682f310b629942dc80e98ca22eb42b240df81be084c14480e9053e1172074ccd105e6159436281871079037e51180ab80760bca044cb8d0b5e182433385e30dca2f4a017c5d70b2e0af44418144804f20840138845005e1fac14782b90ba22e94055402f81120a3401788b70a0a009c4228549093a22bc2a0841105722a6c2ea4089805e04d445b402f804e21146408a12804f208401387eb011222dc14b84fd005e1d6412881d7115e227c5e185af16ae16ec33386370a6a09945ac84150349022644f80b30d9222a2017c103116613c464080270fd6227c45784050f4a10e4017888501261234044853901be039c074898705b622da017c8af080a009c3f586ef059622dc27e812f115200bc20986d50cd60cac1a7412f8872103419b83b30f5d040e64080270fd6092c45784050f4a122c55e810304ba22142dc851f0a2a145c45b88d31151040e205833f113e3204081825d0c5616dc2288605078100be1d8824b1706180c26c825d08662dea013c821005e221401387a5091a210c28c8177004e1e94410824d0959009e410824d005e09f401382d503960a3414185c7170602ae64085ce805f208401788a9113e32040bf402f805e1bbc055402f904200bc45987a5157a122c0ad81cb0d1e04b4098812f1151056e410829d11521aec465856f066e04b40ad84eb09c6121431e828d03d90a76410816f87fe21a2017c8210dde13c421c84b3076e05bc5b6808f030600bc454829d02621fda0b7c6ef05ee0c0444f8c810a5e05bc45444b38f4a1d644108187096614ac25d81cb0d1e04b409888a9066e306225dc7590f4a061c21c84ba89671d6441087a5030e10e425981cb0977309c2b7832b1152101c44f44b38eb220840c384f10d1e04c4454854d0d8112b653287588953115c18244a78e7a061c3c344a587da306a03dc07b186111f63828755030e1e82239cc9308e318045d28a9505cb1024172436986d20b5219ec29709fd02e65ea8800816f0cf405c80a7016d0da613f81650b0102de05b836888cf1dcc2468808805f06540c9802e88cb2284037445391ba1da2226c72f0e4a0a443ad444b8b020a241cb444588ee0c3a220c05f00fa0de42be443d8dee1cb40c3877886e312d42964365831a1292143c8a90fbe06a43a54189887a0cdc3ed81890fce0d2c613836500520ecc1b84189887a1da446987ef0a2a0a1c19b8c750fd610d4245818916ba0bf43e2443d91a61aa40544287880a1f8a0eec24d0262101c0ee832b050e072c613440781ea04c4470860d0bc506260c487148393191c322860b16ae03b2060c0c103910e9618f83a486a70d4c29643fb802e21421f1c5cd06790f260528c2e877b016402f89c087732c341bf8b12876b2944525831f149902c64e880b106460c945a243978ff61f0a1b8c40d066e04e21b4cc9f0d8d057e07a815f171219021b2c47d08fe26a21a7cc7f18e10d3621c8692869710e454e433586020c0c368433181ea227218dc0f50e890c2607a8792860f145428c877485ff12a43a942f3880a10243c642d785ae23840c1820103f2021c0e581450b1e309216bc5af0b6e199c2ca8c25028a072c04381fc856f253c48640a9807602a418d4027893205941084015802a009c1858b9c82c3152424e8cb906de15040b0870c84f712b429d4267866a00ba0ffc429179e23aa0eac02d0d45057e098892081571534144831a80eb075403a815f0156205c2a4849d00761e2442b809704760aa20afc07502be07fc13384f90d16143c13d88f90ca20a3c33041ff80ea2e7c32885d703fe0ae450887ac83ff2e7c3238ba500ea07fc50887ad0d4a20ca0afc1d501560adc054c337081a02a41d98331183231bc0af82d706d202343bf86110a6d0b5e25d85370e190ade0ea80ab081a02a401d831a84cf213c1a541ff90622f0c3dc40ab83aa02ac4698a3504da144c3238ba505e621542248549093a140c23c8541069a104419586fd08ca1bfa055c30900ea02ac28786510bae193c30f8a4f03fe0bfc50882670eed07fe0ea8449081a0cdc0ff836506d2013c185844507720ada0ffc07503fe0752140c4110ce107fe25e828b05ad02ae27a84f9060d01d603a81d505020754144854d05a20c6c0ff8a35069613e4055434b934e1f72055ca3503fe143c32389a70b8a2e9456d80ab03061ea218dc40d066e1b0426f84dd07de312c54e815f0942184438684a6861309b4184407580ea07fc0ea826d05960c265088794860f09b43b542cb893a0ac404040ed954203b416542ff8eca320c3b142f3934e1d820ffc54d03aa2e7c323851503fe0a2416b82f3146a1882179c1d50a9a07fc14482d7173e191c2e28ba50a3a0bcc4cf88550306251c0e58b590ca50bce120854d173e19145ab82eb134e0aac3ea42eb94221f4a16bc6c109be137415b41ff973e191c28a81ff0c4211042028700856f2a74637849115c107fe0ea848b03fe2e7c32385c5133e112463b8b590c76072c0968131119629020ffc4f50de618e43ae41d583aa13e41a580d083ab075450887c883ab03440c18cc082d7152465c413389d205aa068c08302660b5c51f80d103fe0bac33e82b881a3020c09982d7147e0adc0ea803b0b7a0bcc4d3889d054a152449e811b0cba02ec10080d119710bce5cf86510bae2a4c508880e85d7) (ReplayFast.packedGroup 6 0x28cc0708003161e0de403e800515de2c4c0a8800d176d001e0038063867e000c5878ac106860d0450089171615003626084b700c5001e4978b1080072b040038a0100060e141aa865a80072c440018b0b001a158c656806f824a26aa006c0031616176c2c2841900de2c32003c125010e01dc0188a33000a26ac05f813d154e00341c582ed07960f4c0038b1314ee080c0708151176e0e0c0308b14801b26ac0018b0b006228cc586812308ca158c2ed85851856026c1dc855902b5000e0068003140101be1e58b13007b00c451983d301150036002879c800700c45198003007a0f2c1e98b1314ee05442ac858b0ad2252c006400380062c441c283510cb62b02001c003001b01c44d5400395820b9c586809d018600c4519803900de15b42fe83730ac6176c18a800d0006045c53b40038006162c1b980e305762a9c5898c09094902761cc86dd00e30494560403d87962c4c04e838b000a01c45b483db007a0eb4588403d806228cc002837507a629dc30b83a1013e00f2038c38b000a0d441ac8b111402030c1ba809f14ee2d3c038409f80ee00c4519800501c205445db8203000e2b0204ec03114662a9c04e8359027a280204ec30f08ee0c12045cbf314ed01c61e986dc80c72c541058b0680b711e4260805a807b31245004031823a2b02010c1df0201003e1e98a76800b2b0405380a3014a195c06c8a01160e0084002400b827a2a9a002c00b0ae6028c05280a70cae280406989ab006200140bb8b11017a00f432f808b16162c3c19f86b68017028c05280a70cae280406989ab0206003a002c005001613b40bb8b1100c62a9c1f8852b081a0334500813d158228cc06980d9160e01c402880530dd22bc41008b0b03be0d2437d40718016018c55380cd140204f451980e701ed018e00580a318c9008600584e709da029449381d703b60082002c005161605dc58883cb161a029c05180a51582195c5008349018100160bb8b11000a0ddc1b981d31629008662b8b04800b002c0bb8b11000a0f2c1e78b0d14ee07b44d580030b16038c4ae8aa6800b2c2404f80a7014a2b043538b070412040c05e83cb079e2c3453b814f0009002e0f680cd140205dc5888021161a002c08180a70146029404f8ac10d4e01c403180c11616027422b8b0f03f610a41ed81b0818305dc58880bd074a17e42ef841880c72c1c578806317e2154204ec2e708ae2862038c09f014e002c0528021161a033456086a7140205dc588833f06860d245878b0b05ce01c42b3827100c501c619f800b019a28040bb8b1106862c3c1a48b0b05ce129455383eb013e029c0528021161a2b043538b0706e6017c49383cd079e13bc53b847b029215d458a405b88ae1ba2010c3cb0017029c493805b00162c341e883c703d1002e05180a5014e05dc5888b131582195c50080d3135600c406c8b07020600845878071067e0d240058b0b162a0b9c105809d13ce09c4374409d96220d245858b0703ae077c0ed8af1160a0154078407180422c3c05180a5014e05dc5888ac10cae280403b80d31356016406c8b0706ea040c03881db160a11fc58a820b0af215c420b84950bf501c605180a5014e05dc5888ac10cae280406989ab06ea040c05e8cdd088500860bb8b111582028c05280a70cae28041ba82e302ee2c441a18103017a008202dcb1300b62c340668a011582034c06c8071037e2c3a038c0d313560364583807102ee2c441ba8103017a002c1d185f70ac2110c0ed81a48017036458380d3135605dc588837502060d2423f8b0b160a002c2d2800f8ace252a005c1db040a017c0e68c9102d2003c5788781001603040a68151154e03ac53b4071962a0a5c03b805f02ee2c441ba8103017a082c06485f50b3a153c29f8151161205fc553406393561ba40388af080b72c4c02d8063161e0a5c1058205034a2c52031c17716220dd404e85f70bd60a5c0bb8b110412082c5848b150426018c1ed83dd02ba2a9a04ec10302ee2c4405e83a3068628040678391160d016e132817716222c4c1ba8103017a01dc1e98a7700b6054404e4213892e2c2a0dfc9ab00622c1c0bb8b1106ea040c0528343037e16340eb81db0dd2327c582409d8b3a02742fa83db07460cfc1a18b69161d040e1098177014e08bc23481ed020508be10980a7045e09445858b6708b60f4c53b825d052f2c1c06c8ac084bb0974132ca01019b0334560425d82ee2c4458a820b16260ddc05e807709261a7a128c17716220c940f689aa845f0f2c109c1770dba07b60698ac083a7125c58641a588fe2c120bfca7701d632aa0bbc0db1581056e1e78a76820726ac58886dd064a2d9c58540e9830e08ba06fc2a5017502ae05580df01d2212a06fc0ab109e037c22e84fd146a18b46688297020614d433485c516b225fc31d41038c5a28d4248834a81bf037c425847707f20b7c51a40e980ea1592055c3f9015615940ad82f301d21174534817681d3056c17983f9015615945cf84f50c8a2d5c08184110b660bbc2a686bf01d105de136884a820728d431683f901561594637867109be1244631810282b7056c42580df81be15920adca350c5a0fe40558565154a29a422e8b9f0c8a2d5c09ac08f087215bc0e98c7906060eea081c2ef055903a6527884a81bf333441e40ab8156037c42d883d020603a42eb8bee8207))) (q (q (ReplayFast.packedGroup 6 0xb4404084f116e60e3420741b1924a24bc5b641ad8a9a0a2427880d1124a14b41b18b6c80af015c3db872b036220d40d6883704fe05e4005405780ae1cac0d8806f1069015e41c80570eee06b441b87f50e562eb4412864680af20e441d805703061b143fa4057800a20ec02b8413106220e436180a901a1015e41c883b035a20dc3958bad00ae2ecc3238491174a111c3fa87ad17aa060c21b8b6d18e21eec04183030dd906c60c688390a26191c5d28bd50fe906b623b88350fea20e42898647174a2f540c6872a81d72ec417a849d02261524281878900de307411180eb0e3101de03b854e800301dc00041a580ee2eda0c8c0771829062603b857a82ff01dc2ce417780ee15f20b9c0770aad05b603b8236817302e4362876c82cf304c04441618c860f120adc629138e1d2a0a7ca110f150536508888c8293143c3238ba517aa050e508880a827f284439f413391562844448411f88fe0d9a08dcc7107ce14b206fc2450369035e1c4811e80f3101420b842c80ef01dc323851301ad01de2e280790b2201da03cc2cf0d6101de03c80770285035e03c80770d7a0b3c2e4859502861b6a069c0d701a605ac5ad82d281bb0a6c1fe40bd84820e5c24c40a597f60802042c08504cd0276241838f090d01be04e802d127a1b2435b8bb0805b0274665802d16da1b2421c8be702d6079c04d402d805a332c04e811301be036c06e80d7017a11dc2a4850509e232d43c484390f761b24052849d02662ccc134826f000601bc40e80cc80df2b2c1de81c1040e26342ee89c1139201e4037402d88ee24f418e8445087600b425b8480805b15246658477127a0c74016801b027e10ec22c8197023619740b5413d8cba002204ec82905d2027209bc51f172616e4126825f0e4a061c3b9413591c614b2027c30b009e0802092c4910905048e33f81bd0386070451440218386008208ec9d51389040e5ea808881bf24f408d80de81ef2d8c434851f045a060c2e58b4d03f103c60c7848b10d103ae65f82ca815b02b413d403999aa1b1a019c0330071039e06d8aee81c712ac29d40d9845608ea017c02f0c0d033e20281df03c22922066c73514221cca065c183005d03263e28a110f7d031e3fe886710ca06445ef40c3950a1f8a060c1270b0102de22b86191249029e49e803b0a9212741b78857047619740b040a589e2152421c849d03750286153865c813f12dc1b6409d89e2152424e811314d231c41a9835702d632845b6409b887205cc17a80b6812b044c0e580a10f11022e0d68bd48113206c020c0ab134e001201cc0390082259a03ec8a7031a1d2a03dc25709dd01c6093869680df0e0422f82c880c71ffc64a885c805704c40444017802e00ac594899a80bf1c5442c8744807f31b4379818f0e2500f65078757030e1e8a018c1890fbd004e1d881c8801f1a6c289828d0992193a006c2a502361c32005c1a900050016002800b1125001644b80050106060c003899f0fa9001644b80070faa00143c6800d113213e436b850f0c8e19142e28b57026a203444581310c75003644b80070faa13e4002878d0016224c278880d001a267c28781830c8e171433b883316e6103444581310f522f4a006c00b1126001c3ea88970802020a005c89700ea001e44b8007106620340058491001a127444c400d85220ab2005c897000e20cc406800b11320034449800f0396277444a84f70c721d02007c897000e20cc406800b1132003444985050dae003c244886f054a2abc0b0828d045a170a007c897000e20cc406800b113200344498c8d0e8100362828bed03960034638832b17da072c21c84f1000a1e3436b80ab0696004c339888b0da204c42778bd3075e0f92006c08303062f542d78aaf0cce0282005c5bf1019001e4068897105222645cf86470b8a2e94002878d049a2f540c1894703960a0c146827d05a90016406889704da224c23b889509ee143c3238ba516061d02001c0711356001c0018b0f00fa00c451980051616002c589837b001e0c9458883d314ee03840a8800d09822edc0628b06801f002c5898005161600c451980711356001c01e858b0ad232b43858b11018a1304583400b8796001a002c031146601c44d58059000e2b040018b0f00fa001424b8b1506fa002c58880c707960f4c5898a77007a03840a885870aaa29b410b807b0ac2080c1058b09160a2c1c162824703ae07ac32f8a008017001c0078005000e32cc500838700062c3c24b8b1506fa01c44d5800b01162c4a005c071135602fc0188a33013e002a003cac1022e2c340018b0f05c60de4003809500062c3c5868a77000e0b8c1bc8063006228cc070805f158201f4002855912320aec0718cb1028e09845898aa716122f04578803f065e17b42a9816d160a19d40d08423026d018e53b8b0d00062c3c0188a33135600cc0378063058d01be0378031146626ac0038a7701c2000c5878b0d05c60de436e808b16260aec04ac56b0b0d022e0188a3301c22b040018b0f00fa00144938aef06be0d740068a01017e2edc325814f154e2c24160816680df00c451989ab14ee000c5878b0d06f201bc5854007806228cc53b8003161e2c341bc833f000e2c2c1a28a01019626ac037c123008230ac031c5e10bca162c2b680950ab1001e53b806316220cfc5868ac1000e280403780bf0062) (ReplayFast.packedGroup 6 0x149c294852107361564000891b026a009400140cd917e049c45d40a58bbe0bec18c405580aa22fc02a80a5023222e202ac01d0a42130c05280cd07a6046402a40cd91ea07d40548497064a23ba05fc949129a0c8c46040a581f2007429084c309e207d4234847880d303d43eb403f803a13c42948171007d015606680a88087007406280bf11a100d601a88c1008622f201fc19d033100de02a801d09e214a40cc81d5188a0c341af80a4806b00dc01a891c804b0144034401d803a043427080d9003a009416682c504e9009600e80d904fa241a00ec0d909e200741228199004a020425c80d5059a240423e80ff00ea00f4278847d173e191c3278c59174a187c278803f0e9e320c278874914b21e5a06ac0c70152130425c80d9004a137426d8945128203dc23a893f01aa0c8c45f40f781b213c400e819912360914040803d0796250c298893b058a241a06cc0d9003a151413f84f10332246c23e843d007e003c55c803d052624ea06cc4e101b2087410d827881b300745c384f1033208b4480847d087a003c513803c8193032405440cd92820326191893e818f13c423c40b9965a02a42548b2b063e0c845978c23137902a606480c7015201d406480b901b2031c05485130ca2175c0668a9307c1033605480cd0fe1036606480a90d06031c289864708e206aa05cc0b9048203242a6827d08f20b5424c8c75152205944ec8674817302a406481fb018e03642898647174a0d9405c40cd96a6033206cc26d018d032606480a90a26191c5d280cd16060f8405440c981520024508877c815303243c18009015207ec43688630ffe21740af885281931ffc06c87c501fa02f443180a90192217206cc0a910ba0364037886310da03340c38b030262036e2d78aab0afe1a3a06cc0a910ba031c245818f02dd03260a5886c81530324431840501521e0c06681870ffe21a4246812f109103260548783018e1a0c23788528153002405488490ffe093434180c709122ce442940a9815202f40fd40a98da602a2061c005171a0222007c0950a06284400280570a92003a060c229068d02f600480ea812b02f40308094817b03ac04a40b794221f62051cb7d0a25027e3a78102809f2864027409588f2028c04f83c50542140404a821e813f028c23c8115094614042a584b1013d028e14f8478813f152c2a182b10545025620f8503093a25da02fc291007603da016c1510349002602f800908ae018404a81130f12079c0e8816b154600b41544095812a332c02f8061001211540c98195030611dc278809f004e028c40487ff0ff22b9c30d8623174a175c12c82b9049218cc0d940a397aa16d42d785b70bce16ec30f80a3104e20bc3978847073e0cf43de88c308222b1c1dd8c7d0622015c17c832681472f542db861f01462224573886c814713ec4b0896b0922072c484409f812a00240c9805f08aa06540c185130c9e187c3238ba509e2267c5ea8259049218cc0648ae70f550256030800908aa060c23b8089020616bc2dc86670ca20254289824d004e21044588ad109f625840e5812480bf027c02f84a1085d027e004845709e2027c0f381ef014231c405184bd0bd1028e1a984c2814312dc08f409f801211542788483184e12e41b8835b03f9017e004845708aa14ac5ba81f7013e120a00cc0f500ad002602f801909e200ec0048b6d097212fc4b88c7080bf00642788b6d06c60d640a0837118e1016e2a486ab0142130a00cc03b08ee016c00c81b700de0184041810d0d66028c278843916da14b443a897900be103c51d810f083a0f9c08d865d027a309c25b891718ce02dc350844c816f1a845668adc8147149425a84bf04021cc45b6405f8d26103a02dc06104fe11dc02f8b6d00b63084196800880bf32d445a81b90462217c59a405b810611dc5b680030186016c17b805e80b7000c01381a900b61f143e7839f023902465ea846c80c30184051828909e2103c6314061848202440328061047e023423f892508ae0d9a030c06105a202dc06e81ba816f0904048849f00c90246120854d096e02dc04889d918e1024632d8091093102de25b854d051213c41a98c70812312dc03080a309e2196c2c0826b04d20f8c638406180c206ea031c13f0e9501862a684f1051214b40308655036a31c45ad88a480c30a242788c6300c206d405b8b5b06d1018605e8129017a018c048847708fe12dc65a80a309e2030403083d111d1030612082b503ae17bc443807100ba04644d182070b021a1c0ae81d9074e02c4178816c817b06d4048822505aa12640ab82b280c712440488477196a06d406680c900c60b54001828d0352009c156886a80c7030414681b50192028c14484f10872318c5ad80b708b2060c4cf8062812306d41208289128e07f405e809116b6112a05ec24109e20a240fe854d0a5a0d6c61340a38a9a13c4144852d0376036436081b505a2036c4a380bd042206540c9845501460eec61382b30676132a06dc0db0342153427882890a5a0904168849f0431068627881bb034209a41a641a181b60ecc0da81bb0342153427882890a5a03644af847f07ed036e2a684f105121b0432a8aa301b6126432a854d09e20a2429681bb01b206d4168843915d631c415981b107d2065426540db8a9a0a2427886550a5a036c4528c708377030416a41b58d92)) (q (ReplayFast.packedGroup 6 0x144c323802d03062e940038cc1004900b600380d0804b2f5440140078152003c03a85130c8e18042e2844901de11e40e58c75066e00545548007004a00b2047c35b1009019603281630c2101ee289864516ae0ab45d486a5092201ea043c5130c8e2e945ea861d01ea1dba03fc3ef002901f628986470c022e941728409058501ee140801480e7041c0b3406d80da02a4456881f0766232444d8b8d078616dc17b88810c3e0442038c03b081e00e2034c06914a62922036c015103e02cc44d40698a3a07940a285930b2a2e0c2ea825f019e0af2017c183005d018e01d803880030004631405d80021a6202cc001012d015600086c0809b00045bf40438002315a01fc0010d2500f60008c0e807300042964033800213ba016c97d1029005e206801480270044004801108ee00b45b68183016e14343238ba50082004c50880328027004400b802d011e005423b80b70a1a10e4009801108ee00b400b808f002a02dc286864f0c3e320c0024033801e00fa016c01108ee003c05b850d0c9e187c3238601174a0bdc0168015015e00140198039030e00f401fc9e50fb900f6008843908ee02dc286864f0c3e0bdc01686470c0200540578005006600e40c381c909ae1baa01cc00f19061e52019c015001e320c3a6402d802204bc00bc011010612a400880831996002404d80010022020c21c8009002e0ecc016817500f500b6008847701060024332895b13de23dc0bc80a900662fdc02383d5079a00e425b84b9005900e600880a90106002401983d517ee011c23b866512b623dc638833900721a5c32d812a807300440418009006610e413f854d00722d7c64f40398022020c00483c9193d00ce1ed801117da12e425b847701060024332895b13de23dc0bc80a907aa0f340168129008e00440bc800300ba11dc041800f001219944ad88f717da12dc05483b5097227bc32c8215092202dc0cb816900e6034c56180b9041e006456b803316860c7c59b403382a60dfc0c881890c26168c564841b049e073a016c0710d2e17bc44382b70d0e02c413f8461040e00cc070802d056a08e44964037896e1334638401180ea004201ac49d035d004601a8011007100d603a8095007a13e401a85ad133a03042c18330806b104401e84f9006a01d401b80950a1a191c5d2868b0ce2030413b8330807b01d401cc7d700d230f201ac075006a00e43eb806917a100e604a8075132e13d401a80150d161434327861f003d00de0688183012a01d401b899f0fd100de068818300ea2e7c3238ba50d0227943eb403580ea1f8433d8004804b07c432740218a26193c30f8041003f320c198401d85fa02a200ac01d003e005441f401f803e20640a1801f849a0084375802117aa2e942e8824d15261574099828d051e007c1b74021804201f401280bd026500962af8a128043003c28989030265007e28287de803b008400f8095026613d400e81488043007c04a813309ea05240c181ad0042063409f4021829a007e010801f10320904522828904fa0b54146888f01ea0b5a010c6df003e206401288a700de291409980210f3210e43a58187160621a42da85af0d7216845ab86cb12b600d4116823d048a07140d1810b03fe12bc3868611066500d621c854d180a00d414680dd062e1244158403582c610e42a68c0504fa0b4c06f803905c21b62012c021004e1e64245818f17aa056c2da40218f322064522847701e2229a00fc01f00421f7c453888f0496008e05482fd1021008600f80750299007e00f8a4500c21e643ef888f017a04cc27e80a901ea1f7c125874b172220440c385b50b6e1684317860508ee0efc013828709a6071c1908462803f0184175899f003b053c0c380628023004400aca1100ad004600782610d1601d44c08330800301fc0668025079602a4012841109e200040088325110202ac05181f2802302a42788305004a02fc073890a800302a4000801106420422008c0a909e2149c00a8025003a02fc49989490756031425b8951079e082c1c088ef0c9623f406b80110386070448e8929044200fa008c01d126612dc4a8820b004a004401a806d056a05644854011803a24cc25b895104160314012801f11ae013461c81d7046a03942d588e50ace004200fc33f0a4e13c4290808702020dac0eb801f07da066c09d4001867e00742788001126a00841af88d9004604040eb81df033e247a011c01d126a070c01b891e8043254c08280c8800313c40548323067e009400e83cf004624e447a800112ae0b9c04c8a1911b60084491400181520c8c00e89390a42130c27883fb06560de4063846b007a24ac0a38000807b00941ca852709be128c09c842880470eac01284f10a4e005426e84db096e00f43788425044e008a01ec4b706be010c1a8802507120f3c054832309e20fec20880550852166c2d380b5028e016405280ab003a13c429480370402060407d847d0e9e28b401e40a585c60de427880a50881016600e893712b223cc47f820b0702192a02ac35109e20fec29384df027100960668055004a035409384db09be0f641e9812100b2007448288e711be031425b81510ab224542aa820b070605da06ac025024e244a012c907022e0092036c0c500d9009602a80cd12860074476893102a212dc4a2820b0706016400e8931018a05fc2b181910b16) (q (ReplayFast.packedGroup 6 0x14318851f1706002400b825f0076032a004c0050156259400180850156001402f8028800b0024007848d000a000c0418049008a012c019803502be2e342d78b57001600445b682f7078500460028009010611dc008849117da32840aa8c9e8023000c004800f091a011401384fb0a6a14cc04b8411072631f2007c0050012019c001803f00f202640af80050012020c033807900ea00b40498003007e147404c8477013e2e34013839305ee16bc2db801301222db42dd861f00160cf447b80770a7231f40f184110116007c2154009800a004400780050006146c004806d091201e401f8291000200e2007c001000a003c0354011806e003e244801a800b0044001800500da093400780230079003e008824d000a01b428e8019002a009c5488c7503960cac00780730506104c2e485cb0c1e19bc4c783de80330044126802100020014036851d00fa0a4400e80190dc1005627d80210002004401280150b6619a43378ba50bae173c5498018802b04b420881310029009627d8011049a0a142e385cb170619bc06185d9004a16ca010c011000a01b4245851d0096007412680870dc10046002806d091600cc002806d0a3a000403d8021003a005c31a88fb007600ba006c003006900160048011008e00140108089002e104c4aa8641065617fc63a8c7116ae2a2c0134005808e00ac002800d0262036c01840478006011401e85f1002207740c3804c8087005c074809c806b00cc023808714260112008c439002100c65ea801704bd00460058010805b03d403c402981ea00f200bc0f500410036025818700190046007801712ea004403f80291881005600b800f0029007e19280a8802b0fcc00a401187ea0052007c3370029002e1d980148007000c005806f054a1414021849d105200d4210828b065601641fc83e7002a145c013806d012a10d4313848b0066101c025400b8a92018c0058cbf014e1524364807080171414001c0430a92000c26a890f1875000e0218027001e000413f80030016004400f800d0166234c00a4011835200b402d80b30061003e075804308f1002e0218027001e004c03b8011001609fc000807514b216d43148263017a01b2008c043084d003e05e806d0912013c04a862d031a000400f800f034e0042027c06d0912010c0138a0700da014442a804e80a301b42448043004e10d4227862900a6007c20182be809f2f54016404382f61704027821d02c2010c121803b08ee16f405680ba80871704027821d0a020f14548804307ae0bfa027c5c102c2128c2a484c307520eac3448a90807311cc035401b801201b2000c06104821534028800107922a8c2a6828900c200e4207824108f2017463a89d90b12196c16e827d055d00060008289048201842a6804f003616a449780518cc6130a000c0a900c201b414482d10482153402882fd000a023c0468081000201541b0801500ca028a047c00501560a2416882410a9a07f4050839907560ea404080af007a09f4093805b05b213f414680550cda0052028c0610512153401c808f0a9a0a2412081fd0142249403085a900a2090414481fd0a9a00e420683ab07520294057c2d50cea1262052c12705b205742a340a18142130a051c05b007a052c0104007800e3262039c00700e501b6003806c813f001c3734031800e00c204ec0070635026e00381368133001c2334097800e114a013c007004d0256003847c8123001c2534087800e0c22042c0070419020e003817c80fb001c580407b800e1fe203cc00710e501de00387ce80eb001c3c3406b800e20ba033c00710f9016e00387da80a7001c3a8404d800e1d6a025c0070f250126003879e808f001c3bd4045800e1e9a020c007108d00fe0038888807b001c4514037800e2022019c0070ee500b600387b28043001c409401f800e1c92009c0070e790046003872e801f001c38a400d8e8a001e0068009000e00360068478800f00b40038187087202f400785130c8e2e9412c810309ae04bc00a81c90121001e00380d10306021a003c011012a0c1c2898bdb01520cfc00380ab0c62156c30a80ab0a26193c30f864d0bce191c5d2800d005a010450880f30f221a543ca876f073a01ec03c86c503160a640c2817303120c4c1d0806b0651004600780bd001a144c32885d70c9e187c19f802d000e02ac50887910eee1a54002879509ee2ebc15c86490b3210c414a823300ee123a007c0d1030610e400686650a26191c5d28259049202a4138895b001e027401b8bf7008e1a5c0938678801f10e401f8012801b003423b8010801b00cc071843f19aa126c010800f001a016a007c4770a26191c5d285c5001e00cc54881cb0936019c00a803d0492193c30f825b000e007a01ec97d01110086019849b00ce0054007825504a631d40428a91049213b4289864516ae191c5d2850908ee00b40cc809f009a0b8459f8aaf007a0aac2918525004100f60038a650f4500860168007007a0114024805300410116003836d00960114010c021024500ce00782490a26191c5d289db01a1003e21f803f002a142401983af0a2611dc007864516ae191c3058ba5000e265c07680c2805b001c29e802d00ea1b140c18013173e194450888c700ae1a14041804116da01ec19a828d150501d60078272805b284438e40258822233c00a400780fa) (ReplayFast.packedGroup 2 0x12000c0038001010a02ac002809a8013001c04e8001010e061c055800510d2005a003c0070006010428a8057000a02ac28f85b9171a01ea003c00301560024003800d00160214034400b8006010c01440078156001400389650111002600180850156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19644 : (runProg 6 (evenMask 217) (s19644,get4 s19644 0) p19644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h76 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19644 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5531 u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1128 u118 118),(R Z6961 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u62 Z2360 62),Z3708⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5741 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1461,(R Z7252 u28 28),Z1461,Z1461⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z6294 u16 16),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1744,(R Z7526 u28 28),Z1744,Z1744⟩,(R u121 Z3055 121),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z6754 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1996 7),Z3388,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5579 u93 93) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z7075 u16 16),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2440 107),Z3763⟩,⟨⟨(R u71 Z319 71),(R Z5782 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1588,(R Z7310 u28 28),Z1588,Z1588⟩,(R u120 (R u117 Z2855 117) 120),Z4340⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6378,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1822,(R Z7690 u28 28),Z1822,Z1822⟩,(R u126 Z3200 126),(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6787 u16 16),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2048,Z3512,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5636 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1223 120),Z7111,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u121 Z2547 121),Z3837⟩,⟨⟨(R u7 Z337 7),Z5998,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1635,(R (R Z7413 u16 16) u28 28),Z1635,Z1635⟩,(R u120 (R u116 Z2923 116) 120),(R Z4430 u106 106)⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z6550 u28 28),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1925,(R Z7754 u28 28),Z1925,Z1925⟩,(R Z3258 u125 125),(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨Z976,(R Z6841 u28 28),Z976,Z976⟩,(R Z2161 u58 58),Z3579,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5688 u100 100) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1341,Z7174,Z1341,Z1341⟩,Z2633,Z3878⟩,⟨⟨(R u1 Z389 1),Z6114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),(R Z7462 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2953 121),Z4648⟩,⟨⟨(R u71 Z751 71),Z6715,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1965,Z3341,(R Z5212 u106 106)⟩,⟨⟨Z1089,Z6919,Z1089,Z1089⟩,Z2318,Z3647,(R Z5488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5540 u93 93) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),(R Z6992 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u14 Z2367 14) 62),Z3733⟩,⟨⟨(R u14 Z267 14),(R Z5752 u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u126 Z1541 126),Z7273,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2789 62),(R Z4168 u84 84)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z6314 u16 16),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1761 u100 100),(R Z7588 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z3059 121),(R (R Z5088 u84 84) u93 93)⟩,⟨⟨Z877,(R Z6764 u16 16),Z877,Z877⟩,(R u71 Z2012 71),Z3425,Z5267⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5597 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),Z7082,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2451 u112 112),Z3780⟩,⟨⟨(R u71 Z324 71),(R Z5830 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1600 u93 93),Z7332,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u117 Z2862 117),(R Z4364 u124 124)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z6418,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7713,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u126 Z3206 126),(R Z5116 u84 84)⟩,⟨⟨Z926,(R Z6796 u28 28),Z926,Z926⟩,(R u120 Z2059 120),Z3546,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5661 u100 100) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z7128 u28 28),Z1235,Z1235⟩,Z2560,Z3860⟩,⟨⟨(R u7 Z344 7),(R Z6042 u16 16),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1643,(R (R Z7424 u16 16) u28 28),Z1643,Z1643⟩,(R u57 Z2940 57),(R Z4464 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,Z7818,Z1937,Z1937⟩,(R u126 (R u120 Z3292 120) 126),(R Z5166 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6847 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u108 (R u107 Z2219 107) 108),Z3595,(R Z5454 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5700 u100 100) u124 124),Z141,Z141⟩,⟨Z1368,(R Z7191 u16 16),Z1368,Z1368⟩,(R u116 Z2645 116),Z3882⟩,⟨⟨(R u65 Z422 65),Z6182,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R Z7469 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z811,Z6731,Z811,Z811⟩,(R Z1974 u118 118),Z3355,(R Z5220 u124 124)⟩,⟨⟨Z1104,(R Z6932 u16 16),Z1104,Z1104⟩,Z2326,Z3661,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5546 u93 93) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),Z7045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2401,Z3750⟩,⟨⟨(R Z295 u78 78),(R Z5767 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1557,(R (R Z7297 u16 16) u28 28),Z1557,Z1557⟩,Z2825,Z4196⟩,⟨⟨(R u76 Z573 76),(R Z6330 u16 16),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1765,(R Z7592 u28 28),Z1765,Z1765⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5092 u84 84) u106 106)⟩,⟨⟨Z887,(R Z6779 u16 16),Z887,Z887⟩,(R u71 Z2021 71),Z3452,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5609 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z7096,Z1194,Z1194⟩,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3810⟩,⟨⟨(R u71 Z328 71),(R (R Z5852 u112 112) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1604,(R Z7357 u28 28),Z1604,Z1604⟩,Z2868,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R u14 Z609 14),(R Z6494 u28 28),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1899,(R Z7738 u28 28),Z1899,Z1899⟩,Z3231,(R Z5126 u84 84)⟩,⟨⟨Z940,Z6813,Z940,Z940⟩,(R u57 Z2089 57),Z3564,(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5667 u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z7132 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2585 u58 58),Z3864⟩,⟨⟨(R u71 Z364 71),Z6058,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1651,(R Z7439 u16 16),Z1651,Z1651⟩,(R u57 Z2944 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u7 Z723 7),Z6626,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1951,Z3319,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨(R u117 Z1053 117),Z6875,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u108 (R u107 Z2223 107) 108),Z3615,Z5463⟩⟩,⟨⟨⟨Z164,(R Z5711 u106 106),Z164,Z164⟩,⟨Z1386,(R Z7199 u16 16),Z1386,Z1386⟩,Z2655,(R Z3903 u84 84)⟩,⟨⟨Z440,Z6206,Z440,Z440⟩,⟨(R u65 Z1701 65),(R Z7491 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4732 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6737,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),Z3373,(R Z5229 u93 93)⟩,⟨⟨Z1110,(R (R Z6936 u16 16) u28 28),Z1110,Z1110⟩,(R Z2344 u125 125),Z3670,(R (R Z5509 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5564 u93 93) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),(R Z7071 u16 16),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2423 u43 43),Z3758⟩,⟨⟨(R u7 Z314 7),(R (R Z5773 u106 106) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1568,(R Z7304 u16 16),Z1568,Z1568⟩,(R Z2851 u53 53),(R Z4248 u124 124)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6358,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1791 u43 43),Z7607,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6783 u16 16) u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2030,Z3489,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5615 u106 106) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1207 u56 56),Z7101,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 (R u117 Z2538 117) 121),Z3823⟩,⟨⟨(R u71 Z332 71),Z5962,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7402 u16 16),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4400 u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z6514,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u117 Z1911 117),(R Z7747 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z3235 u64 64),(R Z5140 u84 84)⟩,⟨⟨(R Z968 u84 84),Z6832,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2126 121),Z3570,Z5435⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5681 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7146,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2611 u118 118),Z3874⟩,⟨⟨(R u71 Z368 71),Z6074,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1656,(R (R Z7448 u16 16) u28 28),Z1656,Z1656⟩,(R (R u57 Z2948 57) u58 58),(R Z4568 u106 106)⟩,⟨⟨(R u71 Z740 71),Z6670,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1957,Z3326,(R (R Z5185 u84 84) u124 124)⟩,⟨⟨Z1077,Z6893,Z1077,Z1077⟩,(R u107 Z2241 107),Z3620,(R Z5468 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5731,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1392,(R Z7238 u28 28),Z1392,Z1392⟩,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R Z3935 u106 106)⟩,⟨⟨Z493,(R Z6234 u16 16),Z493,Z493⟩,⟨Z1723,Z7513,Z1723,Z1723⟩,(R u57 Z3022 57),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R u65 Z849 65),Z6742,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3382,Z5241⟩,⟨⟨(R Z1124 u118 118),(R Z6940 u16 16),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2348,Z3691,(R (R Z5519 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5532 u93 93) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z6977,Z1129,Z1129⟩,(R u62 Z2362 62),Z3710⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5742,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1469 u30 30),(R Z7256 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R Z519 u43 43),(R Z6298 u16 16),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1757,(R Z7530 u28 28),Z1757,Z1757⟩,(R u121 (R u107 Z3056 107) 121),(R Z5067 u84 84)⟩,⟨⟨Z864,Z6756,Z864,Z864⟩,(R u7 Z1997 7),Z3390,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5586 u93 93) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z7076 u16 16),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2441,Z3764⟩,⟨⟨(R u71 Z320 71),(R (R Z5788 u106 106) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1589,Z7311,Z1589,Z1589⟩,(R u120 Z2856 120),(R Z4342 u112 112)⟩,⟨⟨(R u76 Z589 76),Z6382,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1825,(R Z7692 u28 28),Z1825,Z1825⟩,(R u126 Z3202 126),(R (R Z5109 u84 84) u93 93)⟩,⟨⟨Z917,(R Z6788 u16 16),Z917,Z917⟩,Z2052,Z3519,Z5302⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5637 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 Z1224 120),(R Z7118 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨(R u7 Z338 7),Z6002,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1638,(R Z7415 u16 16),Z1638,Z1638⟩,(R u120 (R Z2928 u118 118) 120),(R Z4432 u106 106)⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z6558 u28 28),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1928,(R Z7760 u28 28),Z1928,Z1928⟩,(R Z3259 u125 125),(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z982,(R Z6842 u28 28),Z982,Z982⟩,(R (R Z2162 u44 44) u58 58),Z3589,(R Z5449 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,Z7176,Z1358,Z1358⟩,(R Z2637 u52 52),Z3879⟩,⟨⟨(R u1 Z398 1),(R Z6130 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z7463 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2955 121),(R Z4652 u112 112)⟩,⟨⟨(R u76 Z790 76),(R Z6716 u16 16),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1968,Z3351,Z5214⟩,⟨⟨Z1092,Z6920,Z1092,Z1092⟩,Z2319,Z3649,(R (R Z5492 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5543 u93 93) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z6994 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u14 Z2368 14) 62),Z3735⟩,⟨⟨Z270,(R (R Z5761 u106 106) u112 112),Z270,Z270⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z7293 u16 16),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,(R u62 Z2790 62),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u76 Z525 76),(R Z6318 u16 16),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7589 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 (R u107 Z3060 107) 121),(R Z5089 u84 84)⟩,⟨⟨(R u26 Z878 26),Z6767,(R u26 Z878 26),(R u26 Z878 26)⟩,(R u71 Z2016 71),Z3427,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5598 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),Z7084,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2475 u44 44) u64 64),Z3782⟩,⟨⟨(R u71 Z325 71),(R Z5837 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1601 u93 93),Z7334,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u117 Z2863 117),Z4368⟩,⟨⟨(R u76 Z593 76),Z6430,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1871,(R Z7733 u28 28),Z1871,Z1871⟩,(R u126 Z3209 126),(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z932,(R Z6808 u28 28),Z932,Z932⟩,(R u120 Z2072 120),Z3547,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5664 u100 100) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7129 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2579,Z3861⟩,⟨⟨(R u71 Z361 71),Z6046,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1644,(R (R Z7434 u16 16) u28 28),Z1644,Z1644⟩,(R u57 Z2941 57),Z4468⟩,⟨⟨(R u7 Z719 7),Z6606,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1940,Z7820,Z1940,Z1940⟩,(R u126 Z3294 126),(R (R Z5170 u84 84) u124 124)⟩,⟨⟨Z1023,Z6860,Z1023,Z1023⟩,(R u108 (R u107 Z2220 107) 108),Z3596,Z5458⟩⟩,⟨⟨⟨Z160,(R Z5701 u100 100),Z160,Z160⟩,⟨Z1374,(R Z7194 u16 16),Z1374,Z1374⟩,(R u116 Z2646 116),Z3883⟩,⟨⟨(R u65 Z424 65),Z6190,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1695 65),(R Z7471 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R Z4670 u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z6733 u16 16),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1975 u118 118),Z3357,Z5221⟩,⟨⟨Z1105,(R Z6933 u16 16),Z1105,Z1105⟩,Z2332,Z3663,(R Z5501 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1146 7),(R Z7068 u16 16),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2404,Z3754⟩,⟨⟨(R Z298 u78 78),(R (R Z5768 u106 106) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1560,(R Z7298 u16 16),Z1560,Z1560⟩,(R (R Z2848 u53 53) u56 56),(R Z4200 u93 93)⟩,⟨⟨(R u76 Z575 76),(R Z6338 u16 16),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1768,(R Z7594 u28 28),Z1768,Z1768⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5096 u84 84)⟩,⟨⟨Z897,(R Z6780 u16 16),Z897,Z897⟩,(R u71 Z2022 71),Z3454,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5610 u106 106) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1199,(R Z7097 u28 28),Z1199,Z1199⟩,Z2507,Z3811⟩,⟨⟨(R u71 Z329 71),(R Z5855 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1605 u93 93),(R Z7398 u16 16),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2869,(R (R Z4384 u93 93) u106 106)⟩,⟨⟨Z638,Z6502,Z638,Z638⟩,⟨(R u117 Z1900 117),(R Z7741 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3232 u64 64),(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨⟨Z941,(R Z6819 u28 28),Z941,Z941⟩,(R u121 (R u107 Z2121 107) 121),Z3566,(R (R Z5429 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R Z7136 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2589 116),Z3866⟩,⟨⟨(R u71 Z365 71),(R Z6062 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1653,(R (R Z7444 u16 16) u28 28),Z1653,Z1653⟩,(R u57 Z2945 57),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u7 Z725 7),Z6634,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1952,Z3321,(R (R Z5177 u84 84) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R Z6886 u16 16),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u108 (R u107 Z2224 107) 108),Z3616,(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5715 u106 106) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1388,Z7203,Z1388,Z1388⟩,Z2659,Z3915⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z6210,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u65 Z1703 65),Z7501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3018,(R Z5058 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z6738 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3375,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨Z1114,(R Z6937 u16 16),Z1114,Z1114⟩,(R Z2345 u125 125),Z3672,(R Z5510 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R (R Z7072 u16 16) u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2427 u43 43),Z3759⟩,⟨⟨(R u7 Z315 7),(R (R Z5777 u106 106) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1584,Z7307,Z1584,Z1584⟩,(R u120 (R u117 Z2852 117) 120),(R Z4316 u93 93)⟩,⟨⟨(R u76 Z584 76),(R Z6362 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u107 Z1808 107),Z7613,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 Z3181 62),(R (R Z5104 u84 84) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z6784 u16 16),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2031,Z3498,Z5291⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5616 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1212 120),Z7102,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨(R u71 Z333 71),(R Z5970 u16 16),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7404 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u120 Z2912 120),(R Z4404 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z6534 u28 28),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u117 Z1914 117),(R Z7749 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3254,(R Z5142 u84 84)⟩,⟨⟨Z969,Z6834,Z969,Z969⟩,(R u121 Z2128 121),Z3572,(R Z5436 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5682 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7147,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2613,Z3875⟩,⟨⟨(R u71 Z369 71),Z6082,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1657,(R Z7453 u16 16),Z1657,Z1657⟩,(R u121 Z2949 121),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R u71 Z742 71),Z6678,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1959,Z3327,(R (R Z5192 u84 84) u124 124)⟩,⟨⟨Z1079,Z6901,Z1079,Z1079⟩,Z2295,Z3642,(R (R Z5471 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5732 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1393,(R Z7248 u28 28),Z1393,Z1393⟩,(R u117 Z2757 117),Z3943⟩,⟨⟨(R Z514 u12 12),Z6238,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1724,(R Z7522 u28 28),Z1724,Z1724⟩,(R u57 Z3029 57),(R Z5062 u84 84)⟩,⟨⟨(R u65 Z851 65),Z6743,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1992 7),Z3384,(R Z5245 u124 124)⟩,⟨⟨(R Z1125 u118 118),(R Z6941 u16 16),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u62 Z2351 62),Z3694,(R (R (R Z5522 u93 93) u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5535 u93 93) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),(R Z6982 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 (R u14 Z2364 14) 62),Z3713⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5745 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1470 u30 30),Z7265,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4152 u84 84) u106 106)⟩,⟨⟨(R u76 Z520 76),(R Z6306 u16 16),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z7568 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u121 Z3057 121),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u26 Z866 26),Z6757,(R u26 Z866 26),(R u26 Z866 26)⟩,(R u71 Z2007 71),Z3422,(R Z5258 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5588 u100 100) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z7077 u16 16),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2444 107),Z3776⟩,⟨⟨(R u71 Z321 71),(R (R Z5821 u112 112) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1597,Z7320,Z1597,Z1597⟩,(R u120 Z2859 120),(R Z4344 u112 112)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6398,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1831,Z7705,Z1831,Z1831⟩,(R u126 Z3203 126),(R (R (R Z5113 u84 84) u93 93) u124 124)⟩,⟨⟨Z919,(R Z6790 u16 16),Z919,Z919⟩,(R Z2053 u56 56),Z3521,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5645 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 Z1228 120),Z7120,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u121 (R u117 Z2550 117) 121),Z3858⟩,⟨⟨(R u7 Z340 7),Z6010,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1640,(R Z7416 u16 16),Z1640,Z1640⟩,(R u57 Z2938 57),Z4440⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z6566 u28 28),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1931,Z7800,Z1931,Z1931⟩,(R Z3260 u125 125),(R (R (R Z5155 u84 84) u106 106) u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6843 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u108 (R u107 Z2216 107) 108),Z3591,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5696 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),(R Z7188 u16 16),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2642 116),Z3880⟩,⟨⟨(R u65 Z418 65),Z6138,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z7465 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),(R Z4654 u112 112)⟩,⟨⟨(R u76 Z801 76),(R Z6721 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1971 u118 118),Z3352,(R Z5215 u112 112)⟩,⟨⟨Z1095,Z6921,Z1095,Z1095⟩,Z2320,Z3651,(R Z5493 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z6996 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2382 126),Z3737⟩,⟨⟨Z289,(R Z5762 u106 106),Z289,Z289⟩,⟨Z1553,(R Z7294 u16 16),Z1553,Z1553⟩,(R u62 Z2792 62),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z6322 u16 16),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1763 u106 106),(R Z7590 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R u26 Z879 26),(R Z6769 u28 28),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u71 Z2018 71),Z3430,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z7088,Z1182,Z1182⟩,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3783⟩,⟨⟨(R u71 Z326 71),(R (R Z5841 u112 112) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1602 u93 93),(R Z7353 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u117 Z2864 117),(R Z4377 u93 93)⟩,⟨⟨Z599,Z6446,Z599,Z599⟩,⟨Z1893,(R Z7734 u28 28),Z1893,Z1893⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z5121 u84 84)⟩,⟨⟨Z935,Z6810,Z935,Z935⟩,(R (R Z2078 u100 100) u112 112),Z3550,(R (R Z5421 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7130 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2581 u52 52) u58 58),Z3862⟩,⟨⟨(R u71 Z362 71),Z6047,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1649,(R Z7436 u16 16),Z1649,Z1649⟩,(R u57 Z2942 57),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u7 Z720 7),Z6610,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1943,Z7824,Z1943,Z1943⟩,(R u126 (R u120 Z3305 120) 126),(R Z5171 u84 84)⟩,⟨⟨(R Z1046 u53 53),Z6864,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u108 (R u107 Z2221 107) 108),Z3613,Z5459⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5707 u100 100) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1378,(R Z7195 u16 16),Z1378,Z1378⟩,(R u116 Z2647 116),Z3885⟩,⟨⟨(R u65 Z430 65),(R Z6194 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z7474 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R Z4688 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6734,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1976 u118 118),Z3359,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z1107,(R Z6934 u16 16),Z1107,Z1107⟩,Z2336,Z3665,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5550 u93 93) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R Z7069 u16 16),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2409,Z3756⟩,⟨⟨(R u7 Z304 7),(R (R Z5769 u106 106) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1562,(R Z7299 u16 16),Z1562,Z1562⟩,(R (R Z2849 u53 53) u56 56),(R Z4213 u106 106)⟩,⟨⟨(R u76 Z578 76),(R Z6346 u16 16),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1787 u43 43),(R Z7596 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z909,(R Z6781 u16 16),Z909,Z909⟩,(R u71 Z2023 71),Z3456,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5611 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1205 u56 56),Z7099,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 Z2509 57),Z3816⟩,⟨⟨(R u71 Z330 71),(R Z5862 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1606,(R Z7399 u16 16),Z1606,Z1606⟩,(R u120 (R u116 Z2909 116) 120),(R Z4392 u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6506,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u117 Z1903 117),(R Z7743 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z3233 u64 64),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨(R Z964 u84 84),(R Z6829 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3568,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5671 u100 100) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),Z7138,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2590 116),Z3868⟩,⟨⟨(R u71 Z366 71),(R Z6063 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1654,(R (R Z7445 u16 16) u28 28),Z1654,Z1654⟩,(R u57 Z2946 57),(R Z4548 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6650,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1954,Z3322,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R Z1070 u93 93),Z6888,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u108 (R u107 Z2225 107) 108),Z3618,(R (R Z5466 u106 106) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5716 u106 106),Z194,Z194⟩,⟨Z1390,(R Z7205 u28 28),Z1390,Z1390⟩,Z2665,(R Z3918 u93 93)⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z6214,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u65 Z1704 65),Z7503,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3019 57),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),Z6740,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),Z3378,(R Z5234 u93 93)⟩,⟨⟨Z1116,(R Z6938 u16 16),Z1116,Z1116⟩,(R Z2346 u125 125),Z3689,(R (R Z5511 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5571 u93 93) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z7073 u16 16),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2438 107),Z3760⟩,⟨⟨(R u7 Z317 7),(R Z5778 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1585,Z7308,Z1585,Z1585⟩,(R u120 (R u117 Z2853 117) 120),Z4320⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6370,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1814 u100 100),(R Z7645 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 Z3191 62),(R (R (R Z5105 u84 84) u93 93) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6785 u16 16),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2035,Z3505,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5625 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1217 120),Z7106,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨Z334,Z5974,Z334,Z334⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7406 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2921 116) 120),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u14 Z657 14),(R Z6538 u28 28),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1919,(R Z7751 u28 28),Z1919,Z1919⟩,Z3256,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨Z971,(R Z6839 u28 28),Z971,Z971⟩,(R (R Z2157 u44 44) u58 58),Z3574,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5685 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z7151,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2629,Z3876⟩,⟨⟨(R u71 Z370 71),Z6098,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1658,(R Z7456 u16 16),Z1658,Z1658⟩,(R u121 Z2951 121),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6686,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1961,Z3333,(R Z5208 u93 93)⟩,⟨⟨Z1082,(R Z6902 u16 16),Z1082,Z1082⟩,Z2310,Z3644,(R Z5472 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5736 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1426 76),(R Z7249 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u117 Z2758 117),Z3955⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z6262,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1726,(R Z7524 u28 28),Z1726,Z1726⟩,(R u57 Z3031 57),(R (R Z5063 u84 84) u106 106)⟩,⟨⟨(R u65 Z853 65),Z6747,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1993 7),Z3385,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R Z1126 u118 118),(R Z6949 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u62 Z2354 62),Z3696,(R (R Z5526 u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5536 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1135 7),Z6983,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2365 62),Z3715⟩,⟨⟨Z247,Z5746,Z247,Z247⟩,⟨(R Z1472 u30 30),Z7267,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u76 Z522 76),(R (R Z6310 u16 16) u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7578 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u121 (R u107 Z3058 107) 121),(R Z5072 u84 84)⟩,⟨⟨(R u26 Z875 26),Z6759,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u71 Z2010 71),Z3424,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5596 u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z7081 u16 16),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2446 107),Z3778⟩,⟨⟨(R u71 Z322 71),(R Z5826 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1598,(R Z7322 u28 28),Z1598,Z1598⟩,(R u120 Z2860 120),Z4348⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z6410 u28 28),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7707,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u126 Z3205 126),(R (R Z5114 u84 84) u93 93)⟩,⟨⟨Z922,(R Z6792 u16 16),Z922,Z922⟩,(R Z2055 u56 56),Z3525,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5652 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1229 u84 84),Z7121,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 (R u117 Z2551 117) 121),Z3859⟩,⟨⟨(R u7 Z341 7),Z6026,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1642,(R Z7418 u16 16),Z1642,Z1642⟩,(R u57 Z2939 57),(R Z4442 u112 112)⟩,⟨⟨Z705,Z6598,Z705,Z705⟩,⟨Z1936,Z7809,Z1936,Z1936⟩,(R Z3261 u125 125),(R (R Z5156 u84 84) u106 106)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6845 u28 28),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u108 (R u107 Z2217 107) 108),Z3593,(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5697 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7189 u16 16),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2643 116),Z3881⟩,⟨⟨(R u65 Z421 65),(R Z6174 u16 16),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z7467 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z6723,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,(R Z1973 u118 118),Z3353,Z5216⟩,⟨⟨Z1103,Z6923,Z1103,Z1103⟩,Z2323,Z3656,(R Z5497 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5545 u93 93) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z7040,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3739⟩,⟨⟨(R Z294 u78 78),(R (R Z5766 u106 106) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1554,(R Z7295 u16 16),Z1554,Z1554⟩,(R (R Z2795 u53 53) u56 56),(R Z4186 u84 84)⟩,⟨⟨(R u107 Z538 107),(R Z6326 u16 16),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7591 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5091 u84 84)⟩,⟨⟨(R u26 Z882 26),Z6773,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2019 71),Z3451,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5606 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z7090,Z1193,Z1193⟩,(R (R Z2478 u16 16) u64 64),Z3789⟩,⟨⟨(R u71 Z327 71),(R (R Z5845 u112 112) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1603 u93 93),(R Z7356 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u117 Z2865 117),(R Z4380 u93 93)⟩,⟨⟨(R u14 Z605 14),Z6490,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1894 u53 53),(R Z7736 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3211,(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z938,Z6811,Z938,Z938⟩,Z2083,Z3563,(R (R Z5424 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5666 u100 100) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7131 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z2582 u52 52) u58 58),Z3863⟩,⟨⟨(R u71 Z363 71),Z6050,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1650,(R Z7437 u16 16),Z1650,Z1650⟩,(R u57 Z2943 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u7 Z722 7),Z6618,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1945,Z7834,Z1945,Z1945⟩,Z3317,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R Z1049 u53 53),Z6866,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u108 (R u107 Z2222 107) 108),Z3614,(R Z5462 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5710 u106 106) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1379,(R Z7197 u16 16),Z1379,Z1379⟩,(R u116 Z2649 116),Z3886⟩,⟨⟨Z436,Z6202,Z436,Z436⟩,⟨(R u65 Z1700 65),Z7489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u121 Z2964 121) u125 125),(R Z4704 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6735,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3372,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z1108,(R Z6935 u16 16),Z1108,Z1108⟩,(R Z2342 u125 125),Z3668,(R Z5508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5559 u93 93) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),(R Z7070 u16 16),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2411,Z3757⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1566,(R Z7300 u16 16),Z1566,Z1566⟩,(R Z2850 u56 56),(R Z4216 u106 106)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6350,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1788,Z7605,Z1788,Z1788⟩,(R u62 (R u57 Z3130 57) 62),(R Z5101 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6782 u16 16),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2024,Z3458,Z5286⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5612 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1206 u56 56),Z7100,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u121 Z2535 121),Z3818⟩,⟨⟨(R u71 Z331 71),(R Z5868 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7400 u16 16),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6510,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u117 Z1905 117),(R Z7745 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z3234 u64 64),(R (R Z5138 u84 84) u106 106)⟩,⟨⟨(R Z966 u84 84),Z6831,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3569,(R Z5433 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5680 u100 100) u112 112),Z88,Z88⟩,⟨(R (R Z1282 u90 90) u93 93),Z7145,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u116 Z2602 116),Z3873⟩,⟨⟨(R u71 Z367 71),Z6070,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1655,(R (R Z7446 u16 16) u28 28),Z1655,Z1655⟩,(R u57 Z2947 57),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u71 Z739 71),Z6654,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1955,Z3325,(R Z5182 u84 84)⟩,⟨⟨Z1076,(R Z6891 u28 28),Z1076,Z1076⟩,(R u107 Z2226 107),Z3619,(R Z5467 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5730 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1391,(R Z7217 u28 28),Z1391,Z1391⟩,(R u120 (R u116 Z2693 116) 120),Z3931⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6230,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1712,(R Z7512 u28 28),Z1712,Z1712⟩,(R u57 Z3020 57),(R Z5060 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6741,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3380,(R Z5237 u106 106)⟩,⟨⟨Z1119,(R Z6939 u16 16),Z1119,Z1119⟩,(R Z2347 u125 125),Z3690,(R (R Z5514 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5575 u93 93) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z7074 u16 16),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2439 107),Z3762⟩,⟨⟨(R u71 Z318 71),(R (R Z5781 u106 106) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1586,Z7309,Z1586,Z1586⟩,(R u120 (R u117 Z2854 117) 120),(R Z4332 u106 106)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6374,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1819,(R Z7689 u28 28),Z1819,Z1819⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R Z915 u90 90),(R Z6786 u16 16),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2041,Z3506,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5630 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1222,Z7110,Z1222,Z1222⟩,(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨(R u7 Z335 7),(R Z5990 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,(R Z7412 u16 16),Z1633,Z1633⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z6542 u28 28),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1924,(R Z7753 u28 28),Z1924,Z1924⟩,Z3257,(R (R Z5149 u84 84) u106 106)⟩,⟨⟨Z973,(R Z6840 u28 28),Z973,Z973⟩,(R (R Z2159 u44 44) u58 58),Z3575,(R (R Z5444 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5687 u100 100) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7153,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2632,Z3877⟩,⟨⟨Z387,(R Z6110 u16 16),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z7461 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2952 121),(R Z4644 u124 124)⟩,⟨⟨(R u71 Z746 71),Z6713,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1963,Z3339,Z5211⟩,⟨⟨Z1088,Z6918,Z1088,Z1088⟩,Z2316,Z3645,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5737 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7250 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u117 Z2761 117),(R Z4132 u84 84)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6270,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1729,(R Z7525 u28 28),Z1729,Z1729⟩,(R u57 Z3033 57),(R Z5065 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z6749 u16 16),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),Z3386,(R Z5250 u100 100)⟩,⟨⟨(R Z1127 u118 118),Z6950,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u62 (R u14 Z2358 14) 62),Z3707,(R (R (R Z5530 u93 93) u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19644 ok19644)
