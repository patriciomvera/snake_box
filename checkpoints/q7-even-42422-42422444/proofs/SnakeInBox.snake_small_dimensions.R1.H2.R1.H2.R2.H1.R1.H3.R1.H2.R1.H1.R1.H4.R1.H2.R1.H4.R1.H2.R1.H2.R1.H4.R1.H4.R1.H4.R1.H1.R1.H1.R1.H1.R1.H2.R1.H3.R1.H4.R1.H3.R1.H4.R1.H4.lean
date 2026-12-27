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
private def s21809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035922479141093420) (lf 90117) (lf 90117)) (node (lf 103915728511117) (lf 7674728321559367811092) (lf 103915728511117) (lf 103915728511117)) (lf 104576584825608357357961242) (lf 3227975)) (node (node (lf 9664798854) (lf 1026926274868215872) (lf 9664798854) (lf 9664798854)) (node (lf 11437512784544503480342) (lf 909831590682116158) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16040911047) (lf 105562444922904)) (node (node (lf 12013707411) (lf 7231754255613330292744) (lf 12013707411) (lf 12013707411)) (lf 1153027620231151792) (lf 13651140118577370775602) (lf 100059450884120)) (node (node (lf 2886000675) (lf 7305577262904345001996) (lf 2886000675) (lf 2886000675)) (lf 114912724082885) (lf 3260681) (lf 119852807700520))) (node (node (node (lf 1204359) (lf 864791192066850870) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 7674593214670058078230) (lf 7449468967) (lf 7449468967)) (lf 14832853197) (lf 3359067)) (node (node (lf 918828891447050372) (lf 1026932871938015304) (lf 918828891447050372) (lf 918828891447050372)) (lf 9076626847213796245654) (lf 16040681643) (lf 112159246352424)) (node (node (lf 12282159251) (lf 6124994647185017716744) (lf 12282159251) (lf 12282159251)) (lf 1613893) (lf 16577781943) (lf 918839882200645656)) (node (node (lf 6778331173) (lf 7231817308207136849932) (lf 6778331173) (lf 6778331173)) (lf 6376005711) (lf 3227927) (lf 1026932871938015272))) (node (node (node (lf 4630618117) (lf 100063611977782) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 828753601236353050) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338129) (lf 3244399)) (node (node (lf 1695883) (lf 8412697194487219961932) (lf 1695883) (lf 1695883)) (lf 35738356244535) (lf 13503584176538181550126) (lf 6442926091)) (node (node (lf 221197) (lf 828753600028393480) (lf 221197) (lf 221197)) (lf 12027736546106405347334) (lf 2089087) (lf 119853210615832)) (node (node (lf 88859811120685952352403462) (lf 7305586274501646270484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714439) (lf 3326247) (lf 819749696624312364))) (node (node (node (lf 581639) (lf 139646433034298) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 7674638259462424887334) (lf 12282388643) (lf 12282388643)) (lf 1603336999258325028) (lf 3219847)) (node (node (lf 401425) (lf 1035947769116541018) (lf 401425) (lf 401425)) (lf 1144019871287656606) (lf 1958097) (lf 4832165912)) (node (node (lf 12819095707) (lf 7453367386077380771848) (lf 12819095707) (lf 12819095707)) (lf 13893214411) (lf 2105537) (lf 94564442800168)) (node (node (lf 11745468587) (lf 7231871355800711905300) (lf 11745468587) (lf 11745468587)) (lf 1613973) (lf 3359031) (lf 981879282807144492)))) (node (node (node (node (lf 155659) (lf 864791188308705334) (lf 155659) (lf 155659)) (node (lf 846773498580123788) (lf 8781541973183208931348) (lf 846773498580123788) (lf 846773498580123788)) (lf 122610245001371) (lf 3457353)) (node (node (lf 614411) (lf 918839883542921280) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 909834889216999492) (lf 105015777091751) (lf 105015777091751)) (lf 15503777959) (lf 9060483096)) (node (node (lf 801725406134829203) (lf 5682263782215928414216) (lf 801725406134829203) (lf 801725406134829203)) (lf 4765294659) (lf 16510632114) (lf 1026920777309929496)) (node (node (lf 15235063971) (lf 8781316788803793485836) (lf 15235063971) (lf 15235063971)) (lf 112713566560397) (lf 3195149) (lf 918839882200645672))) (node (node (node (lf 1335435) (lf 1026920777310076982) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 7674638250666331865110) (lf 12819243183) (lf 12819243183)) (lf 69825498701903) (lf 3277151)) (node (node (lf 253963) (lf 1026940568519524424) (lf 253963) (lf 253963)) (lf 12886417590) (lf 15973564586) (lf 94561892663307)) (node (node (lf 13745439023113) (lf 7453160220494521352200) (lf 13745439023113) (lf 13745439023113)) (lf 13758931139) (lf 25233924214) (lf 105561169854488)) (node (node (lf 125905692565637) (lf 828753600296828940) (lf 125905692565637) (lf 125905692565637)) (lf 7449731147) (lf 3195163) (lf 119854821228584))) (node (node (node (lf 11074084997) (lf 1144014369366933558) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 7305703371390492999706) (lf 12953460911) (lf 12953460911)) (lf 15504023779) (lf 3482023)) (node (node (lf 1433759) (lf 1035940071327137868) (lf 1433759) (lf 1433759)) (lf 69823216705591) (lf 1958063) (lf 1144019866924613643)) (node (node (lf 1302559) (lf 8191102041038283653128) (lf 1302559) (lf 1302559)) (lf 44535120453701) (lf 14093884496544902398014) (lf 126450683084824)) (node (node (lf 1035927981061849222) (lf 8781325800401094754324) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53331750395977) (lf 3326251) (lf 864785690750566444))) (node (node (node (lf 1630343) (lf 112158239719482) (lf 1630343) (lf 1630343)) (node (lf 20669939732) (lf 909828290939273254) (lf 20669939732) (lf 20669939732)) (lf 15369789605) (lf 3441021)) (node (node (lf 11879456909) (lf 126451891093600) (lf 11879456909) (lf 11879456909)) (lf 1581121) (lf 2105553) (lf 126450682626072)) (node (node (lf 14966841503) (lf 8781541966586139164680) (lf 14966841503) (lf 14966841503)) (lf 14698537163) (lf 3227907) (lf 100059450884136)) (node (node (lf 26941055131685) (lf 8781397857995132813332) (lf 26941055131685) (lf 26941055131685)) (lf 1826967) (lf 3440955) (lf 94566053642284)))) (node (node (node (node (lf 548883) (lf 100062001053750) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 7231817313704694988822) (lf 3288719403) (lf 3288719403)) (lf 120960977551514) (lf 3293515)) (node (node (lf 1663115) (lf 981890278326222912) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 1071965575314260038) (lf 105015642841255) (lf 105015642841255)) (lf 135805726941351) (lf 126452897726488)) (node (node (lf 172037) (lf 828743704423596040) (lf 172037) (lf 172037)) (lf 6644359235) (lf 8121147447) (lf 112155286781976)) (node (node (lf 12013887651) (lf 7305586270103599759372) (lf 12013887651) (lf 12013887651)) (lf 121509793800333) (lf 3162383) (lf 112155286896680))) (node (node (node (lf 1597603) (lf 918834385984782390) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 7674701301061115166742) (lf 16040452267) (lf 16040452267)) (lf 12913288357382577569822) (lf 3440993)) (node (node (lf 647215) (lf 126450683084872) (lf 647215) (lf 647215)) (lf 1573049) (lf 7315693613) (lf 94567060668460)) (node (node (lf 6107389979) (lf 6125012661583527231496) (lf 6107389979) (lf 6107389979)) (lf 15369543813) (lf 1007675) (lf 6443040792)) (node (node (lf 125355399856260) (lf 855785093665898508) (lf 125355399856260) (lf 125355399856260)) (lf 14027448523) (lf 3244321) (lf 125352379449384))) (node (node (node (lf 13221601413) (lf 1026926274868150330) (lf 13221601413) (lf 13221601413)) (node (lf 12953460881) (lf 7453376403172240179226) (lf 12953460881) (lf 12953460881)) (lf 1892579) (lf 3375481)) (node (node (lf 1187857) (lf 9371972922318135263308) (lf 1187857) (lf 1187857)) (lf 96114251527134608588390430) (lf 17114718383) (lf 139647037456456)) (node (node (lf 778271) (lf 855785093397463048) (lf 778271) (lf 778271)) (lf 1477224663142154308) (lf 140204310388927) (lf 1144039658134208536)) (node (node (lf 22542605918217) (lf 828747003763834900) (lf 22542605918217) (lf 22542605918217)) (lf 12396644407632502292496) (lf 3244337) (lf 94564442914860))) (node (node (node (lf 79790579942186610048679940) (lf 1144034160575987770) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239992635415) (lf 7305793449980110340134) (lf 30239992635415) (lf 30239992635415)) (lf 1892455) (lf 3383707)) (node (node (lf 14027202705) (lf 666609718919331852) (lf 14027202705) (lf 14027202705)) (lf 106115691421873) (lf 1007735) (lf 94561892663320)) (node (node (lf 794649) (lf 5682263784414951669772) (lf 794649) (lf 794649)) (lf 44535388921925) (lf 3318163) (lf 981884780365135912)) (node (node (lf 11068532857727317475340) (lf 7305703368091958116372) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16577716423) (lf 3309887) (lf 8486421102795223040044)))) (node (node (node (node (lf 1138821) (lf 7527136373262611120182) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 7674584207470803320854) (lf 3154468903) (lf 3154468903)) (lf 6510321741) (lf 3211601)) (node (node (lf 112711552868493) (lf 1026926276210622528) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 7305793463174249873470) (lf 135802505322663) (lf 135802505322663)) (lf 1892581) (lf 100059182333963)) (node (node (lf 10256524826167014998022) (lf 7674512142180183867400) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 13624729795) (lf 17114783975) (lf 126450682773528)) (node (node (lf 6778298403) (lf 6051225687487578062860) (lf 6778298403) (lf 6778298403)) (lf 990906280989720716) (lf 3293455) (lf 8053653544))) (node (node (node (lf 1409359877) (lf 8412697182392592056374) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 8781532967083465801750) (lf 1450033) (lf 1450033)) (lf 17114587343) (lf 3424613)) (node (node (lf 1302673) (lf 1144039658134208584) (lf 1302673) (lf 1302673)) (lf 11585104749883086422042) (lf 69826438291503) (lf 105557411708939)) (node (node (lf 119857371897994) (lf 8191047997842755108872) (lf 119857371897994) (lf 119857371897994)) (lf 56630151028807) (lf 2105565) (lf 139646433034264)) (node (node (lf 56628540203047) (lf 936849886958714892) (lf 56628540203047) (lf 56628540203047)) (lf 13893198023) (lf 3211559) (lf 7084369473998944649260))) (node (node (node (lf 1105927) (lf 119852807815226) (lf 1105927) (lf 1105927)) (node (lf 483379) (lf 855785095276511268) (lf 483379) (lf 483379)) (lf 1876069) (lf 3473785)) (node (node (lf 5435957261) (lf 119854821277786) (lf 5435957261) (lf 5435957261)) (lf 140200551833775) (lf 17114718415) (lf 8053850123)) (node (node (lf 4228112407) (lf 936849886690279432) (lf 4228112407) (lf 4228112407)) (lf 12175202411205714526218) (lf 1153061708849987774) (lf 94561892663336)) (node (node (lf 1400875) (lf 7674539170375017906196) (lf 1400875) (lf 1400875)) (lf 114912791199888) (lf 3391797) (lf 8043645201829859950636))) (node (node (node (lf 79174032212100) (lf 139646433230906) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437260579116744491030) (lf 936849889374634032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13208400242012120989734) (lf 9060483083)) (node (node (lf 1812111379) (lf 101166881923120) (lf 1812111379) (lf 1812111379)) (lf 141300197695665) (lf 1007667) (lf 94564442800152)) (node (node (lf 10625756967207314849808) (lf 6493920523659648335884) (lf 10625756967207314849808) (lf 10625756967207314849808)) (lf 59928820162629) (lf 3383707) (lf 1144014369366392872)) (node (node (lf 103915460059301) (lf 891813891221798932) (lf 103915460059301) (lf 103915460059301)) (lf 135254830006422) (lf 3547567) (lf 8412697176895033917484))))) (node (node (node (node (node (lf 155653) (lf 94566053838892) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 8781532965983954173972) (lf 103915460010125) (lf 103915460010125)) (lf 104576584825608357357895706) (lf 3260743)) (node (node (lf 106507) (lf 105561169920064) (lf 106507) (lf 106507)) (node (lf 105015777091763) (lf 936853188446388286) (lf 105015777091763) (lf 105015777091763)) (lf 16040911015) (lf 9060286488)) (node (node (lf 10403111059) (lf 7453115184498247565320) (lf 10403111059) (lf 10403111059)) (lf 1153027620231119024) (lf 2023651) (lf 864791188308672536)) (node (node (lf 11208532131) (lf 7453151215494289850380) (lf 11208532131) (lf 11208532131)) (lf 121510062301387) (lf 3293449) (lf 6442926120))) (node (node (node (lf 1335431) (lf 9371810780636921724982) (lf 1335431) (lf 1335431)) (node (lf 7449600047) (lf 7231889371298733047830) (lf 7449600047) (lf 7449600047)) (lf 1810637) (lf 3391835)) (node (node (lf 253969) (lf 112158239719496) (lf 253969) (lf 253969)) (lf 9076653869361651826838) (lf 15235375275) (lf 9060483112)) (node (node (lf 12282224791) (lf 828744803935240200) (lf 12282224791) (lf 12282224791)) (lf 55530505183301) (lf 2023607) (lf 981890277923356696)) (node (node (lf 6778363941) (lf 7305604284502109274124) (lf 6778363941) (lf 6778363941)) (lf 7449747535) (lf 3277079) (lf 112158239719464))) (node (node (node (lf 2483200005) (lf 1144014369366736950) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681310224) (lf 7305658335394219212826) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 1302663) (lf 981896877006602316) (lf 1302663) (lf 1302663)) (lf 69823350956091) (lf 1958119) (lf 125351036928011)) (node (node (lf 761883) (lf 7231871349203642138632) (lf 761883) (lf 761883)) (lf 12027736546106338197510) (lf 69826438225983) (lf 1026940568519524376)) (node (node (lf 127005875364007) (lf 7453160227091591118868) (lf 127005875364007) (lf 127005875364007)) (lf 16040845519) (lf 3457321) (lf 8412535047308448284716))) (node (node (node (lf 1122439) (lf 981896874993221690) (lf 1122439) (lf 1122439)) (node (lf 12282388627) (lf 855785095410728998) (lf 12282388627) (lf 12282388627)) (lf 13134568224772871192612) (lf 3375485)) (node (node (lf 663569) (lf 1144034160576233562) (lf 663569) (lf 663569)) (lf 1144019871287591070) (lf 1958065) (lf 112155286634520)) (node (node (lf 14966579355) (lf 7674728314962298044424) (lf 14966579355) (lf 14966579355)) (lf 120410282221763) (lf 3162371) (lf 1026915279751708712)) (node (node (lf 11611234467) (lf 7305658332095684329492) (lf 11611234467) (lf 11611234467)) (lf 14765555860) (lf 3522871) (lf 94564443029548)))) (node (node (node (node (lf 286731) (lf 100060390441014) (lf 286731) (lf 286731)) (node (lf 846771849111306380) (lf 7674755343157132083220) (lf 846771849111306380) (lf 846771849111306380)) (lf 122060556427466) (lf 3162443)) (node (node (lf 1155211) (lf 8486421113790339317824) (lf 1155211) (lf 1155211)) (node (lf 105015777091735) (lf 936856486981271620) (lf 105015777091735) (lf 105015777091735)) (lf 131407143526599) (lf 6442647563)) (node (node (lf 1220629) (lf 6051198663690790535176) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 2023543) (lf 1144014369366392856)) (node (node (lf 11476983971) (lf 6051207673089068548108) (lf 11476983971) (lf 11476983971)) (lf 121510062301381) (lf 3244301) (lf 105559559241768))) (node (node (node (lf 1597579) (lf 100063611781174) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 855785094336987158) (lf 16040468655) (lf 16040468655)) (lf 69825498701855) (lf 3318163)) (node (node (lf 385035) (lf 1035947767908483144) (lf 385035) (lf 385035)) (lf 12886417590) (lf 15168258218) (lf 864785690750451723)) (node (node (lf 1677910025) (lf 7674521149379438624776) (lf 1677910025) (lf 1677910025)) (lf 15369543875) (lf 3080313) (lf 1144019866924613656)) (node (node (lf 94569074278532) (lf 7305658327697637818380) (lf 94569074278532) (lf 94569074278532)) (lf 6375989319) (lf 3244315) (lf 1144034160575987752))) (node (node (node (lf 13221568645) (lf 105557948629050) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 891813891624452122) (lf 106114751766673) (lf 106114751766673)) (lf 1876195) (lf 3359091)) (node (node (lf 1695903) (lf 112158239883340) (lf 1695903) (lf 1695903)) (lf 69823216672815) (lf 17114718439) (lf 9060483144)) (node (node (lf 253979) (lf 8781397851398063046664) (lf 253979) (lf 253979)) (lf 40136939708425) (lf 141304358887615) (lf 8053850136)) (node (node (lf 1035927981531652230) (lf 6051225691885624573972) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53331750363153) (lf 3391789) (lf 94562832302124))) (node (node (node (lf 1122313) (lf 1144026463994478650) (lf 1122313) (lf 1122313)) (node (lf 20669825044) (lf 936849888703545382) (lf 20669825044) (lf 20669825044)) (lf 125909316706469) (lf 3473789)) (node (node (lf 14026940557) (lf 139646433427552) (lf 14026940557) (lf 14026940557)) (lf 4362592305) (lf 2105521) (lf 8053391384)) (node (node (lf 532511) (lf 7674755336560062316552) (lf 532511) (lf 532511)) (lf 14698504387) (lf 3252619) (lf 864791188308672552)) (node (node (lf 26941055131661) (lf 7231889370199221420052) (lf 26941055131661) (lf 26941055131661)) (lf 2023623) (lf 3522875) (lf 1144008871808401452)))) (node (node (node (node (lf 548899) (lf 1026920777309962294) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 7305604289999667413014) (lf 3288719399) (lf 3288719399)) (lf 1810525) (lf 3342667)) (node (node (lf 5167751181) (lf 1026926274868412480) (lf 5167751181) (lf 5167751181)) (node (lf 105015642841239) (lf 936859785516154954) (lf 105015642841239) (lf 105015642841239)) (lf 131407143297191) (lf 9060679704)) (node (node (lf 10000416900) (lf 7231790284410349322248) (lf 10000416900) (lf 10000416900)) (lf 13356277955) (lf 8523800679) (lf 119852807700504)) (node (node (lf 15235113123) (lf 7453160222693544607756) (lf 15235113123) (lf 15235113123)) (lf 990906280989769924) (lf 3211535) (lf 119852807815208))) (node (node (node (lf 7158066364012550996100) (lf 8486421108292781178934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 7305793441184017317910) (lf 12819226791) (lf 12819226791)) (lf 14967070927) (lf 3490145)) (node (node (lf 81605370723245044590002182) (lf 8053850184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 34638576050203) (lf 7315497005) (lf 100059450884107)) (node (node (lf 85232590957989897410068490) (lf 828747002958528520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1026932878448541828) (lf 1007725) (lf 125351037042712)) (node (node (lf 125355869642884) (lf 882806691430170636) (lf 125355869642884) (lf 125355869642884)) (lf 14027448519) (lf 3178789) (lf 1144039658134208552))) (node (node (node (lf 11074183301) (lf 105561169854522) (lf 11074183301) (lf 11074183301)) (node (lf 864788446912544912) (lf 7674737332057157451802) (lf 864788446912544912) (lf 864788446912544912)) (lf 15504007331) (lf 3408249)) (node (node (lf 1140957193) (lf 1144026463994839116) (lf 1140957193) (lf 1140957193)) (lf 140200686117047) (lf 17114718439) (lf 125351037239303)) (node (node (lf 2080595991) (lf 882806691161735176) (lf 2080595991) (lf 2080595991)) (lf 1477224663142137864) (lf 140203773386943) (lf 126451891093528)) (node (node (lf 26940786663433) (lf 7010456383720266088468) (lf 26940786663433) (lf 26940786663433)) (lf 12396644407632502259728) (lf 3260721) (lf 1026915279751823404))) (node (node (node (lf 79791760533807327459983364) (lf 125351037239354) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 855785096081817648) (lf 34638307581975) (lf 34638307581975)) (lf 61029808136231) (lf 3408255)) (node (node (lf 936845489248239752) (lf 101164466003980) (lf 936845489248239752) (lf 936845489248239752)) (lf 106115691389105) (lf 974947) (lf 94562832187416)) (node (node (lf 794641) (lf 6051198665889813790732) (lf 794641) (lf 794641)) (lf 44535388921869) (lf 3350935) (lf 100062001020968)) (node (node (lf 97318390292645) (lf 7453277320681902964756) (lf 97318390292645) (lf 97318390292645)) (lf 14966907031) (lf 3350935) (lf 918828890037256236)))) (node (node (node (node (lf 1204357) (lf 8043645207327418089526) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 6494001593950499291158) (lf 4228243499) (lf 4228243499)) (lf 794717) (lf 3244369)) (node (node (lf 774698310208405636) (lf 1144019866925072448) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505322647) (lf 8191246189211708604484) (lf 135802505322647) (lf 135802505322647)) (lf 1884388) (lf 3892641803)) (node (node (lf 10256632915856673923078) (lf 8191020976244990836744) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 15235342531) (lf 2089207) (lf 8053538840)) (node (node (lf 3020234789) (lf 6125012663782550487052) (lf 3020234789) (lf 3020234789)) (lf 1695823) (lf 3326223) (lf 139646433034280))) (node (node (node (lf 2483101701) (lf 981884782378696758) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 7674755344256643710998) (lf 35737416605737) (lf 35737416605737)) (lf 17114587295) (lf 3457381)) (node (node (lf 1433745) (lf 1144040757645852744) (lf 1433745) (lf 1433745)) (lf 12953559213) (lf 1648386740300070958) (lf 112155286781963)) (node (node (lf 119857170497674) (lf 8781343808202534502408) (lf 119857170497674) (lf 119857170497674)) (lf 12027628456416746422278) (lf 2105533) (lf 112156629106712)) (node (node (lf 88858040197222780681601030) (lf 7305766414088694906892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966972619) (lf 3227943) (lf 819749695013699628))) (node (node (node (lf 73735) (lf 6443040826) (lf 73735) (lf 73735)) (node (lf 417811) (lf 936849888569327652) (lf 417811) (lf 417811)) (lf 59930162520101) (lf 3506553)) (node (node (lf 139273) (lf 1144034160576036954) (lf 139273) (lf 139273)) (lf 140200551833759) (lf 17114718383) (lf 94560953106456)) (node (node (lf 6375596055) (lf 1071957875511640072) (lf 6375596055) (lf 6375596055)) (lf 12175256455500821782538) (lf 1153061708313116862) (lf 94562832187432)) (node (node (lf 90067113590792198824411146) (lf 7674584206371291693076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6107586627) (lf 3424565) (lf 864785692898099244))) (node (node (node (lf 79174032212100) (lf 1144039658134208570) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578662) (lf 1071957878195994672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16040911075) (lf 9060024344)) (node (node (lf 1812127763) (lf 5460866824533992112136) (lf 1812127763) (lf 1812127763)) (lf 869299194305118384) (lf 811091) (lf 1026915279751708696)) (node (node (lf 1335331) (lf 828743704692031500) (lf 1335331) (lf 1335331)) (lf 44535388872717) (lf 3178761) (lf 105557411708968)) (node (node (lf 95119232770189) (lf 936849887495585812) (lf 95119232770189) (lf 95119232770189)) (lf 1794139) (lf 3195205) (lf 981879284820557868))))) (node (node (node (node (node (lf 286725) (lf 1026915281094344748) (lf 286725) (lf 286725)) (node (lf 846773498580123812) (lf 7453376399873705295892) (lf 846773498580123812) (lf 846773498580123812)) (lf 104576584816600607743361050) (lf 3293511)) (node (node (lf 221195) (lf 1144019866924679232) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 1071961177267748926) (lf 101717107957927) (lf 101717107957927)) (lf 16577781959) (lf 112159246352408)) (node (node (lf 12013723795) (lf 7674476113383164837896) (lf 12013723795) (lf 12013723795)) (lf 1153027620096901296) (lf 2023603) (lf 100060390408216)) (node (node (lf 11476967587) (lf 7674512144379207122956) (lf 11476967587) (lf 11476967587)) (lf 114912724082829) (lf 3326217) (lf 139646432919592))) (node (node (node (lf 1597575) (lf 981884780365283382) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 828759098526138390) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3162463)) (node (node (lf 385041) (lf 1144026463994478664) (lf 385041) (lf 385041)) (lf 9076653868811560468630) (lf 15973761226) (lf 126453166161960)) (node (node (lf 819742003734659206) (lf 7231799291609604079624) (lf 819742003734659206) (lf 819742003734659206)) (lf 11953832472922519257092) (lf 25233924214) (lf 105559559241752)) (node (node (lf 88255274378863047984037892) (lf 7674539165976971395084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5302214727) (lf 3293463) (lf 1144026463994478632))) (node (node (node (lf 9463472261) (lf 9371972910223507357750) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 7305676349792728727578) (lf 106114751783085) (lf 106114751783085)) (lf 1859683) (lf 3309935)) (node (node (lf 1433735) (lf 9371927886321861476428) (lf 1433735) (lf 1433735)) (lf 69823350956087) (lf 2089199) (lf 105562176553024)) (node (node (lf 172045) (lf 7305658325498614562824) (lf 172045) (lf 172045)) (lf 15503777987) (lf 14093884496544902529118) (lf 119854821228568)) (node (node (lf 819750800901554310) (lf 7674521155976508391444) (lf 819750800901554310) (lf 819750800901554310)) (lf 1712209) (lf 3195179) (lf 8486322023603420708908))) (node (node (node (lf 1237127) (lf 112156629106746) (lf 1237127) (lf 1237127)) (node (lf 100067571941522) (lf 882806693175001126) (lf 100067571941522) (lf 100067571941522)) (lf 1603340847750348836) (lf 3391869)) (node (node (lf 5436219409) (lf 125352379449440) (lf 5436219409) (lf 5436219409)) (lf 9371810785588483047582) (lf 17248936145) (lf 6442778648)) (node (node (lf 12819095703) (lf 8191237149027105013768) (lf 12819095703) (lf 12819095703)) (lf 13758980291) (lf 3187075) (lf 94566053412904)) (node (node (lf 783720904639398026) (lf 7453232284685629177876) (lf 783720904639398026) (lf 783720904639398026)) (lf 1827015) (lf 3359035) (lf 1026915279751938092)))) (node (node (node (node (lf 548875) (lf 918834384642457654) (lf 548875) (lf 548875)) (node (lf 846773498580074636) (lf 8781559987581718446100) (lf 846773498580074636) (lf 846773498580074636)) (lf 122060556427418) (lf 3195211)) (node (node (lf 1269899) (lf 918839885153534016) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 1071964475802632260) (lf 101717107859607) (lf 101717107859607)) (lf 127008828350631) (lf 9328918552)) (node (node (lf 172051) (lf 6124985639985762959368) (lf 172051) (lf 172051)) (lf 5033746499) (lf 8523817079) (lf 105557411708952)) (node (node (lf 12013854883) (lf 6124994649384040972300) (lf 12013854883) (lf 12013854883)) (lf 114912724033677) (lf 3293453) (lf 105561169854504))) (node (node (node (lf 1335443) (lf 1144014369366540342) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 882806692101259286) (lf 11745452199) (lf 11745452199)) (lf 12913153249393756454942) (lf 3342687)) (node (node (lf 385055) (lf 119854821228616) (lf 385055) (lf 385055)) (lf 1515702) (lf 130857051963562) (lf 918828887084204043)) (node (node (lf 1677893641) (lf 8191029983444245594120) (lf 1677893641) (lf 1677893641)) (lf 15369609413) (lf 1040507) (lf 112155286896664)) (node (node (lf 125355869642914) (lf 828759097855049740) (lf 125355869642914) (lf 125355869642914)) (lf 7449731143) (lf 3277083) (lf 125351037239336))) (node (node (node (lf 10000375941) (lf 918839882200645690) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 936849887898239002) (lf 12953460909) (lf 12953460909)) (lf 15369789635) (lf 3391859)) (node (node (lf 1695919) (lf 1144026463994642508) (lf 1695919) (lf 1695919)) (lf 69823216672799) (lf 16040911023) (lf 126452897726536)) (node (node (lf 253975) (lf 828759097586614280) (lf 253975) (lf 253975)) (lf 44535120453641) (lf 141304358756543) (lf 139646433230872)) (node (node (lf 8486322024707295297670) (lf 6125012668180596998164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 101553310987325458780586000) (lf 3178801) (lf 918828887084318764))) (node (node (node (lf 40134926016521) (lf 1026940568519524410) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 999900283486847014) (lf 1499191) (lf 1499191)) (lf 15369543845) (lf 3539325)) (node (node (lf 11879456905) (lf 666607519896076296) (lf 11879456905) (lf 11879456905)) (lf 175926223028272) (lf 1712305) (lf 139646432772120)) (node (node (lf 794655) (lf 8781650052977196253192) (lf 794655) (lf 794655)) (lf 8043708269824413548682) (lf 3260675) (lf 100060390408232)) (node (node (lf 59926403964965) (lf 828759098391920660) (lf 59926403964965) (lf 59926403964965)) (lf 1630359) (lf 3162431) (lf 8043699245025388494892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100063611666486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 7674539171474529533974) (lf 4228259887) (lf 4228259887)) (lf 6510321755) (lf 3391821)) (node (node (lf 81000834017446539126980612) (lf 105561170116672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 999913478834339920) (lf 100617327796375) (lf 100617327796375)) (lf 135805189808295) (lf 8053260299)) (node (node (lf 30238650343447) (lf 7305577260705321746440) (lf 30238650343447) (lf 30238650343447)) (lf 13624713411) (lf 8523800631) (lf 6442926104)) (node (node (lf 1351717) (lf 7674521151578461880332) (lf 1351717) (lf 1351717)) (lf 990906280989769868) (lf 3244303) (lf 6443040808))) (node (node (node (lf 1089541) (lf 918834387595395126) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 7453367393773962166294) (lf 16040452263) (lf 16040452263)) (lf 17114587355) (lf 3514795)) (node (node (lf 1187979) (lf 139646433230920) (lf 1187979) (lf 1187979)) (lf 11585104751532957909034) (lf 1957999) (lf 100064618414134)) (node (node (lf 120407194820755) (lf 7231817306008113594376) (lf 120407194820755) (lf 120407194820755)) (lf 1630279) (lf 893021) (lf 126450682888216)) (node (node (lf 56628003282983) (lf 891813890684928012) (lf 56628003282983) (lf 56628003282983)) (lf 14966989007) (lf 3195173) (lf 126451891093544))) (node (node (node (lf 13221798021) (lf 1144019866924613690) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 828753601907441700) (lf 1466419) (lf 1466419)) (lf 1859779) (lf 3424633)) (node (node (lf 139277) (lf 1026940568519573594) (lf 139277) (lf 139277)) (lf 140200686117039) (lf 16040911055) (lf 126452897726560)) (node (node (lf 4228112411) (lf 891813890416492552) (lf 4228112411) (lf 4228112411)) (lf 1663051) (lf 1153061708850118878) (lf 139646433427480)) (node (node (lf 26940786647049) (lf 7231817312605183361044) (lf 26940786647049) (lf 26940786647049)) (lf 14027448525) (lf 3309873) (lf 1144008871808286764))) (node (node (node (lf 79791760605864921497911300) (lf 126450683084858) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161703) (lf 882806693846089776) (lf 65425170161703) (lf 65425170161703)) (lf 13208400242012121219110) (lf 9059893259)) (node (node (lf 1204243) (lf 101166210834470) (lf 1204243) (lf 1204243)) (lf 141300197744817) (lf 974899) (lf 918828887084204056)) (node (node (lf 794689) (lf 6124985642184786214924) (lf 794689) (lf 794689)) (lf 42336231399437) (lf 3449251) (lf 1026920777309929512)) (node (node (lf 103915728511147) (lf 8781442893991406600212) (lf 103915728511147) (lf 103915728511147)) (lf 16577716375) (lf 3440961) (lf 9371864818334892130348)))) (node (node (node (node (lf 1335429) (lf 864791190456238134) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 828753600967917590) (lf 7449468971) (lf 7449468971)) (lf 761933) (lf 3293521)) (node (node (lf 918813498284261508) (lf 981896874993221704) (lf 918813498284261508) (lf 918813498284261508)) (lf 7010591510958326464662) (lf 16040878283) (lf 9328607272)) (node (node (lf 10256632915856606773254) (lf 8781316786604770230280) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15235375299) (lf 17114783927) (lf 139646432919576)) (node (node (lf 55528357437477) (lf 828747003226963980) (lf 55528357437477) (lf 55528357437477)) (lf 5436465227) (lf 3162391) (lf 981896874993221672))) (node (node (node (lf 4630585349) (lf 1026920777310273590) (lf 4630585349) (lf 4630585349)) (node (lf 91880723694654925561987088) (lf 8191291199919214952470) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1144036915530023070) (lf 3457383)) (node (node (lf 1695889) (lf 139646433427528) (lf 1695889) (lf 1695889)) (lf 12886450348) (lf 1648378493358686254) (lf 119852807700491)) (node (node (lf 981871590588432522) (lf 828752500516749320) (lf 981871590588432522) (lf 981871590588432522)) (lf 98531217785703672605851654) (lf 1810621) (lf 112158239719448)) (node (node (lf 88859811084653856798556166) (lf 6124994653782087483412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040714443) (lf 3260711) (lf 7527091331768779194412))) (node (node (node (lf 188423) (lf 125351037042746) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 828755801064947750) (lf 3959873587) (lf 3959873587)) (lf 1603340847750594628) (lf 3539321)) (node (node (lf 3288473609) (lf 1026940569861783642) (lf 3288473609) (lf 3288473609)) (lf 864796144030826654) (lf 140203773452463) (lf 3892641816)) (node (node (lf 6375858207) (lf 7231979435594699227144) (lf 6375858207) (lf 6375858207)) (lf 12175256455500754599946) (lf 2105599) (lf 918828887084204072)) (node (node (lf 10994466657705893576714) (lf 6494001592850987663380) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1810629) (lf 3473717) (lf 9371810775139363586092))) (node (node (node (lf 79174032212100) (lf 139646433427514) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578646) (lf 882809992917844030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007367) (lf 9328607256)) (node (node (lf 10134659219) (lf 5682227753418909384712) (lf 10134659219) (lf 10134659219)) (lf 9445602264933595545776) (lf 811059) (lf 94566053412888)) (node (node (lf 2617548835) (lf 7010429357724455305228) (lf 2617548835) (lf 2617548835)) (lf 100344237589254090412032012) (lf 3211529) (lf 4832313384)) (node (node (lf 103915460059277) (lf 7305793440084505690132) (lf 103915460059277) (lf 103915460059277)) (lf 52232909840411) (lf 3162439) (lf 9371927868729675431980))))) (node (node (node (node (node (lf 548869) (lf 9371972904725949218860) (lf 548869) (lf 548869)) (node (lf 792728653582860428) (lf 7674737328758622568468) (lf 792728653582860428) (lf 792728653582860428)) (lf 122610379350219) (lf 3342663)) (node (node (lf 352267) (lf 8043699256020504772672) (lf 352267) (lf 352267)) (node (lf 101717107957911) (lf 891820490707484740) (lf 101717107957911) (lf 101717107957911)) (lf 16577781927) (lf 6442647559)) (node (node (lf 12013756563) (lf 5534689829625983565832) (lf 12013756563) (lf 12013756563)) (lf 1597507) (lf 1859763) (lf 100062001020952)) (node (node (lf 12013838499) (lf 8191020978444014092300) (lf 12013838499) (lf 12013838499)) (lf 121509793849541) (lf 3178765) (lf 105557948629032))) (node (node (node (lf 1204363) (lf 100062001168438) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 7231916392896497319958) (lf 11879702695) (lf 11879702695)) (lf 69825498701915) (lf 3244383)) (node (node (lf 647185) (lf 119853210615880) (lf 647185) (lf 647185)) (lf 12886417590) (lf 15973761194) (lf 9060679720)) (node (node (lf 1677910037) (lf 7305586267904576503816) (lf 1677910037) (lf 1677910037)) (lf 11953940561512800755716) (lf 25233924214) (lf 1026926274868150296)) (node (node (lf 125905692565667) (lf 7674584201973245181964) (lf 125905692565667) (lf 125905692565667)) (lf 6375989323) (lf 3326231) (lf 119853210615848))) (node (node (node (lf 10000343173) (lf 9371981917422762115126) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 828759098794573850) (lf 11879702701) (lf 11879702701)) (lf 6913040483) (lf 3342703)) (node (node (lf 1695879) (lf 1026932871938179148) (lf 1695879) (lf 1695879)) (lf 69823350956063) (lf 1958095) (lf 918839886160166976)) (node (node (lf 761877) (lf 7453232278088559411208) (lf 761877) (lf 761877)) (lf 1035941177349128326) (lf 14093884496544902529086) (lf 125351037239320)) (node (node (lf 1035923583015338118) (lf 8191029990041315360788) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53331750412361) (lf 3309867) (lf 9371765739143089799212))) (node (node (node (lf 1368199) (lf 1026932871938015290) (lf 1368199) (lf 1368199)) (node (lf 20669939748) (lf 891813892429758502) (lf 20669939748) (lf 20669939748)) (lf 15369789637) (lf 3416479)) (node (node (lf 9731940489) (lf 1144039658134208608) (lf 9731940489) (lf 9731940489)) (lf 1144019320927797406) (lf 16040730801) (lf 125351036780568)) (node (node (lf 14966579351) (lf 8781532959386884407304) (lf 14966579351) (lf 14966579351)) (lf 14698520779) (lf 3195139) (lf 1144008871808172072)) (node (node (lf 1417261) (lf 7674593213570546450452) (lf 1417261) (lf 1417261)) (lf 2023647) (lf 3391803) (lf 1035922479140896812)))) (node (node (node (node (lf 286739) (lf 981884780365168694) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 828747003898052630) (lf 1433647) (lf 1433647)) (lf 999920078253801626) (lf 3244363)) (node (node (lf 1400971) (lf 9371864829330008408128) (lf 1400971) (lf 1400971)) (node (lf 135802102669479) (lf 936857586492899398) (lf 135802102669479) (lf 135802102669479)) (lf 135805726941383) (lf 125353386082328)) (node (node (lf 204821) (lf 6493920521460625080328) (lf 204821) (lf 204821)) (lf 5570617411) (lf 8121147495) (lf 4832313368)) (node (node (lf 15235080355) (lf 7231799293808627335180) (lf 15235080355) (lf 15235080355)) (lf 121510062301325) (lf 3326221) (lf 1144019866924613672))) (node (node (node (lf 1597587) (lf 8043699250522946633782) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 891813891356016662) (lf 12819226795) (lf 12819226795)) (lf 12913288357932668928030) (lf 3408225)) (node (node (lf 647199) (lf 125351037239368) (lf 647199) (lf 647199)) (lf 12886417590) (lf 7315693645) (lf 94564442800139)) (node (node (lf 1269787) (lf 8781325793804024987656) (lf 1269787) (lf 1269787)) (lf 13758931077) (lf 1007707) (lf 119852807815192)) (node (node (lf 1026915284114751620) (lf 7305703363693911605260) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7449862223) (lf 3293467) (lf 8053850152))) (node (node (node (lf 11074117765) (lf 105559559241786) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 7305793443383040573466) (lf 11879686289) (lf 11879686289)) (lf 15369789603) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 1026932873280389196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 96111964126363120197550110) (lf 17114718415) (lf 9060679752)) (node (node (lf 516127) (lf 7305703361494888349704) (lf 516127) (lf 516127)) (lf 44535120437257) (lf 140204310388959) (lf 125352379449368)) (node (node (lf 26940786663461) (lf 6493947549655459119124) (lf 26940786663461) (lf 26940786663461)) (lf 12396576851988690042896) (lf 3211569) (lf 981879282807029804))) (node (node (node (lf 40134926082057) (lf 119854821228602) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680295) (lf 1071957877524906022) (lf 34638307680295) (lf 34638307680295)) (lf 125909249589412) (lf 3359103)) (node (node (lf 14026940553) (lf 101164197568520) (lf 14026940553) (lf 14026940553)) (lf 106115691421881) (lf 140753461969072) (lf 819749693805658136)) (node (node (lf 532505) (lf 5534689831825006821388) (lf 532505) (lf 532505)) (lf 1679437) (lf 3293443) (lf 918834384642424872)) (node (node (lf 26941055082509) (lf 7231916391796985692180) (lf 26941055082509) (lf 26941055082509)) (lf 2023575) (lf 3244351) (lf 918828888426643500)))) (node (node (node (node (lf 1106053) (lf 864791188845625398) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 7231862349700968775702) (lf 7449485359) (lf 7449485359)) (lf 761947) (lf 3178833)) (node (node (lf 95117487743109) (lf 1144019866924875840) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015642742935) (lf 1071971072872398928) (lf 105015642742935) (lf 105015642742935)) (lf 9076870067985174806694) (lf 139647037456408)) (node (node (lf 84022336846697872777953286) (lf 7453151213295266594824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 15235326147) (lf 7986798647) (lf 125351036928024)) (node (node (lf 2751766563) (lf 8781325796003048243212) (lf 2751766563) (lf 2751766563)) (lf 990904631520952460) (lf 3260687) (lf 126450682888232))) (node (node (node (lf 872488965) (lf 9371864823832450269238) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 7674728322658879438870) (lf 16040583343) (lf 16040583343)) (lf 14967070879) (lf 3391845)) (node (node (lf 1187975) (lf 125352379449416) (lf 1187975) (lf 1187975)) (lf 11585104751532957909018) (lf 69826438291535) (lf 1035927978913873974)) (node (node (lf 86871821664394) (lf 7305604282303086018568) (lf 86871821664394) (lf 86871821664394)) (lf 56629748359235) (lf 208915397443676) (lf 8053653528)) (node (node (lf 56628540153895) (lf 909828289194442764) (lf 56628540153895) (lf 56628540153895)) (lf 16040730831) (lf 3162407) (lf 819749694074175532))) (node (node (node (lf 7231862348606289805445) (lf 112155286896698) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 450611) (lf 828759099465662500) (lf 450611) (lf 450611)) (lf 1859747) (lf 3449251)) (node (node (lf 3288473613) (lf 1035947767908532314) (lf 3288473613) (lf 3288473613)) (lf 140200686117023) (lf 16040911023) (lf 9060679776)) (node (node (lf 6375596059) (lf 909828288926007304) (lf 6375596059) (lf 6375596059)) (lf 99739700883462732043010058) (lf 1153061708850118846) (lf 819749693805658152)) (node (node (lf 1333091880732508168) (lf 7305604288900155785236) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14027432081) (lf 3375413) (lf 864785691287486508))) (node (node (node (lf 79791760605869320014209030) (lf 8053850170) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 65424633159703) (lf 891813893100847152) (lf 65424633159703) (lf 65424633159703)) (lf 13208400238163494748198) (lf 9060024331)) (node (node (lf 1543675923) (lf 101166479269930) (lf 1543675923) (lf 1543675923)) (lf 106115557171377) (lf 1007715) (lf 981879282806915096)) (node (node (lf 6510092313) (lf 6272559594774731063308) (lf 6510092313) (lf 6510092313)) (lf 51132727140421) (lf 3547567) (lf 1035927976698888232)) (node (node (lf 97318390292621) (lf 855785094202769428) (lf 97318390292621) (lf 97318390292621)) (lf 16577519767) (lf 3522881) (lf 981879283209945132)))) (node (node (node (node (lf 1597573) (lf 8412580088802280210486) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 7231871356900223533078) (lf 4228243495) (lf 4228243495)) (lf 1810651) (lf 3342673)) (node (node (lf 7527046280383705464964) (lf 112156629106760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 9076653869361651925142) (lf 16040878251) (lf 4832165899)) (node (node (lf 100615985488019) (lf 5682272789415183171592) (lf 100615985488019) (lf 100615985488019)) (lf 1017924579749298371) (lf 2023655) (lf 105557948629016)) (node (node (lf 2751766533) (lf 7010456379322219577356) (lf 2751766533) (lf 2751766533)) (lf 5436465223) (lf 3211543) (lf 112156629106728))) (node (node (node (lf 2483134469) (lf 1035927976699232310) (lf 2483134469) (lf 2483134469)) (node (lf 11215841098488869093392) (lf 7305649328194964455450) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510338141) (lf 3162479)) (node (node (lf 1302667) (lf 981896875395989580) (lf 1302667) (lf 1302667)) (lf 1564735) (lf 1648386740299874350) (lf 6442926087)) (node (node (lf 221205) (lf 6494001586253917896712) (lf 221205) (lf 221205)) (lf 12027736542807803314182) (lf 17181671612) (lf 1144026463994478616)) (node (node (lf 88859811120685952419553286) (lf 828744804740546580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14966972615) (lf 3309863) (lf 8043600165833586163756))) (node (node (node (lf 319495) (lf 8053653562) (lf 319495) (lf 319495)) (node (lf 3691405331) (lf 828759099599880230) (lf 3691405331) (lf 3691405331)) (lf 1603340847750594596) (lf 3187075)) (node (node (lf 5435957257) (lf 9371972930014716657754) (lf 5435957257) (lf 5435957257)) (lf 1144019871287656622) (lf 2105583) (lf 105557411561496)) (node (node (lf 10671579287) (lf 8191210127429340741640) (lf 10671579287) (lf 10671579287)) (lf 120410416455883) (lf 17249067201) (lf 981879282806915112)) (node (node (lf 10994520702000933650442) (lf 828753600833699860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1810581) (lf 3522869) (lf 918828887084433452))) (node (node (node (lf 9195012228) (lf 981890277923422272) (lf 9195012228) (lf 9195012228)) (node (lf 11437512780695877238806) (lf 891817192172601406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15504007335) (lf 105562176487448)) (node (node (lf 10403094675) (lf 828739306377019400) (lf 10403094675) (lf 10403094675)) (lf 1153027620231151800) (lf 679987) (lf 1144008871808172056)) (node (node (lf 2885984291) (lf 7231790286609372577804) (lf 2885984291) (lf 2885984291)) (lf 100344827939109294114897932) (lf 3227913) (lf 112155286781992)) (node (node (lf 103915728511141) (lf 7453367392674450538516) (lf 103915728511141) (lf 103915728511141)) (lf 104576584825608357357961290) (lf 3211591) (lf 1026915279752134700))))))
set_option maxRecDepth 524288 in
private def p21809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4602f8b10964b03ec02e8b2496df019c5b74adb811e2b6a56ac08f15a90db6048836c8143022c050409f8116027a553c067154d071603381c4839b019c0e641c980ce07220e3c067038d072e03381ca83cb023c0f2434780d20d1a092c065024902060318080813b022c04e409b8116026a09bc08d026d04ee046813a97a703bc59b4a9d80ce2a722bfc57f0c9e17441214bd185d608541214b8583a62e125a2c0dd16892f3e15d8204966b085407082eb0479171659a85c4979b073c11f4bcb808a039c55a46138c2e0f422f8c4110879156e2ae855a860718ac2f842fb860614ec17d45bf8be6184a2b7c0150ade16fa5e4c0f7024e045a5e3c08d02c62ef22cbc0670906071a059c0b30b2e190c314842c96af2d5c0ef4bc5876a13ba5e1c59701652f06011801d00f92efe07883b3019d2ef60788b9b876a033a2b9c57301291806043856a8b2b02cc2ca864f0c022e622d8c5fd0af516460598b9b0b2115c602d80890ae22e720bcc5b102f12eee186835c96572cac0594b1184322c425dcc0f117692ede2ff860d8cc218325dac08f044a033a5d9c05b0166164432f857b00ea00140d94bb1849e033a5d7c067044e033a5d6c34f07992ea60aa808517512eae1398b18975303ec5d3c2730ad52cf605985950c9e180459e4ba588e616625d1c037012916660598599174318ac32284c0973b0e7402d830d17392e7e02d8b9d869a0cf25cbcb9701652e6e32f8617079d2e6602d834d06812e5e2ca8b5100e9166e2cd80b2972b150c218411980b604ac08c4ab388822aca5c9cb510c352e462c880b2971f12640d64b8d83ce08fa0d9c1b303791936333864d0a0116362c685be8ed30b0c3b44b8b80b6074401d807097132d442e84b878256036c0e9821316312e161758242967311041e94b1980b62ce431585bf0376003c0028b189673016c2c185a516712cae59581be9707016c095811a9703079c1294b1f802a02cc58f85668b8f18ac2e34b7f830a0822303c5f30c0d15ce2b980b296fb013c0fd8b7b830a06aa2c9c59301652ace05983d3156616425bcc24d04112dde098874283b70acc0ed4b0980ce2c225bac08703b52cfe3338b3e96e719cc2f3c6670bcd16c62d085b08bb3194c33385d916c5163e30f85f30b1d2dc602981128b1b18ac2c6456f8c5615ba5b7c22703892db62938b6b8a6e194c33386648b8719242e14b6984b209a42ef85f90cba2bca584c2271611188e33386228a53143429446558cae19525b3c59901652d965a4826896c709641344b6184b2099a5afc16105cd2d7612e82c9056d2c1612c8b0496b70edc0674b59878610f25a6c25916992d5e0598b1f0b892d560248ad096a7018c07780808b77193c2dd4b518c9e15fa5a2c05f03a62d1203fc063008e01fa5a7c05d023115ae02e856a969b099c57382b68bcb19c42f24b4b84ce2d2657d8526968f171459a823e968b00e40384b3f8bb2099a2c4c6610b1115e6587823e8a9315e42a44b2f8cc21712595cb2f0b7516de02f8b3e8ae7164432f85868ae3181c05985730b3515962db85bf0aca15c42bd860516552d0e2ca80b296572cac03a4b418c9e180259fc18103792cf62398b3b861a0d0a59cc0710006045a59bc04915692cd633085ce966702441d880ce96632cc40594b2d965a02ca2d0c64f0b412cc62d08b2f8c9e1652596c5971586045a2b5c0b30b2a15ac2d0811c8bab15c42ea4b2b800e0cf22cec65f0b392c7602e8b1c9653017401d80db02562c9e0388b0d81662c342bd45ad8c8616b258acb150b6d2c960a981169647197c2db45fd8cbe17f2590c0b30b2a15ac300833a8b5302cc2d48b1f8cc2164a58ec0fb163702cc2ca856b0b4204622d1c5a30c8616f258cc11700e22c5e2ce8b158cbe15ea589c5710b7d06ce2df80b30ae216620d6c1ad003a06ca09cc08d027104f6046813c962306040dd413d820604f2587c0b30b9a2c3632f85909617019c1198b0983060712583c01f006206aa337c04b00f515e633785790cc7198c29b4aa3811a04f2170c50d15450b7e17080c905bd178e2ae84cb0aad15de2bb85e2960b0adc294c5290bc92b9e57385e4960706340c78508960314345758aff8a5219ba57ec50f0a492bae2868aea95c32b842f24afb8ca62be633385d88aeb19542ba85f505d914a62bc86510a512bde11c82ec95eb042c1344af38a1a14a2578c18700652bbe0c2804f035d2bb628a85488bc319c42f04aeb8a5a1522574c66f15cf19c42eb45db84d2062629b81890bb52b9612b826895c70f5c27746218ce21882570c6710ca12b7e32b85da95bb094412480ce95b708bc0f24ad98886195432b863095af1454162827a95ab06140fc81e495a70fcc084407980c603b403c4ad180c601fa567c2bb0f992ac618c8ab0959b16dc32f85cc8bdb197c2f64acb8abe2b2615d853e958f01a428f8346958b180c561c6430b452b0603483b9157f0d1c55ec47d090a142255dc0c1018e00ca55cc5370c72062632b8668830f061c0c48508956f0e741e846258cbe189255ac06300f92ace32f8616956302441dc836c9557024418a8aaa955f0ecc556c06906260d1a03dc06301de01ea555c38107620db2554c52708be194c31bc6670c6d2a9e2498a9c954b10542004aa38a4e151c3288aa18ce219ba54fc5110a512a760c5822d0399) (ReplayFast.packedGroup 6 0x33560ee85c919a717cc25e4ca5994a12f2668c33100a611ba667c067038e00a40674ccd8ca618dc22e4ccb8996332628c8554998f148c2844cc3895e330a662c40b18be0fe2661c32308b90ffe20a842707fd330602880a095232a344ad834b152132fe4a08a650696299a58acb1500e932f620d8b6c99770afc2f1c5190bc532e627084a8996f32dc4ca8371131d32de1b98375146d32d62988b6c996714dc2ef81a316c132c63298a9e995f18fc329852a93a327440a0897a995b177c32e8a9e8117022c00c808f005206c41054cab88be32a631d85dc96f30aec5bc4ca784ae043c1344ca58c562d9a651c14112e532860c48b60993f1494645cc8b0ca5327600c80290355326e045808f041511ee23d85089933192c31d845c992f11242844b798116023c5bc4c958a6218fa649c091011e2fda645caf916c1267e645899e84fb144413e85250aef15dc32e4c918122023420849a5828a04fc4d24c8f857609341824c8d898a13ba4e9c13f16c9267e4e98145133d322e09f814112f93226116818b038d321e58b8116990b089c63f4c838322064c2844c81810e08445b34c7f8306071a63ec3a5061a0d0c5db835c8ac7017c0be856298f70ea41868c7988e60d0a63bc473068131d604483a70c6931ce0b0813698e308940f98c6f830a0792636c37306e225fa5b5cb6b153d3096612833a85030f042aa427984f213d414049e98426085c4f4448b87ca0c6c2aa848b068d31ae047822f019d03ee07b80fb12e12c6e02e8b1a98d3015423681b096eb015401945c5842208f42e28b7498cf08440bf81e903b9319606680bd1782071a62fc3b918bd271e4e383e513812cc60a68b310235318e0b0822f05b93186223845e98bf0c641a34c5d84ae177c1334c55884214342258367081631542524c5b865a0f8a62cc52307f1315e291829e98ab12d4212854498a7095c162827c98a30cb42374c4f81fe04da626c44b0949312e21083670815312612a8268988f109c2014c45845e0b8a621c5610a7d30fe61f82689883113c2268032987f13d42924bb1848e2ec261ec4d1019d30ee29b84f10a4930e6298866304b2179415c4c37898a155a61ac25905712d7e1178b5e9867017c3028b4116262d0c00581bc986302241d48634985f006c0d54c2d88421042615c051013916c619e85b100e919a602e8669158a0472614c4510949010606b8375008215ca613c03d06960cf4612c5b100e5301606d8c04808b011404e4c2380422a8a610c4330815307e0af8103026d307628d8556983703b460cc04b1569305e0ac8273022d3056236833298270364020837b01292d1e0f48b46891f122c24785089823080429f4c0f8a3a1552606c31b0a11302e303833a96af021c10d82b316ad2c5658a81bc98130ecc1a34c0781a22ad2602c0d51205300e0be8b8b162a06ea600c3a10c692ffe0328165019d191e323802d02250bde17b853e97fb13642aa4bfb8402026a5fcc16504520bcc14582dc97ef13142544bd784320604043805f168616ec5eb4bf582d20b725f9c4230a7d2fc6114816917792fbe184833a97db131c0674beb85360a4c2844be9889612aa5f3c4690a112f9612c82b497c7006c5684015958600525f0c3b307b113a6274853e972b2e542bd4bdf8c6a166c2bd860700ea001c19d4bdd8aa60b9a5edcb670c5612fa5dfcbbf05b92f6601181aa813f079c04f4bd7837609b416e4bd596a201d25e4c3c115592efe11b855497770c2419e4bad8a3615525d4c0fd02492e8e2a9823705c92e7e17482dc972b167408c4b918b422d3a5a3c21102fe2d1c0ee4317862e1422592c071162e2c925c3c59d169d2d7613d85e10bad011e0238ab4969b16f4561811c967703f408942a382562c9214ec29d0a0a0a8a59cc0fb023915ce04185728367017c0d94b2b80be2caa2a4c52d0a912c162888b04957f01a455f4571874a15c22b2c0610ac92ca60a68b2895830c6456041db810e076a576c0df17592a961d08b388ce302245dd466d875e2e52335c21f175119a61d38b3a8ccf05345e4407d80d201f2332c069177d04660a681188cc305345c3465f873e2e7a32bc0831745193e2988b4c8c9314c45ae464780a606aa170c52d05c119162968aec80eb016c03a407180b601c2039c05b00e501de02d8076880714bc20143ff8a5e0ffa0ddc05f03750256041809483bb021c0ee4133810a04ca19fc061067d0cf6030833c86b302241ac433b80c20cea1a1c06106850d0603083408383017c0e041bd80be06f20dfc05f037d047602e811c8237017408d411780ba045a1abc08906ad0d6e044835a83bf021c0ef435d81120d722a2c52d0a890ad629882b4880b14bc20244018a5e1002321c52f15490ae629882b8856f14c415b45478a5a151a31cc6570c7118fe33386648c2b199c30a45cb8cce172a2b4c64f0ad118d632f8b908ac7197c2b1460b8cbe18fa2fcc65f0c1517de2fc85f68bd717e42f545df8bf2177a319c6350c6518f6324863c8c131924304463b8c9218ea280c6710a0117ce2f986468c5b17cc316461f8be6187a315c62b0c8918a632186288acf19842b345fb8cc217ea2dac6610b6914de33685368ccb199429b464b8cd614da2b6c6690a6d14063258500802b15b400a45698ad200522b3c5670029158e2b18014859f0acc0aa821b059d)) (q (ReplayFast.packedGroup 6 0x280223dc68900de1a8a13bc2770d2e276a13bc06713ce0744351427183d6018c48d83e700c623b4033890d00ca241c02c86790dae1a8448c8913073e11ec0718271123a09dc23884e3121e018c033890d0d46126c0e7846d121509de33c82770da911ee0328063029a241a13bc0630d6223b4033890d00ca241c02c827104ee247412a847a8d63018c033890d0442084c48e84e3121d09de5a18b4106860044188830f0ad609dc358427188e608845a18b4106860044188830f0ad609dc13886b18a4a140432841eb80c608040f58d230d422462353c60316822b0c5a18009169d1a8606380b707b2018c033890d00ca241c034891500b2108c1f18381071a053448b88fb01120e9406a84ed09c2243c48e89e916791a4e29586928caf102455141eb9a4607aa308c2bb188515ce10f8baa86a32be413541eb8402031c05b806903d6281c1ec8069140e13b44f88573032a249c1a8853d071e260410681ef0d610d460348a0709da27c403389e303a60d422c6c38513010d46353852b0cb218241a8832107c515ce033806913c6281c27689f103a601944e086a70a56194c57c866104e2099a0f5c2010696008c50081eb0ae633e44ed457380ce279c0e889270d4d07ae03389e7065a11b44ed81d10d4e1a84295841915b1008e06380b707b213842b9806713c2280c2398221075a0dbc011861113fd008e03389e109da27bc0e980dd140608841b780c500460e144bf8083125e07944f581eb0b6e163432b457386de13b41c0838d0d8e15ca497c0c30042079c09b892f12f205044e7492f80ca016406e81d3042615e411f85cf0b12195c496c14d12dd15ce033806500b227744de89e512ea03744f483a5006e24b40f3814d0ae524b6062802303ca12a2363c06500b21b1c4e489f5141a262406e81d3042604ac0a68089074a00dc59346c780ca018c02c83ad0d8e30144e189f3130604ac0a681d3010600dc0388b5119c51b1e1d286c6925304ac51649278a56341c32d46b7951e11de1a58a8a8727295c67f420180d2018c1c9820112aa2a1c23b83e113f111de1c9806300d208044aa8065145e04a408584768d2f11b467c468f828a04fc4d146858b3a045a100c6b7069e0e4c034806504021a141f0812b14651a1610086b707260194096812b138d080635b820108ef0d3c1c983c90d261a1429586530cb2194431b863d154211dc34786918846316a23bc4770d22249c25a84cb0d2e19ee286854488ef143c223847708c2074433d492780d2019c28f8451092d0f2e1b384a484031adc1a78393078e0f241e586930d0a14ac3288aa10cea0f1406280b700d2019c032805908460f8454d8a33073229c44938a9915d61a5c2ae85530a7e13bc177820104a5249e139821f1661248628f849a921304fc49b46b780c60e4c0348065124e05340338945078e0f2c691891501ee049c68c8221042625a4271894e87270f2c1e483c7069a25742b084df09d614e42ae892d1212248435b839292430fec033806500c601644a48921129624fc2048217128e022418683570b7e05342cd46b787f6019403186b7081224c4497893912511ade06280c300d20194031896d07f211cc291851f05ca257c35b493187c224c249cc30d18f62edc1ab4931926205d433f493585862baa498c063024e247448b86c7844211cc308c30d0c210e4e1a4834d07920f14031896508120e4c34281770d8d24261e583c7069a0d244ae84df00ce01940318909128624944b38935044224ea484c06500c60f844988939044224244838b1d827e247a484c063127624240a680f7024e346249dc08502a605c458e493980c624ec09f891c9263019c0318931027e2432496c0c70186019c032806300b210f44a4892d12da08842398c23127202140a98ca492bb0d241a683c70796031c06180630042345c4b28d25087a347c2a0806300ca2494033894300b202140a9866b12ba154c4b38221174934960108017083e044c1f14d238042005c0894d21861a0d5a68fcaa31269346e0a98b1c9847030c6114d1787ba0f8468b834d1a360ac259fcb3f0ca534760d08b608bb317642954d1b8a7e030c05b80630042005c15d809b026e23f647e88fb0282242247ec145027e23f268bc349069a018c4a983e1078e0f2c686806700c6250468b806300ca248c48880f7029a346633a8b1a9a2f0884109895b09c6253268aca8712a916c600980050b61244e0348913069a0d3c4fe491380d2018c48a83491225343603280631a192a1e1a6834f150d344e2bd85fd0675309e1848c2694c307545304d119952099a687cb89047d3436684891100ca018c685c12712453426095812d137d2d365a681c092bf0194031892d04e6257a683c6330836110a682c6cb0d0605dc3624d0381ee2c6a4e2c12b025a2712680c1f304a533fe03380631282297c0ea8a5494af074c0e88a5699fb06cc67dc013068533e600b8023036133de2c08603069a0cec003807299eb2c5c08d4cf3842606ca2b2c565037933c60be8cef844206f25eacbd50c3533b60258ad095772aec1a34ceb87820d1a674c48918fd2ff62ae8bfc99cf0c541b64ce58a3a155a671c21701ae2d0a670cb03038918461ac84bd0c56184266fc3fd02652ce60a98b3899bb01740ad8b6699b708640e04cd982b2047266bc42106be3082669ccd30b81) (q (ReplayFast.packedGroup 6 0x574336493f831a24fa349c0550d250d5e1ce83568717058c1c5465782c6195a04dc0e9013525962b08c8e92bf0b14322495d82d22e8a4a2c55f1289080623f820092af1574665456588e615924a7c085010e30d24a5c231019d25260d181f0928f060c0e2494585a633920cec19d096231824a1c227039524fe14281c89277060c0e449398c6a24de006833a92572c5c03945b183d22cd22b2c5b10ac9248e1e181690aa610f2484c18119b5241e21a840c8d2f05f410f81ba808b039c022469383e61a262368185035d16d60b18c4e88a7142418b84530065163628689228b171584277435786160dc41ab4563890233aa2a6c2e3181e0b721c5c3bb081210f21bec45506ca129217cc01f022508062818b0303fb089c0e3409b83ee014404d40f986120e7c609858b01ef2d0419d40c781da020204fc50f088e3334293405988320df201cc47319dd00961ee853e804703e4032820101ee07f4011892b06960d34012803900b213a42b1405980ca108461180590716263c0a08a1080b301942b14039804a00e41ee838f0b1900e6274836f025a036c1a68065018e030c03380590b1a28841c482f90a7e28ec5148089074a0c341098b450af617e431a8357029e05441fd8a31147a153421e4025825a036c1a6803900ca031c05b8067004a005c1ec858d14420ccc22c846d143207440be8b8b0afa16d40a281a5013e26522dbc151029e2c0207cc20103fa008c07c834b0d1103e607b820103fa008c349853d00ca042c0338039069a16dc2c68a210d2e28640e889c501b62e2c2bd80f914520be42b1c145132903e6591806500ce28840be8213037a0cdc4878a15010a03e42b145b78b6e0194484806709da1a5c2708937120e07440ea8a1a920f04b406d803900ce0194038857b164605144c68907132d24de0328145131516de03280c500ce287c09684ed09c2289c51c81d304262d14239857b164616dc6788a2315aa285a495c2010d27008c344c06500c6243c58e458d80ca16341a5834d146d080607b8023024e080403480650d121a4c32d8633028e110c156842518b1248e57f85448403008c09382010d111ac60be86b08d6f1adc30c4393829a0e4a48ec1ab08dd245e2ae8554922709b4631467589820bcc48b439381c22c6a1c8c55d0a7d03de011810b1a1a0e44031839312b207f41cf802300ca248c07b8675029a038c5c8806300ca248c0a68067128201640108b43043e04fc489895087270e441c9891d0b4e181c0fe806312a60c24033894100d2138454883ad18f1247603183910046019449389228727018c0328391124607f448e836f0702255c1d2830d0d6e167c1c98153121e24ca35bc60d06b10e4e1c8806300460194492892287230e4406e80d303fa0d341a5839314f229d448489ac872713b41c880d303fa0d3405b8069002e1adc4dc83dd09d62fec29f439183fa0d34034806707220e4c35b8a6b17161a5c52d439380460e440fe834b00ce0e4c5328b4509da29d21c9c02300720e4403884ed0d2e0e4a493c14d124b03dc5a74391804601941c8813f121e283a48cc15b169d0e461c88022921302dc00b838d01390e4607b8b9483fb07f401180c300d2008409f8391026e294a1c8c0210186008c484834f026e0e42333c42107290e4609f812d01b601a405b806700ca016400b868f1486292c5098a4f013a05341c8838914a20be4044839d14922d141098b0c8acf0b0c58041fd8046031c06180b700d200841ec81fd0ace13a42108aa30d1d159e06380b707b20e3c27441fd9212008c034806703fa159c27680690cce074c0a289ae8ccf04b406d8039018a030c034806500b201c42bd85830b3a17540a28991135e199c5e88213048609b45cf89ba8acf05144d541fd818e02dc1ec890900460e341c281fc8407005c5ec41fd816e005c04d813f025a036c01c80c300d2019c0328059004207f4101813714a228fc5228a4f1486284c1858b8b01ee159c2be49099212008a100c4410401242603180690186008409b89088acf021c0c08566922f1504172490f8186008409b4023921e008c06380b707b2348c0f5c42307c5008e48780231a4607aa489cc73126516360328063124a0d2449541eb80c6244c48c402380d2019c01181eb1a46278a0f5c937124e00f401181eb02a2036c06380b707b201a403280591a462704095891709c213b450489f1075e074c038857b18ea18d450280830b1924de493834f004601a46918a06926309cc330492f8a3e0fe204ac1ef0129249e034890f0046348c4fe4023921e0d2c1a68d230046280248ec0c7016e0f62487c90f03d61094034806507f2148c15642f9818a02dc17b825309d6304217bc2f905ed246e2cd861f07a1245e033806913c6084c11089f109c6282248ac5df04d5243e48781eb00d201941f089f9137e0eac0ad806713be01944df8063122201640958675121a13b44f6490f80d2018c1f0891113f20d344fd490d81ba074c109890b8c6a2c6c2bd800300e1241e2398cf0920b06040d948ed8962068c13584659952119236bc2190b6d1b560e88c028d8f16ec0de46b1839e33ca351cb4915c91a864b58375120919e65a48b6288f7074452d41eb9a4607aa138c65315f22b920f5c27100d2018c48a81eb08f509de4eb8141130109c6138834b03d6008c1a5834d04ee) (ReplayFast.packedGroup 6 0xad6164825d056930ee2288c3a9ad303fc2064d67898630a24cec1451339266e0a2813f133515961d685649acb053c071859a934304fc0a289a0939b27344ba49d5828227524e6c1411399267609f899c8f8706840cd87c29a9f00ec6a74d63807601ca6b0c1d30b79357e0e581c7051e2c0a6aec1010225356e64181e49ab30eec6734d578316165a6aacc8315b5354e5c4823c9aa311fc2844d4f83aa01c26a6c03700e5351e00d8d469a97097415b4d4982c604da587c217161e19a22e2c17f03d217126a3c02f066505e60a68d4502f2045a6a2c12712f5350e0c5822d038935060068013036534fe69f889702e21caa69fc17502de1d3269ec3af0746110a69ac05d00be09fa00ac27f1a6a017400a4d3b86ce30b269cc235039528f620f89069427284c2798a3c9427284c2934d0f81ba343c03a4d37873a0f3a69ac27b04fe05645a74d338a36155421a8d3187760db2697c9fd098e1292696c4c7094d34ae11782e695b30aec1268ad89a53179415b4b9780b62e5a693cb03039134962448aac924b056c4924b9b81de018c0b48b9a9a3f023c11680ce9a330e94186833a832707940c984a49a2f040c32b4d1182b60472686c0eb07620e1404e801f06d9342e22584a69a1313142534d07883e103267fc0dd00e933e61aa84a499ef095c6454cef84b20ada671c25d04f5337e097864899b7042c5b24ccd896626b2665c53104b21402654c94108e62552365c0230d95249e2628c4c8adf05f42b786968cd3085c33440d7824e249a01fc0d7007d311e2968c46965b017459646a780ba1a9a612c34f007a01ca2dec5bd0b0201c400281bc932b04ac4ca834d1586046400880031849325e0428d1a848b092c12280ce89bb146426e8556991f0964645c10f16c930f62678c3c98f30b5c16a80ce98ef109c3224c6185861c0262ec3b107b12126424889a98b7298c0e8895098a729c421e4c4f889611ba4eec2c313ba2d82488cd091a162442611c2591845311e297853110e130fe19583e29877130c2534bfb81222fea617c2c505861eda611c2c3056d17c657a8cc6881f17c42074c13819a304a60ac22503c929c605c8a70982702f41294c1182be040c0924c0f817603341ec84ee980b05845514c03805a30ba5fdc31500652f6618a89fd06d92f46126820c97570efc1a34ba58a2a314a424c87d058221225a2c44b189a12ac0c28b909037206c213881c963b12cc3d247b588e61ed240ac52115ea14223c7c81516891dee161880a8ed71de43c282c10f1d1da63bd87690ed5295e5c88c4c927b2c7449e8a5714a92e8e0cd8b60972b02ec05c82e2972312ac26481e496af211c5b64af584c22d5a062c067018a2bd259fc3ef0a112c7659f8b1c97170edc1ec4b5784c600ca5a4c3b507b11dee16282c90ef5243602f890c968b214c1648820967f07540e78940967b148c1318508966b0b0c15a4b3185821c7258eca5f14ae253240ac2c505862052586c12318b104060808508960b096412b881095ff322c5794ad7836e2b5a4d1c18113452bde3d781b711d12bd603280c305c60a72575c46504cd28fe0d18a3e95d302ec05c82e495cf0b1417643d18b1e0f4256cc561060128f651e845e95ab0ca41f14ab989fe1002231c4b108c518e6071859088c7068c2b6863915be09ac133810b09fa118c1f14aa5884e1d1254dc0e5079d2a662ae8556951710e42aa4a798aba339250bc1a3142d1d7e0d0875e88c70c842314a7181960f62529cad90a49293e52785df04ce13e427a8b6c94a3095c288827a8d07008c34148478a1a14442878846949f197461d4a4989fe2922525c19b04cd292657a83e2948b06545a54a43833628224e7c9cf09e213e45b24a3f94262bca51ec4f51a212476258891c9473068c0d08760923b068c48e4a37834606843b24a338836105c46c4a318792110a3afc1a30ebd114e28f8452945b043c3934a29883a106c465443f858a2a7c328843f15421912463c41b118d222620d841d1111231e20e88c6944f106c20e88cc9447107c510c05500a60f8a2bac5750a4d287e56c8af2943712c431f4a19838a125a48ac1a30962245250bc1a10ecd285615f8af69427194c57c826709fa2aa2508c523192d283e0d189f993f22a7a28bc51716d928361e284b509dd282612b8266922b245429b4a07834609aa18ec031003e0c7248ecc5d0a6d0c7618e831512392816027809c9407065413349fd87620ef427749fb9572117a4fcc257167d27d628f85088d930bac2a186c893e705d40b7874693e313ac10649ef83ea13ba4f6c3510a4927ae28d85088d9f008c36746c580461b124f4c1311869279e0b082e28a8f1454162854693cb13cc29249e38abe15524f0c2c315e62b845f249dd95d2151a09ec15f0279276e59f852a93af195429549cf8c7e15b43298adf187d0d461a886529393048408449c7884e2c024e2cc3515ce2d82138c271153d270e0d4846e938309342c549bf80ba2cc24d7c503135d26f6161864e937705c439349af889233124d6c52d0a1a2db2245c3eb091526ae02a8c14934705545ab49978a622c124cac0df19ed26460418ce28cd30394121457182b619a204ac0df0ae100fe01f8094931f055c66f498d875a31da4c5c415188d076e10d81da92db038c552496b81c22f424b4c3a906b9259e1d286708cdb)))) (q (q (ReplayFast.packedGroup 6 0x165a716c5b1098138ae4b981d5098138a62d386070681180e31486029b0b0324095896f12f636144ba828d039607142438b029b0b380c095896f07da260406d814900b605944be822302be25c40428b430b762d04714898d068601bc6c24e2988e6389e1f689809c2b37ac4bc4b2984da350c4bb821d010e03240e2818312e600740e580b9156a23ec59483ad1c29389647d80db12fa0524064805b1c4a09b44a38d43039625cc4bb8489090607544c0898912f20eb46f08b511ac60d346f54e2591f6036c4be80c91c4225cc0ea897909c626241118e25130212240e38c8912ee0fc40438987075e26fa712c14904460eb435389bf010e388e0068977068611c46444e2191f6036c064818319d231fc4c08471090626241d68c2718d225fa70fc2a312e138766a789729c37350c04389769c33139c4bc4e1784da071270ac4891301257610e8989042225e4241895c9b8f371c4bb4e13842a088c4bc898901e20edc5d74b9988e22e62708cd4312ed383e1138c8503962dd44b94e0d873a0c2c1ac4e0b803a071a704c2130981381e27089848983138c4bc40e593120e8c0728471041e0fb44b7805d02b22f344ba822d12ee320431584c10a8637fa5e6c15900ba09cc5a68b430ad616ec00781c0969b00240058b4c959b03941078233045e25d44bb8db71b7625cc36b8acd179933ce04381810d6233cc4b981d3166e23ea59cc20f044e08a44ba897d030209cc0e085a3167138164c48e03875a0ebc700c9811bff0f944c34dfd840e07a40ea875a9bf30bac5b3830304da0a34167896f12e204ac59680f5026d0a5e0a6814f12de0a5c4be4df7842207a411f4c6181e226141cf83a118c226024aec0ed11f603c44c280d1017625744ba8df91bee071a6fdcb17170537e606880ed11f603c44c2895d12ea02ec6fd89811bf2071a6fdc0ed11f603c44c280d1132937e606880ed11f603c44c2895d12ea063e0c6818f0fa937de1cf83a113020fc44c3495d810e04ac0a6821903a21b54594857304da0e841d1897b12fa261c4c482f312b937d60958df3824a25ba5cfc21103d22e7c6a94ab387422aca6f8c00f037937be27689789bdb031c4bc4deb89da2612632c48918ca0d1a6f4c019016a2ad26f3c06301da033a6f2c14f042a18d26f1c13712e13786043821b16852ee6109821912f22ee44bb4b7583a225ec1468974862f0c5c5ba4ddf80ce353c0388973006a060c01e8033062e25fa6eec97b051a25ba6eccdd31bb1376e0a68dbc9bb3038c030839d0112031c4bc8d570d1e2d0c6ebc151029a36f44c34dd589c626226abc20f0422084c10b897712ea355c4c44dd386923746676897e9b9f084c1cf806101ca02f41e183bd130e260c044815116862d0468c8349183225fa6e6c97903aa039410b8c89047e372e0f489769b470bcc4bd4b9b87562e6c4c340df81be01d2633c0e507a52f360f48bcc8c8336dc4ba818301ca19045a0862b075a01842e48471191231fc4bb8233190225f40ac896f0392173e146897a8b930d34163c3ad06810906108808718ce07a42e48b2f0be6173c2c98da3058e09026e4c94712e5335610e8cd49b8f350c6e2c28912f5241604389049b8709b46e0c9771b7f318c4b84dbd87d225ba6ddc1cf03a625cc47d8db99b6e2f4c4c24db79b6a2d5447d4db581ca08840e98db3869a15925cdc3a5073e260c4c28091173505ee109805f036615e40bd818103ce2b6c4bb4d1792de31861f98986962b00040058b14985f05340a589711a2e25ba5fec1d512e52f160a58c1112e127462398309075a0d0a4cec55d019e30f45e28bfc8feb12c425787f48fbb26744e847d587d614223e4c7d50f721f2416487dc8fab30bc3e382c10fa90fc61f88b0296631c2c598872a8e17318438548498f1e212254fca9f108936c640e82c9109d36be1648c609b5b0fdc2844dab95ea315a69bc55d19c528066368a00941734dc5058375130934de1bd837113052f5606f8bd51a6d36a61d786349b4f30ec24d46b786160dc435b8d3786e234da2c7c58f079d36966448c850415368e10e84be9b432c6c3538d9f80220cea630cc610e051e2e3c58d9e90230b0c16288108f1705c40b7878a9b3f1b940ba86de9b3b10f420780ce9b37041c09b4d9981de011a3bdc2c50ef507c625981f08fbf12bc3ef4d59870e101c6ac49bd826226f26cbc10f139d103e06080bf01220234207437f81260dfa651c12b1455272e65189ca8d1f2d0468c42778d1e09da6cac091011e12aa1a8c1a106a22bca4f7c53b098a27bc6844d49806200bc1324c2d805e30b46a4840a9b27106c20b88909b23023c0488be893870cc44e14d8f841603a404e4d8d886a2eb212dc25b021a09a26c5c41b0c7d36262578a129b0f13f413344978962125a6c2c0130379360e1c68c2a9b03111c64c4d7f81be30926bec43917f92c3e0728b0e9af733ac1fc4d7988a2129a6bbc1a115fd35d66168d738b6a102a24bc1a314250a462848497160608cc14881c48e7712643a386e50e961cec6b8c1a114251cee24c87470d1a1b2c25884af0df21cec22884d31ace34242ae89570bc60d840b48c6b17622b8a671c51b087615622bbc2c90a22338c2bb8af29adf0f0c1dd8c2899c706dc6714d539a9e07546a94a3f8a1a12c451f4d6d883e14fa33dc4270cf535ae3e981a10eb1) (ReplayFast.packedGroup 6 0x25d402f8085014a23c456d849516ce2d0c5898b4107da260423989d1131a0d0c4bf801306220c3c0d981c104ea09bc676850111f6194403785250ea52b6e28f810515a711442844495820a040c1d783ad130e2b4c4c041798b9e05e2246c48d092a14222cbc51f1aa105e601681c4814b0294107802d038a02940bc898904463882171c34d1ba623ea0bcc0a5041e00b42cb40a592ea084c4bc80ab004e083c052821f12fa0084067821912ee08844c4802d15b6127c1258b3d05b9029601089751772261410c8977042625e410f897d04422624052820f01ea02ac1e18987184e0b9c171826d04c60ba4179849f0882142414d817912dd309e11084d913112ee6110898901560edc5dc4c178aa2127c2844c0782ba2f14145897c8ccb054455945ef87460eb41d489851302260c048866485a315040a6826d01a202d44bc8235015601ac09580f312f60a244be8e1305d60b442f7848316a231fc70e40fb81ea04dc07d4bb382b22d4402e80e31bc225dc2bd80090c6a087c5ccc975090632225bac159025624ac6fd8b5b81c601cc1a6898104021f52495c15900ba038c0008007000600ec08b89730b4e1684642860708e2197c4c0849313121a9e1d18223168516560a7897c8ae7074c67f4521873e038c613812b1b79133e1e6836f085b2ac4172c3fb08590596071805f19da25fc0b28349130e1a7c5594063846e018c05580ed05e637a417284cf019d13064ba817d130200e42e085bb1626181c1d6822108e6017c4e8834312fe003402584c1130e2d4c4c280e31bb62d9a260c151180e2d0a248c22b16b507a60a8834d01c60eb4030821d010e2f0c31a859b158615ec30381e9092211cc4ba8c85128625cc136803b00ea383c4b78d9f1a211246043821d075a0184071859483d30184071859b0c0e2e620eec21d03b905966ec898307760244055816512f203b45d784e312ea11cc4c4416588e205945aa8973039e25d40408ad10176382a0b2cddb02ca355c2388dd913060e7c071806103d225dc250898908e632244ba41e9810e07a42bc41b98d4e0cea0b2cb5512e5057e2448974817f2c4c48440ab96ea02ac2b9898501c605944c080bf12ea032c1a7897f155a0f94238848107da261c4c4896f165236141108bcd192e25f40b08970815715cc4c280ab0742261c0b280c387ca2602055c573130a038c06181b9015623ea0a4c61f12d902ae0558573130a038c05f8975029202e459b80c712e61ac44bc40ab8ae6261407180bf12ea0214055897102be05844b78bcd12f906e62b9898501c602fc4ba81b9010a0004004897102be05844b7897d025624ac60b41b9817e25d40dc89891c1206e44c48573130a038c06180bf12ea05245d981d3098106e62b9898501c605944c080bf12ea017c0a48d8504422d0c5a8807300062c6c27341b59baa25e2061c471018623ec0b28981019602e41a3801f1569030e2388165130215cc4c280bf12ea017c0a480cb01860d1c62f8313130602246368590818702fc4ba821f037206d44be84910a42030a0b3c03d12fd059605f89751b5225bc0b2897d043e05240af8971010a15cc4c280e302ce261c02f8e3111f60d345594e1f86922fba6d4c573130a0e7c071899516e92ca61d58b29130115ce2b98b759c6223ea2b9c57312fa05940b0896f01f62dd45e0cac302312dd62b9897d02d2261c0b080db16ea26045948971010a02fc4ba805f02922f045e14b29875e0e9c4c48b2913052f0605f8975042637ba5bac57312fa05844b8808502d2261c0b2896f092202fc4ba8149075624346f745738ae637ba594c3190ac515ce2b9896f01b6057c4b8808502ce261c05f897503a602fc4ba821f00be0524270896b131236a42e645738ae6361458bc4e1131115ce05f89750ae6074c6f74573817e25d40a4857301ba37ba290cb1700ed139e1f6896e8923059418bc12b12dd047e10b8242818705940b08e1f12dd02fe59480bf11f6173c5e040bf9652032405f8d85131225ec14681cb0922338205fc0bf1652036c02d8167130e05944be8b7502920324038858316a2175406181c51a86060c4bb89730b6237844bc83af0742262427389848187173c59440bf9652032406180bf007600f44b9897f0306071c0e28521052a047c18b4b299c622ca2710cdc512f92ca6594896e8eb325dc4b98979040e07a43ac4b2991f62dd406d812b165226247178183031625cc4bb803b00e215ec2c1859d0baa3884716897c9c4305247194b2991f604ac7018b29007638844b94b2982562dd459480db029238ac0388009190d38ae6c2805b16ea052406d8b29164a2c9c4b8822302c225f25e0c0c9038a02e45e04b75817203247158b751c6a2f040e24e359c6a3772715ce3512de02e40648e2b11f62ad400e85cf038938ae71a896f019236144c4897b1c560a344a34e359c6223ec0958b749c672d3c0b080fa9c6302e40404e2581c237ba6e3c3ad13112dd606488fb1b8e31fc0e5897316ea25bc4bd82891c49371e47d805b029211c42418489131226041d68dc712de05940af816712fa25c44c382230a86021406d85989b8f120c4c4848913020eb447d8dc7019207140c1897312f60aa447d897b03aa25e41798e249b8f26044c48471029209b408d85a70c0e0d041a1806d001a00445968223043a371c4be4e2f8192)) (q (ReplayFast.packedGroup 6 0x9d44bc8dbb007109d6037896f02be25d40fe897b04e625f403d8981075a054c052808500ba2d9c31581db08e602ac33a41fd80f609d44c041db80f626041d6815f12ea11cc037896f02a6021405280f504da15ac0b3c07b130201bc4b780f50042009c05580d101c6033c4c283b50762261c2b8898282bf00b40af816701c207f44bc4167825e057c0b3802d03b605ea0b3c07b130201bc01683ad131208d40b381cc861737140e2415f861611fc241815f00f626044c48275875a05ee037896f010a054c07a80a50ad5057e1368d43094d01ee037896f029a01bc4b7807b06b625d44bd827312fa2f8c47d815f04ea11c413680a501560d740bd897907eb0bcc16e417b814a03840af827508e22f8c47d81d3120a25dc037896f00f609cc4be826d02f60fd404282e91b7d0fd6070817b0486002c36385d086bb08a4117897912ee03840e9890486b7122413a415f86b6057c4be435b84ea01ec037896f04e625d42498e0482bf057c47d839b0042009c055835b019e08dc702435b81de0f944c283a1130d057e037896f06b604ac0af435b84ea122424089751312074c1d18e1482bf029c057827508e201bc4b780a501ea2d3c56185bd02bd0ce64be8c6b12ed0c46037896f0042009c0558bf101e225f45d7827312e909d6017834700de25bc05280f5003602f41cd83bf07720ecc4c38983130a056c04480e316362ad409588fa80f701bc4b780a501ea01ec1cd83bf07720ecc4c38983130a056c04480e30ad501ee00d8311130a09d403d88fa84eb09d44bc802f068e01bc4b780f507ca261c0ad811d158604ac070847100de25bc0528d6112ea12342498107131225c41d78c9684eb0c444c28021004e02ac13a80f109223812188cdff01c600bc1a3847100de25bc05280f502b60e842b58085169a25c44ba8107091909d6037896f01ea00bc13a8227045208944ba897d12ee0d1c2388cd90537168c484427580de25bc05280f5005e008401380ab019e379c06888fb02560534596808512e2041c55f423b814a03d4016856b03b709b40e4416784c6042203ec5af0606171c2d585bb030209cc0ed81bb04760b3a037c0a501ea040c0828971010a01bc13a807d131208ac11b8231046a25e44be897712ea0384159805f02ce26041f989870622260c4c783a70b51059e037807d131208d44ba823112ee0604052801b017608ac4bc835d00be040c4b8823712fa0acc070810504ea021407a802d0eb2059c09985af0b5a171c5e181db0756079c4c381af07ea2f9a0b3c01b00de02ec03e8989046a25d4115897906ba08c44bb829b030202940de8ab511f6017c0708275020625c404283fb06b615f42c983a5073e0ce44c189850ae62aac0b3435b80de01f44c48237020608c44b8897d12ee0acc11a835a86bb074c55a88fa853701bc03e8989046a25d40818971046e25f4118897705660604052829b0b7101f61ae806f00fa25e4113897500be040c4b88275010a029424a8593018e036c47d435d820625c4037807d12f208a44be822512ee0acc113835b92ea0604052829b965e077a03ec07d12ea25ec082802d051a165c0e4407d80de02ec00d829b03a636ec47d807d13010a6e07083e9130e0ebc14d430f81c211cc3588db912e50a6e13a805f020625c404280a516862d045b38b1305362604239803999f600e214dc06f019a04140178abe84eb040c0bcc97102ae05561f4898680df389c037898902aa009c01080ab04ea033c068817912ea040c4b88085014a11cc1d6814b186633f2037c0ab00de25f414d812105cd0a6e0138021015609d406780d100de25f40bc897500be040c4b88085020a02942a085510aa614244c38157093a260c1d383fd178618a4218415584ea04140178155157e26020aac06f12fa05e44ba815506b626220aac103020a09d401380210156033c0bc8975061e0344037897d00be25c404280a5053614241ae8553130e055c2cd85bf02aa12744c1435d81560b9c145897a8537154414d82e686b736ec4bd8bf912f109d613a830b81c638944c2427580de25f413a897b05162f1213ac39b02f225d402f810312e202140528b670b3618ac2df827513120c2c1dc835a8617040c4b88085014a0e6c0bc897500be166c2df8275130626241cd8085014a017c2cd85bf16ce18ac626830b07fa261c1df835b930211cc25e430b873600bc00d835d06b60c2c1b7833312fd09d61cd83c107860ef44c08987130605561fe867080df01bc0aa826f020625c40bc8975020a0c3c02f83f50a12127c247415580de09bc0818971010a02940aa817912ea017c082830f0b3616fc13a85ad01ea261c2e9898307fa263c1598977093e14241ae830d07ee26022e9c97100be1284247c9a312ed0c3e187898707560e9c4c08983062312746d6430f87e6260418783a513050c3e24e83f50a1109d6037826f020625c40aa817912ea017c0428105014a00bc5e18275130e0c3c1cf83f313010c3e017810500de040c4b88155010a02940bc897500be09bc5e18027004202ac1cd80cf04ea261c2e98985177a03bc4bc8b8511f509d61d58981091e33aa137c021004e02ac06880e3019e0edc4c2406f820625c40bc89750042009c055898900de034407180cf130a0ecc1da83b11302261c4c183fd18f6180c336406f9312040c4b8815502f2) (q (ReplayFast.packedGroup 6 0xef44c183c3130e0b8c186808900c2038c1cd818b12ee084407dc151164100e64bd80fb12f2086c043815f01b609b414680a712de26144df80f1044e02ac1cd85ef175e00e44c440fb84360764043815f052e036c136806700b60084055823901f607544bd89731bf2060c1cd8167047601cc0ed897f00aa07f211dc39b00ce008401a803d12fe07f65fd8d2513060e944c0416785d6059a0edc34b165238020b3c021015615ec2f682cf1bc503ee0af829704da25e40708021015637140b3897b051a0a3c142896f1bbe03ec643416792fa25dc046897105661a720afc12b1bb904ce4a180f1130a02fe4bd80a784da0a34144828512de2dd44be40a598e625c203dc2350906333a03cc3130ac501be113830a80c712240c781c6804f23ec03180271c31018e01c80ab00c608ac5de4039804200a400c802b0122260c1d2898109022aea013c0270156019c01c897480c723ec4bc8027073602ac067806312ea01bc4be807b05a209b417588fb004e02bc03c89711706169418182cf12ee127c66380a3850a25ea03dc97d05d623ec013812b014e02c44a389730906354c54e8dca80df23ec031806f12e901e61c58983074a260424983f1038d01be0558553004e37141734063804e02ac01cc661126209b45ee897c804f08d411b8975126225f2010c07b130200e44b8810700420eb41d583a51312261c4c1849d0a12153c1c54021807225c4037896f014a03d401080270156018c4c380a300f226240af83c3019e02fc4c28bc701de25e447d812b072502fe0518063130e04cc03d898100de25bc00d899503b501e60318987014604cc01c897100f62604037896f0036008405f8979178e26144ca807911f5047631584bc817f01ec4c0816712ea11cc0318987014604cc037896f014a36ec0a6807c8147059c4ba807b130201bc4b780a503fa028c11d898908e62f344be8229045e25e44bb8dbb159a1b5c4c285c10c0e31ec4e88983155625fa051c0cd02ce25d4031898700f62604037896f01ea028c07180e1130a25e4188822b044a04744c489770b4a11cc05f423b82ce25d4037896f014a03d411b823112fa25dc0ac82730c0107f60b3897500c6261c01c897100de25bc05280f50812260c04481fd0476262411b897d02b22e9a11dc03912e2018c4c3840913060fec0b3897500f626042398c7c83fb0334031898700de25bc07a80a301c603844c28979062204742cf860d03f9059e0b3803912e2041c2cb41fd807225c403d898107f610244b3898282cf059c113897901c201bc4b7823312fa05641168977010e08ea0b3c02f00360084013802d038a071c23f88148267008401380ab01a2038c06783b51309018e016806312ea04cc1198e1702cd07366318b5f0abe33220b3c06312ea04cc119806f12de056c03d8981007225c408380a501ea00b468885a70c0e059c2b58087011200344bb8983068611c40e684a3053214220b3c02d02cd04ce0318975005a04cc0fe80e112f2089c0b3c16708e2071a0fec97d03fa01ec4c080f500de25bc0998d110b4e181c2d0806312ea056c01c8971020e0174052802d0ad637840068977068608b42388c57039907f603d898101ea01bc4b781331a22169c30385a100c625d40ad805d014a07f42b58de11c4507f60708979044e357c23881668267018c4ba826d00de01ec212802d125e0722031c06f12de018c139826f12f9018e099897900f62604031898908e607f4037896f02b6029407a8167169a15aa137c13312f209b44bd82f3055d07f6037896f01ea0894114897712fa09cc14d8d1080c7057c0998979045609bc037896f02b6029407a8b1b0ad604ac6a2826d04e623ec031897c8267006c09981db95a223ea0bdc4731b7601f2099c0e100de25bc0ad807b130202940e9807d08e62624099815f810e02244bb84a1130504ce037896f014a056c07a812b163501f66198d41068500e603e8039131201bc4b7808500f626040528021004e02ac115826f0266033c6f380f111f62614095839f1a3504ce01c898900de25bc0a9808500f6260402e80a507360ef41db859b13062614303813280fb00e44c4806f12de054c042807b13020174052897901c205ec2cd860700fa0ef41db8983130a04ce18682e3067501f64bc80e100de25bc0a980a5010a01740bd859b0c5a057c4ba813312f609cc4be826d00fa00e44c480ab17ba261c173806f12de00e44c48153005e02ac2a0854b086210bc1fd83fd13060db416e82ef0a7e11041c1898482f701bc4b7815f12ea04cc139897d04da25e403e8039131201ec4c080ab07562f744c3413392f201f40af897500f62604037896f026625f40bd8b9b0cc223ea0bdc97901c205ea099c07d01c2057c4ba806f12de19ac03d898100de25bc010802701560e6c1cf80cf130a03bc49888fa80fb038401c898902be25d4037896f02a601ec4c080a501ea02ac11b823112fa25dc13982b300fa05ec09983ab07f6261c26d8b588073057c4ba806f12de054c042807b1302029423983ad0072076c4bc80e1061e07f447d827306ba25f20edc03900f626040af897508e601bc4b78225167225da01cc07b1302057c4ba847300de25bc05581db007203840b3897904e625f41fa897a807301ec4c083ad02be25d4239806f12de054c042805d014a2d9c2cd8b130c0e) (ReplayFast.packedGroup 6 0x2560c18c6880c7059447d897f0696018c015822d12ee01ec11c8095127637f44b9409582ca23ec015822d12ee08cc01c897c80c700ac1168c3a8057019c0558063130a2ccc4c1802b012a2602015c063130a019c05583b3019e00ac2448c08812b018c4c2806701560d5404a8987076a347c65c409580c6261403d84e11312054410b830d074a0224070816511f6016c5a18b410686085c070816511f6016c618857b004202ac2388c7f12e6353c0af8df480c701ec0b288fb00c626041cf809508e2120c4c482170146029c0ea89730c8212f2053c0e102ca23ec0fe8035000e00f401d865f12fe25cc302846d030617545c681ae8147059447d857b0bfa172204ac063130201ec11c816511f602ac63f8973007607540fe85830baa37340e38167199d01ee4bc807b012a073c4ba40959bde26144bc807b00d202ac053809507460e744c4898304560244067409592f237544bc81db012a25dc10c8def130a038c0b288fb00b6028c04a8977030225ec4bc81db015e165411482f309c6094c4c481e719a9029e04a89770432059447d897b1bde2614071897900f6076c02d839b077e0f044c389890146301c0ad896e8147021c652409582ca23ec04a897b03a225cc6f7898501c625e403d806900b602ac5da80a70d260efc1dc83c105e625fc4c38983131225f41a780890442053c55940959bde2614071897900f601a40ed80ab12f6028c5da809507360efc1dc83c112e6261c4c1898902fa02246788221162607740d940a392f637bc4c280e312f201ec03481db02ca23ec02d80ab12ee021c10c86d70b762c4c0bf80a3019e0e6c1df8b67130e07766038cdd12dd028e04880a30d4905fe4bb808701c6059447d805b045608a44c4897d0b2a1a9a051c47d090212b204acdef130a25e403d806902ca23ec0558bb50d260ee44bf8983007a0d3c5ea407b89da028c4c081db02ca23ec055898501c60d341cf817f13062e745a0861b00f625dc0478baf12ea138c1e7898918da0884124869303a225ca03dc98103b6059447d898502fe260c5ce86051626077403d8975043224240f4809503ff09b45e2896e80f707640bf80a3015601ea0eec1d902fe260c4c08985014602ac0ee897500f7080403d84ac83bb076c0b288fb173a17fc59781810432025427189890b2a07741148b8083d30e7c0b288fb01c6016c4bd82f312fa16541398de10b7624220bfc0a3015602445d78975130a26040b288fb09c62624110824903a225cc0bf824d04062b720bfc16511f6138c4c48985044209240e8897309d6029c0bf853f03fe342c0d6417f82ca23ec110824903a225cc053897703d2261c0ed8d590a4225fa053c2251a01028e4c081db02fe14f405384e309da26244c2826f12ea08046d2820b090e028c284426f83ce0e6c0b288fb044209240e8897303e625dc0c08cd48493059447d80e31b65082e6a18b090415029e0ed84e31312059447d84ed130a0d340718c130736016c01080ab04de25d4124897312f60bcc4be80a7029e350c6fa89771ac62d446f0426f82ca23ec1a6839b044225ec179897d029e02544c183bb130e25b42a18ba10c3909265c78c8482ff05fc1248c1282ff079c0ed839b09c62624275853f03ea07fc4bb897302fe3352124c2f712f507f61a680de83b737ac0fe84e31312076c4ba8473130211c462f898307520224034822102ca23ec02d80210156038c1248225176a094c1df81f3130e25cc0e8817d007605445a18b270b7606ec1368df48493038c0fe84e31312076c4ba8473130211c462f898307520224110816511f625dc0c0822712fe0c4c5568bab1826261c0f381dd0b8e3374273422787520d3c35b41fd83b625d423884e309da09244c48985044211cc4c080e3015617bc0b288fb00b607f462f83bf1306261c0448da312fa150c0ae8bda83fb01a4067802b068d076e6f58471191225dc05584e31312089c66781cf1302059447d820103d2261c1dd84aa839f089c03141cd9606071a0c7c217168505960c7898902ca26042b1801f15a105960c78989018e25e46ab8b53130a038c144896f029a01741cf8ced16aa25fc4b98349039a2d0c5a081fd04ea25d40e78164839b021c34f8977039e2e620c7c0c712f2063c4c08b53130a09bc4ba8dbb03b5063e5a98985074612d406389791aae038c144896f029a25ec0c78975051a021c044808512ee260c4b88c5f08e22d345e6897d07ca09b40e6428d9bfe2d4c4c280e307460a244b7805d018e25e46ab814d0b3618b4220891b06de0a342168982851b2d4c4c28ced18d9063e2448c65127e063c18d8cc703910a261448b5313090a261448151130e0fcc4c08dd9185e260a144cded004202ac144898112f602040928ad1017a0a1c00f8abe851337441848349073e355c0718061004202ac19d8b41168602146f14275873e0d245dd426f873e031c0408ad103fa25e405d801d0c0a085c0e3862b047711c425e41db9302076c4ba8db7098225ca0edc1db0ba22d040fec39f010233b456880bb12fe00741a48309038e11c419e41db8cd225ac174897d12f60a2415340fb930225d407d897303b626246da84c111f503ee109806101c60e6c6db8989077a0f0c4c1898701120c3417180fa83b7084c1de89830786261c171808901c60e6c6e788fb007605445cb41679312))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6a005c03902ca23ec00581d503a601ec4b9818312e9002e00380d102ca23ec02d801312de25f40ac800b168616ec2d0807512ea09cc047800f19b101d601c816511f601d401d8973012b060c00380bb038901d601c801312de25f40ac816511f6016c00380d1001600840558df5164d018e0b288fb007a01d2005c03912fa004c4b780070176021c000800b12ee018c4b9818500f601d42bd8b23011e251c4ba408f84e606ea03dc0070176059447d81d3038a25d203ac00701a2059447d8021015637d403840638072004c4b7897d02ca23ec0ea806312ea09cc34c40639c3600e64be8039010a25c401080ab026d00e6136801312de056400380d102ca23ec02d8b430b42004c4b7816511f6008405582a31bc500ae004863516862cb42bd85bb0006003c6128073038225fc1a68471155a2602004c00701e22614009896f01a2059447d8087001225dc08b8693158625fc2c08c248027001c068816511f6016c01080ab002603c44c280390bfa01ec0158df502be25ec4ba828b07da25f44c0814f043e0d3449c402b80ea25d4031807b0072001c068816511f6016c4bd828b12fa053c10f8635010e00ac4bb407b800e3184009402b80ea25d40b288fb00f607444b98007002603c44c280d10d2625fc61285850c3e00aa03dc07b05d201d44ba80391646018c1368b1112ee1894003801301e22614068816511f631c44b986d50d2e3184056822112fa26245ca85530a82261c03ec441085d01ee03a897500722c8c031826d162225dc2918007002602ec36f824b1ab5018e009800702ca23ec03d89750266147c031407b9c4e00e42fe8007002603c44c2816511f60d344c68dd480c7001c05d8ce08073185c015c007002603c44c2816511f60fb41f48981130e0d344b640139c4e25e403a89750426059447d81d300c615ec2fe8b23005601ec01c81bd00260cfa03dc16501e6001a015c0630af625e403a89750426059447d834d130a00e41f4802b130d018e4bc807512ea0554109816511f6074c1d58151000e03440b288fb00b601f401c8985069a018a03ac0210156173c092406397be00040fe402b875617f400380d102ca23ec02d8343001a054431a40078056001c4c08095000e389a015c063130a01d4003898100f600ac4ba821302ca23ec0e980e1011e25fc01e834f172e2c54044847118be260a047c00713020c4c0518977011e018c4c28007130201a403d80ab014e0d1c63580cf12fa08c407240a782ca23ec02d807b01c200ac4ba8213000e26041dc898303a60efc4c38c750b9a090c17480a312ee02ac053897d0186150462240c380f600ac4ba821301c2059447d805b00ea001c4c083b9130602242cd85f3078212fc4c440a780f600ac4ba821301c2059447d805b000e26041dc898303a60efc4c38c750b9a25aa051c063130a01d4003898100f600ac4ba821302ca23ec0e980e100b602ac0438181120a32045a184710b8e18ac5a880a312fe0c4c67583471312033458781df097e0ba41618bd712f9028e01e834f01bd018e270800713020ecc034816511f601ec015897503a6038405580c3014e31ac4bb80fb08e22abc4bf803d0146183c5a885bb00e2018c58840a3800e26041d980fb08e20d1c18380a31306262405580c3004225a41fd8115130e055c5518970822b0fcc49640fb9312001c4c083b3015601a406180a718d625dc015897500ea01ec109816511f6074c66986d68187028c4c18089000e26041d9807500d201ec01589750426059447d81d301c202ac07d890501860ce207dc07b005625d410980e10146260c044816511f6016c03a80071302074c2388aaf12fe00f41f68317164d030e03a807b005625d4109816511f6074c070802101562cac13682731be5029e4be815902ba345a051c0071302317c23880a312fa001c4c0807500f60384015897504262f344b7831907662afc01080ab024a0a1c4bd40a3800e26041d9807500d201ec015897501c202ac635897718be11c467983ed012b0f944b7815b130d01d6003898100d202ac701898900ea261c1d083a7130a260c59984cd18bd01d60618007800e01d44b783e902a2261a03ac14d000d018e1368021015604546f9403988e62c5a003c07b005625d410980e1000e26241d6817a800f381c19a807b005625d4109816511f6074c07080ab1b6a03ec1a6839f1312001c4bb808f0462033c032896f00c619dc01c406382b201d44be4007805625d40b288fb00f6074c6da8989066a03ec003897d046e018c03a896f17fe02340bc4075846e02ac0a98971011a243c0674063805625d4043839f02ca23ec1a6807b0426074c070803980b62f7a003c02b12ea0604043839f02ca23ec1a6807b0426074c070805b17be0e7c0b288fb069a01ec01589750426074c01c81bb0b822c8c2bd8573000e302a01cc15903fd00ae03d80e102ca23ec015820f046a08b44c4897700c626141d1809513020d3403a89730c8208ec0b288fb00f60384015822d12ee08cc4be8063130a02544c0834d00ea25cc01c893a812b018c4c2802b046a2624066807b01c2059447d8d25091225fc62f8227130501d601d81d500ea160c2ea8df680c700ac116823500c626042448c0918be0c6c2564063805608b44bb82351312018c1d6823312fa01ec070816511f6016c04a824112e5) (ReplayFast.packedGroup 6 0x324415d81af07c630fc139833108ce0a5c0eac2ab05be11b424c8ced0f162444007895114b207540e88a731286298a14bc5f1056203120d7c53b0a7a09241378c91016209cc1f08d23007206bc22589c30be106be15d82ab05be126462f807f052e34fc3c7895114fe06bc53e834b0e6d0a5e15d88470a4e194c57c8d3f02160aec14c817502e20a5c38f4299960a09a214bc5350a7a0f2450f844b084a0a3e4e18d6902250a3612b8ad6851710d4483851b0ab227ac144c1611b350a060ba887284eb26ec449427387d2307c2064249857614f429d82491a7e09be21a8d8d147a146c60f84d31989094e2628d8c849312bc124850d04de094c212840d025e12bc57986530bce09cc61181710e2d09ce25789ba84df21cc647874684a712bc29a8b0115e6196c319825314620b0c4404253895e14d442e8a3110e5092644c88e502ee1d3a120c50700d22fec0c88563094d08ee21c8280823f047c208423786c630b211ac3a3153508ce1d28d2084630dc470640b78ac202da116c39f1c3d08ae2ae8c36844f07ec577422588462b52069c0d31a9908661268bce8417107c20542038a3635f2100c0eb1b0503e61a480f883ff12c44a441e985762f420efc31307c5077625284ab0782252a0edc05315e1075e028831507120cca0e7c2f105ea14fa0aec15d0a8616620e6cd15151d071e11981ca838b05e431786310c6e19544f28cc28383132c4a2417b849a05ec5e841bd836e075a0dac2c1036704fc6a5402b8576158401541af994625420c7c4b31b15063614f82a1046607320c5ca1d025625020c4c4351895060632585370c76177c0c041858e2634ec38841838962068c31b8af90303361c22f417f9ae21df20bdc1ad16fe06c20bcc4191461059e1cf899482cb0964575415f86ce35d41f14157878e10a450f415598f234dc61e4153890634e2099c50f1695047e09b813b02c6102a08bc96306e6258208accb7146903ee262894481cb2efc2ac40df85820b2444240c387620db205fc56d09ee117205bc2bb1ad902c66b98410815f1314055c51b153102a625984af0ff1029e46184b30ff5029601881e504620df2051c36717ed02560b485e2811f068464f407b89922fb203ac32f03d501be27b8aa880c7043c2ed4039805e0be201ac48918bd00ae12682fc804f0624521402181fe2a8a009c0e1031d003e3858b31058a0b24386400b81c63002004c05117f5001e1b08c2880070024136800b12ea004c4b78003000e003c584897312ba3842007c1650006003c003400982ca000c0038009001f25e40798217162d002600589750006004c4b78007001e25f4004897712ba25cc0c1806e8013003c4be800b12ea0024009896f02ca23ec095800701a200840c58c7312e22c9401a803b12e607cc0d5400f800e03c44c2800b12ea0024009896f02ca23ec0958003016202b4068822312562624038857b17661a12005c00b00050026001800912ea002e10982210369002600180b1000e02d40b288fb015600244be82151c2625e44c280bf001d002600180b10071000e001807b12f2059447d81d3001625d2001c00902ca01ec00380f3004e260c0158981002625bc47d808f12ea000c2bd859d1646317c2388df10231009e009896f02ca0ea41d380268007023c4ba801312de059447d812b00f6001c079897900ea0024015898101a201c4031800312fe2abc2388bc11ac1023e03a800701763724009896f02ca23ec095807b12f201d400380d1017602ac6a785830baa023c4bb85b1173e25f2047c5830baa15ec305807b12f201d4004802b1302001c0688a9d154e11c44c4811f12d60ba44be8ae90a8212ea005c07b12f200240b288fb00162ff203dc009000e02ec05585ef1ba901d6004826d00f625d403a801312de001c0b288fb130a03c4330897880f709b4057801312de001c068816511f6002c4b98075130a03c44bc812b19ea353a03ac02b13020e846ff402b802625bc0b2839f075a0eac4c280279312009c4c3400b8306001c05d81c719d2120c6e389808013002c0048975005600e66e2801312de001c06880bb02ca23ec0e58b0b12e607544bc80f1091226144ca89808057004c4b7816511f604ac015801312de054c4b8800b004231ca015c00b001225d4015801312de001c068816511f6016c593800300762cb44b9826d012900ae010808501490026009896f02ca23ec0958009000e0344015897900720ba42bf8009000e03440b288fb00e2375c000807480730024005801312de00e40a68075805625e4009896f02ca243447d4039802625bc00380d102ca23ec0438085015225dc4b88913163100ae004800b002625bc00380d102ca23ec0a68b1912f609b4179802b010e02146e0402b802625bc003814d01a2059447d805b12150026005801312de001c068816511f6016c0e981d112f225cc4bd80f105e62614095814d001218d42bd802b00062c6a004c01312de05340b288fb0256021c0428dc3001100ae00380d1017a02dc05a816511f60084612807312fe0d3402a8981155a0c4c1578af508a5002e009896f000e034405e816511f6016c4be8159001625e40788985025600e44ba82730daa00ac4b94039801625e401c897d001f059447d8b0912e600ec003801312de04ac078898502b2034402d8b6f1a8606344bb8de116a2)) (q (ReplayFast.packedGroup 6 0x1ad4033c51119ed0196011829900d2019462c842500ce0afc1698b010da1019e34180230a46019403382a504aa0904645850f0bc61b32120c6830046090436842a3884a0f14529429f883e0f8a14ec39f06750a6e1fd836c8533008c68242978a1e14443bb415585b634da055c15518f202aa137c26f13950a2e0a0813f000509ce0988c3884df051409f89988477003c10641b985ba278c173411b8476046a006cda1001a06e2132c0e30d4d045665b811513260dec51d423b875a38a211bc52d0a6221f2119c14b029a247a10fc08704222d0a10dc1a3026507d61198bb71a31075e0eb88cf096620120ebc4b1095e1fca0e2c4e31a15070e0ca8b60801f003c0e181f502ea070e00782bb112a003c15d80b0836704ec09c813d005e032c1a383f882e7179c31182b709fe190a0a1c1630271042622889f4813f146c189823b068d003e04f800f0bb1027e15d8109013e213a084c2bb02ea05c438640c58ef62182031c4d31851005e57a803308ae331a007c0630216003c15d853d018a04241f18c3f0662050c3628017021e1c0a0a1c10f0d01005e57a8cc71422310400b81390196058c1a38b0c8213031415d8a2d018a05cc084810f05761cac6bb86de82130aec062853d02160f8c00781b30a76146c262814319261554283845508ae109421d83e90272042408787250cfe071401980750e4106ce087871e821b275c2f440c582ea05cc12c80630216003c29d86cb021e1c1c343868b0e821a3429184170262044408680c50e9a1cec3a4850f15fa276c32986590bce188c31e8cef057e15646718ce5084a0fa409c84b5080206cc27d83db0e8e023c2b78474836714f41f18331187e2bd44f58109188105ce0b981af821e1c520b9c2bb02ea05ca0c2c321189d018e15d806302e6043c0ba871482e7043c386414782e62c7a031c2bb00c5050e26289ef15561292031c063057e0b240578d3e80c732c42f381b2806b0ef41b6401b83c212a200bc5071391003e15d800f003606bc0c281af0576003c01a85230036142c0318017109d018e582881100c6027e0b7871480c732d40a38b630bae050c694401b8036075c03181f51129018e296817510a6106c12c85db021e1ca201ac035035d012e08785d8806b00d415d809f038614f415d800f0096103421282c300c6106c0fac16f0e95018e296854909ea05d4031874a83872254058c1710e51027e04f850d001e14b465e409f813e143415d81c2813f027c20d853d006a103421285670a7a00d4208809f083a0d9c432409f801e26b201ac00f025e00d421285b5081202c40d789ad0a1a0aec00d800f0a7a106c20e809f0387213c12c8c8b0e49027e0fa886507c61a4419081c30b1a027c25a8c2910e907d649a8b73184506be15d801b1a7d02c615d801b03ae04bc15d800f009602c444a841b04b207d2058c2c30a5a33bc2f485eb15be14dc0a38b62809706bc43b4035816214f42058c1f07f2012c01a4207883621920fac52d0cc617942ed810f0e52308c38d41d791d605d444d41d5883621da09acd710f0900d618c83b9183e00d455f8289053902c629e8c1f07f202c409a8cc508a21f541328c831875070e4398893018a239a00bc017103906be0ba8852830b106c4d640b18a7a102c60f80b107f1041e6068abe81cb05d446640c58a52308a058cd9b1581006e29e853b04dd005e28a82c90a7a2c0429284250ca610342f38cde801f005c66b853d0a76003c00d8435147a0a2c60f848b18b1006e15d800f0096031429e8017046e006c2918c9101ca02c403a827300662bd46d582a10212070c4f340b18a7a005c1b380b081cb041c24d404b85760ac2007c2bb05520aec29d80e5002e14f41b382df1aea102c20881eb07ca307c0c28911001e012c5408a2b14fe25441c683a501b626545414185979619bc33340e5886a28f428d855902c20392025c2df001e27dc0a289b08037148c1308b0304e60a8200bc1070a7a012c08583e303aa041c49081070a7a012c08583e3062a0ccc00b89ab03ae09cc00d8207030a0fe466280791af106166488433086e2ec200dc53d0096041c29d82bb035e09bc1fd81f500361094204810f0309006e08583e3062a0ccc00d8273081a0fe409b807914e213ba025c2bb035e086c295865315f2012c1f2820b18922b02025c53b0a7a0aec0d7810704de086c295865315f20a5c10f827319223164219843700960f8c05880391a460a64511804d05362ec4103429b8946312466342998a7a32442f884510935012e29e8107009607566a3811e809714ec29e82bb035e041c1f0827304de086c14b821f18b210941fd831508120ccc02581d503090a5e4478b691099087e10f828f82ea219210fc25916d22d942888836843722340ba88ca8393087c10d8a5c820f0aec0d781c9065a14ec29e826f07f6041c212843707ce112c28482551b36061469f824102de2232120c50d19150616390873f030a159c39e41d585622442083c53d04e626bc29e840d041609cc0e4832b066207541fc8509020e09020eac53d03920f84139853b04de148c15d81d4839314f41f181c90a060f9c14741c98a7a0f8c1398c91052e11246628433086e072214bc9c31ab9072615d8507089e112423481c9056206320e4c2bb0556348c03f81c91762092649e878a835f14ec29e824904de) (q (ReplayFast.packedGroup 6 0x1ef2268c4af09621d72266c86709661f4a264c50d0a5a2bcc5b686530982286c257875c898f1de419f8b6a838b30540e244c18ec612cc3d044bf98b62962103c41d040d124e6858c4d03ca0334673438f88aa13142498bf6865f1e8c049876485ab157c16a84dc848f02ec123822f065e08241c784ee83c3141c28281fd03c2342225dccb50fa112b628c8ad2886310c422e44a9819604e20fec55d098a07f411544a38956129426d8c6e893b13142ae84ef1a1a12920fecbf50aa900ee01d81fc892b01ec253438b8fea0e2a249c55d1a620db42ad80cb0a99124627989fa8907120c22e421b8aba131428d82530435123e2ae84c50437086c2aa448d8642057a245c4af0a6d11fe23f88111b611226357857887172344259880684bb14b429788e2825302a4460411790aa097441141158716045c0948114890f317c5e484a4890700b408f40a588aa0294227447f90f2225c1608842840b363c102447782e205bc44a44758e9605d4394445f882e106c45f445d972212921b5c02f083e0dac08f44538a36136454544518a5e14c4437444f86ca12aa1b4c369184110f63be876d0f2a1e6c0b9879288771cbc39c84270e6110e63f381b70f7509be13788fc886f09dc47e834b000726844ea80028867317c6758c4c8717282c50089fe84df09bc0e8838a886334b41b6442f9a86054c685442d9282299c1a68a6a848703740e98243171201c2214ca7714ea0d2c4a641cd839a10a423b895888532a1c1a48952862f074453542fd85fa0c5a206c41d082e218a205c41711ad0fde611813f16c502fe29386530caa18dc05f43f182160fc21facbcb12810fce29e83e287e30c8414f43cf834228221e5c41b195d09d64f9827480df13c4037407d874201f20b3c0db02cd05860b08138878f028c45c43c380b62c9a037c53300dd057e210815e878303846f2400b82a2002a03ec15100f908861108564877f14c465043b9821e1c221dbc41d11a10ec629d8204873710ec5d6438b933627321bec41b083a20c21b1c41d08361e7a0aec3af02b90d8609889c486bb03ac502435b883e102c2088509086e366a197c32f04090d0e6858be909b20db216cc2d909a229e219fcb1d0ecd0cf62258b3c867305a421e4333898e339a197ca0504110c6e198831785e6331a188c3d707aa033a0c9c19309510c3e1ec80f105f50c0e21b8b0c85c702e405e843c82f70aec0bd42d38a1a10542138a5281fb03f415042cf84ae2912128c0a30482094445e88b71056217c16788b3083605cc45680b705321fa4258866282e70b2463b8427026205cc33942cf84a2220c0ba88b284a30b3c12882e315e6194c32885e706060b246a5829902620b4c18b430395e6194455086530482217442d830f14361f2c05b8859066a31da171c2510a220b3c0518241117222d420d8b6d0ac212bc25888a50fd60b5e2118ac8859f028c06282e305ae2bcc16786530ca2179c14c8d4b02620b0a16bc0a305ae2212171c81702de1c1216bc17511690b4e1648af30ca6179c57f8a0f17ca06543f081d904310946051882d10520944405429985922a842f28645084a352c0978d0684a335dc3b640df89aa135c06740c5818a205c06280df1095031606282c10ef620b20e7c22b05aa0b5c262855d084605fc0e7830284370a6411540a381460c6a0bfc25115c5028e025855d065e05fc25884af04360b4c17180a30fc10b4e05b82bb17e6227210dc04b065e05fc258821b0f9603ec09883390f75086e1fd804b0aba0cca0bfc04b015605fc197804b05a60c4410d841b05d6090441287bb083e118a10dc8a70436209a188c24110160c3c5b542d3848202dc565882508262daa10dc311043505fe025817f01570b4c055417f82fe0cbc120833d0262105c19f86630bca352c15f85e30a2e090448e87e6843709743f181a3043632ec327433f848232cc3dd421b8fc6086c458433d809605fc56584130262090433185e5067733bc19ac2bf15b105fe0bf832f8096217419783350fca12cc45080fb031220a44548131067302bc15f8996866b157402580b706670aec5f982b2865f22bc20d8d970e65012e025831b916e157418d84b1095e1fa419788a28637217c12088b3083614dc2ef8d1d0f310c5e09888a88097012c2ae8733062e1bcc18d84af0e5a0cbe0078bf2863735c43704317892e1cca025c04b02de220a025c16f0096212a14ccd5505310c460978a3c861f106c42d430b883a106c44f430986120dcc1b889b286132a241bd89b6822f045c350837106f6240a183c1a30eb502ae2f1849a8047080c05540178046005a0edc02303b5077601181dc80f7008c03d40ab804602aa004c02300110c0e011899c85fb008c62042f980463672122c02304890bd60118bfa85e7008c57a42f1804631aa177c0231761033e01180ce8067008c01942eb84822daa173c45513d5028e262836701460f2c0c98503045e08aa171c4b10fbd0b46262858a859f212c0ba885a858721fc0ba88a6856f359c24d429997ee0a6468442b389360abe2f184cb0a3211446b38ab105210a9e2288d671ade2ac41b68031143102861988cd107c5013e0508cc1009e313a129c55d04a50a96210853e8533115469842418a62217c29884f909e2322c3874117822e2402034c309064901960ca89f880471b3c341802300ca) (ReplayFast.packedGroup 6 0x147413e828f0a3a0b64157822b039e0afc0ec8be50bd2195457e8175119109f64268887055e08ac098888b057e33bc5708afc81cb0394447427384e606d446681b502e21cfa139c00f0721016615e87f50a3a0162124c1b5004a2bcc32985e715f2143412483f704b2322c39042658ad20992124c28f1099090e2068caf0a5e218a0dac41d095e06d405f8321139e042c14f8d71195e14bc3c041b58a6232ba086cc47195d01662ae8d6d091d012e02581b50486016401281a11ae204340f0c1e1101a12b412c81331065090e02581b50486016441b4243836a012c579865315f20f3c0da8d77101906d6025876f0a2200943c485270ca6179c35181b50efd012e20e84af135a02fc19182eb004a005402541cf871e3422025c04b105902fe05f84f309e232620dec837111e21ac28882570582274c4cb41a58e8e329c41e417f8ac205fa0cfc455089d065e26182a682bb088c0ae418d81c619920c2cc93039d05b63e38cf70dfd05662af845280b306844fc4025804a016426281e916f227040758022826b094c157410d82da32b42694059843600960128a27021a056410c81d9016e061425781351ae201620c2c7a510d623140d08360821b00940ac80150432076443d80b711be04c40868c34804b2bcc32985e702b2005410c81d9032e02dc0c684af030a35dc0128350832f02dc57986530bce2be40cb8b63186a043c5bb41978e2e05c4439418d935a35c41b141858efe27a43ce417d8cf628341694159802a05640be838b092e35c43b3406f80de12445b6417d82b2005451f81851aee1f342578d7082b300540ac88070f66066c1c583b7149d056600a818d15e6194c57c852d02fa05645d184cc831b1ffc0b886fa830b0d8c264417d918e18fa0b6c3cf09a5056626884c0824304840c64139896a33e200ac01500db112c6c8806d189d037622584ab0666342a064c33106560bf203fc033068a0fe2036c32b0635016613987aa804b043c388401580b2009400a81e9043209345e58d43055a24f202cc015004a01640f48561049a02dc03f806d0ede1dc41e482d302721de2036c025002a01b402c407f8896127421e406d89320a5c293865315f2096c6538a0915ca010c12b86510bc2079c22c816d15b20afc528827d02fa06945c385b280b3009415d87730a22095c29386530bce112c4e182050f06076415c8131016e1e9a00ac0c9002a1f040b886ee802b144429286530192016403f8025002a0a342b08249030a0b4200ac5110a4a194c57c80c900b201fc01284991286037400a8ca70de5005624c85110a4a194c57c8a09032e067c29a82570ca2178432d86330cb2170c11c81850d5a1fc40db81bd194e096c528827f00da005411181591a7a2c6a0c2c4991286009428885250ca62be450486590c120f24627832107ba13b41a982f7062d037624c85110a4a19642e182390fc620040db81bd0896313c243806b09da0a8a064c059019214ac06e865309662be4121405980fe126414b85250ca62be430a81850eb61d743ab876107922b940a28c4f0642138c02c83551899061624c82970a4a194c30a836305be1dcc3b7876d09660f240c2837e860b131468542df89320a5c292865305be18541b18caf051a14c46278321060a1dfc1e4837e860b14c43c142df8966019c37142a3885a0f7417b4139989e1314626825317b101fe012856102720a8c295865304920a3403f82d1883632541e58acf0a5e35b43f6407f82720a8c12484190a56196c31983c902f2109429586590c12009403f8139061e293a124c4990fde092420e84ba854704e406e807e8493143c288883e81bb14ac57d80dc802b06dc32885e10cb218f423c8337002904e6012807f0a56194c57c82df0ca2178429a849902721f8c3dd84390fce144452882bf0f9615dc3f582d1098a0a8c2ad413980fe14ac3298af905be126409c87f10f7a143c12486a2827301fc29586590c1200943298af905be0c1432d863309320f240bc8425067e1f14287804f02720c3c4f68145134d0cfe295865b0c6601fc32c8609004a194c57c82df060a05e421283c914120c3e627842f02720c841a981d114c10c163e080670df10b7e2598a4304872e8c40640dd8336290c1be8a4e80ff009424c82970ac20d8c293865315f20b7c5b684f916ca099c021853106c6009417482ad00fe23e447780dd0b8a23dc6a188f50426365c121413994e215842258c4f1a5e04e427083d91a0e342c05d8137005a079216fc0250ac20ab42258c4f1a5e0b7c195858b1a1631341878a711a6634aa16fc4b5055a0094262833f05c20afc17d407f99da01fc1f9830485570afc5f24249821e1bd2012c02501270cb462740258126003c0128c4f1ada0aac2178ced09d60922012cc4f0126112c00789c30656009426f84eb189a08341b680bd01390a36120830b195d024e24c8c4f065a024a064c19b13f1024e0498c4f066210bc15482bd1ada13ac56882488127135c42385250ca217846278cc1055203240498a2706fa22241b1843f051a102a049cb57135a14bc47988c501261ff2064c5350a66135c62783310656330421782a908960af416f80c907c20f7429f84eb15a224f421884c689af313c26ac32b098a15746998c4c88631da44cf413989c22aac62640c9827604e401680c903ca10c2269c4af0962)))) (q (q (ReplayFast.packedGroup 6 0xd244d4828114c903d601f8b5514a901062508a5c806f00dc2708a6e806f03bc4a080eb135200dc068828d008229b407a8cbf01fe01cc080c3e9031503fe07a8a67075a03c452f821701de250402d80eb1352020c068857b01fe18d40a58a4081eb01041f28a6c808303ac4d4827f02a203ac4d4808301de25041d780d101e2297c10b828d14ca016c4c88b51096a2d040808cbf025e099405a805307da28741f58393030e03d4019831914d201040f38b06825f03bc081c3ed031504064a080d303160fb40978a6681ff15ec0788a5f042e03bc4a0805b01d626a404180d101fe0f0431a8a63029a28740818c7281ff034407880ef01d626a41468a6501fe02f405a83ad0752299c5348319028a317c56389df08fa04040ed40ff8b0617542be858916a2297c10b894100b624f452a8145007e07bc4ef8375028208f45348a4102d603fc4c88657075e29b2132c0831282016c31a85cd006e297c49e8a5504ca0f0a146c0eb051726a4140c3e104ff05144ef426f928229ac216834f155a2992110c941031604b45d489de83f335c43c141e985b2033a0e8c44b08420d9c241419f896615b20bfc75302e223a2099c4091a6104be5f78341151a11cc5324039946e00e206ecaa50ea900e63d8819b100900be628819515fd00b65b08860805700ac01680af005e06a423681950932317c04882f3025e0d745e98ad904aa04cc01c82670bbe19742938af301b904ce0998039807210da097c02d015e11b424c8ad9032a317c0978b5505620734099c883115a22f44de885e825f09540ca89da81bb143c45d40d98a0a073414383f8805b0c741b680bd0056112c04880cb092a03340f28261198d00ae048802d08d200ac58380c586da033405e80d8805703740f3802d08da02bc017849918be00ac0998b37140a05fc09780c5033e32fc214819903a60504499417f89c607cc68541338056079c016846d015e00bc24c8c5f049e04cc0bf8a7d150629fc09780f9008a26c20bfc0c516aa0732099c4e106ba342c0fc84e907be1f72097ca7d14c629fc4a88a73007a084c1a581d31a1d037656c82a881b3032c099402d815e126462f8015189e339c55580bd077a3064615802d03d20aa442481d1150a298c53f8951136212fc06c834d044100b66278ce7017a30ac60c80dd15560054017849918be04bc00e802d022609bc1568799065e05fa017c27f005e04ea13fc4a906d909f63758c9f0db901de06d807683a3296c4ac8a6b151e2a5c0e887b484ef126462f427380c202241d28b4284cb03840f7816f0479096e0d08306825f04bc249424991c220ec0db87a88487109c09885450ce6179c3118ab9057104e632986510c462a8409c4227873a0dc457642078b3a17f41d58d9f123107861c1853e833f1da43b54199936a23fc1a589b282ff26d447f834d137105b602d806112a903f601c811305e603f20abc92902560d2c5174003800609dc1a4828b134a2762090c44d0a460bcc0908032828f300c5b8411f88420d9c08f413398de1252097c49f0942295a08bc52d0a5e237a088c41b0f5d037e40181710df902fe20e845e8133108c0cf832906ca07ec1cb408f8aba1314646822b0aaa05a4188400781be001a021c3650065006e047801b008601ee2ae84c5001e02bc1cd8391048e0b7200dc08f0086006c04c807b02ea208c08b851119161caa03dc84308fe21e403d88da8133079c04c817515e619442f08aa10ca62be42868c470266023c6c980bf04b604bc13889f904ae34d465381110332116c32687230cf631dc0b983db05a60b3435c8264825f206c4048b0102e236ba04ccaf30cba17dc3298af9011e11fc5828b0105c2099c1d781a101320bb4070821702a22d1c11f89e10b9a1b0435f86348133213c40e889100f704c44cb401b8266010c09783670842103c66b84111896058c0a3839501320be403d801a828f139400d8310825f04cc021800f0549010e099808f008615740f0404382fe010c24b816c808704cc047817f147e081c04785270cba17dc09789ad0a5a19442f08aa10ca62be4113827113f2095c1e7825b0086116c0cc85011a6a051c5d2895f15ce151c0ba815b075e085c0708488828f1f643eb86ab0fb619ec1ed8157138e088c2db8146844f1f040ba87b8840f312c21287c9160105fe286851102fd078615e8bf2811f023c09981cf8846184205fccaf017e1234623408f8266116404781bd830a146424d408f811e05fc50b89f882ff125c3e3417b898a05fc01141398cf604e41ff412f882e106c3fb408f8ac204cc16b8af30ca614b4047863f1426106c51c408f826612c40478af30ca6179c4fc84591ad6192409781311a761d7a047c50d0eae023c3db413388b206d40bd8025032a27e40128195092e20643de8133106630ec0ec81e1101a27840de417b82f61444167802482f706d401281cf1876359c26181ad044e27040bd801f1446030a0e7c195106604ce0998259101901be2578025032a01ba0dac025032a3622072c55d1919012e3298af90bce0fda012c01501ca00940258015036a05d447341b580960054579865315f2179c1fb828081cb094c1594025802a00940258727021e17644284059801e0af2025c1b5009635c402c853106c632ba02cc207048602fc1f889ce8097092401281b500960164139841f01ca) (ReplayFast.packedGroup 6 0x36c1fa403d89da138401e40618022277c1008040804329b41f2802100c2016c034842c80c3008453683e50022277c0308cbf028a01a65e589a880c329b41da800107b200444ef838d008305144d44021804229b201bc0d501b60fd44d4402187ca299c0068a690022277c1f48d1900e62872006c069006e0e14535800d14da11041d080e306de01ac309400d815a00dc1c28a6b06de0084532800d148202140a5806100fa01dc0488001041e033c0b48a63044601040e4406186920e7c0308638801b01f403b8037070a29ac0108a6506920e7c0718091001600040b180cf041e0fa450e814d001901f601b838514d600845328349073e038c1b78a6d088203da03bc037070a29ac0108a6506920e7c071836f0022277c00583bb06be29b422083cd027e185c5208207027a2872039cac501ad00de01b8a6b004229940058045128235fc2bd806b804229942fe859d045a299c1f28a6d008f00444ef800b07da011a010c06b0002016c010406b871201a64d4805b802209fa023c925143900fe6bf8b93044d00f6537821714bd00ee24d84ed00f9008661589a880230084535803b004229ac1f08a65007e002c0008731008e250401e8d7f0af615f42ce85fb00d20c941938a670022116405183e50e720fb4536842b169e287201fc001069e011c4a0403b87c22994085800b06ee0dec1bc89a9179625041a789cf0e6d0086005800100420f8401d8be107b22d24536820b1b3232fc101843a8077008401bc00118b90086211836f07c229946cc89410016036c0108cbf076613a427084ed14de297c10b83e50076003c53683af006e0fb45208c97143900de14482fb0579008606d803d001601cc2bd857d0b3a17ec034832514ce00441f681191439002e000800b1282008450e8127008e277a010c00b128200845358001183229941f68b55018e299c5e58a5514be26a40f780f88043002c5a98940801701ac0c5800b1352050460f8a40801701ac09689df009a2cec0c54001816a02e40008505001626a40738941004204b411089df009a03f2010c00b1352039c4a080e914be0084536803714d603fc02d8a5d007e07ec49e80770292161202dc05b010e08440c6403f800202ec0c881e4801705144ef803f01720504005403f8042341c00080b91b35008601b8a6b0042299405e803f128235fc2bd85fd045a02b205ec101007f00fc056c3e514cd00fe0108a6501ce03b44d44021804233b44a04021806e29ac1f280ad14cd002e0108a40800300040058a67017a26a4069803f14ca03b601b8a6b06f603b452f80ff020629bc11a86190b1203d2081c061006e29ac1cf837b020e298c081892281ef03dc1e6410781da297c04180ff006e29ac0688215029e1642081c03714d60dec07f83fb0282290420481f514d100fe05e89a9006e29ac000803f06de0dcc5348315026629041f0813f13bd00fe06980ed14be02f44d4803714d6002c533839f01fe03440818a550b1e00fa081c00101fe0f9c1f482a10a1211ac12840d38016299c069800081ef186c5a0822c81a7250401b80ad14d502f601b8a6b0002002c53380e7128202b61f48167143901f6236893c80170f94000c00b000100ee1f58106801700dc535844114d90006536800114ce002c4d4808300c200dc53580ff031a00ec01b8a6b074203fc03e894101da297c1088a5d025e186c5a084a11a3229a203ec151006e29ac1d080ff01a202f403e861b0c4e0f341b7837306f629a453282e519cd01f607f803714d62d045a880d3025a277c11683e114c900ee537806101fe00dc535803b12da186c30b80ad0c4a12e403e40b387f6339a056c0ff16820b1a01dc083006e29ac07f818c801700045338a6d001629a40738941006e29ac53680ad00762992056c2270c321834118403b94d20c340a880e914be018401b8a6b074203fc068803b14ba03dc10f403b80a229a407480e7006e29ac056803b03f61a2201dc941127a00ec52a40ad861a00dc53583a101fe344a020c4a114dd002e01b8a6b074203fc06883d300c200dc53583a101fe186c30b8b41008224dc005400194da00040598a69015a26a4020c0e9008102b65368001016629a4056894101da010652f82170422010453740ad816629a4056803714d60e8407f80d1020615ec2c286250c3e133a081c06b01fe040a059c03714d60e8407f80b30c3618645a8860d023a297c07480ed13522504081c10301a5047601b8a6b042a085c5318a6f023a0d5c1fd83fd02c22902059c0ff006e29ac06883cd06e626a40748c6714bd000601b8a6b14da0e8405989a901ce04bc4a0803714d603fc068810300b6186c30b8b5100160004039412f81fe00dc53580d107a502ce01b8a6b14da0e8407f80d101060fb450e805d02b602ca08ec07914c902ce31a80b30c2e0fec1e6836f06e62ac453440ff81fe00dc53580bd023a01e42408a6504de317c07680e714d20c2452f89a901ea161c2fc8230823b03fc05e8a6f025e076c5328aad062611c455e848507da287408e8a5f01d20a2a08ec05d14da29bc06880b9017602d411c811d1352014417981b905f6298c2ad86c902b9047601b8a6b14de085c53683a301a2020c08e8cdc83b704bc536803714d60e8c068834f128203b40738a5f13520dec07a844107a104be1f280ff806e29ac2168a6701ce)) (q (ReplayFast.packedGroup 6 0x441ee80c700ad00460078c43000601d4012803c800b01e4001801904c609842838523001e107c1ad8303053e0da4511800905de0832001c07904c2098c002800305ea01b415b400380f20984131800f000a326c019822500da0a7c1f18539004a000c01e801100fe126a008c293050e0bfa001c02500e6003c10282630276098464d80330a0e0f9418f84a10a46000c2ab82910935000e18f83bb18a60b8c04e8002800b01e42838d9500f2141c13082630066026403e836b011a0f941f4831f0776027c5aa800518a60ce40088285005500460e689110021027e13081b0811b01e41308263011901f603c826104c601f4046c0c9036101f603c808d052a0a4c13082630066026403e8d070a0e0fb418f802b03610236046807904c2098c01985070a460fe418c81dd094a12ac0f981fb09c22d54079408d80fa341c03c826104c600cc04c81950a0e095405c8123161a2ad4502807f06260c640ef8539011a0b6c671408d8956076425284b514e202fc4ed808d013e04540b888ca813f05fc289800b0e96090c3a2408d91a604543aa407d80f2098c1308523011a00cc03e816302462c3403f8313053e02b203ec07904c604da03cc109198e112c24d4073802205c445940718f1a05d43d7403d88ee11d2006c07309aa00160398d91000a313c129844b1a1203940f9806a800b027c6c88073060a01f407580f101de034424c851d04da3224057844b067a094c03c84c5180a0a0c5f5821b0002079c01e8037152210a410b823f0ba22d442dd81bb037e0014006815700e100f613680d5007a25345238a77144a29ec0a584730256046a01ec16d03a6084c499823312aa256c042803c81ab05b40cc8a910852020c10b81d3046600f44aa409f8932080c1a38277089a027c27084a4813f15746c8849904060d1c018801f013e113423781ab02aa0bbc072407381f6016403940d3896a129a066c47b12b102ee5b0804680ef095c5ae8ae48017004405d865b0c66194c03b871100161c74296804702f2063c0ba84270de21c3405b87128177002c38e8af30e3501de03b87170e36002c38e832d0846011c57986510cb62a843198c55189e1c4c20a84270cf6110c25a83c51a162df41cc407780161c7438d8a3f0de2003c03b84231886011c0ba870c80ef06d4388400b8e36002c38b80bb00ed01f6101815503d101de24b86f1001e146c33e8d890e2201f41c8400b8e36275c38d807700161c0412b851119b61a42005c0770e02002c38d40778e3601dc3898047019a1c4400a8419032a034c37884b3149d034e007855d1ad9033603b81890e2501de2fa851b0cfa0b6406680b500ee1c32066c71b0cfa126438c850f0a4e194c57c8047082a14bc3888015032a067c37880fb034e06a4158812104ce095466340c1888e0f3c0d08caa8023004439b80cd0136112c01f8737032a2d5406080d305621cdc037871f019a026c2628305093229e46268c890e6a0afc62f8001001a143c0e9857481a7004439b80cd0136112c07d87390e1e2bfc0ca803e802301bc066809b0e0a0ab424c842f00221cd2066c45901461ce439b870f1aee01ba060c73915fe1c3a05dc1a100df01bc20d86e480df1bac05d86e7018201bc37140c181821e2a062c4b10301030637580bb0dce03043768a3f039e1b6a060c0bb0dce03ec00d40bb8dd614ac3298af901761bac36e827d0cf202f60ca810b0d22005205dc50f0dd2112401f81c30db902d6649817a800f0304003407f8a3e01fa056c143036500de0568799006e1e6405687911b12026c3be8b6115fe175c3cd85e500c902b605687950f0e05dc37040ad8f3202d43cd80a309321e5c28785270ca61944211832d15f202b205ac7990a1a2bcc329865115f202d404d8423065a02b63be8a49015902d63cc8af30ca22a842b084970eb60aec1268795054a05f43c940ad96c2332c0ca8445007d026e42e83c7116e2da40878732809714340258526811f2bdc420407d8406003c2ae84c504560e6c12382ef011d01e6225850880ef08ac50a808e80e715742628305072231340f0838701ca31c4627406b88962d1418e80c480d3112c00f833113860d0c6278c6f094603341b64065860a076415580ae80c3146c6bd805d9a920b9a023c04710ee1e0c0308195033600543e88715001e2fcc2b0805c80c321dc03088750a1e14943298af9035e09aa030c499008f1c54023805d82de213a023c87710e6006c023856100ba0b5c3e8405d947e060c43c865303821494287887480b70c8c25781a108ca0f3a023c87710ca21cc25781f880831d3c0d086ea807f314400a403d875a11cc6524037832a0092010c7c30eae068c3ba4011836e0002006cca912b5002e03280148003000402d89a9007a2994005836f1855002e00889df007e04fc520803714d6038c0068a6900420e9c0a880890022277c0058c1f1a06287201fc05b135200f4532803f008201e45378217043a297c04d8a5c808300dc02d89a914ce01045e5842c80830034534830d168200dc14e8a6a807f00dc0108a6b0882038c0068a690c362ada01ec03700b626a40108a6b08820034534800b007e0fd201bc01113be0104030803d14ce00dc5e58cbe807b00f40068a6900420e9c0a8808907da011c50e8ac300ba01a45e14037807a00840a8800d14d200dc347827280d3) (q (ReplayFast.packedGroup 6 0x4c005c01b005e0ee4016801b0016005c017805d0066194c57c81a504ae144402e801b006619442f08d350cb618cc55086530c46009c20a842718ee19ec1698179059634f402a85bf027e262c20083db06b1002e00d805d0066194c57c800b16c609c4409400b80ba006c019800b0ca500ce5798a9e8017006c02e8af9004e002c3288af28017002c1dc8299004d002e030800a805f006c02e8271108a2da44094027908a019c3a84017808600dc017805d002e009405f8c9d021a01ac01a4017806e009c017805d006614340528017008228fc4368c8f0e850106017805d006614343e78c8f0ded005e6c88016806f000c0134017867a112c21180a1002d00be46c81710051009e0178027003620e446a805d006627e45798041032a194c10c85e703b200da020c7f900ba00cc286811713f22bcc65e865303da179c01bc2b510d9009e017883b11ba009c15d88dd0ac21ea41e785df14662fcc228848b1185009e3fd883b146612c43d480c102fe009c2a085190082016c0c288c2804f0974013402f805e20ec02b8037001a0cb424c803310de14541648c4f04920654327813f00ed00de51980570ff620ec0538451004e1ea2017c05d006600bc012819500ae27e405f87bf199a20ba017c05d0066112c0178037101d00d609480a909621fb2009c01304da006c12b851119161c9a009c013006a108c02c8390806b004c0028034802709b4288801b0a4e194c57c8013194e1d42009c013058a144429382e11602194432e85e10bee0bb410b83af058a054407084bd0be618ac027805100be09e2009c26d003605d428885270cba17dc32885e1058a0b8425b8b010da60bb40b7816b002616843d681b715ae09e412f8918806f27e405e8270805b00dc04d80730036000c03980370146026c023852b0ca62be412d802c808f125c04d403780e6090429586530caa2be403280371746011c185819f10ad011e0f3806300d2300c08f80730a56194c57c8037149613fc5d1844b10c2011c09c885880d3112c01f807280cb018c039852b0ca62be42258015007e06540164063802a003202ec057001a126c05581bd12ae0b5428c805d032d0186653881280bb10d428d84c513c5005602e8057002a05d4058401580ae017400a8469032a14ac3298af913f22d841338255198e05d4404405d80ae005423481950932011c05d85d70bbe179432e80650a5609640bf889511d62cd428989dd03b2034a01dc03b00e10056049800300ae0aa400a403b82fe023c0db81751041005624c803b189e005460d8bcb047500ee64481530396250c1d88c0e802b005424c8c4f0002023c02e800102fe06dc01d882b106a0f24066405d802a01c402bc003055a259200cc1a301890036493831d098a0c142ae851b015e0034699822f016a07f2009c0190025015600c8d6480a3006466e404f8032166a026c911005100b60168aff0f95011604a89568087010c0b8816f1121010e39181750e81010601988ad0586028c24c88ab0a1e010401b8afd0ca2178407d882504ae06dc19a827a8083028c24c88ab0a1e1f8429380370ca6066c57c8b6110b100d60d6802480671eac471852b0ca62be401a88df034200ca01ac8e30086238c295865315f20654019cb6110e100a6014874f006a1d2c019873d0832002c25783be80531d2c019803500521ca4022804d05760934104800b03b201044e2404d8e7a106437e84b3077e002a022c035006600a4394804f00162d842eb85e50676010609880b70e8900d60148729032a0104627849900de33b40cd86fd049a0864644893d00060ab2019c033008200cc0ca80928067002c01986fd00de2d842ee85d70bbe18ec310803506ce359c0bf819d03a21d3a01ac5310dfa1d2c3a28415006a037429b84b10e9e04c4225840318a20d545a24035805202d439440338052073c3944031865a057a014c2e90079006601980350bce00640ca8029012600c2014c0350032179c4a7804480330dbc2f3894f0032188c57c8637010a02241358267021613f427f84f5005200c42308aa9064214d40af84050d7900d62f3894f15f21aec01a86a9009a282400186b2809b179c4a78019032a0054018804583421a6a01ac5e70b960064041808703fe00d401881950087112c01f40358106021c0f840338ca614ac00c4031929e1b0a014c6910d75008e0c88c1480331a540b886d88023000c00840058006001403d4011807a006c13a400580060174007855f02b22fcc6b6836d00c60014034849a800b000c02e8159001e157c6b68bf306da2fdc00c800f000a008c2af8bf31ada00440ac800306da00cc03180291246305c08280608053092c62681b1041a03ac0724019801e00142af815919c60914180400580320012008c031002100160148d910009004622b81e3005500160d88c9a800701e41318003000a044a004c091008500160018053009a003c10684eb07be14fa001c07904c609842838523001e000c002835b053e35b4511800913e1001600280790a0e000c03a8ab1094a007c2b1400580f2000c28389c300ea007c002802b002207cc02a83e30a720adc697836c802301e42838003003e01d4002802b001e00940088097008a01441f1853900e607dc01a84a5171607341418301007900d669880c301b100ae253803509550046001800f041a) (ReplayFast.packedGroup 5 0x80570079000600081ad007a000c1e280010936015c6d381090986008c2c54003800a002c211800300b213a2002c00b001a07ac0858001000e00240028057008e00fc48a400d800200a4003800b000600241908381000a015c01f8d670092360425880208017000400880050012001c009800f001a002a001c003055a00f452d8057000200e2005c01b0059000600180170d22126400a801d18220ab42338005167e0fbc1f481051a4e009c0928001019629c402580b30032013c005401d99da0ab402640158006005c00a82ad009a2d546274015802e0f8c348800307da005405c8a71010200aa00ac015024a300c6274017802e014c00a8646802f0f846274003802e0094291800300da061c0d54017804a0cc462780250006007401e8561003e288400b84230896117414d802f13f900960128423000600dc0048029000600c4010c171004100c600b852f082615b456f8031005100b64768020804b00b40124031821e281a016c007000a00fc01640258006011a00cca93152a0ff4526401180ae0042009c025002614b400c4017883e005a017c015038900b62318008800f001c01a8031005d001e004802f006a14d40208043034212340b24005800a001a007c323005900360878028800b001416c851d0aba131407d803303260af41c8840717e6123a003c0070aba003469c81c718390036003800d00ae0aa401d8000801b003424d8007826a178c0288229008a0154127800f0932022c00380ce80ab178c02882290a32356c61d40518bc60114265855d09de0f541eb82f11875013e1e4802c805700b415683dd0399006e0b880288017004c015817300150026004801a8077002401d404d80120132014c0090051012e004808e807b002401e4049801205fa01cc0090071011e00480de8087002408840418012075201fc009046d00de00481d6806b0024519402f801228a2015c0091069009600487f28043002440140138012234a005c8690013002400a800b0013002424d400b804200940ca852b0ca62be413382550896331c00940098012126400540098a56194c57c81090056098c1308d6700120954134810b00e900ae08482550a56194c57c8a030049009e6838016803700a40b888e48027002c01680130932112c01f8b07180610cc013801b19a2044a00dc46d160e112c14f802b16f6012400d84e101863132013c00b00260086225803f08da051c0f5401b855a0732009c0150017006c00580210026207a010c027102600bc013800504b200844ed4033898a245a017c00b002621140258812804f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21809 : (runProg 6 (evenMask 217) (s21809,get4 s21809 0) p21809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5293 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1116,Z7147,Z1116,Z1116⟩,Z2318,Z3645⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5592 u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1366 u28 28),(R Z7735 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u116 Z2645 116),(R Z4000 u76 76)⟩,⟨⟨(R u65 Z421 65),Z6723,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1656 u80 80),(R (R u57 Z2948 57) u58 58),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨(R u1 Z823 1),Z6894,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1951,Z3355,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5441 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1148 7),Z7222,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2382 126),Z3733⟩,⟨⟨(R Z298 u78 78),(R Z5657 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1391,(R u117 Z2761 117),(R Z4146 u84 84)⟩,⟨⟨(R u107 Z535 107),Z6751,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1712,(R u121 Z3059 121),(R Z4827 u76 76)⟩,⟨⟨(R u26 Z879 26),Z6924,(R u26 Z879 26),(R u26 Z879 26)⟩,(R u7 Z1986 7),Z3425,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5492 u112 112) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1206 u56 56),(R Z7322 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u16 Z2463 16),Z3821⟩,⟨⟨(R u71 Z326 71),Z5726,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1554,(R Z2850 u56 56),(R (R Z4395 u93 93) u112 112)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z6808 u28 28),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,(R Z1790 u43 43),Z3211,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z943,Z7046,Z943,Z943⟩,(R u71 Z2022 71),Z3506,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5531 u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),Z7583,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2584 u52 52) u58 58),Z3868⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5830 u124 124),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,(R Z1602 u93 93),(R u120 (R u116 Z2910 116) 120),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6857,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u117 Z1900 117),(R u126 (R u120 Z3305 120) 126),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u117 Z1053 117),Z7099,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u108 (R u106 Z2177 106) 108),Z3572,(R Z5250 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5418 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1126 u118 118),Z7157,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2336,Z3656⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5601 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R Z7742 u28 28),Z1372,Z1372⟩,(R u116 Z2649 116),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R Z436 u105 105),Z6732,(R Z436 u105 105),(R Z436 u105 105)⟩,(R u1 Z1663 1),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4807 u76 76)⟩,⟨⟨(R u65 Z847 65),Z6900,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1957,Z3373,(R Z5116 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5448 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),Z7243,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2409,Z3754⟩,⟨⟨(R u7 Z308 7),(R Z5681 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4199 u93 93)⟩,⟨⟨Z548,Z6758,Z548,Z548⟩,(R u106 Z1743 106),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4836 u76 76) u124 124)⟩,⟨⟨Z909,(R Z6961 u28 28),Z909,Z909⟩,(R u7 Z1993 7),Z3443,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5508 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1217 120),Z7346,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u121 Z2535 121),Z3830⟩,⟨⟨(R u71 Z330 71),(R Z5733 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1566,(R u120 (R u117 Z2855 117) 120),Z4467⟩,⟨⟨Z705,Z6815,Z705,Z705⟩,Z1819,(R Z3234 u64 64),(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R Z967 u84 84),Z7052,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2041,Z3525,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5540 u93 93) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7591 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u116 Z2590 116),Z3876⟩,⟨⟨(R u71 Z363 71),(R (R Z5845 u112 112) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1606,(R u120 (R u116 Z2921 116) 120),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6868,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u117 Z1911 117),Z3321,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨Z1077,Z7106,Z1077,Z1077⟩,(R u108 (R u107 Z2222 107) 108),Z3593,(R (R Z5256 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5424 u93 93) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z7180,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2346 u105 105) u125 125),Z3668⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5625 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R Z7753 u28 28),Z1378,Z1378⟩,Z2657,(R Z4030 u76 76)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z6738 u28 28),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,(R u1 Z1675 1),(R u57 Z3022 57),(R (R Z4815 u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6910,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1968,Z3382,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5457 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),Z7260,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2427 u43 43),Z3760⟩,⟨⟨(R u7 Z316 7),(R (R Z5688 u100 100) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R u62 Z2790 62),(R Z4246 u124 124)⟩,⟨⟨(R u14 Z609 14),Z6766,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u106 Z1758 106),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6992 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2007 71),Z3471,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5515 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1228 120),Z7377,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u121 (R u117 Z2544 117) 121),Z3858⟩,⟨⟨Z334,Z5742,Z334,Z334⟩,Z1578,(R u120 Z2860 120),(R Z4510 u100 100)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z6839 u28 28),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,(R (R Z1839 u44 44) u52 52),Z3255,(R Z4893 u76 76)⟩,⟨⟨Z973,(R Z7058 u28 28),Z973,Z973⟩,(R Z2054 u56 56),Z3547,(R (R Z5228 u93 93) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z5565 u93 93),Z162,Z162⟩,⟨Z1355,Z7605,Z1355,Z1355⟩,Z2613,Z3881⟩,⟨⟨(R u71 Z370 71),Z6031,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1634,(R u57 Z2938 57),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z6885,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,Z1925,Z3326,(R Z5094 u84 84)⟩,⟨⟨(R Z1101 u30 30),Z7121,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u107 Z2232 107),Z3611,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z7210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 Z2362 62),Z3690⟩,⟨⟨Z289,(R Z5641 u124 124),Z289,Z289⟩,⟨Z1385,Z7769,Z1385,Z1385⟩,(R u120 (R u116 Z2693 116) 120),(R Z4131 u84 84)⟩,⟨⟨(R Z515 u43 43),Z6743,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u65 Z1698 65),(R u121 Z3055 121),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u26 Z873 26),Z6918,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z1976 u118 118),Z3388,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5482,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z7271,Z1182,Z1182⟩,(R u107 Z2444 107),Z3778⟩,⟨⟨(R u71 Z320 71),(R Z5697 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1472 u30 30),Z2843,(R Z4371 u93 93)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6776,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,Z1771,(R u126 Z3202 126),(R (R Z4848 u76 76) u100 100)⟩,⟨⟨Z935,(R Z6996 u28 28),Z935,Z935⟩,(R u71 Z2016 71),Z3500,Z5209⟩⟩,⟨⟨⟨Z88,(R (R Z5524 u93 93) u100 100),Z88,Z88⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7522 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2560,Z3862⟩,⟨⟨(R u7 Z338 7),(R (R Z5821 u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1597,(R u117 Z2865 117),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z6843 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1894 u53 53),(R Z3260 u125 125),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨Z1023,Z7063,Z1023,Z1023⟩,(R (R Z2078 u100 100) u112 112),Z3564,Z5239⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5571 u93 93) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1362 u28 28),(R Z7692 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2638 u52 52),(R Z3947 u112 112)⟩,⟨⟨(R u1 Z392 1),(R Z6495 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1650,(R u57 Z2944 57),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u16 Z783 16),Z6890,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1936,Z3341,(R Z5101 u84 84)⟩,⟨⟨Z1107,(R Z7130 u28 28),Z1107,Z1107⟩,(R u107 (R Z2241 u105 105) 107),Z3620,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5296 u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,Z7151,Z1119,Z1119⟩,Z2319,Z3647⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5596 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1368,(R Z7736 u28 28),Z1368,Z1368⟩,(R u116 Z2646 116),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z424 65),Z6725,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1657 u80 80),(R u121 Z2955 121),(R Z4800 u76 76)⟩,⟨⟨(R u65 Z840 65),Z6895,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1952,Z3357,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5442,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1149 7),Z7230,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 (R u106 Z2391 106) 126),Z3735⟩,⟨⟨(R u7 Z304 7),(R (R Z5661 u100 100) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1392,(R u117 Z2764 117),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u107 Z538 107),(R Z6754 u28 28),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1724,(R u121 (R u107 Z3060 107) 121),(R Z4830 u76 76)⟩,⟨⟨(R u26 Z882 26),Z6925,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u7 Z1987 7),Z3427,(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5493 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1207 u56 56),Z7325,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2475 u44 44) u64 64),Z3823⟩,⟨⟨(R u71 Z327 71),(R Z5730 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1557,(R u120 (R u117 Z2852 117) 120),(R Z4399 u93 93)⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z6810,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,(R Z1791 u43 43),Z3231,(R Z4877 u76 76)⟩,⟨⟨Z961,Z7047,Z961,Z961⟩,(R u71 Z2023 71),Z3512,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5534 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1277 121),(R Z7588 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2585 u58 58),Z3873⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z5837 u124 124),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,(R Z1603 u93 93),(R u120 (R u116 Z2911 116) 120),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u71 Z746 71),Z6858,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1902,Z3317,(R Z5067 u84 84)⟩,⟨⟨(R u117 Z1056 117),Z7100,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3579,(R (R Z5251 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5419 u93 93) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1127 u118 118),Z7158,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2342 u105 105) u125 125),Z3661⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5603,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1373,(R Z7743 u28 28),Z1373,Z1373⟩,Z2651,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨Z440,Z6734,Z440,Z440⟩,(R u1 Z1666 1),Z3018,(R Z4812 u76 76)⟩,⟨⟨(R u65 Z849 65),Z6903,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1961,Z3375,(R (R Z5120 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5452 u100 100) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R Z7248 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2411,Z3756⟩,⟨⟨(R u7 Z309 7),(R Z5682 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R u117 Z2770 117) u118 118) u125 125),Z4203⟩,⟨⟨(R u16 Z551 16),Z6759,(R u16 Z551 16),(R u16 Z551 16)⟩,(R u106 Z1746 106),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4837 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6964,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1995 7),Z3445,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5509 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,(R Z7355 u28 28),Z1222,Z1222⟩,(R u121 (R u117 Z2538 117) 121),Z3833⟩,⟨⟨(R u71 Z331 71),(R (R Z5736 u112 112) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1571,(R u120 Z2856 120),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z6817,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,Z1822,Z3246,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨(R Z968 u84 84),Z7054,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2048,Z3528,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5541 u93 93),Z141,Z141⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7592 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2596,Z3877⟩,⟨⟨(R u71 Z364 71),(R (R Z5852 u112 112) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u16 Z1614 16),(R u120 (R u116 Z2922 116) 120),(R (R (R Z4766 u76 76) u84 84) u124 124)⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z6869,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,(R u117 Z1914 117),Z3322,(R Z5089 u84 84)⟩,⟨⟨Z1079,Z7110,Z1079,Z1079⟩,(R u108 (R u107 Z2223 107) 108),Z3596,(R Z5257 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5425 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),Z7181,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2348,Z3670⟩,⟨⟨(R u14 Z267 14),(R Z5632 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1379,(R Z7754 u28 28),Z1379,Z1379⟩,Z2658,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6740,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R u65 Z1689 65),(R u57 Z3029 57),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6911,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1971 u118 118),Z3384,(R (R Z5130 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5459,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z7265,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2438 107),Z3762⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1461,(R u62 Z2792 62),(R Z4315 u93 93)⟩,⟨⟨Z625,(R Z6769 u28 28),Z625,Z625⟩,(R Z1761 u100 100),(R u62 Z3181 62),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6993 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u71 Z2010 71),Z3488,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5519 u93 93) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1229 u84 84),Z7378,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2548 121),Z3859⟩,⟨⟨(R u7 Z335 7),(R Z5752 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1586,(R u117 Z2862 117),(R Z4649 u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z6840 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1844 u44 44) u52 52),Z3257,(R (R Z4896 u76 76) u124 124)⟩,⟨⟨Z976,Z7059,Z976,Z976⟩,(R Z2055 u56 56),Z3548,(R Z5229 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5566 u93 93) u112 112),Z163,Z163⟩,⟨Z1358,(R Z7688 u28 28),Z1358,Z1358⟩,Z2632,Z3882⟩,⟨⟨(R Z386 u80 80),(R Z6063 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,Z1637,(R u57 Z2939 57),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z6887,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,Z1928,Z3328,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z1103,Z7122,Z1103,Z1103⟩,(R u107 Z2233 107),Z3613,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5435,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z7216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u62 (R u14 Z2364 14) 62),Z3691⟩,⟨⟨(R Z294 u78 78),(R Z5652 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1386,Z7800,Z1386,Z1386⟩,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R Z518 u43 43),Z6745,(R Z518 u43 43),(R Z518 u43 43)⟩,(R u65 Z1701 65),(R u121 (R u107 Z3056 107) 121),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨(R u26 Z875 26),Z6919,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1977,Z3390,(R (R Z5137 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5486 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z7278,Z1193,Z1193⟩,(R u107 Z2446 107),Z3780⟩,⟨⟨(R u71 Z321 71),(R Z5701 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1541 126),(R (R Z2847 u53 53) u56 56),(R Z4379 u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z6778,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R Z1787 u43 43),(R u126 Z3203 126),(R (R Z4852 u76 76) u112 112)⟩,⟨⟨Z938,Z7002,Z938,Z938⟩,(R u71 Z2018 71),Z3501,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7526 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2567,Z3863⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5822 u112 112),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,Z1598,(R u117 Z2866 117),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6847 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1895 u53 53),(R Z3261 u125 125),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z1044,Z7090,Z1044,Z1044⟩,(R u57 Z2100 57),Z3566,(R Z5240 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5576 u93 93),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1363 u28 28),(R Z7696 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2640 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z398 1),Z6713,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1653 u80 80),(R u57 Z2945 57),(R Z4778 u76 76)⟩,⟨⟨Z811,(R Z6891 u28 28),Z811,Z811⟩,Z1937,Z3351,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z1108,(R Z7132 u28 28),Z1108,Z1108⟩,Z2295,Z3633,(R Z5290 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5301 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u118 118),Z7152,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2320,Z3649⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5597 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,(R Z7740 u28 28),Z1369,Z1369⟩,(R u116 Z2647 116),(R Z4006 u76 76)⟩,⟨⟨(R u65 Z427 65),Z6726,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1658 u80 80),(R u121 Z2957 121),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u65 Z843 65),Z6896,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1954,Z3359,(R (R Z5114 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5446 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),(R Z7238 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3750⟩,⟨⟨(R u7 Z305 7),(R Z5662 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1393,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4172 u84 84)⟩,⟨⟨(R Z540 u76 76),Z6756,(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1734 u42 42),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4831 u76 76) u112 112)⟩,⟨⟨Z887,Z6927,Z887,Z887⟩,(R u7 Z1990 7),Z3428,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z7336,Z1210,Z1210⟩,Z2507,Z3824⟩,⟨⟨(R u71 Z328 71),Z5731,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1560,(R u120 (R u117 Z2853 117) 120),(R Z4422 u100 100)⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z6811,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,(R u107 Z1805 107),(R Z3232 u64 64),(R (R Z4881 u76 76) u124 124)⟩,⟨⟨(R Z964 u84 84),Z7048,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2030,Z3519,Z5217⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5535 u93 93) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7589 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2586 u52 52) u58 58),Z3874⟩,⟨⟨(R u7 Z344 7),(R (R Z5841 u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1604,(R u120 Z2912 120),(R (R (R Z4761 u76 76) u84 84) u112 112)⟩,⟨⟨(R u71 Z748 71),Z6860,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u117 Z1903 117),Z3318,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R Z1070 u93 93),Z7101,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u108 (R u107 Z2220 107) 108),Z3589,(R Z5252 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5420 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1128 u118 118),Z7162,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R Z2344 u105 105) u125 125),Z3663⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5606 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1375,(R Z7747 u28 28),Z1375,Z1375⟩,Z2655,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z6735,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,(R u1 Z1672 1),(R u57 Z3019 57),(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u65 Z851 65),Z6904,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1963,Z3378,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5453 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R Z7249 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2423 u43 43),Z3757⟩,⟨⟨(R u7 Z314 7),(R (R Z5685 u100 100) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R u117 Z2771 117) u125 125),Z4211⟩,⟨⟨(R u16 Z557 16),Z6761,(R u16 Z557 16),(R u16 Z557 16)⟩,(R u106 Z1755 106),(R u62 (R u57 Z3125 57) 62),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6982 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1996 7),Z3446,(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5510 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1223 120),(R Z7357 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u121 Z2541 121),Z3835⟩,⟨⟨(R u71 Z332 71),(R Z5737 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1572,(R u120 Z2858 120),(R Z4494 u100 100)⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z6829 u28 28),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,Z1825,Z3247,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨Z969,Z7055,Z969,Z969⟩,Z2052,Z3545,(R Z5224 u93 93)⟩⟩,⟨⟨⟨Z160,(R Z5560 u93 93),Z160,Z160⟩,⟨Z1341,(R Z7594 u28 28),Z1341,Z1341⟩,(R u116 Z2602 116),Z3879⟩,⟨⟨(R u71 Z366 71),Z5959,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R u116 Z2923 116) 120),(R (R Z4767 u76 76) u84 84)⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z6882,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,Z1919,Z3323,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨Z1083,(R Z7118 u28 28),Z1083,Z1083⟩,(R u108 (R u107 Z2224 107) 108),Z3606,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5429 u93 93) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z7183,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2351 62),Z3672⟩,⟨⟨Z270,(R (R Z5636 u112 112) u124 124),Z270,Z270⟩,⟨Z1381,(R Z7760 u28 28),Z1381,Z1381⟩,Z2659,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z499,Z6741,Z499,Z499⟩,(R u65 Z1692 65),(R u57 Z3031 57),(R (R (R Z4819 u76 76) u93 93) u112 112)⟩,⟨⟨Z864,Z6912,Z864,Z864⟩,(R Z1974 u118 118),Z3385,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5462 u124 124),Z35,Z35⟩,⟨(R u71 Z1174 71),Z7266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2439 107),Z3763⟩,⟨⟨(R u71 Z318 71),(R (R Z5692 u100 100) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1469 u30 30),Z2825,(R Z4322 u100 100)⟩,⟨⟨Z638,Z6771,Z638,Z638⟩,Z1765,(R u62 Z3191 62),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z924,(R Z6994 u28 28),Z924,Z924⟩,(R u71 Z2012 71),Z3489,(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5520 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z7491 u28 28),Z1235,Z1235⟩,(R u121 (R u117 Z2550 117) 121),Z3860⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5817 u112 112),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,Z1588,(R u117 Z2863 117),(R Z4654 u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z6841 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1871,(R Z3258 u125 125),(R (R Z4903 u76 76) u124 124)⟩,⟨⟨Z982,Z7060,Z982,Z982⟩,(R u120 Z2059 120),Z3550,(R Z5234 u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5567 u93 93) u112 112),Z164,Z164⟩,⟨Z1359,(R Z7689 u28 28),Z1359,Z1359⟩,(R Z2635 u52 52),(R Z3895 u76 76)⟩,⟨⟨Z387,(R Z6411 u28 28),Z387,Z387⟩,Z1641,(R u57 Z2941 57),(R Z4773 u76 76)⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z6888,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,Z1931,Z3333,(R Z5096 u84 84)⟩,⟨⟨Z1104,Z7127,Z1104,Z1104⟩,(R u107 Z2234 107),Z3616,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5436 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),(R Z7217 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 (R u14 Z2368 14) 62),Z3694⟩,⟨⟨(R Z295 u78 78),(R Z5655 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1388,(R u117 Z2757 117),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R Z519 u43 43),Z6747,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u65 Z1704 65),(R u121 Z3057 121),(R (R Z4825 u76 76) u93 93)⟩,⟨⟨Z877,(R Z6922 u28 28),Z877,Z877⟩,(R u7 Z1981 7),Z3422,(R Z5140 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5488 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,Z7284,Z1203,Z1203⟩,(R Z2451 u112 112),Z3789⟩,⟨⟨(R u71 Z322 71),(R (R Z5707 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z2848 u53 53) u56 56),(R Z4391 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z6796 u28 28),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1788,(R u126 Z3209 126),(R (R Z4857 u76 76) u124 124)⟩,⟨⟨Z940,Z7040,Z940,Z940⟩,(R u71 Z2019 71),Z3503,Z5211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5526 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),(R Z7568 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2581 u52 52) u58 58),Z3864⟩,⟨⟨(R u7 Z340 7),(R Z5826 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1600 u93 93),Z2869,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R u7 Z725 7),Z6848,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1897 u53 53),(R u126 (R u120 Z3292 120) 126),(R Z5062 u84 84)⟩,⟨⟨(R Z1046 u53 53),Z7096,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u108 (R u106 Z2173 106) 108),Z3568,Z5246⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5586 u93 93) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1364 u28 28),(R Z7733 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2642 116),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u65 Z415 65),Z6715,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1654,(R u57 Z2946 57),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6892,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1946,Z3352,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩,⟨⟨Z1110,Z7145,Z1110,Z1110⟩,Z2310,Z3642,Z5291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5302,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1125 u118 118),Z7153,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2323,Z3651⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5600,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1370,(R Z7741 u28 28),Z1370,Z1370⟩,(R u116 Z2648 116),(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R u65 Z430 65),Z6731,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1659,(R u121 Z2962 121),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),Z6898,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1955,Z3372,(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5447 u100 100) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),Z7240,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2404,Z3753⟩,⟨⟨(R u7 Z306 7),(R (R Z5680 u100 100) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u16 Z547 16),Z6757,(R u16 Z547 16),(R u16 Z547 16)⟩,(R Z1738 u42 42),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4832 u76 76)⟩,⟨⟨Z897,Z6954,Z897,Z897⟩,(R u7 Z1992 7),Z3430,(R (R Z5165 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5502,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1212 120),(R Z7343 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u57 Z2509 57),Z3825⟩,⟨⟨(R u71 Z329 71),(R Z5732 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1563,(R u120 (R u117 Z2854 117) 120),Z4426⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z6812,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,(R Z1814 u100 100),(R Z3233 u64 64),(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R Z966 u84 84),Z7050,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2035,Z3524,Z5221⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5536 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7590 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u116 Z2589 116),Z3875⟩,⟨⟨(R u71 Z361 71),(R Z5842 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1605 u93 93),(R u120 Z2914 120),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),Z6862,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u117 Z1905 117),Z3319,(R Z5072 u84 84)⟩,⟨⟨Z1076,Z7102,Z1076,Z1076⟩,(R u108 (R u107 Z2221 107) 108),Z3591,(R Z5253 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5423 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,(R Z7178 u28 28),Z1129,Z1129⟩,(R Z2345 u125 125),Z3665⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5607,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1376,(R Z7749 u28 28),Z1376,Z1376⟩,Z2656,(R Z4026 u76 76)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z6737,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,(R u1 Z1674 1),(R u57 Z3020 57),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨(R u65 Z853 65),Z6909,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1965,Z3380,(R Z5126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),(R Z7250 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2426 u43 43),Z3759⟩,⟨⟨(R u7 Z315 7),(R (R Z5687 u100 100) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R u62 Z2789 62),(R Z4227 u112 112)⟩,⟨⟨Z599,Z6763,Z599,Z599⟩,(R u106 Z1756 106),(R u62 (R u57 Z3130 57) 62),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R Z913 u84 84),Z6985,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u7 Z1997 7),Z3447,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5514 u93 93) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1224 120),Z7370,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u71 Z333 71),(R Z5741 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1574,(R u120 Z2859 120),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z6832,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,Z1831,Z3254,(R (R Z4892 u76 76) u124 124)⟩,⟨⟨Z971,Z7057,Z971,Z971⟩,(R Z2053 u56 56),Z3546,(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z5564 u93 93) u124 124),Z161,Z161⟩,⟨Z1352,(R Z7596 u28 28),Z1352,Z1352⟩,(R (R Z2611 u118 118) u122 122),Z3880⟩,⟨⟨(R u71 Z367 71),(R Z5991 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1633,(R u120 (R Z2928 u118 118) 120),(R Z4769 u76 76)⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z6884,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,Z1924,Z3325,(R Z5091 u84 84)⟩,⟨⟨Z1088,Z7120,Z1088,Z1088⟩,(R u108 (R u107 Z2225 107) 108),Z3609,(R Z5261 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5431 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),Z7207,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u62 (R u14 Z2358 14) 62),Z3689⟩,⟨⟨Z285,(R Z5637 u112 112),Z285,Z285⟩,⟨Z1384,(R Z7762 u28 28),Z1384,Z1384⟩,Z2665,(R Z4046 u76 76)⟩,⟨⟨Z514,Z6742,Z514,Z514⟩,(R u65 Z1695 65),(R u57 Z3033 57),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u26 Z866 26),Z6916,(R u26 Z866 26),(R u26 Z866 26)⟩,(R Z1975 u118 118),Z3386,(R (R Z5133 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z7267,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2440 107),Z3776⟩,⟨⟨(R u71 Z319 71),(R (R Z5696 u100 100) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1470 u30 30),Z2842,Z4350⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6772,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,Z1768,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨Z926,(R Z6995 u28 28),Z926,Z926⟩,(R u71 Z2013 71),Z3498,(R Z5208 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z5521 u93 93) u100 100),Z87,Z87⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7512 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3861⟩,⟨⟨(R u7 Z337 7),(R Z5818 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1589,(R u117 Z2864 117),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z6842 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1893,(R Z3259 u125 125),(R Z5058 u84 84)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z7061,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u120 Z2072 120),Z3563,(R Z5235 u100 100)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5570 u93 93) u112 112) u124 124),Z166,Z166⟩,⟨Z1361,(R Z7690 u28 28),Z1361,Z1361⟩,(R Z2637 u52 52),(R Z3903 u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z6455 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1643,(R u57 Z2942 57),(R Z4776 u76 76)⟩,⟨⟨(R u16 Z777 16),Z6889,(R u16 Z777 16),(R u16 Z777 16)⟩,Z1935,Z3339,(R Z5097 u84 84)⟩,⟨⟨Z1105,(R Z7128 u28 28),Z1105,Z1105⟩,(R u107 Z2235 107),Z3619,(R Z5285 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z7219,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 (R u106 Z2380 106) 126),Z3696⟩,⟨⟨Z296,(R (R Z5656 u100 100) u112 112),Z296,Z296⟩,Z1390,(R u117 Z2758 117),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨Z531,Z6748,Z531,Z531⟩,(R Z1706 u105 105),(R u121 (R u107 Z3058 107) 121),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u26 Z878 26),Z6923,(R u26 Z878 26),(R u26 Z878 26)⟩,(R u7 Z1984 7),Z3424,(R (R Z5141 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5489 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1205 u56 56),Z7313,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u16 Z2458 16),Z3818⟩,⟨⟨(R u71 Z324 71),(R Z5725 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1553,(R (R Z2849 u53 53) u56 56),(R (R Z4393 u93 93) u112 112)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z6807,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,(R Z1789 u43 43),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4858 u76 76)⟩,⟨⟨Z942,(R Z7043 u28 28),Z942,Z942⟩,(R u71 Z2021 71),Z3505,Z5214⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1251 57),(R Z7578 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2582 u52 52) u58 58),Z3866⟩,⟨⟨(R u7 Z341 7),Z5827,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1601 u93 93),(R u120 (R u116 Z2909 116) 120),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u71 Z742 71),Z6853,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1899,(R u126 Z3294 126),(R Z5065 u84 84)⟩,⟨⟨(R Z1049 u53 53),(R Z7097 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u108 (R u106 Z2175 106) 108),Z3570,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z5590 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1365 u28 28),(R Z7734 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2643 116),(R Z3998 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z6721 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1655 u80 80),(R u57 Z2947 57),(R Z4783 u76 76)⟩,⟨⟨(R u1 Z817 1),Z6893,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1950,Z3353,(R (R Z5104 u84 84) u93 93)⟩,⟨⟨Z1113,Z7146,Z1113,Z1113⟩,Z2316,Z3644,(R Z5292 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21809 ok21809)
