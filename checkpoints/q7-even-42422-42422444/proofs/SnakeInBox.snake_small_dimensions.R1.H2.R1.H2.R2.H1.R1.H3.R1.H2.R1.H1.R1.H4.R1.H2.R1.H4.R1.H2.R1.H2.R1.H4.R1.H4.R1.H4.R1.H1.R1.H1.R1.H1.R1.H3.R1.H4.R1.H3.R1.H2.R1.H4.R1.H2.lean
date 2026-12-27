import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s35286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 1319071) (lf 9371954881531346681884) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 8781397857995132813332) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 106507) (lf 981870486713761803) (lf 106507) (lf 106507)) (node (lf 1433771) (lf 1144042956669141032) (lf 1433771) (lf 1433771)) (node (lf 1531272257522516036) (lf 134704671424600) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507191877809) (lf 7674584212968361459744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 1053942375476805643) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 8265096208204882935862) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 7674566185375712411656) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140203706269886) (lf 7674728331454972461094) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10404368998033136959498) (lf 1144042956669141003) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 7674755369545411149892) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 100059182432296) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1103492968776024076) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 6051225692985136201750) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 702640716170477700) (lf 3489988619) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 96768433094796) (lf 123151745384500) (lf 96768433094796) (lf 96768433094796)) (node (lf 14967054535) (lf 1103512765085892696) (lf 14967054535) (lf 14967054535)) (node (lf 2007219) (lf 7231979448788838760480) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 9371954895824997842998) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393756454942) (lf 828759097586614280) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178761) (lf 7674737340853250474026) (lf 3178761) (lf 3178761))) (node (node (lf 1946378253) (lf 85767007666204) (lf 1946378253) (lf 1946378253)) (node (lf 6778626117) (lf 9372062998708729348180) (lf 6778626117) (lf 6778626117)) (node (lf 125909316706469) (lf 7674584201973245181964) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 8781650092559614853200) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 1080963973643681832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223437) (lf 1103469879971020826) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 936849887629803542) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302667) (lf 131950724382760) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1026940568519524404) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568218308758) (lf 828743704423596040) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8523800631) (lf 7969741127546529169444) (lf 8523800631) (lf 8523800631))) (node (node (lf 1499287) (lf 1117012562409111563) (lf 1499287) (lf 1499287)) (node (lf 12752076954) (lf 1053958868151468108) (lf 12752076954) (lf 12752076954)) (node (lf 17114587295) (lf 7969849198544423469064) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 8781541988576371720240) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084564) (lf 8633895967397272535068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893165251) (lf 9150666044325327929434) (lf 13893165251) (lf 13893165251)) (node (lf 16577847527) (lf 972878683977744396) (lf 16577847527) (lf 16577847527)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 1080983764853276712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131956429430928) (lf 134702523793446) (lf 131956429430928) (lf 131956429430928)) (node (lf 8855513644349823500462) (lf 7231871359099246788634) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473609) (lf 128649974415371) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 1144039658134208564) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909840411) (lf 7674521149379438624776) (lf 52232909840411) (lf 52232909840411)) (node (lf 16711884985) (lf 7969930278730879074340) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416360585) (lf 1117018060974129252) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 1035953265466703948) (lf 17114325151) (lf 17114325151)) (node (lf 123710025113761) (lf 8191327221019652587528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326235) (lf 936859785516154954) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 8486457122796149047324) (lf 10805829783) (lf 10805829783)) (node (lf 1477229061658411016) (lf 9372026978707803340900) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 136355549855972) (lf 7305604288900155785236) (lf 136355549855972) (lf 136355549855972)) (lf 3473749)))) (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 9150611967044938924060) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104460) (lf 1103500665089097736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 891813891221798932) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1155211) (lf 1008892087766876188) (lf 1155211) (lf 1155211)) (node (lf 1925291) (lf 100060658843700) (lf 1925291) (lf 1925291)) (node (lf 119311307530437) (lf 1103492972534120516) (lf 119311307530437) (lf 119311307530437)) (node (lf 16174948529) (lf 7231871362397781671968) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570207763) (lf 1144014369366392843) (lf 5570207763) (lf 5570207763)) (node (lf 34638307680279) (lf 8855392018564662329398) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 7674584199774221926408) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 7453376409769309945894) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 85765396955164) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 8781623064364780814404) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 123151745187880) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 134702523645972) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 8191075027137100775446) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647185) (lf 5100601351) (lf 647185) (lf 647185)) (node (lf 129754184581260) (lf 131948912148532) (lf 129754184581260) (lf 129754184581260)) (node (lf 14564253847) (lf 5903588682303826657288) (lf 14564253847) (lf 14564253847)) (node (lf 1859795) (lf 8191237162221244547104) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645083369476) (lf 1026937269984591883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 9371972910223507357750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195727) (lf 7674638242969750470664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293449) (lf 891813893100847152) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 1026906483658752028) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182403) (lf 9150593986731289870426) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 7453232280287582666764) (lf 130307497435301) (lf 130307497435301)) (lf 3309887))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 125351037075496) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096337) (lf 1103500666297057306) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058063) (lf 7969885235038023893014) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433735) (lf 139647037456424) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1117012562409111604) (lf 11745452199) (lf 11745452199)) (node (lf 8120901717) (lf 7674512142180183867400) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 7674638258362913259556) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659209) (lf 1026943867054456843) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 1008926169741606988) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 7969876220142187741192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277077) (lf 936853188446388286) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 954848888547278876) (lf 1302559) (lf 1302559)) (node (lf 5436399685) (lf 9371972933313251541088) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 7674737324360576057356) (lf 16577781927) (lf 16577781927)) (lf 3195211))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1053965465221333032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698586323) (lf 1103500667102363686) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 7305703371390492999706) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 136347495333895) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 1144040757645852724) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224209946) (lf 6051225685288554807304) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1941725) (lf 7453277330577507614758) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 1144039658134208523) (lf 14563942537) (lf 14563942537)) (node (lf 140200551833775) (lf 1080992560946430028) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 7305793463174249873470) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 9371900838335818137628) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 9372063008604333998182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644964582) (lf 828750302298767380) (lf 16644964582) (lf 16644964582)) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 1319057) (lf 9150620974244193681436) (lf 1319057) (lf 1319057)) (node (lf 5436465227) (lf 1103466580496564236) (lf 5436465227) (lf 5436465227)) (node (lf 1071985919098699946) (lf 7674728321559367811092) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 1053928081825431563) (lf 1155085) (lf 1155085)) (node (lf 15906250923) (lf 1026920777309929524) (lf 15906250923) (lf 15906250923)) (node (lf 121510330671253) (lf 1103512763743715396) (lf 121510330671253) (lf 121510330671253)) (node (lf 974899) (lf 828759099197227040) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 125353386082380) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8486484158687564480566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 8781541983078813581350) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 981870486713860124) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 7969930297422576746566) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 131948911951912) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 1103469879702585366) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 828753600967917590) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 123151745089543) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1008922871206674484) (lf 4228259887) (lf 4228259887)) (node (lf 14966907031) (lf 7305541231908302716936) (lf 14966907031) (lf 14966907031)) (node (lf 2040053) (lf 7969885240535582031904) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 1117009263874179083) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 17114603743) (lf 891813890416492552) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 7305793455477668479024) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682651) (lf 1116978477548339228) (lf 121506840682651) (lf 121506840682651)) (node (lf 125357547602052) (lf 8855464095949909688410) (lf 125357547602052) (lf 125357547602052)) (node (lf 65428391780423) (lf 7453250294686092181516) (lf 65428391780423) (lf 65428391780423)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 139646433067048) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553901350691461298487312) (lf 1103489671583268896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994831) (lf 6125039693076896153626) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 119852807651339) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1053965465221333044) (lf 16040452263) (lf 16040452263)) (node (lf 1777877) (lf 5682272789415183171592) (lf 1777877) (lf 1777877)) (node (lf 2023655) (lf 936849888569327652) (lf 2023655) (lf 2023655))) (node (node (lf 12416458903) (lf 1080987064931844192) (lf 12416458903) (lf 12416458903)) (node (lf 1432213954964602910) (lf 1080983764853276748) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1585320401457315872) (lf 7674737322161552801800) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227927) (lf 972885284000301124) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 1035913683047907356) (lf 6375612447) (lf 6375612447)) (node (lf 5436399625) (lf 9150666047623862812768) (lf 5436399625) (lf 5436399625)) (node (lf 135805726941383) (lf 6124994653782087483412) (lf 135805726941383) (lf 135805726941383)) (lf 3391821))) (node (node (node (lf 1368199) (lf 9060319243) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1080989262411497512) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 1103486374122078256) (lf 1728707) (lf 1728707)) (node (lf 1657386792661942320) (lf 7453376403172240179226) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14026940557) (lf 139646432870407) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1117024657037197364) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 7674539163777948139528) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563640414) (lf 882806693175001126) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 972865490509791368) (lf 1117019160485757030) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416589985) (lf 1144046255204073548) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976446263456) (lf 6493920523659648335884) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227941) (lf 7969885257028256448574) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 8855419025868775440412) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 1103463281693196296) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7305649324896429572116) (lf 61030076604459) (lf 61030076604459)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9371999917527620468764) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1103478675124649996) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 8191246162823429537812) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797112474035109892) (lf 1116978477548142603) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879620749) (lf 1116992771199516724) (lf 11879620749) (lf 11879620749)) (node (lf 9003002017000365523092) (lf 1103500669518282826) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1666396739890462770) (lf 882806692772347936) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 131948912148491) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 8412724203990356328502) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 8781397851398063046664) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1080949679992406044) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 9150639019429028773972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 828750301761896460) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 8781650087062056714310) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 954863182198259752) (lf 29139809902627) (lf 29139809902627)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 7305703369191469744150) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 126453166161960) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1080980466318344244) (lf 7449468971) (lf 7449468971)) (node (lf 999917878626533526) (lf 5682263782215928414216) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 8523817079) (lf 828753601907441700) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252017190627065862) (lf 1026940571136852058) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819194011) (lf 9372062982216054931510) (lf 12819194011) (lf 12819194011)) (node (lf 14967070927) (lf 1071957875511640072) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7453376415266868084784) (lf 3211535) (lf 3211535))) (node (node (lf 88521223348365) (lf 8043600157037493141532) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9150621008329054142554) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 882806691430170636) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1080980466318344232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159329751184) (lf 1103512761327796256) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773452495) (lf 8191075029336124031002) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 1035953265466703924) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272277) (lf 6493929528659879837704) (lf 15101272277) (lf 15101272277)) (node (lf 206716307161176) (lf 7674737337554715590692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14564139159) (lf 1144037459715145824) (lf 14564139159) (lf 14564139159)) (node (lf 1564831) (lf 1053965465221333068) (lf 1564831) (lf 1564831)) (node (lf 123710025212113) (lf 7674755336560062316552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 936857586492899398) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1144000075715411996) (lf 4228112407) (lf 4228112407)) (node (lf 5973254153) (lf 9371981942711529554020) (lf 5973254153) (lf 5973254153)) (node (lf 16175128805) (lf 6125012668180596998164) (lf 16175128805) (lf 16175128805)) (lf 3178833))) (node (node (node (lf 2751602697) (lf 85764591550475) (lf 2751602697) (lf 2751602697)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1103512762401538096) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8191327230915257237530) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879587985) (lf 981884780365135883) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1053942375476985910) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 6493974564656153624584) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 972878685722574886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878685320413320) (lf 1080992560946429963) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12752126112) (lf 8634058127770183745620) (lf 12752126112) (lf 12752126112)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 1297054836638056464) (lf 8486511165991677591580) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1053962173196812426) (lf 1103473177297993736) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1630363545428901930) (lf 7231871355800711905300) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 8486529180390187106332) (lf 15100813471) (lf 15100813471)) (node (lf 44535388872717) (lf 1103490769484300296) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245291) (lf 7305703368091958116372) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 221195) (lf 981870490002604060) (lf 221195) (lf 221195)) (node (lf 15772016811) (lf 1117024657037197352) (lf 15772016811) (lf 15772016811)) (node (lf 1531272257522515988) (lf 134705074077790) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16175177937) (lf 7969732118148251156512) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 8412670160794827784246) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867162) (lf 828752500516749320) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1148553160883421374) (lf 7969876236634862157862) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671595675) (lf 1117024657037197323) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 8781316788803793485836) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 7969930296323065118788) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 5100699688) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 1103469879568367636) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 8191048005539336503318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 139275) (lf 9328558120) (lf 139275) (lf 139275)) (node (lf 129754184630436) (lf 125351037075508) (lf 129754184630436) (lf 129754184630436)) (node (lf 16577716441) (lf 1103512765488545886) (lf 16577716441) (lf 16577716441)) (node (lf 2023651) (lf 7305766425083811184672) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 1008922871206674443) (lf 46732801122309) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 8634103147273783115830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932668928030) (lf 7231916385199915925512) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211529) (lf 7969885246033140170794) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 954848888547082268) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 8412724223781565628506) (lf 6778691653) (lf 6778691653)) (node (lf 15906676933) (lf 828753600296828940) (lf 15906676933) (lf 15906676933)) (lf 3522871))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1116992771199516712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583965261) (lf 1103475377529241626) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090831) (lf 7305793441184017317910) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035947767908483124) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 7010429355525432049672) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 828759099465662500) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 1144034160575987719) (lf 100615985488019) (lf 100615985488019)) (node (lf 11946770586) (lf 1080980466318344268) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 7305793433487435923464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178773) (lf 7969930285327948841008) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 8855256896282189807644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503777987) (lf 9372026973210245202010) (lf 15503777987) (lf 15503777987)) (node (lf 16040911047) (lf 7305793435686459179020) (lf 16040911047) (lf 16040911047)) (lf 3457353))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1117012562409111592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 1103489671985922086) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 8191102050933888303130) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957257) (lf 128652189450292) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795094032) (lf 1053968763756265524) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033349713947) (lf 7969669054559328321544) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521802424) (lf 828755801064947750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 1117018059967332363) (lf 14563844233) (lf 14563844233)) (node (lf 17114325175) (lf 1117018059967332428) (lf 17114325175) (lf 17114325175)) (node (lf 123709890961617) (lf 8781623031379431981064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391773) (lf 972891881070067792) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 8634031075386093895708) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 9372063007504822370404) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 7453178241490100633620) (lf 136355549855972) (lf 136355549855972)) (lf 3490133)))) (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (node (lf 10805813393) (lf 9371972895929856196636) (lf 10805813393) (lf 10805813393)) (node (lf 1495237412451287052) (lf 1103503963624030216) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 936849887495585812) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1269899) (lf 1026906483658555399) (lf 1269899) (lf 1269899)) (node (lf 15771984035) (lf 954863182198259764) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237829) (lf 1103496271069052996) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919390896) (lf 7305658338692754096160) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 116557292929100) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 7969732104954111623176) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 7674737338654227218470) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 819740897712603164) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 9371954912317672259668) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7674755370644922777670) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 125351036878888) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 6125057705276382412822) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385035) (lf 5100601355) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 136347495530548) (lf 1433647) (lf 1433647)) (node (lf 14967005383) (lf 6272523563778688778248) (lf 14967005383) (lf 14967005383)) (node (lf 1859763) (lf 8781532972581023940640) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 1035944469373550603) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 7969786148149640167432) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178765) (lf 936849889374634032) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 1035913683047710748) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125908377182341) (lf 9371954915616207143002) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 7674593209172499939340) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 128649974612008) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 1103472079396962336) (lf 6510223377) (lf 6510223377)) (node (lf 140203907735759) (lf 7969930271034297679894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 139646432772107) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1144034160575987764) (lf 12819226795) (lf 12819226795)) (node (lf 8120967257) (lf 7969660047360073564168) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 7969786163542802956324) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416376981) (lf 1035951068658057312) (lf 12416376981) (lf 12416376981)) (node (lf 69823216672815) (lf 1026940568519524428) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 8191237149027105013768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293461) (lf 891820490707484740) (lf 3293461) (lf 3293461))) (node (node (lf 2214846491) (lf 981870486714155036) (lf 2214846491) (lf 2214846491)) (node (lf 5973270597) (lf 9150621011627589025888) (lf 5973270597) (lf 5973270597)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)) (lf 3244363))) (node (node (node (lf 581639) (lf 85771235328007) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1080987063388209192) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 1103503965637296166) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 8191147086930162090010) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940489) (lf 136348502523956) (lf 9731940489) (lf 9731940489)) (node (lf 1450129) (lf 1080992560946430004) (lf 1450129) (lf 1450129)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16376496348) (lf 7674638259462424887334) (lf 16376496348) (lf 16376496348))) (node (node (lf 14564139169) (lf 1144039659006836836) (lf 14564139169) (lf 14564139169)) (node (lf 12819308721) (lf 1117021358502264908) (lf 12819308721) (lf 12819308721)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 7674728344649111994430) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 9150666053121420951658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16644964580) (lf 7231844334202947633172) (lf 16644964580) (lf 16644964580)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 9371981903129110954012) (lf 15100813457) (lf 15100813457)) (node (lf 5436465223) (lf 1103469879031496716) (lf 5436465223) (lf 5436465223)) (node (lf 16175177963) (lf 8191237155624174780436) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 1080949679992307723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11476967565) (lf 1035927976698888244) (lf 11476967565) (lf 11476967565)) (node (lf 9003002018649834406084) (lf 1103496271203270726) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811091) (lf 7231916398394055458848) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 125351037075467) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 8634058111277509328950) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 7453232278088559411208) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 7969903258232626429990) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 1008892084880736284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 9150621005030519259220) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 8191291226307494019142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 136347495333928) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 1103472078725873686) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324303) (lf 7305658333195195957270) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1026937269984591924) (lf 7449485359) (lf 7449485359)) (node (lf 16577716375) (lf 7453115184498247565320) (lf 16577716375) (lf 16577716375)) (node (lf 2007269) (lf 8191246169420499304480) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 1144030862041055243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2039993) (lf 9371999931821271629878) (lf 2039993) (lf 2039993)) (node (lf 15101321375) (lf 936849886690279432) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 7674728336952530599984) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 1144000075715215388) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 9150612001129799385178) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 7674611223571009454092) (lf 61029808136231) (lf 61029808136231)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 56628003266595) (lf 1008922871206674472) (lf 56628003266595) (lf 56628003266595)) (node (lf 132506252353743) (lf 1103496268653133856) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994799) (lf 828750302701420570) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 123154362794036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1080987063388209204) (lf 16040583343) (lf 16040583343)) (node (lf 1843417) (lf 5903633718300100444168) (lf 1843417) (lf 1843417)) (node (lf 16577781943) (lf 7305766427282834440228) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942551) (lf 1080987063388209163) (lf 14563942551) (lf 14563942551)) (node (lf 11732696719070564040734) (lf 1117012562409111628) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457250336) (lf 7969885227341442498568) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277079) (lf 999906881764573252) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1053928081825824796) (lf 2080595991) (lf 2080595991)) (node (lf 5973270537) (lf 9372026976508780085344) (lf 5973270537) (lf 5973270537)) (node (lf 131407143297191) (lf 6493929535256949604372) (lf 131407143297191) (lf 131407143297191)) (lf 3440973))) (node (node (node (lf 1630343) (lf 123154362793995) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 1117018059967332392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728659) (lf 1103489672657010736) (lf 1728659) (lf 1728659)) (node (lf 1657386792661942320) (lf 7674737332057157451802) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715081) (lf 139646432870411) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1144046255204073524) (lf 3691421747) (lf 3691421747)) (node (lf 121510733439179) (lf 8191047997842755108872) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884563640382) (lf 891813892429758502) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 972878685320429716) (lf 1117019159478976523) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104465954111648) (lf 1144050653250650188) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013430876934635680) (lf 828743704692031500) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309861) (lf 8191246185913173721150) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 1103464381204840456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 7674584206371291693076) (lf 58830516477995) (lf 58830516477995)) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 134702523580428) (lf 6375989323) (lf 6375989323)) (node (lf 1974509) (lf 7969903248337021779988) (lf 1974509) (lf 1974509))) (node (node (lf 9731940485) (lf 1116978478823964700) (lf 9731940485) (lf 9731940485)) (node (lf 15906250917) (lf 1144014369366392884) (lf 15906250917) (lf 15906250917)) (node (lf 9003002018649834291348) (lf 1103500669920936016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 891813892027105312) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 136348502523980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 8634085132875273601078) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701915) (lf 7231889363602151653384) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 8781623047872106397734) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 1116978477548240924) (lf 2214830107) (lf 2214830107)) (node (lf 1613893) (lf 9371999948313946046548) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 7231844329804901122060) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522869) (lf 8191291228506517274698) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 55528088969251) (lf 981884780365135912) (lf 55528088969251) (lf 55528088969251)) (node (lf 53331750412365) (lf 1103490770423824406) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567638062) (lf 8191147084731138834454) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302673) (lf 128649974317063) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1117009263874179124) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568621060246) (lf 5903624711100845686792) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 8121147495) (lf 7305658340891777351716) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252030385236402182) (lf 1035947767908483083) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12013887643) (lf 981901273039798348) (lf 12013887643) (lf 12013887643)) (node (lf 17114587355) (lf 7231979435594699227144) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 7674737344151785357360) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 8264961085922410414108) (lf 121506840682637) (lf 121506840682637)) (node (lf 6912794691) (lf 8855491117547673960538) (lf 6912794691) (lf 6912794691)) (node (lf 16040911075) (lf 891813890684928012) (lf 16040911075) (lf 16040911075)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 1117009263874179112) (lf 100617059360931) (lf 100617059360931)) (node (lf 131955422773392) (lf 134702523777060) (lf 131955422773392) (lf 131955422773392)) (node (lf 140203773452463) (lf 7231862351899992031258) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 126450682724363) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 1053967664244621364) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885013) (lf 828744803935240200) (lf 16711885013) (lf 16711885013)) (node (lf 25233924214) (lf 7969885242734605287460) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805747849) (lf 1035953265466703883) (lf 10805747849) (lf 10805747849)) (node (lf 2089151) (lf 1080987063388209228) (lf 2089151) (lf 2089151)) (node (lf 123710025212065) (lf 7969930263337716285448) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195163) (lf 972886383511928902) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 8043735265026314502172) (lf 6375596055) (lf 6375596055)) (node (lf 5973352457) (lf 9150639028225121796196) (lf 5973352457) (lf 5973352457)) (node (lf 16711999717) (lf 6493947549655459119124) (lf 16711999717) (lf 16711999717)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 85765396856839) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1342097980609806346) (lf 1144040757645852712) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48933972369429) (lf 134703329247300) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192107185) (lf 6125057710773940551712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 1080963973643862070) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243271902) (lf 999900283486847014) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269787) (lf 1117021358502264839) (lf 1269787) (lf 1269787)) (node (lf 12349472928) (lf 8855419056655101018196) (lf 12349472928) (lf 12349472928)) (node (lf 6778806339) (lf 7453151215494289850380) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 7969885260326791331908) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164884652048) (lf 8634085118581622439964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634058124478159274122) (lf 1103478674856214536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 7305658332095684329492) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 8634103132980131954716) (lf 15100813471) (lf 15100813471)) (node (lf 1495239061920104516) (lf 1103492968507588616) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962027) (lf 7969786154746709934100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 1008892084880637959) (lf 352267) (lf 352267)) (node (lf 1400995) (lf 1144046255204073512) (lf 1400995) (lf 1400995)) (node (lf 1531270608053633044) (lf 134706147819630) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175177905) (lf 6494001599448057430048) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 1116992771199516683) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 8486457137089800208438) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 7305649318299359805448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 8191237165519779430438) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1144050653250650123) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 8634085149367948017748) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 8191291225207982391364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 116553870114856) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 1103473178103300116) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929871) (lf 6051252714582900473878) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253969) (lf 100059182333959) (lf 253969) (lf 253969)) (node (lf 129754184630412) (lf 126450682921012) (lf 129754184630412) (lf 129754184630412)) (node (lf 14967054487) (lf 5460866824533992112136) (lf 14967054487) (lf 14967054487)) (node (lf 2023635) (lf 7305793446681575456800) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 1008922874092453972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8855464076158700388406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577569822) (lf 7305703361494888349704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227913) (lf 8781541985277836836906) (lf 3227913) (lf 3227913))) (node (node (lf 2214830101) (lf 981870486713958428) (lf 2214830101) (lf 2214830101)) (node (lf 55531042086981) (lf 8634085152666482901082) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 7231871351402665394188) (lf 15906676901) (lf 15906676901)) (lf 3244351))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 116553870311464) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192781) (lf 1103486372645683226) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 7674728322658879438870) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 136347495235595) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1053962166686400564) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 7231790284410349322248) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 7305703376888051138596) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 1144034160575987723) (lf 12282159251) (lf 12282159251)) (node (lf 104465551409306) (lf 1117009263874179148) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 7453367386077380771848) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 8191327243009885143088) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 9150404801462079504412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 9372063002007264231514) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7674728317161321299980) (lf 16040911015) (lf 16040911015)) (lf 3490121))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 1144034160575987752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762097385646) (lf 7453250302382673575962) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 131948911951883) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 1080990361923141684) (lf 1450159) (lf 1450159)) (node (lf 1558297154224275530) (lf 8191029983444245594120) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007277) (lf 828759099599880230) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 1117018061242564708) (lf 14564139157) (lf 14564139157)) (node (lf 17114325167) (lf 1144039658134208588) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961569) (lf 5534689831825006821388) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 8855392004271011168284) (lf 14966595743) (lf 14966595743)) (node (lf 58829040083011) (lf 9150639029324633423974) (lf 58829040083011) (lf 58829040083011)) (node (lf 16108011748) (lf 6051252713483388846100) (lf 16108011748) (lf 16108011748)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 8634112140179386712092) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920055308) (lf 1103512759717183496) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 972878684514615316) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1400971) (lf 1026906483658555403) (lf 1400971) (lf 1400971)) (node (lf 11879669925) (lf 981884780365135924) (lf 11879669925) (lf 11879669925)) (node (lf 121510599237781) (lf 1103500669115629636) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 7674593220167616217120) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 119856096297036) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9371900852629469298742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853205) (lf 828753600028393480) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 7969885243834116915238) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 85767007567900) (lf 10671579283) (lf 10671579283)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 828747003226963980) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 8191264204709729747014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 126450682724392) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574767) (lf 6493992586751244533782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385031) (lf 116557292929064) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 139646433067060) (lf 3288719403) (lf 3288719403)) (node (lf 14161600663) (lf 828739306377019400) (lf 14161600663) (lf 14161600663)) (node (lf 1728691) (lf 7453376406470775062560) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 1053958868151468043) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 9371981917422762115126) (lf 1515703) (lf 1515703)) (node (lf 123710025195679) (lf 855785093397463048) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195149) (lf 972878686393663536) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 1053928081825628188) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554259650) (lf 8486529214475047567450) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 7969741114352389636108) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 131948912148520) (lf 30239321546787) (lf 30239321546787)) (node (lf 7583965201) (lf 1103473178908606496) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 8781587010278994346006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433759) (lf 5100699655) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 8191020976244990836744) (lf 15101272277) (lf 15101272277)) (node (lf 2089207) (lf 882806693040783396) (lf 2089207) (lf 2089207))) (node (node (lf 14563860629) (lf 1035951066443415563) (lf 14563860629) (lf 14563860629)) (node (lf 69823216672799) (lf 1035947767908483148) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 8781532959386884407304) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 1008892084881031196) (lf 2214846487) (lf 2214846487)) (node (lf 4765294601) (lf 9150639026026098540640) (lf 4765294601) (lf 4765294601)) (node (lf 131407143526599) (lf 5682272796012252938260) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 1122439) (lf 9060024331) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (node (lf 202317723713616) (lf 891813891624452122) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805715085) (lf 136347495333899) (lf 10805715085) (lf 10805715085)) (node (lf 1974449) (lf 1117021358502264884) (lf 1974449) (lf 1974449)) (node (lf 12765570287405265141786) (lf 7231817306008113594376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2089087) (lf 7969786164642314584102) (lf 2089087) (lf 2089087))) (node (node (lf 14564139145) (lf 1053968763756265483) (lf 14564139145) (lf 14564139145)) (node (lf 12819308705) (lf 1144042956669141068) (lf 12819308705) (lf 12819308705)) (node (lf 1013431976714764448) (lf 6124985642184786214924) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293473) (lf 8191237178713918963774) (lf 3293473) (lf 3293473))) (node (node (lf 12819095703) (lf 8486484144393913319452) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 9372063010803357253738) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7305631310497920057364) (lf 1925227) (lf 1925227)) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 1843361) (lf 8855491083462813499420) (lf 1843361) (lf 1843361)) (node (lf 6376005711) (lf 1103472078054785036) (lf 6376005711) (lf 6376005711)) (node (lf 15906726117) (lf 7674737328758622568468) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 1080949681804935196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906201765) (lf 1053942375476805684) (lf 15906201765) (lf 15906201765)) (node (lf 9003002018649834406036) (lf 1103500669249847366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 7305703374689027883040) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 126450682920971) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 8855419040162426601526) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 7674593206973476683784) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1026906483658653724) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 9371981933915436531796) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542276) (lf 6051252709085342334988) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391797) (lf 8781587036667273412678) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 139646432870440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 1103478675795738646) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 7674593214670058078230) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 125351036780551) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1035944469373550644) (lf 3154468903) (lf 3154468903)) (node (lf 16577519767) (lf 7674476113383164837896) (lf 16577519767) (lf 16577519767)) (node (lf 2007253) (lf 8781541979780278698016) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1026940568519524359) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 9150666024534118629430) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 972878683709308936) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 7969876242132420296752) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 819740899189112860) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 9371972930014716657754) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 828759097855049740) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1026937269984591912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353681) (lf 1103500666699710496) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485263) (lf 7231844337501482516506) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 123154631229492) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1117015860944044084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2040025) (lf 6051207670890045292552) (lf 2040025) (lf 2040025)) (node (lf 2023607) (lf 7305793448880598712356) (lf 2023607) (lf 2023607))) (node (node (lf 12416376969) (lf 1117015861950873696) (lf 12416376969) (lf 12416376969)) (node (lf 1564855) (lf 1144034160575987788) (lf 1564855) (lf 1564855)) (node (lf 1585320401054597152) (lf 8191246156226359771144) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293463) (lf 1071964475802632260) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1080949679992700956) (lf 4228112411) (lf 4228112411)) (node (lf 5973352517) (lf 9372063005305799114848) (lf 5973352517) (lf 5973352517)) (node (lf 135805189808295) (lf 7453160227091591118868) (lf 135805189808295) (lf 135805189808295)) (lf 3457357))) (node (node (node (lf 1122313) (lf 126452897726475) (lf 1122313) (lf 1122313)) (node (lf 1333088032240467976) (lf 1144039658134208552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14698569923) (lf 1103500667773452336) (lf 14698569923) (lf 14698569923)) (node (lf 202317723467824) (lf 7969885237237047148570) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456905) (lf 100060658843655) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 1144050653250650164) (lf 1499315) (lf 1499315)) (node (lf 121510733439131) (lf 6051252706886319079432) (lf 121510733439131) (lf 121510733439131)) (node (lf 1720444884563509310) (lf 909828290939273254) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 972878684649324680) (lf 1117019160754192486) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12752191664) (lf 8412697198885266473044) (lf 12752191664) (lf 12752191664)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 8781587032269226901566) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793629) (lf 9371927859933582409756) (lf 53328528793629) (lf 53328528793629)) (node (lf 1053955576127045770) (lf 1103466580228128776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545429098570) (lf 7969732111551181389844) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3244383)))) (node (node (node (node (lf 1138821) (lf 3539303) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 9372026939125384740892) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 1103489670241091596) (lf 7449731147) (lf 7449731147)) (node (lf 1941733) (lf 7969930269934786052116) (lf 1941733) (lf 1941733))) (node (node (lf 10537279629) (lf 1144000075715018763) (lf 10537279629) (lf 10537279629)) (node (lf 15906250893) (lf 116553870311476) (lf 15906250893) (lf 15906250893)) (node (lf 14967054547) (lf 1103503968455868496) (lf 14967054547) (lf 14967054547)) (node (lf 2007267) (lf 936849888300892192) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 136347495530507) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8855446061760190873654) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701903) (lf 7305676339897124077576) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 7305703380186586021930) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1144000075715117084) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 9150666041026793046100) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789637) (lf 7305631306099873546252) (lf 15369789637) (lf 15369789637)) (node (lf 3359031) (lf 8191327260602071187536) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 1008906378532012072) (lf 55528894275619) (lf 55528894275619)) (node (lf 6510223439) (lf 1103496267982045206) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332299202606) (lf 882806692101259286) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433745) (lf 128649974317067) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1144030862041055284) (lf 7449468967) (lf 7449468967)) (node (lf 1108004269683425430) (lf 6124985639985762959368) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 1053962166686400519) (lf 1237139) (lf 1237139)) (node (lf 12752142506) (lf 1008922871206674508) (lf 12752142506) (lf 12752142506)) (node (lf 14967070879) (lf 7305766411889671651336) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 7969885249331675054128) (lf 3260687) (lf 3260687))) (node (node (lf 121506572181645) (lf 8412535038512355262492) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 9150639022727563657306) (lf 6912860231) (lf 6912860231)) (node (lf 15504007367) (lf 909828289194442764) (lf 15504007367) (lf 15504007367)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427555) (lf 1144030862041055272) (lf 127005338427555) (lf 127005338427555)) (node (lf 1080987069898670224) (lf 1103489671851704356) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762366017742) (lf 7969732114849716273178) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5435957261) (lf 128649974415367) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227842846736) (lf 1080989262411497524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711950553) (lf 7231799291609604079624) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161176) (lf 8191246171619522560036) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416458901) (lf 1053967664244621323) (lf 12416458901) (lf 12416458901)) (node (lf 17114325175) (lf 1117015860944044108) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 8191291192222633558024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 999907981276201030) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061658427460) (lf 9371999957110039068772) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16712081639) (lf 828747003763834900) (lf 16712081639) (lf 16712081639)) (lf 3391829))) (node (node (node (lf 79174032212100) (lf 85765396856843) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 1080992560946429992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 134703463465030) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194321) (lf 6493992592248802672672) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027202705) (lf 1026920777309929483) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 1116992771199696950) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 7231844327605877866504) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271870) (lf 1071957877524906022) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10404098780955983101962) (lf 1117021358502264843) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 7674512144379207122956) (lf 6778806307) (lf 6778806307)) (node (lf 3309863) (lf 8191246189211708604484) (lf 3309863) (lf 3309863))) (node (node (lf 1297089471455674384) (lf 8855446047466539712540) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921925) (lf 134702523547656) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 7674593213570546450452) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 1319069) (lf 8855464061865049227292) (lf 1319069) (lf 1319069)) (node (lf 12248998395249496195084) (lf 1103496267042521096) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411765419) (lf 882806691967041556) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 1008892087498440732) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 1144050653250650152) (lf 15771984035) (lf 15771984035)) (node (lf 1531272257522401300) (lf 1103490773510832196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057660081) (lf 828753601639006240) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1144014369366392839) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8634031089679745056822) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 7453223270889304653832) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3187075) (lf 8781532975879558823974) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 1144050654123114616) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 8855446078252865290324) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 6051225687487578062860) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 8191327254005001420868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 119852807651368) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 1103478675661520916) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 7305631311597431685142) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385041) (lf 100059182333963) (lf 385041) (lf 385041)) (node (lf 129753781928076) (lf 128649974612020) (lf 129753781928076) (lf 129753781928076)) (node (lf 16577667271) (lf 5682227753418909384712) (lf 16577667271) (lf 16577667271)) (node (lf 2023603) (lf 7674728328156437577760) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 1026937272333533268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 9150611981338590085174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321435) (lf 7453277314084833198088) (lf 15101321435) (lf 15101321435)) (node (lf 3260681) (lf 882806693846089776) (lf 3260681) (lf 3260681))) (node (node (lf 2214830093) (lf 1008892084880834588) (lf 2214830093) (lf 2214830093)) (node (lf 97926681115943859833552900) (lf 8855446081551400173658) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 7305658327697637818380) (lf 15369543845) (lf 15369543845)) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 123151745384488) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395921) (lf 1103492969715548186) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 7674737329858134196246) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302663) (lf 139646432772103) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1080983764853276724) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 7305577260705321746440) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040055) (lf 7453277329477995986980) (lf 2040055) (lf 2040055))) (node (node (lf 10805764245) (lf 1026943869403299936) (lf 10805764245) (lf 10805764245)) (node (lf 434205) (lf 1144030862041055308) (lf 434205) (lf 434205)) (node (lf 53332690018385) (lf 7674728314962298044424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 891817192172601406) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489035404) (lf 9371765730346996776988) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1035941177349128326) (lf 9150612004428334268512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (lf 3162443))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 1026943867054456872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1745107) (lf 1103496269055787046) (lf 1745107) (lf 1745107)) (node (lf 9372022478413690945710) (lf 7674611231267590848538) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436088337) (lf 131950724382772) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 1117019159478976564) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275482) (lf 5903651732698609958920) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2007261) (lf 7305703377987562766374) (lf 2007261) (lf 2007261))) (node (node (lf 12416458889) (lf 1144039658134208519) (lf 12416458889) (lf 12416458889)) (node (lf 17114325151) (lf 1117019159478976588) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 5682263784414951669772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 1071975470918910040) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 9150666050922397696102) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644882660) (lf 6125039689778361270292) (lf 16644882660) (lf 16644882660)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 15100813469) (lf 8855473069064303984668) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 1103463281961631756) (lf 1695823) (lf 1695823)) (node (lf 1062978719843958954) (lf 7305793440084505690132) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1663115) (lf 1035913683047514123) (lf 1663115) (lf 1663115)) (node (lf 11879669901) (lf 1008906378532012084) (lf 11879669901) (lf 11879669901)) (node (lf 119311307415701) (lf 1103503967650562116) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 7305676353091263610912) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 123154631229516) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8412697182392592056374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 7231871349203642138632) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 8191246172719034187814) (lf 3285391) (lf 3285391))) (node (node (lf 14698143899) (lf 954848888546983964) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 9371972926716181774420) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 7231817308207136849932) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 8781560015069509140550) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 128649974415400) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 1103496267847827476) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 7674584207470803320854) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 116553870016523) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 981901273039798324) (lf 3288719399) (lf 3288719399)) (node (lf 16577716423) (lf 7231754255613330292744) (lf 16577716423) (lf 16577716423)) (node (lf 1108019663920054450) (lf 7674737335355692335136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 8855491097756464660534) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 882806691161735176) (lf 15101321423) (lf 15101321423)) (node (lf 3244301) (lf 7305766433879904206896) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1080949679992504348) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561454579844) (lf 8634103167064992415834) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808365639) (lf 7305676342096147333132) (lf 61029808365639) (lf 61029808365639)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 136347495530536) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192721) (lf 1103478676466827296) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485287) (lf 6051252716781923729434) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 5100699659) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1035951066443415604) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 8781316786604770230280) (lf 16711885013) (lf 16711885013)) (node (lf 17114783927) (lf 891813892295540772) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805764233) (lf 1053965465221333003) (lf 10805764233) (lf 10805764233)) (node (lf 1432179319744348190) (lf 1053962166686400588) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401457315920) (lf 7453376393276635529224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 936856486981271620) (lf 3211543) (lf 3211543))) (node (node (lf 4228128799) (lf 1026906483658948636) (lf 4228128799) (lf 4228128799)) (node (lf 5973352519) (lf 9371999954911015813216) (lf 5973352519) (lf 5973352519)) (node (lf 127008828350631) (lf 5903633724897170210836) (lf 127008828350631) (lf 127008828350631)) (lf 3375437))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 1144037459110920232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794259) (lf 134702523875376) (lf 1794259) (lf 1794259)) (node (lf 202317723713584) (lf 936849887898239002) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 136348770959412) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1144042956669141044) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350219) (lf 7305604282303086018568) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826438225983) (lf 855785095410728998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302433935496) (lf 1080990361923141643) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819243169) (lf 1117024657037197388) (lf 12819243169) (lf 12819243169)) (node (lf 1013431976714698912) (lf 6272559594774731063308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 7674737351848366751806) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 8634058096983858167836) (lf 14966579351) (lf 14966579351)) (node (lf 120410416439491) (lf 9372063014101892137072) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 7969714097152671875092) (lf 61030076801099) (lf 61030076801099)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (node (lf 15100813457) (lf 9150638988642703196188) (lf 15100813457) (lf 15100813457)) (node (lf 7449747535) (lf 1103473177566429196) (lf 7449747535) (lf 7449747535)) (node (lf 1941739) (lf 7969885233938512265236) (lf 1941739) (lf 1941739))) (node (node (lf 9887797105876965343236) (lf 1116978478555529244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906201741) (lf 1080963973643681844) (lf 15906201741) (lf 15906201741)) (node (lf 9002984002601856041108) (lf 1103503967784779846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 7674638256163890004000) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 128649974611979) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197329564) (lf 7969741112153366380552) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3449251) (lf 8781587019075087368230) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 1053928081825529884) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 8855491114249139077204) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542244) (lf 6125039685380314759180) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473717) (lf 8191327255104513048646) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 100060658843688) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 134702523662358) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 8191102048734865047574) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 126452897726504) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1053958868151468084) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060294) (lf 5534689829625983565832) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2023543) (lf 8191327234213792120864) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856606773254) (lf 1026940568519524363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819259547) (lf 9372026953419035902006) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862815) (lf 999900281473581064) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 8191237171017337569328) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230797) (lf 7822239228152575868956) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259588) (lf 8855473103149164445786) (lf 125358554259588) (lf 125358554259588)) (node (lf 13208400242012121219110) (lf 7305703363693911605260) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1053958868151468072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429430990) (lf 1103503965234642976) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203773485231) (lf 7305631313796454940698) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 125351036878855) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1144037459110920244) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 6124994647185017716744) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 7453376408669798318116) (lf 2039929) (lf 2039929))) (node (node (lf 14563860617) (lf 1117015860944044043) (lf 14563860617) (lf 14563860617)) (node (lf 1564847) (lf 1026943867054456908) (lf 1564847) (lf 1564847)) (node (lf 123710025212121) (lf 8781541966586139164680) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 909835988728627270) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 1116978477548535836) (lf 6375596059) (lf 6375596059)) (node (lf 5436383241) (lf 9150621013826612281444) (lf 5436383241) (lf 5436383241)) (node (lf 9076870067985174806694) (lf 6051225691885624573972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125))) (node (node (node (lf 2751537157) (lf 85764591550471) (lf 2751537157) (lf 2751537157)) (node (lf 1333091880732491784) (lf 1080990361923141672) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569875) (lf 1103503966308384816) (lf 14698569875) (lf 14698569875)) (node (lf 16175194349) (lf 8191264180520473935898) (lf 16175194349) (lf 16175194349))) (node (node (lf 14026940553) (lf 981884780365135879) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 954863182198439990) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 6125039683181291503624) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884026638398) (lf 936849888703545382) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 972878685320429704) (lf 1144040757645852683) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12752191648) (lf 8486484175180238897236) (lf 12752191648) (lf 12752191648)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 7453376426261984362564) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777233) (lf 8412724189696705167388) (lf 53328528777233) (lf 53328528777233)) (node (lf 1053962173398212746) (lf 1103469878763061256) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1630363545429098538) (lf 828753600833699860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 9372062967922403770396) (lf 3422855203) (lf 3422855203)) (node (lf 6375989319) (lf 1103490769752735756) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8191327227616722354196) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3489988615) (lf 10537246853) (lf 10537246853)) (node (lf 15906152589) (lf 119852807847988) (lf 15906152589) (lf 15906152589)) (node (lf 14564352199) (lf 1103503968992739416) (lf 14564352199) (lf 14564352199)) (node (lf 2007251) (lf 972878685319921696) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1008922871206674439) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 7674611221371986198536) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 7453376411968333201450) (lf 3383707) (lf 3383707))) (node (node (lf 1946378261) (lf 819740897712701468) (lf 1946378261) (lf 1946378261)) (node (lf 5704884293) (lf 9372026969911710318676) (lf 5704884293) (lf 5704884293)) (node (lf 15369789605) (lf 7674566187574735667212) (lf 15369789605) (lf 15369789605)) (node (lf 3408183) (lf 8781623070961850581072) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 1035927976698888232) (lf 55528894308389) (lf 55528894308389)) (node (lf 7583965263) (lf 1103500666028621846) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090855) (lf 891813891356016662) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 128652189450280) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1008926169741606964) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568620961942) (lf 6493920521460625080328) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8523800679) (lf 7674593222366639472676) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302679) (lf 1053962166686400523) (lf 1302679) (lf 1302679)) (node (lf 12752142490) (lf 1035944469373550668) (lf 12752142490) (lf 12752142490)) (node (lf 17114587343) (lf 7674701293364533772296) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 8191246178216592326704) (lf 3293455) (lf 3293455))) (node (node (lf 720662262378037388) (lf 8486322014807327686684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 9371999951612480929882) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007335) (lf 936849886958714892) (lf 15504007335) (lf 15504007335)) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1026940568519524392) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670224) (lf 1103478676869480486) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762366017710) (lf 828753601236353050) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731785) (lf 128651921014836) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795094032) (lf 1117018059967332404) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 25233924184) (lf 8781541981979301953572) (lf 25233924184) (lf 25233924184))) (node (node (lf 14563942549) (lf 1080989262411497483) (lf 14563942549) (lf 14563942549)) (node (lf 17114325167) (lf 1144037459110920268) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 8781587002582412951560) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277083) (lf 1071965575314260038) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 1477229061658427400) (lf 9150666049822886068324) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16712081637) (lf 7231817312605183361044) (lf 16712081637) (lf 16712081637)) (lf 3424597))) (node (node (node (lf 1138699) (lf 85767007469579) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1117021358502264872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972254741) (lf 134704134553680) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194289) (lf 7305649331493499338784) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674638256168252833928) (lf 1053942375476805639) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187605) (lf 1144014369366573110) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243140798) (lf 7305793449980110340134) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590831888008332066826) (lf 1117021359777448042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 9371927890719907987540) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (node (lf 3326247) (lf 8781541999571487998020) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954589) (lf 9150593952646429409308) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921869) (lf 1103486371437723656) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245347) (lf 7969741118750436147220) (lf 131407546245347) (lf 131407546245347)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p35286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda3b5c82f0ed51c2642c87088e2321643b7469990821a6200cc71100311c3638680188e171c2c00c47098e120062382c7050031435606f806521a9437e0ea82b7069d437603281cb01c209bc01e819721a940ae034902aa08b042c0339044a1a7072c869507b80e241ea7dec0f71f793f3607d8fcc87e7023c1f9426180e209821fac08f07e90fe604783f884d301c4134426580e20992131c07104c5099e0388266892b1ad424a43c780e60f1a050c089014116ae35985aa89371ad424d44978d6a125a249c6b50925126635a84988dc71ac43714fa981163ea20c9c08b0325436e0298fcaa1b303dc8274fa580e23e923c2c2d320e509f63c2827ca1af16141cc50d5a0da01ea869c083020a065c0be50d18b1e00da833c0e120cd433e15880e505b942260ea806906164222866c5a70761432e2b4845ea0d3150c23785068f9b185c15247a98ff21ea23acc7ab0f991cde42b8758808b020406d804501251c1e072808720d215343838736a193040c09b50c7811607ac85a50c5834a07ea861c23f1f65430611182d1216701c485950bf83c2034a85ec223049142ee16686668e7b10cc2eb40b58e7a02d2834c41120d142e6269857280fb009c010807ca16f03f421380d2a16b03f482dc42901a5025e82d80968e9320bc3a450b38b8a098a858c621150942be042906aa15b034c07780f9038d42ae4218816a107420c0fe50978706425a815c2b5205542a607e90a4a14f1ed43e4c8590f91429604682c101a50fde04783f6a09302d4824813887f7023c1fd50a380e20b0c06950a183aa020c850477d86161df2850c10b213f0c2c835509d8076025a3c4c7250f111d063a080b4a137019409c50998bb2092284bc5f107d9425639b80b4a05b40b412b484390b6210c34c509380ca09b401f807a8f1f1c943c7509181be09bc157877ca0770724847477d80ca41443fc877d04aa004c003903aa0a30194394875520a1423e37783528f4f20bc3d3508d8ea21d723c5c7f90f15422e11282a48f7b1eac3de505ba0b602d239cc739016941b683681f88ebf088c3af5089821604da810c0712041421e232848084f7021413d508580ca037c0e681f9026e420e3a88768a1031f6c3d58734a0ff1e2c3fc8732a0fb08542b947158e2a1f6a83dc2c304c11e0641e8780a0430b0c810507988c2154283bc8610fd3216c3f44fe588c21b72426c84f10991cfe39f80b48fbb216c3ee47858f0a3f9416e5075841e0de242ec85f10ba403a839c42b01a541c621b85428c6f01a439e877b016a18dc12c506f90ae1e123bcc8470ef141b63b48725908e1c92833c06904de419a835c0670e1d41a607480b4a0cf00f403d472d90b21cb2813d02705bd41967d58808a0ab0214034822120aa09f4831c7770f0f21643c35061841e0dea82fc06920a941760e58199016a025482dc73710ae1caa82cc0db05bd415e3de8715816a1c543a0473b8e7602d23dbc8470f6d41561108256a0a70e0c1df505180f6001409b504f80a63f22823d04701694136047842501a5412e82480b48e1f1c3c05a4751908e1d42824c751108e1cea387c70f0e79411e39f879185c21c4e38987908e9b215c3a6503780ce00fc06f902580f602d481287208ebf0b3c038831504c11d4e417875e8e1f1c3c3a981368eeb40dc3ba504583a604da821c8570ee91d6e42c875a8e0f1c1c820c76503f540fe07281f9016a40943b2503d8ea620bc3bd503b826e01ec81cc74d206f215c39050358ece1d1642c8744a0671c4c3be503190c2208642d8820a05f052c1bd502d8efa02d4389873ea057088412a502985ba409e05a878d204b215c39b502380e20b3c810c22304c1407e03882cf0446098a41dc8650cde1c6638c883aa03b1ae480586f2a03701547dd4fad8d723eb280cc6b90db51c7e42e871f10921b6a80bc6470df9405636a832d02820bdc19347a3899611247f8471d8e3a1e8a809c22d045e1aba38dc7e30dba1c6c429500ba0162172808c6bb0db1403e35c86f4a01b212c3cac85b0f29402e38f88490db91b2636486b1065e1b8a804c6b90db9401e7eb8036a00b1f7c24150038d821bd23cec85f0f3940062a787dd10b61ffa7ffc6b508ce134428a812f09293ff623284829ff709441864845908a1a623efc84f0fbd3fe636286fc8fcf217c3f34ff78fce217c4244ff5841e15ca38bc7170f420c3a177c2ef05d2034a33bc6770dd53fce378866d10ba217c41a4ff18db23fbe2a78461909a213c400445788ae02fc2304fed803e00cc1d74feb844e08941a14fe986b60cfa25fc38f097d3f9e047842d071e0fea7f2c8570f193f6e7ed84bc9fc701cc36883c69fc31ee47efc82f0ea53f761e385bd0b8e1aba7edc1e50d9a150a7ecc0c5019600da7ebc22704521aba7eac43701a53f4e35186a909753f463668bd49f9f104422847f190ae1fc27e6c5610852117a7e5c06d01ea01f27e4c06d00f93f1e1638664897f023c21683f2897312fc35284b89f8b159c3754fc38ab21baa7dbc08f07123eda7e0c4271f7f01cc1c383c69f7b109c22f4fbb80da03dc03e4fb980da109c1e34fb7884a0fca7dac3e70bf13ece36d85971f63212c405c85b10153ebe1f384ea9f5b1b6c37988491f57217c42e4fa98232064a7d3c4cb0dbd11b6235846d006d3e9611582c904d13e8e221844916b9) (ReplayFast.packedGroup 6 0x21d403f8087010a212c42487dd10423eac24186f508c61a4c1a48507067e044417d803707e217ec4b641ab898e15440ff89770a3624ec26386b903561d8e42586dc835711bc28c811d010602043b181ab111e46de28791a18316140a8c8c7ff10021f7442684830d1e1b728c3c5870b0a00da8bec4690a0107fe0ff87ed103e45f48c391a10dd625b43599190a30f07fc3f6881f0c3a461c4ad517da2fa25348d9c5132331465604380850bf1083634d86ea83ff020c04381ff08c60834300c4eb12750836300917d129a14c40ff86a50df6190432591ab10ea01fc0438081010a11d410683f50a09083635286fb0c96193437f84ff03d2034c22a83390ade45a46d841ff8106021c106892b22de24ec8ca888f0c0245f44a68531235621d403f8503030a07fc37d869b236507fe326864b01a607fc22a856ea36b1934069420d8d6a46ca0ffc20d03fe034a8d9c60122fa25348d591ad8c361baa301c12f092918064b7917d129a46ac0438081010a46b449d852b122a180428285010d4a1bfc37d861f0c0625b42fc91af904e1f5c8d7460383d20b4c8be894d10ea01fc0438081010a195406991a10c0636c407891690add18068be894d0a5646cc36686fb0c0246828d9d0c90862198416986cd0dfd46c60438081235f110c20451ada2fa25348d58083010e45bc27484eb1256146423186cd099a12dc2b58fc1092546ae04180870a1614448d351a98106021c28a850f234f24ec8b7892aa34b0bb41bc51a38512182a8bed17d104e1f5c8c5c0870102466c48a517da2fa25b43668087010a462a8cbc165038145f68cb917d23430d6c375919f8d424676144833ca337110420451978d9a0d6c37e864112de465c8ccd195111d465e04180870a2a143c495893b122a45bc8c787d50fd946561a388daa3270bb4345517da2fa463630d896ea2fb1b348be918ca32346144ad518f810e02048bd518d810e02148c3895b0c2a25b48c5c5f92313187c8bb5187a30a185c4b65185810e02148b8517d810e020441387d722f9460e1ad86ff0dfa0cf416684370cc1460636c917f909a208a8bec91522f7111420451798242236a8bbc35b0df945d6214845501a545ce04380850c32184c4ad896d22e315e42fd516f88ca13aa8b6c0690f761edc819873b001e095a8b5c087083a201a8b4c08901da034a855d0ab0b6d443e0fc910f0125459e078916580b602828b1c05d049145860f280fb20b5211e03388471fc204da8afc1a301254576158834ea2b7162430451598562455e39f91558f520d3a04bc0db0802011c04b51538a26071a8a8cf351e7a0f647984f35879a0f4c79a514f809e02828a6c53908de140227dc4fb1f51439e05f80bd21ce1624331514b8d9a1bf28a4c093221e07ea8a3c0f5228b01547e4514383b20c2c09b514188de142c2938500a21b185488650d18ac61baa7cdc59121a117462e88415083e3e2a2e8cf9b08263e322e6c5cd0ba21aba89fc6b50dd544f628a86eaa27714c42b5439187260e4435751398376028289bc76f0a4544d61c583aea267109c1e3513188ce124a897c8250fd61392896c64b0df544ae10d90930eea0952894c415100d449e36685310dfd41063a69040a17f01bc85f51258d12116a343c6870dd5448e0688458a2430bd41a1511f8eb61d9c0fc511d86b2034a88dc2c503e242d288cc1f11fa9445e3328663222b162430751138c2e0a9a3c2c1ed00de1e12888c1fb012a443e3968766a20f10dc8834fd585a63f52886c5830c1d442e3a3872ea213184c30751078df2439a882c7510271425607281a300864252881c4030129440601d807aa1ff04e481e8258a1fb04e47ef870ca1f343dc87c50fb884e116287cc0ed08b543de34186eaa1eb03c40de80a0a1e70e1c1d750f1806a0ec2877c6b10dd543b609c874d0e8543ae02780eb1f9143a64039040a1cf0b4c33250e588fe049a871c139211a05fa870c29f0dd5432636686faa16f185c15150a18b4e0eca84ec75b21a5426e1c383b0a12f0e1c1d95095812641fc13f427d810a087413e438d83761baa1c5c38d07161aba848c07b2072411282ec6cd0a621bea82ac8050a9d414e07d8458a06f1194194c39f09010c8e19186a7065109f6156827c812f020404b502d80d240b231bc2bd0c6d3f7606c905c90bf01cc7ee485b839a40da42cc2b105c5215e0439096909f0aec85048478836414a422c1cd2191210603990b6907b073484d4833839a4242418c081213920be15a905480f7019403d417d810605f212ac06904a90266040809882ff020c0bf418181060602049c08101250fae04383ea877f01ac1df425980d2096212bc06904ad04e603381388277019c09d413780ce04da1f4c08707d10256040809490531114202427f810a09fa1f6c08707d9209642788449033213c40c47c1909e1f023d0c84f0f412036427880c8fa3216c3e8476390b61d8a385c8470e151dc642387708e8f211c3a3480790ae4252382c8570e091f1e42b88288f5b215c3e3479b8f5a1e6a3c1c7ad0f05201640388048fdf201c3f747e3900e1f8a3ebc8070fad1f1640387c4903f20f4412481b907a206a3eac83d0fa91f0e41e87c2901f20f4407469990be1a6240ac85f103d1fee42f88148f571eac41947f98f561fea3edc7ab0fb51fde3fc88308ee71fe43b9476f905e)) (q (ReplayFast.packedGroup 6 0x4aae0388263005a034a954c84b10161652953c647254b1b2c37d52a388ce4a8636a86aea53f11ac1d847e58746121c3f087e5101e1e6c2cc929d8d2a0c1294dc3a3253315e42ca52978a2615ba94ac6cf06ba1bfa949c3a10b294036949880f0b2e1a3434a86db201a0c12949c79710a20c1434886daa523078c8f3528f8a364a3c349868f0bea40c4378528f8a3646a4942528d898a4a2e1d191ce88fb1a4c23e8598a51315dc2ca8405250f1f5c40851798af245e42fa52858a361392941c6210afe17d288ac08f011a4452940c37524ff0b5c3374f559eaa34e41e68f5ea4fb343477883cd1de549ee7718ef50be23bf293cc80d107149de3ca83048dc7136c37152758112022c10381bea4e708541bb50178d96405a938c4430cd949be047808b0a1e1412936c67d08bd49ae0168260a4d3119c29886cd0975499e10a837aa4cb3eac37952638fc612026f4c61f0de537766f48ddd033235ca930cddb04d6375a92fc61f0df94976044801d011a00b412482a6a4b7022404682a5054218749205245811202341769244a4b31ba415252578d7a1b6a92ac511099a4012929c63d24a31fdc39f524f9bca06646b5524d8af2165a925c3e70be949261f385fa8b7716ec35752478e3219b2922c61b054948be199922ea4870dd40a88378a48300740168248a47748ec36d523d8d7a48f238bc71710c548fe91d830ea47b0c3c36e923b8e3a215291cd0db06f548de298856ca46b146c2735233840e0dda918c0890116144c10481c2a45f1b1c371522d904a218a338c2d70ce148ae36384d50dc548a6164822b04c540e681c8136948b0b0c912423394aa0e845224231846208cc3575227810a0ab439f52258446098a853c41907060efc85383eca44701a410d8704a44310741c185b3077d487e0859048a43b021c20d8806a437151c29152198d7e1bca90bc0f9242b078c069521381f248460f280d2a41f3d441eb8f62a41b1a24905c42708b5217642e8848a41315e47d9520788ca139a902c59b24073ec436d51f580de47d28d0c46f234148062bc8598a3ff479c069808b068524461cf83a3122145fe8bf85f6a3fb19bc8fdc71910a147e63ef8822a3ef0fcc30851f580e612e28f9c0fb01da35f2700c2af056638028f8c03b07fe02528f7c4e107d141fe110809320fe09ea0bec1d3021605f28f6c0e3082241228f5c22123d317c413f50e58096439231dc5f10c75479e04682cb01a547961678260a3c7040c0858d66a3c3186c22e504980ce41228efc1d302fa423409c47898f1209ea8eec22104f5476e03085a7049147660308036a3af1b4c35751d5817e02f437c8662a3a70ab410e827ea3a3034405f807d04c507fe21681fea0970734825813aa32346442a751b38bee46ae1a48279067946a63f788670fda207c31185f50d1a1bc28d3c35505ea0cf2622cc4506f5462e7d586f0988b446c2b949778aee165a4b9c5b70ff620224b7c5110dd5256e2888492929b11bc281493b8c461bca495c4690925245626b85e0911f184c375440786661b8a0ffc38f078d06ae0ff89770106021c0408407129a06ac447892b0a1a2454622893a835706ac4b986b10dd6187430d85e4880f46cc0d589730d62101c4ad896d8c3a1baa203d1b3035625cc358808701021bac30d8617122a25bc4b683a1080d45e62ca9173901a208a203c443080d0ede30b86ea875b0eb401183b6880f101c8df9184911f45cc4a691ab0a16144c3f589151276223c3ef839f08ca45e42425173810e020426291732352223c48a8441073e101c3e987df22f2121a8b9c08701021fb43ea891508820e7c2034c4588823f943f687d50811236e28d85508bc314342348494835706ac4258c44835720840d591730fd2020c04385e1129a46ac375869f0d6a236c8d345e18fa2462a0d5c1ab0dae17828e7c7dd101616543498480a39311a424c41ab988a212c41081ab03fe25dc04380850c3218548e4896e8357311442587e9035625348d586018d661baa0d5cc4510961fa43e881ab0c0224ac8e7839f1229473e48a8c4510961f440438081081518060ff89770106021c04086011fca24ec2868499073624542208406a3971f443ff51c38daa0c9a8ccd1bf238d46362338496a00b119c24a4c4583fe40644bb456b8daa050419341aba33215ac622893b0356253408e85130dd61ad449584c9200915ae622893b0356253430d896f0dd207fc4bb86b90106021c042861712da188c8e38823104e208442687ef106e15ac2744c45988a472c8c64c4588de06ac4a6850b0dd6236e285887500fe020c04088db068e223c8e1818b188a140c608835906ae14a404e80d2a39b0a241a151cb8356253428581ff12ee1ae404380850c2e25b431191c71046207c410884d10ca20dc378856b8a3219b436c8439098615aa8e4c96d238f188c2fc51c58b0618228e1c3490a16062c19f91c18d421baa8ddc20f06ed06ae0d58087010246ec42587d1081224528ddc1ff12ee46ec49584c7201146fe40a87cea37b1ffc2a751bb825e46628dcc6d50282134425d41ab835624ac7ff91989fcb146c27446018106021c23184690c0106ae0ff89770d72131c7f2811d098e401449d81ab23724662802c083010e45bc23290050fd546e6287854b03e6131c0ff89770d72062c0e180570dba04740ff89770d72) (ReplayFast.packedGroup 6 0x1b42a2883102ee19dc22c8cc8a5ef01bc0368cb7039a032c05c845f00e232f40398cc700c61a249368cbf199e380407284210b66240c1df8011002a4122481c7b90f6e3f7c39d800d027119de481854502ee01cc03686771a6205946a949038a8a4bd40bb80cb018e01cc038806f00da130c26584c5264a24bc4b884b926264bdc2a186d50bc2240c33b8d1104a2230a997c07100da345c0b28d0ca6571aa435184bc8cef05dc97986768f8b1f14429467790624bd406580c900e201b46038d152656356c26584c5264a0f2c49789711a8e124498985b31abe19dc332532b80da20c4994c1651a654c8634286ea9fbb17ac2f485810b551a1634288eb8c3a17aa0bbc177264205944754f8981063f72475c83111d60f4c7a48f88a6470aec3be4f8991d60f4c1e6932110624bd406580b900e2009c7c4845f1e2a3e0c9968ee104da230a7c4c8eb07a60f34990883125ea01c4013932b12e24c8c7c49329265b169c8b14f899f0649b47c4532b80e2009c2ec91632653230c993d32704da09c478a86891dd94c9e7608ee104de1a24765532387a6032c05c80710b66116478a48eba6424bd499184cb098a24bc09788eb068e225a991c83125ea032c05c807300e23e44786845f0d124c8c79e53258996131449786d125ed4c8641880cb017201cc99084591c294c8e13792e4a64320c41e683d325e638449909323251a37ca991c0711bfa09b497a92e4a64301c46fe92f50b4e37cc13692e591863d267f786de995300a400d86b50d660ecc61548ad9ad207346b241779062032c05c817708b2382a0bbc17702be20c406580b9115a11647b148ad80e620c406580b907a632a20bbc06f00da05dc261883100e201bc014801b09a239b41e688ad18fe3d9477b8e411d3a3d3c251849d01be07341d990a10b3a3b4435790930e421d3441e813b02160c2c73783371e9122b61e680cb017201c422f88ad0d123b3c8508ef1232309bc79350a18052006c8504ecf9d864b92456c83125ea230c8c888ac9cdb032c05c8073195311647ac483180e601c4037806d0052006c2258ca9106231f46988ef31c7e3d741ed93031eb64c84704848f02be0ecc251849d1d3616742d381cd0d5e3b3c84987210e9a20f409d810b061639b419b8f46a64320c40398ca900da34c4981806f1c7e01c4779844b0892047408193210e421ca43a6871322863d1c991836f02dd4c8e03980711de63ca496e82af05bd4c8603680731a6201c477990931d9e4c7e2d3928ca63b02e400d80a0a6370654050510b8346442a6c8cd911cae06746ce4d918346065c6c852ffa6021baa73ac74d026d21c62d186ea906321c41ed8ca90882112c73a88311fb7032c039806f00da134423392ff02e217847ed483190623b56014801b075d20c61eb83db00e601c40378f7b260a390c77f816b02063a9441e874f1fbe1cb4393909320ce3b5479882991062370a436c86d100d3dc635c86f09ceb21c41eb83db195210f42258e749e470c2c15d904a9ceb01cc014801b02ca05747bd8eb1076201bc0398e49039a01c478685a71db609b484987210e9a20f409d800d02160c2c42d8e751ee20ad419c8f2290e3110497a88710996246a438c441195201b40398d5510e210f42258d5302ca05ac6638cff00da01cc0378cdf039a040c0388d110196031c82482bd056a0aec6ab8d1d1a7a1be42a184df0672438c6775057a0ae0efa98ac5ad0bd141e683c86de99530f241e8843d0882112c0368ca91a5e352c03683c900de0f4466e83cf1a9205ac0b28cfd260a073408181390e9e1d443e48769262a137c8718ced09fa351498cc38307d14c56036806f19ba07340388d0f0196031c0128543262a33b40c9819503f14c5e2d9863ca62b020c427921f1a760af437c8d4c995300a400d8ca9075d4c460e9921e99534c341e78ca925fe4c44989c6cd25ed4c4635a80cb018e150c987c50d0dd532a6986848b227d329e6538cbb194a066465c4ca7994e32a40ce8ce6994f068c0cb8ca6a61b00a400d85a30761442e04a910b024d4c2e9818d30a6130bb41bd530580e64c14983c3d107ae383a982c07300da331666383c919894c0e1e883d71e954c06014801b0b460eca97fc07300da35841e88f96a5fb01cc038806d1a223aee75d82711dcd4bee039807100da0f3c1ed8d109dd701c40368d151d7e09c477552f984d609b46954d6380e601b46b185b31aa54bde039806f08ce12f297ac33324554bce065918b817211623fed18b0ff9415637a905510cd4bc628792ef83160702976c7dd090d4bae28a83aea5d30d6c1bc52e78a1e1baa972c07100da343477282711d713b0e137826d1d854b8e7ac92e1879a3d3a96fc07300da34c41368ecea5bb01cc0368d3104de3ca2946c01b004e09228ded28d237949b606580b924d94b6e27b83f2a2bb073c8ae52d98daa0e4296bc2af20594b5617a833ea5a7086c968c2bd04ad4b3e7ec83c6a59b10d41e352cb8b964892964c0bf017a1be433352c787120fca962c6cf0df94b0e15980db0e754b068098260a57f13840c052bd80ce076c39f52bb872e1aba95cc0b9016e0e2402f8036a56f13f425f52b5856a0962871c1d30216065c87147ab8f5618e2928d2510c714ace1ad9126a4d3133492a9237028e49a2958c81f0fd94abe1968376a55b01bc036821502e1))) (q (q (ReplayFast.packedGroup 6 0x32c05c807312b24b8a7edc56925e5383e6548f5302be01cc7a581651c1d3e5e42886de9edb14843fc875699530f441e68f5302be032c05c807319520594269845925c532a606580b919523844979845b0ac646b27a9c15f1d63006c01483b10b460ebc2458eb09e6f021c69b47158e2a114279ac16502bd3b8631485b49db701cc03786a90d4613026f8d2f30ac637c23e2c7c507b93ac669c86ea9d4f1a9c2604d639ac634c41ec8f4a9ac70f4c1e58d2e9a6f038413782af1a5b201c8248721000a01ea4a3c72100f5057e0af80268abf01cc6b1855f07a60f447b1455f9eb60f6c7ac444d992a0f64643415f8a3247d2013c55f02be1134696802707a20f341e98d37128d387698686ea9c27032c05c91249a6f34dc7c385591f05251e69680270abe057c22689469bfb08848164947879a0f4c6fe8ccd128d37f669c8c8c928f0f4c1e88dfd1ec5009e2af815f089a34b40398027128e0f641ed8f791c263d624a3c0731eb63e441eb8e131ef505de15a905e804f34b422680731c3a057c2af89470ac23ac406f8c9500e23c342ac8177004e3a9c8498edb12da458a753c06f00e639242b08eb1039a037c393876b03f939b6136912a9c3b34b41ec815f0abe11344a385591c3a01cc7368c8721ed39b669c90f69c3b032c05c845a9c330b5c13792fc928f032c05c80731f2e325c1ec83db1efa3e4c69b89469a5b11340af855f00e601b46968d631c32354c6a883d51c26350a70ccd6300da38646ad83c91c26352270ccd6300da0f3c1e58e131a8d385e42e90189c2734dc6fec15d0ae5358e039806d1a6234d41e78d329a5b057c2af844d1a5a02e4065845b0ab237c46b191ac9be302e4065845b1a7246b26b1c07300da302460183cb1801356613592d69a7300a400d86b50d660eca696c07300da35846aa83cb1a9634b469bc029003612441d74d2d80da01cc6aa8d61079e35746058ccc928f43dc22d444d82be157c036844d128e15746964947889a157c03689471a5b059469b49478abe057c226894700da155c69683c902ca13645fe92ff1a5d34b6226806d2652157a493cd59080232d2488c18b25a9242e488890b0742249a4a3c44d1be2157a226c15f0abe251c2264ccd8dd632f606580b912b31a0c22d4947879a0f5c1cd807312b215744a3495980e632f2226c15f0abe01cc014801b089a15742ab816509b225641d993010c0125669818f4e92a33a741e88e9a92973a941e88ea6928f05947ae444d89b21132469cf6d06d63cda226ced502ca3d4a0afc17725ea255466688d30986057c4a586bb0db2212c3ee8947079a130c268844c928f234c2af816502ee4bd44aa815f1296234c26186bb0db2212c3ee8ccd0abe01c40368d0d0b6634e49368d33079234bc247844d890e24820afc8d3098633340bb92f512aa21cc2af80cb017201cc038806f00da018c014801b128e358c0b2848f265e34dc66d815f07661b4467d85d90b3a117c4a885d71a66113430f84131e4634b480e86f912b1358e0bb855f199a234c4a380cb017201c40368d631a1a34bc1e48d3308be1a242ec8d21116609ac9468d029ac7157c0b288d2928f0f4406580b900e200a400d894702ca123c1d990a10bb2117c4598ef704da3b424a3c3cd07a2032c05c8073128e117c65ec16525c5251e0398071116605949718ef10d124642469c8d3199a05dc97a8955019602e4038806d124213246fe8d17197a35241e483a31ab6358c4a34cbd82ee4bd44aa892109920e6c65e86de9ac7117c93685d91ac6252a6fec17725ea255449084c9199a0f4470980cb017201c48508dfd08be3c54661ccc31dc137f60388dfc9c270f341e880cb017201c47c18f0308be1a246f98f34999b05dc97a89550abe032c05c807300e201b466688d3124213247098d531e1a3dec1eb8f9108be1a246f98f3c9c2701cc03681651a624c0c7364df180e601b40b28d30999b05dc2af8ccd11a610e497a895500e601b401389210992384c6f88cca9c2701cc03881651de6428496f88b2999b05dc97a89550abe234c49084c9199a05947364ccd819602e4666845f00e601b46a98071004e4cb46fed3271165234e0bb855f025e221c1a388d2999b01cc038806d004e3d647858d5102ca33326fdc30b1edd37c66a98ccda65a330c34c4ccb80e601c478692fb1e151a6676d83db1db1157e0bb807300e201b4014801b0abe37ec66386991c2a4c1466583b10b4e330c6f84ccb8abe01cc0368cc70d3238541ed8e17260a30b46658e18997b4bb4425469980da01cc2af8e1900de1a640bb855f00da01cc66380711bf6032c05c845f0d1237cc701455f8abe05dc65e92f3199937ce13788b2999b0f341e88e11199a4c7c6f94ccd80e237f4661c26d116532f62af83cd19520f4c1e88cc3197a384470e8ccb8aae136497f4cc39c3e384c65fc029003613641d74cbd80da01bc34cc55d0ac205c22afc17700da33342af887300e232f40378cb717e23304031802900361a6465f8cc9260a104c1e78fdb199605ac1d9849d094632ec2ce86af039a039c791921f19860cdc65c455f80de01b42af8ccf89a605c265fc06d00e232f4039806f24da4bdc6678cbb0b6605ac4a586d10bae1aa425e469980da01c465e82bb055e330c1b58cbe8cef1b6434c88488abf157c2b08ccb079e33220bbc0cb0172) (ReplayFast.packedGroup 6 0x20c60be8073020e01bc71f86991fb63d640388ef30a3220c46e18dc906920c2c19188fa9b9301cc794836f1e8d370e439807302fa041c34c8fdb1eb2146441880711be63bca3c4c56908b11a66013806f02fa01b408e817482fb041c4398027023a032c05c80730052006c1b8817d0f121a6479e83db12aa3cea34cc78902fa009c34c88729b6f1c8c3a28c65817200a400d80a1075e06546324ccb9f6e33062f083ae8d3300f40398cc1199609bc83387230e224c7c34c821b0052006c12085930761330608e80cb017200a400d895588b249541d749219a72032c05c801b227243e23c4c16b020d11360ed813682fb041c4398073089a05ac0be444d819602e44ac807302d6113406580b91f8a11620bec17d07b60f647bc417d9ef60f5c7c84107804e01cc0838e9b02fa3a54039806f1c4e040c0388e8b06d63a8c0ec82bb0616450c8aa875482fb009c439810700e601c474590670e521c4c157826f01c20b72083c02710e600f4039807100de24843c4817d198202bc0e681cf1c7e38cc7238e3907ae0f6c60f906704de390c72487210e461b8482187451daa11e40938013020e095491e84d912a93306439802700e601c40378cc11e16391c79d8d8582064a32660c873004e037c01e807300e201bc1eb8c1f03f61da4392874700f633046db90671c66361477f4db780e601bc7988e391b0b42840818c6588f2049a61dc07300e24b74779417d9c320dac0be4c1f8a8a3d4a0bec92102fa21cc60f83d718ca009c1ed8c3b02061e246c24c6580e601c4014801b199631946db8efe987701cc0378029003630ec7218e491b6f1b8497593209b0b037c01e8073039a42140fc90d506161da41368f690e8e3b4c09384792141307e3c4892110e6009c039807100de3d647858e4702060dac6fd908482fb1e244908873004e0474039806f00da05c460f8d851c8e39cc0be81cd01be447a6d3c76503f1307e4398027183e36162698ec4983f01cc0388f0b183e0aec15a8f6f06723c8260fc06f00e6391c0388f0b01be00f460f90931db20a641468dc920fe3c8260fc10322211e264908873004e037c039807100de068c0cb8c1f1e16391c6e48e73039a361414c828f1db23c84849821b056a1e226c2c06f00e6391c0388f0b1e763cbc833826f0efa1c847b7906f067247747904c1f804e068c0ca8073017201bc00d8c1f0142361260fc195004e068c03980b900e2006c60f80a11b4d307e0138103032a21cc1eb83db034601cc98e8dbb1b86307c6e586e122164c846db928da0ce4446390874d1079442e014801b21db122c1d74f2f80e60abc15d82b51e5e0ce478e4ec59ea6221a70cc027023a01bc036816e9243032c05c892108b121163a88103108a09343854ccf857a0ad47924cc19c3201cc97e8cad84da3b12490c027023a01bc0368cce90e701cc03680271a6224846a98cc119fe21cc6568d510ac601b40398c03199932b62a2806d00e601bc66f81cd020604e43a887690172006c0738cad03f521ce036807300de337c0138d31198233fc0e6810302721d443b492f31aa2039c7a981fb034621cc6584f538a9620c2439c0e700da01cc0378cdf039a040c09c87550e263f7c0388d1100c643b468e8f53051e112421f8d2510e60abc05a50ed80da01cc0378cdf039a040c09c874f0f0e01c468882b523b93d4e038807300da3444149828f1a0a349413582af01ca0b7a66dc1a319b53cd604282210e11336e06c8094998301cc036892102d6354a497c6d50655248603680730052006c490847908fe0ebc6a1492180da01cc03784c3023a031c0128921125e32c46608cef032606bc0b84cc180da01cc08e8921125e32c405c801b014201b4039806f19be040c0e981390e9e1d144978cb1098604740ca8127009234140b8829f00da01cc601838c925f01b4039806f19be040c4978cef03a643b4660492f808601b4039806f19be040c06380250326065409387430e8e1d343978139014a024a490c4c300e601bc2f084b90a4e4bd449084cb125d3306021819d024d32f63a3875c997700a400d8511075d32b60ca81a3014232c2654c1a32221057e02180d92215009e0af8ca9197a3cd4013806d02d6059497b8cba804f032c65e80b91e6a117c6548f53004e01cc038806f00da018c00d8bfd198234c46868cdb1a5e107c0ed837f24da1a247aa8d210b660efc3de9305195a43d487b4f3599523d4c039806d1e6a34c469783c91a653cd67a98ca91e6a4a32980c07300da33f667e8d01079233fa97fc3c91a294bee65a83c9195d487e69183c91a5132f66548f5302be009c97d92ff0ad24c0490f86eb0a3232f2982c081055e036c3a052fba5f632a47a9815f00e601b46988d2f19f60f242b48d32a5f732a47a9815f00e601b497d8bfd1a6234bc1e48e0f1a654bee013851903e6057c7a98ca9260232f497d53018ac64bfe0b2928ca5f7057c654921f0dd54bb6037806d19ba4b7e1e48ce0a51b01b49828cc8a43f01b40b28bf0997b1ba465e856ea31747ec336505f80de01b45f98cdd07923384707c563199932a6654815f00e6417c707918b0ac6487c63e86eaa43f158c0398165185a1baa8c5c0cb2316383e70783d71952057c0398f5902ca38528c8c30b106544ae36884c0a0bf383c1eb8ca920be3cd40398cbd1c29417e70783d71ea6)) (q (ReplayFast.packedGroup 6 0x2e422c856309b2333403686b312163002031c10701261f1c0368277243e157c0be816b260203940e680270206018c4378d4706fe012c43a868510e207e479a87090346347c10d92fb0526342243ac06d010a020c68f8cf106720de2438c74f027121be083809300da09dc90f855f02fa05ac98080270206307c07281cd0d0a07f2436c7550f5245723b9c27b0f16489a342d1050ed109de049855f02fa05ac083802700da1dcc98081cd0dc21a1413b8fdd05324bec021884583461c3e06c910e84ef041c0368093004e05f42af87730cfe21b421087c702d64c040e6810304ee351c073870f010a020468d828f195d1c3e15e806d00c61c3c185836b1a7509de083806d0126009c0be855f0ee619fc43684210f8e16cc33486e102d64c0416b810307920dfc6039321108a176443782770d323f841df4277820e0f24049855f098601b46ae855704ee4b94459486f80da02140408d1f051e32d213bc027020e024c031827712c20e8448d486d9abe0f246a64845820e024c013817d0abe1dcc3e386e102d64c040e6806d05ae040c03184210b660af443a88b712e209dc6a380e7209109de15e85b30842040c1bf804b108a20ac31e901910a21e0413b821b0e1a3f7c34c91431c2d1f1e038806d25fe343a3b9c0cb01721b84344868508be17ac2b1860081271dcc0498107079a157c0be816b00e21f1c6f88e888f8f1dcc0498107079a157c0be816b019602e43e38df118a21b84344868510e11f1e049855f1be21dcc0498107079a009c2af817d02d6040c06580b91d261b84833826f055e1c843a687c711861a648a18e171d523a84464855d0df2117c755866908424c5a3b9c0930abe032c05c87730ac611623b9c093020e0f34013855f02fa032c05c87731b0a21bc22f8689019602e4436845f18e643da437c0df0052006c2a2855d09b20ebc0e6810321061a648a188d290db34e44364773839a037c0498107079a009c2af810300e24bcc2ae84d90ee621bc34c8c6b10da3c12437c54501be02e400d87510ed24c6c0fd47738abe15742a281cd004e040c0388ed51b4a3c140d190410d31094e04080871b51024e08383d1079a009c01e855f02fa05ac038886f04a61dcc06f8093110e3c0437088fb00f64c8498f8eea91f70f441e6807111f63c02443c0df079a0f444378d85110e1b8449088fb26423cca490d093124123ee01e81031b6d221e1e683d110de040c370931f26424a347994093879a0f444438093263e3712049c1a301be00f447d874f0e5a024a47dc1031079221e081888701be0f440388dab1b42444484948878dc2037c1e683d110de00f4081888711f6444403d48fba6423baa443c6e1079a0f44437803d0206221c47d906712434c8476448fb8346073406f906c912f1dac0fc4773879a0f4401e810300e601c44a58e8d0ee6367c98f88871d011dce3b9931f1d011dce0388e8d007a09b410d8772910f086c136808101ae424c390874d2086488c09c83bb015e095a129c10702fa157c26983cd02d601cc014801b04a643b44a542538abe442c08383cd07a201c478081cd01be009c01e81030196018c01488870a1e0fcc7c0808708320e0c41e90490e9e1d5c38487bd04a60efa443c55f02fa041c1e683d10dc201c478081cd01be130c01380b900c6006c0508dc50102068c44388970dbe214c402854f083e3c8c69b8f6b06d63cca437cd391915157e013811d255a041c437855f07a6009c1e8817d023a01bc03692f502e24bcc0388f1506e23d0c13788c290df032c05c8459004e157c08383d1079a0f4c08e807300de3e0c25c851910de3d2447d486f80de01cc25c80cb018e21ba47dc0711e2a42846614789900a15522afc107004e0474036855f079e0f2c3c48d47106221ce06580c700e601bc014801b09720ebc437c5e12626150a418c027023a4ab23c4c027023a4ab4979455f804e0474037806d02e205f4083855f004e040c0368d5b082601c40368d1700c60dc41b68d2b1a820abc074830b03b21c3c196886e8abf032c05c84590ac247d20bec06d02fa1e242af8d33020e0f246978bfd106121b698680cb0172116465d86ea82fb05f406f80e101ae041c1e883cd10da3cac7938db512423a42436c0cb01724494039810707a205f406b8dbf01be21b44a847738052006c1d88c650b261d2c3b9824090db02e400d8207014105f608383d100e601c40be886d25c63bdc849931f1da121b6013817d020e0f341e980cb017201c44368f5118f63bc484990671d9a3c9c344829b10e3434422f486d804e00f40be807b1c264c7c767417d82fa1e24758855e906300a400d848b875e0ec424588708f13386406580b90f1201b4013811d00de05d234cc1db027105f6390874d020e0f441e683d3004e01bc7a88f4f1c7a040c0be8569107a3a620bec107079a01c477883d11e9e1ca438980cb017201cc036845f24da19a43448f551e4e0acc13782de820f032c05c807310e6041c0be869910624c0c3c48f58906305f403981070d3220c42b28c7d1c3920c6439817d00e6009c083806f1c7e1a647ed8f5901c601c4779806310623d740ed841511f63ca461d82af20ce21b439048fb82fa21cc013806f00e638fc08181070d323f6c7ac80e310623d740ed841506de01bc0398e3f00e23bcc03183231e8e0aec185886f0e1d) (q (ReplayFast.packedGroup 6 0x48361c7842d07e947d6356833e945b28b451a8a2f0c5e486276ac50f03163b526e2cdc50dfd47861a191df867a07a40c94da59b4a23820a3c1470971477636686aea38b1b442eb51af9046203494c51a1889215528c0c4c3080d45de42588210bf9457e1038378a2ab0bcc182514f8da212da763c57f0d7e3b1a8a4d06d22873b34431513989a612da888c327022b079c08a8192a21f1a5c2414e8986b63a22885c34713c944161aa92d4a20710c433150f9868e285a87ac84b0db543b68e390cd8d723612850c84b0dbd42560bd8349104a0bc419f508d9042421641b866ca0ff1124336506d8d7e18a4378505f868e282a825c5791a35402e11f89769fef25dc337826b0b6d3f86199820106ed3f6e23292849e5f119494286b91e5d3f5601b82fd1eab11cc3574f538c5e3eb27a3d1cf10953d0e5e6851b17793cf69078d349e6b008c1244f2f9fee1b6a790c4310d153c1617582a89dd7017415447898d721e2436c4ee185de0aa2763cec70bf9217642e86dc8bfb15fc31785fc9db3188c4374ed58a061a7c3754ed38c464072768d1c70c46207c43286f29d9f091c2d54ecd909a4062764ca1b02422e72763c82510453b1631492189d77077c0694eb1841a1bfa755c34713b93aa6033904a9d431ae4317857f230217f2749c34713c53a4635c8fb29d1b1d8c3ee882109021a4c2fd4e898e021bfc3658c649d031b1437f4c9f8d160b342ec86668a8f327c2a3854d18ad39ce2eb85e29ccf1ae435e8a9a993f31542a58c9e9ccb01848664e4b81b24522459c43111653926072915e8f8f03643e34e358d7e3b82719c081258538be1d092889c3b105490d484783b6211a70cc2ad2129248604489208e23185c3884e138c464a3a707c1d7257d37ee35a92a29be703748814df181fa48326e5c2c5242d36de08591de9b6b010c8af4d9f856e09ea42cc0e510b1215e20c88568aa7143c2a94cbb845a32ea461c411118520c60f588309a4f07ac3424cdb8086336a371c3330dc5347e28791a09a1303b489c4d078c2a47120bec5bf02f913ee0f584fa99e3015c87a42978c2e0a5a455c57f0bf5154e0c58504852f342414b85529007062c28186ad0685154e2a988ab010e020430e861b19e2257a338c437059a034a2fcc5f91a0e09bc76345f984d609b469345538c3625e214bcd0911561ba40418087010a17e433885190c2e36d4274893f1a3e1f544018db70316149c6cf84450aa607cc0e18297013a3994733842f23c13726222854e9a3f17e404388ab0dd2020468f4db58bf222ac374808701021fb43ea8d1fa31e10246cf843909a615cc1078db68ce334242fc88ab1b6a367c8c787cf0fce372433886e90106021c30b892d22de468449f46718bf222ac8c787d51b921f5c41f88030f9e1f9c22286e90106021c3388d1f0c2e26047f2893e8ce31ba41ad86710dfe07cc35286a70aaa3fa426181ad092937262fc8db69b8b1a9c19e467186b61c041bc861f0ce1370e16b83789b6f0d1c30b88909b6b1ba46d5c4d31b5308542b64da5868e22426d0c61d0c2e25726cfc617129d17e62fc861d1b3e021c0429185238e25a26cfc8ab010e02048d745f98c3a17e26c2c8231ab3213436d45f99156021c04080850bf246bc2fd4d41841e4a5a68fc18b11a517e60418087010a1a4c2bf857903561b2c1ad86fd0dfe187c2fc88270fae1fbc8c784eb1a3e252269cc22304c122ae30e88ab1225347e29589369157185c48b91850af2208c40688ab1a3708fc2cb4d09810e020430e861711c2233c46c8cf1a30a209c3eb83a10815338e3eb883e99c315e49494cd98d9645da66bc61f199b0d749624cc38586099a65fc031003e092265dc31304c932d61118264995b1a5c2404ca98cea47ec36f47758eea01ea632c431059a181c3304c3b886e07c437c8542983f088495a497380ba04ca4b8c3a5240125863f587ef101a219c2cb868d0de925461468342924301b40758fd4923740f409d490b84360aec12a48fb81d6453a469c4690a0523262c6803690df1ae443748c387020ff41f448b78b864b32459c60707e90a5614a90d108ad21ce75d826f195920c621784fd0a85197e28991ac8cbb1974068865e8e230a24151448b8c521bcc43187a110320c3434a85b6830315dc4bb862912e505f6351869d0d52404c1618262820f42340c040b98e221dda031c6bb0aee4aa436d40278b664b4200dc0cb017201bc013810700c6006c0be83d307a2392c22c801b106105f6037806d023a338c1e783cb19c23374986887323ea01bc0368bf31f85006e037806d00c605f408388c31166006c0b58cd28037032c05c802900360f344698459091622da459c8c300c6041c01388b301be0f4401e806f019602e403880290036116445b8e350762164c2d38e2f04da086c84987230e220902459c06d00c601bc5f988c302fa041c97988b719c2442c60f86e126423364036806f00e2335c014801b0762169c66a826b1165230e0318107118623241e68e0f11a701bc69c8c389193230c037806d00c6041c5f990d1261a417a461c10700c632fc45bc06f25da0f341e88e44910f1a7c34d84c090eb0f246ae4871835e02823c4c78910a521be80586f08f8f010c654455f84363562031c55f1d62018a342c4fd032509de2a2845881270734072904880c7157c04980630196) (ReplayFast.packedGroup 6 0x3eba9bbc481080a4dd63ea87e0a6db13241cf86bd26d94dce28c9330a6e3147c387536b8d72146c9b5536f89920e7c9b6c71b210d4dae2208ff0a6d30f9c7ed5367865a4d9a497c141125d4d9e1aa9232a6cb11947d75363888a4c7a9b0c021006a0eba8ebc6b30b02475a9afc3e71e5d48d62329234a6bb0e7c5af517fa2fe1b6a9adc6bd0d762c129acc4cb1715122e360848aa6af131458f535585e61af41865353878a47129a8cba908ca2e229a7d34d15aa131455d534d89961324558534b89922c029a4d33b06792cb635c86bd0d762cb29a3caef0a362b129a2c4e5267f05ec99f53438afe18842fb518b8886462a76dc0c70a863b6a9a0c33f0682023499d533f8a323fa299ec08b011a0d028eec46723b94cee17d82fd006d47b604391ec9fd33fa4998533986b60dda99bc2cd0df94cd63669330a66710dc37e5035824e40d40fd533186b61bfa997c38907e94cb63118f70a6531acc17d85870d5d4c961f38e12a643462c80451b38afe18bc8d99218a63f188c336531d84160de298dc17b1f5d4c5e31183e708861014671866c9ab3356441c5313a3fa4062986c6290cd94c1630c8600a43f11248c590189d133a2490f4b338d721af45994f85856640a26aecf851f260f346ae52c3868e284223ec47d25854c06220854ea5ff0bd46fd52fd8d560cf223ed2eb08f94bee7d886d8a5ef0e8490152f380be0ec2976c6d10d5d4bae35a861b261d4b9641188190b6d4b8e286846900c2017424c52dd8c5e3a4c8189218a5a3186491152c387ee109421891938c36464a95fc6b91b0a3a4a7f7cfef20114aee17a8344a56b0bf419e5203a4064a62956ce9320624a32931d263102111f630d847ca55310941fb43b380c20eca946c62f0d7e1bc233bc2f30ced4a261d291cea4db17f41fb447d88fa488e1fb84250862464a23ec61b08f9487e1ad8dc4a43709e48d35217804241ea8bbc7fb109143362bb86bb1f65426627f86aea01718bc5674f218d8a1bea766c6bb0db53ac621c861f0d15200e28788029d430e5495d4e938afe18bc2fa4e2f901a16526fcc69f0a05102e3eb840a995b0ebc2d54c9f80b2028223eceb108f928be16b82a28f13131c4dd44f3884a15ba23eced508fa0bb42fe82a3054a0fd402c8035014202f407891932132199a23eceb108fa1acc5018ed50bbe1e2437584f3145e2e467498ab6945f177c5178abb068e279a517c5d90d6609e41f182ed0bfa0fd464f839708b203ec1bc83350d5e1adc36d884b104217ec2bf8ab5068e27823c4c47d0d663b545c88a2f0f122dac50b81210dd6176427b8be505da44142fe8b311f4a0fd40198023071229fc0998251073e37e23c4c47d172228bc3598a031daa1bac2ec84f7068e28644fd8a0d0d72131c17691050f1227040f982f32012265c1bc884904a20d243ce830c945f1acc5018aed15a22bbc55384c70d721bac2ec84f715c60bb48828789152a07cc8048a2f06f2212c4248251073e0d243ee879d195a0c323c4c5fd193e10e43c44b9188fa1acc5018ed507c62e4437584f31c5e0d1c2ec82ed0bfa0fd464f83970872116407d837906920cd435786b71d42212c43086db143e3b345084e2f84f20f8c2ec834713ae27644e68e2f13a12e4623e86b314060f8c5c882ed0dd617f427983f5193e0e5c21c85d908b203ec1bc8349066a1abc35b8ea11096218436d8af515ce3b3631786f29d431f441cf84049c5f131c7504b9188fa1acc501827907c62ab45558aa10d72131c2ec86d922ee2a92501c50b0dd517f62128f2088fb09e476a83e31d6217f4501847d1d9a43bc28585dd20162d045c28e2f1721402e8b88347104627844c7880d20153b3676a847d14063ac42fe8e931d6209e476a83e322e20d1c41189e91d9a279a23eca031d6217f41768279241a3b541f1847d21de142c27984f7220a17748669217068e27ec5068e2f888238ba866d171068e208c413881f101a1f5c432928913b226d44e886c10c5e1bcc1a4837906ea1b1c911447d94063ac42fe82ed04f2483476a83e3219a485c1d2921b142e286435c8063141a4a3436e884b0fba121c18186dd1096202c3ee847d0901486e75883470bf9485e1a389d2a19b45c41a38823104e20343eb9289109a275c80c89d89d1b0cb41ba4a039d6217f476a8a03068e2812501ceb10bfa3b54501834713bd280e97a8eb10bfa09e49068ed507c643341a38a0914161ae490b8a03251a3a3290bc6b9243543361a389ce9d630d6c75886ff09ee3fa63538fe88bfb0bb413c920d07c617f490b8ab7157a45c440f8865219a2aec87784f309ee441490f862f0bba2ad290fca8b0d8249b437950cd87c609e48668ab6a42f483476a921f135a2bbc553921725474bd457651818d8e4602947c42507e9485e1d286b900c62b8c90b928d898611bc8a7521787c61d8c3e887dd242d487e176827907c645c44118827101a1f5c90f9289874a25c4205823701220aa290fc3e304f245c440f886505da4834556921f155643bc27984f72512177455252898c5e4a2290fc3e3219b43348b845fd87c60bb49068aa315662b8490f8adf21de13cc27b85fd0bba2b622fecadb04f218bc2fe881f10ca4a2690c926d86920de41ba833f0d4e488e0a884c0a43f2b8456d827907c61ae42648e8d873e3a3290dcd850bf9485e24381a90815))))) (q (q (q (ReplayFast.packedGroup 6 0x76c65c810302721d3c3ab87510e8a1fe43b4852519aa421c024812690d3103c334819510d233a465b8ceb1c76388c71b8ce521ba38a2675cf431c0233aa65bccb71ba2374c6e68dcf00ca037c15780830396411a675cdff16ed33a620780671b6e33a472c8e631cee33cc73581cd1e6d33a62078f4303b632e408181390ea21da47028cd490d306547d68e172016402430f884b10a6464c3ee8805087221a40ed8db71972040c09c874f0eae1d443a287f90ed233540248127210e14842aa81f901be03946754cd59c9e33a406f81f89973019c6f18cb91bb23cdc6ed4869a012212c3ee8e171f5a21a41818b779c5638847168cd521ba3892434cdcd090e37542708b768603441425186b702e204d41809359269e4e9c9ab82f3061e1c7443486f51a573d0c6f7851b0de618bc5dc4301a20a103c35b86691bea34ac72e83011a42387e5d08fd11c372fb45b993771789348636c884b0fba0c0c6904301881e0c047a18e059bfe380630f862f281a4d4a6ffc30327f537be9a88b5d17962ea41f38ec69a5737fc6f78e051c36387c03482af1d6d0c063348fad1c2e402c30f919308723804180923f14764c9c68b826b1a5538066ff8def1c0a386c70080691d6f07440728087208d3a0e35986190dd606ec0db80c9234a0dac9f082a3066a0a1404f81bd0a1e43ac04485ab0d52161473c815902363b6a73cc17100de04f401b4e5d9e8a358473c8eb721ba3c626facdf51a163b2c7608e8321ba3972064c6190d661bac0db850f27c2022402c82931fd60d0c1a086ad0d5602749f592d10bb2169c064802907320f0488e40c985fa03247ec9430a843296ca108a7ea74f4d6459690192696212417993a6a86311648c9542f872a0fca9a5c4cb2695501622093db873e10329a3c6ad0d564f6a7fdc6f520065012516c6df165a212c42487951f561e741828a2d20162a6c7fd8ae8a0173eb470b851908fa154c9a3900aa85b506436a86af08e24ffaa15cd351e5a09bc77c5429859e098aa13c2d30ccd509621983c6a83703bca0d4f33898612e2694cd291e660f3479d4edb9fb23b6c01b5423827a046a9e3c50f08ee06249e3850f27fa140c1fa81891fb1402e8058ad0830b0614281542194c64ddc5275347a68e146c3178ac281930bf4064933aa47f1ae491f9008a83f1b4ca0b86ae81933f640648666a83b040c761c1cd2091348655e90871595340e6908d031d863ae25bbcb790c5e2ddaa0dd4070d15506636a8f54a82f0bdca0b5407817a02fc3334d21a80e3482a0bc2f9006d50562148458a8270b441314d3780d234daa08c68f0901503e2208554a8174d64a0544a3894612cc0b8540784e209ac6864a3b9476146c51e5359a80e13249ac53fb95aa2b2428d93faa81b146c5e5540ba8161b7c5e28ba116e64e245ea540b9096214c3ee88052816421c5a393011715502e5d5930116a950260a08322a6af4d5c5855407974213145ea54058d7e2caa690cee51d8634823d0c7a110c5500e08881130d5d500630b90eea7ff006c01b53fd8a1e14029fdd3fb27fa450c55d8aab27122b229fecacb155a4e2455e53fb95aa21bc56b53f18a362df45a9844127e14fe628d9388a7ef1acc9f053f5813a070a9f9c4770a05491e9238796a7e30e7c2628f82a4ef49dc3795143a2863dc29f7d06f0ec94fb67ad8f51079a34d29f5c61727d20a242c186170c1e182c21893d5011e0fcc014911d0682060c06986450ca60b9415281b721de17a29f4c6b325cd4f9e36b85e8a23b0d5c88e53e583060d029f1c61727c3144c37553d5813a0bac1524e458c463fca721d3d5127533767228cdd07a2390a9efc6b90d7a2cda9eec18b0a0d48069008faea7b70e6499d51ff88a611548ff53d98af217d29ebc20f255d4f568d593b4a3fb188c8fe9008a103420422853d384f246ba842c80b2109101e26e8406a7a30d9c0c1833ea79f05942b9533786ca4cdc19e53cd85de0dea464c6d10d5e162e2c588c8a797062c19f53c9a5ea2b5242ec6b910b93e5e7cb8596904b0bcc3608824a78f14e41fa8506a6a74d4c5dc50778a3648d483b9002a063188c9c290310bed4e863d6872a9f2f203c7cb51afa35e4ed27d8cfb10dbd1dce15687728cef1af433b4fb19f624932900d3a124014f1698e80d2a78709e42fd5265a4ca20d29e0c0b50ede148226dc51509b54efe0bd81c0a37b13148de53bd899e40129ddd0652499136e37186a509b548ce1999232a7734ed481886f6a76f1a3c27347fd8ffa154226dc12f09b612529dac5790bed4ece3108ae8a76313141d19086a75f49e433a51bd889246f29d6c57f0d8618849d5c2510b6d4ea67fc84371d014ac68b792b10be94e9e3ce830ea74b472c20253a387ce10129d0c7e710114e7e2218404a73b11246544d858d763614941539b8fd61fb4426881f0db61a342fb5399859a452a9cbc0cf08b947ee8fd8674a72b10bc1fb539387363f729c8c4710d5d4e3e3119312a71b0f8c8b7538b972617645ce5389873e11042629001a002421a9c3c805107d071602d81c4a32f05ac8cb5277a4ee21829c2c6230d821bc238fc6b90e3e4cb29c1c42f07e94e0628c8d1ea6ff214440d85b6a6fb1c3c20652af86aa4aba9bdc2f3061d4cfe272933f09d54dd69ba8480a6ef11941f384c5073e11049bb537983a21c3a9a2c3e7268a) (ReplayFast.packedGroup 6 0x7ac674547f88de50ba3dfc3dd0f7e421a714c1d30396075c7144d0181c203940748d0099a7074c0e58cd29d2f038c06f8e96a8fb019407082ad01690b76a2b827105b951ee23394798daa050425e530f8d6a4c3a7b8c51b1ee151de26c849aa06b040c0e69034a5f7142c2898192a373119c8dc529ba536132497d54718c4617da84cd0990685394e30b828906820cf435581171a4e183a331c4370cc534862c48d209b1b51c47298d8c8933145424c54758c521afc7f9515b8c7e456aa39c6e7038151c60d18d8c9b13068c0cb8d88a76f073c07387409cab197433084370dfd376e30f8ddb0dfa2e826cdc51b1f561f9c9db86f0988339dc37f4c13982631040d18c10982706740cb8c129b1f363c0ce81971b35363e6c781a31ca937866f08d789bcf379c6b6546f9bbe06646f54de19bda06646f04de79bb206646f3546d9aee36661e58d789b1b36640cb8d8c9ca70674729526ba4d6034aa2bc03f28ad198e1698662a8d709bc805546984ce098c18c9012a8cf00bc1d8410b821604e289fc511227d519621792c6a8c708ac85954618a420404a2fc4df03250b763c782dca8bb1b5c2f5545b8b7e1abaa2cc30b0275515e138807aa8ab03f422d54538176033c22d532f884a4cbaa28c01f28a1362e04280831b1509f66b88d6b04fa35baa28c0330761513e4dd899304a227e2a26c22b0592098200bc011002e40b2a25c3892705512621184170a9d4e4630a9390a88f019c0348310a88b186c151462b8c561474378544385a2099aa20c5030a0e10bc1c4911d268148b635485030a0e0e5c9c146f5a45a1bd2a1fc42f07e550f635686a7097550ee290817f0eb61fcaa1cc623210a4932940c62912ee50c44058349106e4a02a1bc66d24f21652a1acfad262649de1a492768c8717f43218608a867206c43247c58f8a1b62a18cec520ca25daa0cc3492831508e196820706e548fe31186b90afe40647d69143109621440ee882110361c642da806b247d5086074841520514c9e2bc880f103e4c9c2cb4cad8c4632b4a0cc37905ae4c4a846d08d0be9505e0308cb68aa714ec2a9540d90161f742cd940b8606121238bc6c10e2e400a026c381009a1c329fec5cb1f7d4fee0ed8300a0b703dc03681f120b54fce04682c901a54fc608281cb02fd4f7607b93a78aba50529c8c5830c15234e28688d28f7f1f743df53578b12468a977c50f040e4bba8fac18b23e94d4e1f186088c07145430153518f4e0d426accd590cdd4d2e2868500a64f4ed411b827905454a8616b8710a4ef0b5c1ba4ff78aee218443188651016206438c8ff6a4d3468c14492fca47f18a435d92830afe17dc9869313083616dc110923ea347185c8d1523f81d21dca909c5d32825060635f81809c93010c72440c98a320322690c6131a4147ee28793dc924307c44904db581b236d26e6c50b1b99062628781889257143449551b58a2249a281dc2bf20753c8e0348f22a2b3073c8ac490380ce240a86ec1cd0601402e3bd872700f6001c12b4fd181064c427cec2eb05ca034a7c3c80b0b353d56365865b0df93d168fd86da9e6f03ec8394f0585020d0276dc6fd059a4cdc1a0811703253b1e32591b49d6f0dd4741c2c7242539de1b0835f01a5085e10b83789cd713646d44e638992132c5c24e5d8a36400a71dc28d06d60d0271bd1a706aa0a341bc4e2d813a3c12715c0bd017e198a712c0cd019e198a711c08b011e141a710d4172831387e99d80370256061c23994229beb143c6fa4e1b8eb61c8a702c20f22a5380623284849bff18bc55a4df5a7fa141c8a681eb01a537ce21284589bdf4d2c9ab4de382d6054425c4ddb972618bc5cc48698b0e21a26eac037030e4d026e9c4710731374636a93909b9f2ac48438abe9b9b149c4a64d61899628a2695c61927ed348631f860a99e71b447aa4ceb811602341a148698c3221a265bc08f196d33a60f8833e831306249f94ce588de4a8266ad0690a0932e616082c70c1532b61a48fac96ef19fc68340298c321acc9f086190d6644f40144b2d808e37ca014c6190d661bac1038028945b0bcc93b40298a1e32b411b80290c321acc92293eb048e0bb41229309054a0de413c83490ebe0d5419a8339037e058408e812b029605945169359269e2cb49ab801b0d820bcc01b83050b0a11c43c986af1f561b446959002965b4d2c17983050f36215480c4a2d86aa0d2465693eb0a1e08dc65c8b770bb22cb436c884b0fba28b434b8483157a0bcc5864cb98052186417682a506aa0d641a482790a1e4fac6568237197217642d38ce919aa30ec33e93f11ac23e1c1eb8f9c99ab0bb48c98ce519aa150a674cad5179a2c7c1798dee99cb5084672851b1ac23c641378f4499cb2ef45dc8b170c5e094478d4cd5884e10a425c4cb98d72402442588490fba3eac37985d9201628b434b82f309062c143178b06996f0e2401b4cad8c3200a40de4b779742386c5ea4869804200d465644a394a609445c14301820604e20dec2ed055100a630c86b30dd606ec98493eb0051032620d85d08053186435986eb036e44140dd80c9234a0dac2ec835704ce0d240de85150a1e4f8487580890cd20654968809d013e0a8c13c83351d060e6c1d7859d00520e2c88e86b70946103c18084c302b221a470f86d910961f74a058cb9196e34845bb4cb99b6e)) (q (ReplayFast.packedGroup 6 0x18741d58ece915f0a24388881d854e03bc05047898d6625b23bac53b21911d1637390b88e3b0e9494c454795760e945554127a4520cf2037c06f0a8e006c35881270986522434d869f097612f4219871d0d66179c2e5877507b61d148298c668e8b151c037801b0d62049c35a84c329121a6c34f84bb097a10cc38e877507b61acc2f5832d040e0db41b88def0e8a1e241378a5b0996294a3c4cc71061630f43448c348eeb130c34f869b024e1ac425e86b30bce172c037816717e62fe40b386b10d6a0cb41b68def06162ffa38ec4c3023a1acc35886e502ea03cc87594991f9217ac00e8ee08a8f01bc0a8814f17fa00f45fe86b30d621ad41e983db07b2179c2f58c7d18fe31ec3ba8689078a425c9fe80611a050b8635986b10bd5049e10a806f8986047409381710dce521c2a386b100de1ad49a7424b86f20ce4152406f849611fc261811d024e05c437386b30d6a0484091806f038e0b8404f871d0962425c3598c5d191e3144600829904920744639822321aa09bc631471d8c12300438bc3d3190d182635986b507590b8626194730dce071c0bc82e106f21a84147833c85c308dc372836b06720a8a037c60905c2049c037824a88f708fc4cd406f898a0484261811d02e21c5c17994870d6201bc09a86e713fe15b479b847b0a32306450f4717898604740b882f3026a1af491d830f069211ec3a24609823a130c093832d02f116e620692870b350b8612581270d62047426181710d6a0b846f7847b8d620de409f948700de1b9c359856d0a5e0bbc2f542e1823a1ac409086b306920d6c23d8545098e0b8459c8a43164e51cc11f817b25e22c5c28d8961246911ee08e84c302e20d6ca4386e708f6151e2b9856d0962304a23dc47b08fe1acc3588b19163e43d459042e18f122712125c4c3023a049c0b8806f02f21a6c35886b50d3e151c12582e1065a521c585813f096e14642dc83491c2e0d6c58645b98d6a28e43598b03047e1ac4585869b0d420de42dc86fd161a4064425833d10160a249268b0685c31ad40a08a8a8497130c08e812702e20b842a3806f0d3a1a6c35086b10d6a1b9434f8307290e092c55d813f096e146438b871d157a450c30f833f067a20c4a268609238a37fc55b471d86f214fc7ce47178d6a1ac455d83491c2e0d6c55e424b89860474093817105c2151c125869f0d36130c25b85190d621ad409f82f3290e01bc09a871d06921c5c1ad8ba08e3b1a7c34d84c3096e1ac435a8a5b060e1a7435086e506f216e437e833f067a20c4a268609238a376c5c9825118d9092e17984c3023a049c0b88547026a1af436d885110921c643ce8311061e0d2434d869f068e12dc1bc824b02e2521c03781ef0e3a469435986b10bc51c7616b869d0d361ad42eb861f086e0b1c33f866f215a27922dcc4371f39151e17084c3023a049c0b8806f026a1acc35886b50772305409f8141290e151c5c48b8115622c0435e82f30b720f1491d830f06923e741bc45b99706128c2bb85b906221c7440e45478d661ac435a8547084e30cc5fb8c5700ca17ac2f3867d05de4a9c2e58c59189e4d646268423057a0384833851f04de1c8445788069867151c21386b30d621ad42a48def269e17ac2f382f305de4a9c1bc935918330d2438b4c158986047409384b102e1304e0f7806f0d661a7434d86b10bd6179c8ba86890cfa175c167837885c3130c08e812702e21b9c2b681ef0ae601bc359869d0d6212c4a4385eb0bce1a2433e8379238a0b3c8ba4127824e130c08e86e70d661ac437290eb293217ac0e3874505c215ca3a2c6b10d6a4d3c09084c5099227fa093c6b30d62305409390eb0bd61d148a3868918a20f546294745846e1b941544127a06a3054a4a854d046e1acc35886e521d617ac093815505c231fa093d0eb0d661ac42f385eb292a153411b84c30d361b9434f84bd0976172c1e285c3024e30f4170c6890551049e33490eb292a0124036810321ba1d3c3aa87450e26049c60981f70346022c0f58c1705de32741708c18982b312ca4c8c5b02aa30cc08190dd0e9e1d148758c150086068c09354998d665262625c6b3189652660298249044a1b947e590eb054940d626186e70a8a15cca4c903521b2312a81ac0f7209e43ac7e48c5b182a00e40aa80d9034640d4619549989861b9c2b986b30d62526434485eaa93308dc3729497a1d60aa2a4ac6b30d6a2e045299493847e2ac2a48c18b22094f167ce93c4a1eb1ae4a0690f4a91f03c491bc42508b544ee107856ca24f0a248d34f37a24e417489d923706be0d8479b548b87b20f6c6454c9d857a0abc63c4c1b8e5a336a3bac5ad2916170c2e5805b00c232146308c1b18b64b4c06b87748a8f130c2a38c9d18a511762a2845c993b15242a68c9ca91b076418042038dce080c299856ca25b14fc896548b8d661ad484b54898d361a7c0f281e10975521e3508ceaa15b1b9c85653bb875a30029d5c3c509714ea69dd893aa673185c8bfc5890c1544f636193aa9ff315fc310917e9d6f07940ef8fe89d030d6c9d48e811ff23adc99c4a2f84f228ba27cc6b522790e561ca84f907f5473e8e7876286371abc2eb901306350fe62f683e707f23e02a42c285068543c601090f086370b3c18d8260a907193c6664e219c4200da741c4371d054ebe9d7859aa9031b342a086fe99d3) (q (ReplayFast.packedGroup 6 0x359400a81c9019a329481d80df207235fc09d8fdf0e4e01ec1e9803f1af24b2c6b5422ba9a253341158d6503e640e40b8503b9ad2078c6ba81e51b02077c6b380cd04560984a6883071b0641143aa87a9207508ae6b481e303be08b41158344a073329400a80df2072360ca6882231ad600fc03d87210e521d3438994cf1aea433c88954cf839207a4a63d1e3027140e665294cf207200fca638d6aa073005442d80df0392534c03d800d2071534e03280150392037c42d9091204a359c15f81e91ae95336a4d807d819a098405d807c802b526c0668261004202ec7e48014a9370cb46b951d98842360a00ac0cd194a005491282671ad64764a4d8d64802b329403281c9019a17142e585c91b0635e421080151aca07b40f381e11aea359c6b482bf0106037c1e687391aee1e1ca668d9f84c2513410c8d9f1add533606380c1181e097c8ec831d02860e2c6b540158b8a360c2e58d790842329400a80cd04c2088c6b5949b994a35cc1388d7106e20daca668d68802b35e46c185ad03920c1c09d87570f7a0efc03c8011002a41ac15f82b9293635d2a68c0cd2165444e8898d70a99f10842118d79298312846c0485b860e51346b782b9010a033413082231ad6008413380bb1f92329442d84212981533665280cd181e5334183826104ce008401a822f045a172c2e486af1af20f346bb83d31afe12241d754cd994a037c6ba80cd181e531c6b582711ae2444c6c182bf299a35e42e58263245235bc79b80851b02108c7545113819e033433f85c50cc248a488954cd83920afc21094cb92063aa404294c9802235bc1df85ad2451531e65280cd04464b2c6bc83cd23b635daa62d4571ad5530ea2680851add251e1838260800f40b44038007128d53062e58d7892ab0ae46c182ad1ae217144aa549ba93635ba96bc2b1057e35c46c180fd0856428a928d44d1add1dbe208838107d518f66c1866b082e03a42d682ab01a21dbc6b2806703b243fc6b682c91ade489c3fb86390c7a17c43778d7b1b02494425f50ff83b2019c18590ff0e7641ac3bc801304b143fe006800f21fd1dbe1e1876e8abf0214110855f25ae35ac137904f194949461e1827923ee360c2d68085055602f4258852709fa35946b3806703a653046b89415270635f42f6866b01d24942a60c2ab05860b146b68d7504420c2c12c903d208947de6c180d1017a105c2108423083a35f46bc8d811af60f0c90685891a4247dc293845ea97f1cfc3d4830722b952f60e681cf1bbb359418f8d7492ab035407a8ca501f235a44aa8d6d017a52f46bc8ddd04c552f607a8ca501fa3ee61e88d7c9bbb00d405f83c692ab073413693231ae620b61b58d7484f70ab413d47bb857a03dc3dd8d79084e37744aa85ad105a3ee26eec06d0eee1dec3c38fdf027604e418591e31aea413c0f491e71ad637746b74955a5a6413c6b547bb81ee0af42d984210f7648847c183bf1af635dc1be842500aa25523ddc7b90f763f7c81981392977004c12b54b99aca0734a2cd01b1aee03dc7e4904f123635ac6bc826b1f0635cc6b887b906d63f7ca2c8d749237014c6b5826b1ae240d46b28d7301ea059c6b481cd0436008c45b8d83057a52dc6be836b226635d42d6830b12360962a5bd1451aee52d66b9816d29670f546bf51d18b9647441e354b1803a02dc7e454af80da03d406954ad87a20f4c6be855d1afd52ae1eb8d76a953073c1588806a94f021415b873aa1530abc15a8d71215235ba8ecc26d1ae60c5c6b6438b87164762a31c071181e515c03d8d6b0072088c0208037071635da935c2ab055a0abc1598d6f1ada518c6c1514da94247ca12ec22d0456088c150833d06de08ac11182a70c2e1ba411683430542097412f8035006201c40e38193294e35f407e928f229a49aaa53c22b04460a9c30e83c921e235daa52c36b1ae5528e1b88d729c3b1bbc70e54a187a20f3c65281691afd3196218860718ca0fdc27b91aca93f0c5c6b95217a42e3f22a4ecd391ad50e562178394a9375134a44c3151ae537f60428dfca90f35bc19c8d66a8e7059c6b9546584d609bc6b58ca524ba43646be525d87a23294927cd7302da44861e78d7ea1eb35fc86ac16d1ae53f9e27e8fe683ab07740ea8d8109fa359a3bec77d1ac9432660786eaa17b09c46b541559ae605540ac8ca507a635fa856d06703a236040aa8159096232946bf83d31af1419e0a88d68905b008c7dd476f857e105c1e384b1095216b46c08d7f0dde077431e8e1d0ede20b281ac1551ae53e0e2d9837f08420efa6eec21d04f516ee2e085ba9ab718747ee4d499ab635241e88f829ab70f241e68d5a9b1b36346ee5013894e127c3574f37895612bc80941858a1e0612770c6b321793b3e0ac8bfc9c9f073409d4e3b80460f1a6ffc0511f913796081906a9bc30eb463d4ddb8846201a6ebc05f0265365e1eb8c388c770ae431d4d95868607a419e4d9181e2505266ac543189a034a638c331064531b6277946498cf186c92e4c57811638ea629c4450aa9313606280c1011e022c66a4c4b8c2e4452619d1170c1930669278dd6982b3654727819d1bc9304e0ce8d9697ff36446f04bf9811a022c8904b1f833207ea58cc46f0a112c0e581828526912c0e01b8191268128e62c1803305120bf48d1910d068610c40c883f292db0234047910c92c3) (ReplayFast.packedGroup 6 0x444e2138d7ca19f0dac6b845c7a19e171c2de8033003e00940158031181e3f523acc7591ae943d609e8d65004a00ac00a90f4a19f00cc86783c6a1eb446c07e8d7521460c2c6b650cf827a35940558101081e10cc21684271b0235ec6be81db010e050c82450b39b021284849c3db1afd40f61eb93fd1aed386e81e8c1e9c1f41ac4a8c30704c9230e2e4945a8ec33ee46524759a94a35c22eac0250056005406a814301a610ac6be45cf8b9e175435740ab81560aac018826101561d646c182bf219d1d6605582ab006242ca055c0a705560404019801f004a00ac00a8d6d057a0aec15782b51b0635d46b88d6f0156034ca578ca526760ce46b3875912a20bbc6b591d50cc236043b0847707f635ec8498e1b1c1d1d8660785ba8eb335b415a8d6f057635d419c80330056009400f933b057a360c0188c0f0c0a1d646c084731faa12cc08d47599ada0ad46b782bd1b06181c6bd82bb1aea0ce46b382af1ae200ac05580251b9635a48548d7d016602bc080854b09c2383c3b087f90a4102ae6b682bd1b0610c46bd84351af20e0c21b8d81004a42a46be82b51ade0abc6b882bb1aea02b405581010066007c015933b0672359c2708e0f0eba1d843ac88c31aee25446b5821b0e1600fc8a38ca4a1530af46c18015085642a2117cc0f045a08bc8098d7f006a00841e380bf07b63f246525089882e108420e8d7d1af235ec0478840862b1bb46b481cd060e035405b8d7105a2005403a80ff1ae60c546ba92d706a61e942e2872521074894a62400d83b21c940338143294e35bc390800d100e0aec6b685c5245141ce1e88d7882fb303c1e883db1af235fc0be9012a0cf076403381430006001401f81371ad61d4452283d11af2174c6c1903b882e0afc39d4fe19aea07646b281cf20cd3ef619c8d6e8e0f01a404381d1082a15340a18015055e1c1c3a09311209206543fc94611acd246e26f85208ef743d41e78d78804f51cc6b480fd10b236040e8801500da52c47918d8308463f248a38d7721b235ac34485ad1fc235b410d82bd004e35e44208fbd12360b142a282571aea1dec3779136804f51cc6b488591b020744013903528b23592013c0270efe1ef47c14fe181fa526c90b4f23858e41ca727c26b21b235aa485cd6f0432216e15c91e890b343d480d946d03d307a40118fbb0f770e1c6bb94b51af907a6a1281e90b9635b20f4c4330962359425594250b5a303c3dd8d7d03d2050c2e1885f1b060af47e890ff1ace0cdc6ba41e98f7635f420b81e88f7712c406381e9916e360a0f0d033183d031ea398d691aca0734a5c87ba802b005465281e11afa02eca5b401583c235f40a180c71af200546b680cf07b60f5c6bf8d771f7e12842d685c3095236046c18d651bb60af487f8fd11aea07a46b3484f882e078e20888588287038c0738142818f07846be80c707a23292063c0c71aca055c0f091211af9031e0f08d7d07a2329487a81e11afa104c00a8d6d018e35a4a3981df03c632946b38d7501c6213a063c1e11afa0724073854d210600546b68e4f018e216a0f0c1e1194a51cc6b480151ada3c8c6b882af01ca242a791c68928a5242e00a8d6d1fc236046ed8f23010600346b381e703d235946ba903b0616242a7f0cfe103de35927f0c1eb1ace07c46ba80151ada0c2c844890ba07a242a6edc41f1bb635e2485cd75002a35b40f08ca521b235ac10d890b04b209ac2d68d710d123f842f44f2383c2329400a8d6d00d2072405a8fdf206a35940f08ca528e635a400a8d6d2076478c0f48f231ae940ee0e481388c6f05b46bf41e183c235d40f181ed03d235a46b291e30c6e40ae7ef883c9b3f0104812463783c235d40f88d8103d2078c6b480df0c6e35e46ed8d67010600546b6806903921c9c8498d6b1b3e02d26edc423083621666c188591af5367e00a8d6d056a0abc81d463783c235d40f48d670106078c6b480df03e236040f68d6523c600546b681c9083e1a6469b93111fbe35c415a87271ade424c18ec28d1ad5078600a8d6d0392033c05d82bb0c6e35940f381ef03c2359c6c08d690106037c18e8d710d12367c3b2845d88ba07f26cfc0151ada01a40e4921d100e35ec211841f1b0635e442cc38f116d0c7631b8d6503c235a406f81e71ace020c0f78d81002a35b40e480cf017609bc18e81fd0a8a117c00a8d6d057601a40e486690cfa21646c18ddb0f190c7631b8d6503c235a406f81e71ace020c0f78d81002a35b415d806903921d9c3b28787100e367c20f8d83063a35e231bc0151ada0c2c0e4813b002a35b418582bb0392033c3aa8fdf0f5240cc815826d04de35ac6b88d730d120dc41468d691ade0d4c06f80850442307c37686370b5a3f1c6c1502b802a35b418581c92646242c81580e11ad640ee6b79039851a35c2340c68108bd367e05480b3002a35b40e484231b0207bc0f8877d1ae9216e1858d74863b02cc00a8d6d019e106c6bd838f07ea22cc2f68d6f044209fa115c0e501c2050e6b494731949031e0e481ed03d2531c6b2407d81c2515a00ac22b002a3294a4f807c802b031c11581e11ad2037c0f68d75002a033403d872120de367ca4f822a818f08ac06680c70182303c01f80411ad635dc111826304c21b4c18e8143071508ae00a8d650456360ca66903910b640ea867d4891ae941162e58262a073)))) (q (q (ReplayFast.packedGroup 6 0x31a1bfd26b0456005c6c190351aca51cc6b488591b02108c0e68d791f76008402a89031aee3e0c1bf8d6d077e16b44a894ca804f109c0138e3b1f951df692e8d788ec307446b445d583b607746ee45d3845e411227dc43320790c866b983211ae20adc04280df060e0c5c27d8d651afa3aa407e82c3002a103c84490a30146360a190c2b704f20214a5e80df00e2019400882d7064209c46b594bf0446103c2e98d7700c232dc9fe8d7b083235e22e9c3cd07b2376c6bc94c11afd0c866b894891aea0c8404592ba864352f4183822b00220bd48ae87a50f521c948289463064235922e6cd7309f70c4c0be43fb83fe35ea18acd6503b21df2160c3d307b235e47e08d76818f031c6b642578b0616aa00bc01701ee32940f08d71085619f46b984fb062a35b413782af04560b042d685c31af20fec6bf86e10bd60f346bb85a71ad6086c12b90430e42515a1fdc01701ee0fea160c01701ee3294215867d1ae60b042f486e11afd0c5605e85c504ce199418b83151ac9005e21580150ba607846b882af0b9a35cc27d8d69045619f421585d51afe1b8422f85e90aba16b42e18d811af2376c0e880168bab35cc1fd8fbb02da45140118d7f1aee22dc6cc45cd885600542e68d6d04de393c65245d39ada173616885c5255513ee2e384fb1afd171e07d867d0856432a27dd47307f7329421582c187b20f4c6bb8d790b863efa134c387116d078633e842b28a904f6183831f211e35d209bc16b1ae5041e16191208157185c15440a983a24872052c0fd1e45009600d80a3002a009416390b481470044016801d005e023c6bd84191af2170c96740259ad232946b88025081e005406980a31ada02a418a80a522ea171433240a5860e35a465280250162103c00a8543014a137c8f18d67020e04ea054cca5004a02a40598d3905ba35aa052cc0f106235ec20c8d790ba63cdc13140a3804a02a405880b3002a46446ba80a323c6359c052854522ea07f4883876b0b5a51aa052c0b11876137c083883c81471be4207801501a600446078337014635ec20c8d79014a30ec25584af09e2173435786eb0bfe4b22052d1751c0a441c27d85cc814720c47028d26804b0b441698d6d232235d2008c0330b8e35e48ea8d670022103c20f841904d23602008d1d51ace04f46b280ab0202009401580150022360405281371b060fec21b80d3014635f48f990c71ad2024c6b840a383c2028c6b442699af613f41f940a3814a04dc6c183fb00223604051813d1aca02ac0808ec2826f00446c080a5014647546b385c71af204f46b280ab020200940158015026e35c48638d7d04d235a40e683d1194a52bc2178d7b010e4122134c0a50022360401291d51ace04dc6b890c71afa07862e394a11af104de2e38d7904d235b42d980111b020294051813d1aca02ac012802b28ca005c0e68d6928e645843b040a584d235b42e38d79027a359405585d5014a20b46c185b321fe35d416282cb1ae235bca32925d02ee35f43bf87bd24423e0c6bd8fb71aed029606882691ada00446c085c71af204f46b28101014a050c1158d7d1ae243d416382c1026e360c6b787550b660782416c2691ada04f46b280ab02020b4c1668d751ade076418590ae8bab09a46b680111b0247546b3813d1aca02ac08084fd1af6021c2ea882d1b060b4c6ba81d9213d20b62ea91d51ace00446c084fd1af6137c1348d6d0b8e35e409e8d65015616cc87f90a71aea17c41658d6e8bab03440088d81027a359408080a5028608ac6be8d7121ea0b1c16081371b0635bc3a787c90ba909a613491d51ace046408b8c0f118517568ea8d670b8e35e426f84fd10ae35ea134c269058635c4115813d1aca0b3c6ba81d9059235bc04280ab020200c47074269a3aa359c08c8033003e00940158031181e098413185bf283d028e012802b002a03540a180d3085235f2008c031014635b400882cf128e028c6b68011059e04f46b281db23aa359c055810104d241ac0428fbc84d300c41344011814635b401885d5002208ac6b882c304d3211c2d68262802335d441685c71af2040409e8d650baa11343ab87bd0ea2028c6b681db23aa359c08b8067015600c483594a7002235bc1df82c90b5a470c134482d8b8e35e4080813d1aca175422687570f7a1d440518d6d03b6019c055882d20d6529ca64482da3aa359c08c8c0f045635c416194690b5a211a2eac0a31ada0c1c09e85c70a3247546b38119006244ac13240a38b8e35e42ea8d830b6604f46b291d51ace02ac4168085014635bc436d0ff067235d2416c86d1ae2171c6bc85d51b0616cc416813d1aca040416082c51ade35d41858e1b089920b609e8d6522da20b442345d590da35c409e8d6503b602ac08082c70baa41241fdd1d51ace00cc1fd486d827a35940ed80ab020208ac9888ca528e635a4824808510da35baa29c5b328ca005a436d1d51ace04f46b28101067235d4185886d08994c46115813d1aca076c2e38d7923aa359c055803304de005c2d98d8322da0fee04280871ade35ec218860703220fea8b6c13d1aca02ac0ed81012091005e8b68017077d47560158025027a05ec019801f2676475290bd25d1af920b66b9830b1059211e2e38d79027a359408080250056005406a814301a635f421484251b02211c6bd51d588e6046a890d48904c1) (ReplayFast.packedGroup 6 0x413405c82d71b06032c16a8d75071e023c21380a31ada0abc1158011181e3f8c87f8d65095a12c41188703006e00e40658d75026e35e405180b9045601c46b682af21fe35942588d810dde07740138ca504de01944659024819704dc6bc8427014601cc0138ca5017201c46b6822b002a479c6b781ff0b5a032c2af8d7707b235fc25484a11aca076c6c040a3826e35e40a18d7d014607a46c1841d07f5050e0ea8d81017201c46b682af0456009c652826f02860c546ba81371af201cc20b84111b0635ec047911883d3005409b8d7900e6028c6c1841d1af6413420780b900e235b4157822b004e32941378143062a35d48f391f6814707546c080b900e235b4157822b004e32941378143062a35d409b8d7900e6028c88c41d5817201c46b682af0456009c652826f02860c546ba81371af201cc00a84150846106c6be8d831af60b4c8264143826e35e42588ddb1b0104de0138ca507a635fc0a181371aca12940a987611b0104de0a18027194a0f4c6bf81cd026e35a20a1d25d1afa050c0bbc0171b05050e05c80711ada0abc115842128a504f6278819280e3009c652813d1afa41cc09e8d7d00e20344013903d194904f603882c90172303c09e8d790b9644cc1c98143196a374465d8d7282870b5c150413d80e20b246b78085059e35d41688d83055602e41158027194a0194210813d028635ec99783891f6e17b49c883b103aa018439f8d6b0f16474a0a1c071059235bc1688d830be204f405c822b05ae05dc0a1827c82ef009c65282711ad6050e11191da827b009c65283cd1aed032e22d8d21265d01c603880b90456009c6528065002a032c6be904d1af6021c0a18d79027a10641c18271002e35ac6b98d83244a1d7c69c8317056616b46ba8d6503b2415a0a1c0cb1afa01c400a842701a600bc2e59132827b032c6be8071002a0f8c09e8d8108524fcc0698d6f002e360c2f881430852009c65294ad08bd050e00b86830c1a22fa09ec0cb1afa02e40138ca507a6005c6bf8d8305d20acc1c18419010e08ac0138ca500ca1cec3db83bf056608ac0138ca500ca45ac39085ad2105032e0a1877c817335c405c80cb1afa04f46b682c30287172c2e9413d819635f46b880b900e600540bb813d082e10446c18d7b058e023c069413d82ee35cc6b880b900e6005409e8d83058e034c1b5933c827b35c40f4813d1ade0ad40658d7d0286009c65280650436021439d8779183e1d043fc81771ae602e40398015048235ec04780d3058a35d41858d6502b212c46bf8e1d1b01090609e8d6f056a032c6be8143004e3294032821b010a1cfc3c591ea843735cc6b8836b1fc105de09e8d6f04420ad40138ca51ae6032c6be81431ae202e4032840f086610b421a8d811af6360c0bb90ad03b635920bbc0850e7e1e2c42d413d804e329409e826d207235aa09ec0cb1afa050c6b880b900e607a400a8d73027a429481c840f086610b421a8d6b1b0235ec6c1821b010e4b4c15e903304ba40b209ecd73019635f40a18d71017201cc0f48027194a019400a8d6f010a0ad40bb87792066090409e80d3081e10cc39f8d8104bb42b495e8d64827b35bc04788b9027a35ea120cd6f010a050c0138ca500ca0b1c1628d831aea3f8481d413d8b7a170c3088d830be222fa065cd711be202e605c9125242e35e205ccd79017204f46b69217004e3294a518d6901be103c06880cb018a019400a8017216a10948548d831b0235ec0e880870e761edc910413d85da1ba492e8d7d027a513481082a6827b004400a845725f6441205ccd790172009c652801521920a4414d8d6f1ad609b46b68d7306e20dac6b48d750642330c12e907a817335e40138ca51f7207a420780d1019603140138ca5002a005c34490b5084a360c6c08d7b0172010401f8d771ad6169c14d90ef0bd502e6344813d1ada02e46b5828d1ade17c441740b9a5a602e4120413d87060efc3da87b90f0e3f7c3d3831f060e175409e813b1ac90c7e83d944d121504f62ea813d063e0afc6ba4241a5a6086c3bb82410f0e164c2f5885b21de0a446b742e983a2076c6b481531ac907a60f48d6d0b5a0d4c33f868905d2360c6be82bd0b6635e40a180152112009c6528065045e07fc2198d7b1b02021ca528d750dde07749a880b486a707a46b682e506fe35f40138ca520e616b42f285e903d235b41bf8d7d002a07fc117843306a610d46c143539b0235ec20880870286009c65280650c3e0af46838f21294a35d437781dd0e7e1ea41a9825121622a02117c073045e034a1bfc5ad002a005c6c185b31af2109c420822f805e0f1a0f4c5ad148a48a40f48d7d0d120a9c30e85e483d316b400a82c325561df416185d32225031e159873a804f009c0638d8303d235e43dd88b683d3009c9278d7c818f009c6be877b004e35f420b80c71ae249ac0a190351aca35cc1178d6d03d2021404380831ade35ec6b381ff0b5a21b20f4c1e9004e35f40a18417206a359403380c71ae249aca398d69039a1d043fc8d73045e35b42a5837f1af6246c25f437f818e35c40138d7d206a3594a398d690e0e18da117c0271afa303c2e591d1197608bc1c98dd104c9031e6b991471aee05b406341e983d23602063c027296635f2013c0c71ae2451c0138d771af243541e58d7e818f0dfc00b8d83206a03dc7e4802323a2)) (q (ReplayFast.packedGroup 6 0x4fac8f042c5a176509c19e42c183be064a14dc0ed04fb015c050427b868e2b2a12ec6412295096628d87fc84ab11242208b508483110c654422d88824e94a07422b845608b467c826d1d0908b6138826b19ed08ae73e8cf504de39ea10dc61705120a9a0f4c4450cd9078e4058795253a165a0eac63f26ad05f61d2859482ef11c41e184bc82ab0d54a114143a1d6454a09dc68f090504de047842f2421041e35286ad064d032ea09860a818f3a4c2bf92e481730bb41ba40b39a920f5c6a940b18aee50da051c4d1200901c6310866c804f18742d540258c4649c200ac61726720a8c30f927e8027185c144860e802333b4730826d1cb5003e1699214801b0394063400781ce44a2002c65d0cca10c43074003801a0c1c0098d6d002235940018007000a40846b5895524a1001601380050006003c003400d804e00140018007001a003e6b880ff056605da006c0131ada000c0088d65000e00346ba800f1ade25546b58223020d003e0068d75001e00446b28027194a001c06a83391ace424401f831c801b001c07e8d7d002635b400780111aca009c6528003016602bc06a82bf20ce360c03d8721001a39d2009cd7300060aec6ba82af219d003e001800f1ada0abc15d8758801f000c00380b7004e329400a80cb1aea0ac496b8d711afa173405c40058006001c07c926b1ae1000e008800701aa009c6528003001e00148f981371ada0c546b9836d1ae9003e09d8d71004e329413780131ad9001600180270276001c07f800f1af635a40388d790022359465280a31ada0014390874d208607fc2d694bb1079003e0088d65004e107420d8024800b35a40518d6d002235940138ca50276001c07f8d71000601c46bc80d500f6003c0028d771f8216b4815946a814702c400380bd293a009c652813b1ae2001c06a94570e4241bc0a180a31add050e058800300e235e42e58fa4802704ec6b88003004e329400990bc8277000c0388d79000e02f400a80fd2112078c6be40b1800601c46bc8307016235b442780111aca001c0138ca51afa47cc07e8d69106635c2058c307016200446b2800701aa009c65280131ad604dc6be80fd1ae2515c390874d027504de0388d79004e329420a84fb1b0101c60088d65000e009c2098421083e35f48f980259b0600946c040138446001c05e8263259617148ec8d788007000c0098d6d00e2032ea448007017a009c6528267204635ac1388d7101fa172c8398d7c80e3032c03840a3843a09ea038c003002635b403880111aca001c06a8027194a01948128005007e41ac6b583070145004e00180710026032e00380111aca07346b491f303b636040138ca529420f6c6bc84a11afd004e0098d71002235940138d371949004e009800300e200446b2800701f235a40e680d5004e32940328d2c8027001c0138ca504de09b46b88d6b01fa004c6be4071810a020ca434013804e32941eb8d7707b60f442d380611afe35e42689096800700446b2800701aa02fc0138ca500ca35d40ec80031ae203f46be80711ada0c2c73680131ad501c60018d7100e202e60138ca5000e03f46be907b045a05f2001c071004e3294001827104de02e46b582231ad9000e00380d5004e32940088d651aea076400193231ad9000e0388027194a000c01f8d6b0147088c0038073817a0982001c0111aca35d40ec8027194a019400380d500064092007c027194a0104051400380e235d40088d65000e02f40428003001e35bc0398d6b044a02e405187212086032c69c8d6c81970c2c12a40b9800e02f40138ca504de09846b640a3800e0354013807b194901ce03880111aca35d40138ca504e201cc6b6830b114d01cea6180719aea01c46b680730106359c0438d7b010a35bc00380bf181e48a46b985bf0da60c4c35784ff285d01ce1838027194a028c03994aa8147001c06a8027194a01946be91f301fa35a48ac8d7080e7009c00380bf087201cc07f914d27fa35e2039c0270b9a3292038c307002235946ba81d9000e035405f8027194a01949918e6d04de35ac6b880fd1afa004e038873b20d61de400983d704b235dc1e885ad1f7e35e2038c085051a35ba00bc54b0a450046003801101fa35f40138ca507b635fc2549072802305546bc84a91afe35c40088d6d055e009c652826f000e03541ed8d7d002e0b043b585ad2015005e0aa8d79096236042548d7f000e035407d8d6903a215240fe4011800e02f4607814102aa35e425684b52581001e00880071afa04dc6bc8027194a005c6b281db2165005e0038d7d026e35e40138ca50952424a008c0071afa009c65294ab026e35e41c380111ade02340038d7d026e35e403980b9002a005c1e391e701a635d4166863c802f009c6528065017208ac0388d6d055e04dc6bc842d1af609bc2198d81243a1e340038d7d086a360c33582e28023001c6be80a3026e35e405c80711ada0abc0138ca504de08ac03282211bfa489c2d6878b07ae35dc1c381ff259a35ec8f48d82800f005c09b8d79084e001c607845b21f61a0c0088d8103a23f146b44011896215844564007802235ec0438007017201c46b682af045600446bd8087004e329403280a3026e35e413785ad1f82367c6bb4007814602e40388d6d055e009c652826f045601940034011826e35e40ff85ad00e2005409b8d7900e6) (q (ReplayFast.packedGroup 6 0xda417c1cb105d16de35f85b68c77107431d490b810a51f2321c6130c85216601888589207106498c476f87fa1dba24ac511092919e607e867891c715646c846638df2198a470c0e11d2d237e176944491bb1344a3d48c3832e4fc20dec61b037922fe286917c853706e414d48b98d9a44b2456c61322b521c60408d8a86cb0d9476d486d88de37d242dd00f1ff5216600f93c690af0d7c9cc484f884e1712426cf6d0601211e124822524b120f607691649077119c7ff934b032520ce076887090630174803482f81b22c7a085c1d3021504f60f5810f036a04f2416c1dd0dde494a059c0b31a920f4c1e783cb1a8d02ce059882d07b20f546a8482d9ef20f6c6a140b381663dea400d30b1eb11df686c8f628aa70b3c1334483874a131c8e7425f9e8e1b7a116c61b09f1067e3be8aa72546067c568855315d6111411689ad0dbe21444298719100a153c28c825f15de146c68f8ac484bf154c575819f15a21b3437d861f03d108b61168aef0d9a065446f88e306b64cc4a40853b0a7e3e7476d83790422034a116caa70aa62bac400862915c61bb40cf8ad104be08b4562851b09064a8a12fc6ed04be4a8a400c55325ea2bb435c86d910a21c640cf8ad120fe2baa3ddc6471999154e3be819f15a2154c55b8aa725d62b1422087bb234a07cca078801109a1b7c95147fd842246923ddc19f15a20d241aa835b152a2bbc36087ab8a3641523c6c61b05da127624e81bc8aa74a8c3be855315b64a2c85045538efa154c42590110bb22b8a2a9c6d70efa2a9c3ee87d1033e2b44220839f080a1034243908707c606a456289ad0aa600a23bec19f15a2132c951422d8da24cc4577846f0efa130425b85ad09be08b41cf87aa845b130c0cf8ad1088a1e348538829045a1f4c0d287df090e1eae2688ab68f1b19a40cf845709863de43c68ab7099e2bb435c87c48f1b065423c8fed1bae38540d281531d5d1df6368846f11be238c1e2920d163214040c786e926623e74577877d06f60dd41ab833922d20a923bec77d06662bb23bec19f15a22a9c222846f203221443e18719261a2b8c368875f0772483428084cb07ba0e7c2868ab68ebf12dc371c159098103fe04e80fe84bf146457786b904bd120e575819f15a22bbc2228fee84bf097c577848325462b8c0cf8ad109964044429880526022a9a363c0290bcd120e334819f15a2237447085ad0bba2bb4265900910a6201442e886f057e3fbc24185510f564eda12fc19f15a22bac12f8adb0d8e1e8c57646c795d6067c5688aef0bb62b8c83686290bab2194203c71920fd097e575840715c61b442ea8ab7033e2b443d186e315d908d612f82348bab067c56891bd15d5101e577906d0aee51d42ea886110160f242ca419f8d8e067c2038aec8d8f067c3638aec89af1afc3148ff720d9125626b84948eb3144c62291ba8c07136430144e7822a0cfa0cfc77d033e14c457742418a263fd20cfc75915d61df428c901910a21c6442587e90fba385c1a4819f0a26083c6e18675087215cc261824109b22ada120c5130efa14643af84651ffa139c08e93be833f08543ac8aeb203226b43be851910a21c6470b834911be238c6e183790cea10e41208ab7033e2b14294852d1f39067e42587e90fba1194273819f09923ff2120c7590a2215cc55384c304811e2e3148fac8483090457547878a2644ea3becdab042a4abc3be477f86aa0dda3beca95154e144455b850b158a4db4951477b899240da3bcc57722791d66383875915d91d8626984b88eb31de43ac8511156e13243b047598ef61d642618da88ef71d843bcc7790eb22a9c9538ae30d7614442858ab726de2b123bcc2150eb2237c471856f08a6115473b867d0e011dde2888e6a8ec3186c3b0913f156d1d863ac847d15de402442587dd154e0e7c843914115891d663ac875f8a4e2b123accaa70e8a2adc1cf87590e0e2bb484387e310a614c48048aee8eb31c1c57684c9156e1d1630d913e8e0f1b1c20340b381663e42381c121090d1a063408be70c5e2faa340c6230c522f9233dcbe917de18845f6467988561a0231ec6d1097916de2bf862f0b6d18de0e881cf10b9184629e81848bab15dc83694331c69174e311908525311736932866c8b8b15a482945b38b024bb22cbc28b0469157e36286e2864f0cb41aa832686a70d4c99842578c2a095a29ac53b266113ee41c8819227913c62ba868d1bd2182a198c33124551276124861b21150b4e7cd910880a310dc16981f109f6070c04581c7003601449e6849d22ea4f3a24ec6f909f607c42af81c280a3014400d84f109f6071c0f886f90386157c34d86e50d3e1be416984370672445c95b84d30e8a12f407e902e80a3006c27886f909f6070c0e3810f011610dc0c58337187614d437586d100a21abc24e947f0ae6115400986628ad720ec37b455f831641c229ac6f9086e441c447942680a3162c87380510cf219ec07f4523839a07ea27dc50f0a2630ea278c6f903e2446404581c32462143c8384483899610f428e8fee88bf39dca408ec687f71714a21437f8d9614d41b8c6590df50d4e1bb83751d061bf2193c2f50ad508ce1938a49073e08ca193c3a304650c869c2906525310c7e31193b4863b1b2c37f4315884a0fca174c41b0a92148216ac41b23dd0b46032826f055e4092164c2891472) (ReplayFast.packedGroup 6 0x136494f849aa14b0d1c51850a38786179a850c4430819427e22480709b7b15046de50938c5e17da812cfd314090636015818c935b16044d64803a4de200a241c4c70905005e20a801690b300cc42c4d79810635e2792c06520490fe626f83f89c47388c79242d181c20b42063c62f018d42462ec8d5a86cb03341b2508f83ae50ea174c1d105d1422607294a8800f0744003401783a2005a457c617115d0b7607082dc809b021c0264b03a67a2c0a7a3d33d1e8d4216670929b15390d9e904819e80e71b5c039431d86ce33a418e508386b639527fecffd11b6434c91a507381221032298c5310ae125e64bc918512bd41ae1ad831ca0cf0d1c4c75065842a05e27fdc34713853aee56984c71571394656684c71565379e30d8ffb11bd0636019801f1e8e3aec140818d01a5141623e85049827379c6c48c131ca141461b39480a09b2c842638b0c905b108c416504585da19c2821cffb054540f607682a4a07303c464f50379236028a81ad087158d168651583471329122635985a10911085e79b82169ba3016402e81c68ec34ffc7b68dd08c9b05043b0436986d21934962503385ea46ca817caa9033e0f9c563502d8dba212c3ee8795221e0c12815d26706ee15b473685729ad735ac53550219462403e1a3899880e7132c039500b83e2150a065d2290195122624486aea00f4e0c23e4ffb993e0a920bac17515a205ca4d6c5851359184623786109ff302ec05f85429fef26741a38a349feb0b5c696c2a31a5a0a927f7c6b90a363fc27f0d295086e3332273c2f506aa4444882432b89ce0caa7eac4371ef1196e32d865901a53ee61ae8fb8919311c44644fd3868e067a4a8d3570ca2194c79093e501a513362668950929b143c4a64da98a4e36a23acc20f24621d643c34ddb9bb6385a7e5c6510ca6034a7e2c2a51fae34b27dec0ed06f13eee366853b0dfd3ee6367832d06a5395672a86fc9f3b202440a93b49f37146418e4f918dd20aa27a6c1831e6d36f629f80d29b733e44659ccb307fe0ff46dc4cb39e9a100c6de4927924e0ff42018cb29f2336fc7b084011e9d0dc6366853f06e13a061ad933d06663a02632d0170bcd19c61ad933d263a117e45c845e8a5714ac632401b803619c260ac01b182911de00d8476806f006c01b4d6f803635ba6b9c01b1ae52b8e00d8ae29063006c418491b8036246a740c01b1d011d6600d875886a7006c1a942d380360b4a09bc01b026d162e00d858a9193006c464445f8036117a7c1c01b20990e2e00d838a9ef7006ca0b40a580360292007c01b001d3de600d93c49607006c5814f6d8036461a66ac01b19a93d6600d8fd49883006c6204f4780364d2279bc01b1f3939de00d8e769e4b006ca204ec780363b1a741c01b1d05375600d8dd49c3f006c70f4f2380364d1a436c01b10d93c8600d911c9db7006c8ff4ec380364cea75dc01b26813a5e00d92909d0b006c8524e7d8036479a6e5c01b1b9539ee00d91689ceb006c88c4e6d8036446a735c01b218d0bbe00d82ee81a7006c069446d803611b240bc821102d398671491a28d1b49e40f4417d8d2605f2241c3a509061a3434792630b291d8e94487629cb7134c2b84e598a324a92727c28925fa004a71dd1f523f538a600d8f9a9c4313442f04e1d8c9e4d5a632d3310d361a941ad831d0e0237147f4850b18ca140270dd38703d1383e29d84ba9007006c40191b7050a00da6fed18b0db1209641288629beb0f347804de99f8a0dea6eec719284219b24a3c6ad128d376e28c8786891709442454dc38c2e182a6d8cebd1dd209c46894dab86920dda6cfc3cd1d5d36761ad91a49b33142c4474d938a1a47226c8c4df07e5362e30e84f89b0f1acc30e8fc49b073b342bb937e9b0309c468b420b84164fd26bfc28b0685071602f81c49afb185c8e091cc947f1aec35e8a3e887f189421f866c8937145424d45f58bea19b26b9c6b326523f5260cc3e7257d117e22f8e77229516fe2df8c18982b022c75d45bf982a068c0cb8d8684472ecc28d8bc680e72f442648b8680db014c7e480bd244a01b411180730b7e3b8405b82f51ae535ee6bd8f4105723c726bdc2ad05663c926bcc081010e364a6bbc2b3012d35d60428081010e36c26b9cdd11c4135c65e38be317be2f6c7098bb2824f50a40934d6f9236125a23bc6af006f11dc23a80369adb3d9c3358f2c9ad7131c52c4d69826a073471481db1cb1359e209841708223e3a6b2c0530491354e08989729a9325cc6eb85aa82771f7409d4d478d763fe269cc0130862468a696c0590491339e388821b04ae03bc8b24cd388aa1a2a15ac221056a09fa668ccd319ce07346684cf98c2e1644143860a99ef0a243e64671811a19c25b0cb3f07462d8267ac0bb272d17d61fe85f499db0d6c19e49ad935a3f4a039c0731f910ed602a83b4997711bc25d4cb78a1614a42824ca5807a037c03d4c45810a0ab439d467b8d0219ea607c0df01ae36725f5c28927212c7e2bb929295df036c8244aed856651248144aeb888a19d2571c4670146134446e891b070e124a56dc4c71ff92b46079904e958b0074a334ab78b02009a553c57f22792a5621883f2828b13244f441338066008c099411b828a046a4d6d4252655256e25f942f0979255606b910092a3119c4ad42b785760adc77149478d4e12f248dc12d0262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c443c91191d7e0d1c4ea4ebf88920f84654827104de3afa88cc07110fa126c7c2c347139921f636f884b0fa2187436b8fdd073601c443c849b1f0a1c3c36b8b1d088621f27c2c6d70c3a3f741cd807110f23e14387c6df10a6201442887c310961f44230844126020f8420681d100ee0d1c3874f85893601c430e86df109628dc35e87d11f0a424616b8fe988863d127c2c6d7147e110c51bc34713f901c643c849b00e22a245478fa70996110442587d1146e39e630e86d7152e21f643e8ca880e3126c35e86db10961f444108071098644747c285d9037a491446f92eb223643ac13c9119260a39e40cf88ab87ce22aa73cc58304ae0a1c4b083a9107a124473c4f85a23a187436b9121088637667a2887d85ae28fa038c879146e01c243dc19b034a49846ec407180e21af436d8853100a214438c8f85135e268443e887b207d3e1630e86d71fba0eac40e944d0736126c22b80710d7a1b6c429880510a21f0c43c8f851552233c22487a30f8a15541f081d1083e01dc65482d104e23afa7c2c0710d7a2bb636b861d1fba0e6c36d884b0fa211842209056947f0aa40489393081901c635e86db093621e40388a37837a237c17690eb289a229e2688d0a80e32a84428871910961f4430e86d715a6110c9388ca90c3e2fac16b819f055201c40488acf081a22961cd909090f32bb47f484cb15da44b443c85d9147e1b6c429880525d62bb47f488a5132211049808fef0a324cd44ce48a5868e2bb243ccaed1fd2126c2658a470dbe21e44288853146e229c4c588a514821c64402940f260207a433a81f503ee108c7c2487995da3fa443c912d868e263243cc6bd05e61b6c424879d288e214c40288510e320d1c43c8999088a1e8c6fe867518a6512415980e503a240a27f4c49b1ac30d1c4c94aed89363584514889f114226245108a230dbe1af422088531fe2201428c940f03e607d40fb8aed1462237c97591a5144e0ce47f78fe914692bb636f8853100a11046548aed1bf944ae2658a8e84bb0d6c12e51298a224c12892c4c9157144862658ad2a23b132c550511b89962b3a88cc4cb157d14d63668534a22f421c4fa45378a6e034a457c8af00b6086a88ac6d11eb1165e17d85968e07421c3818a26a2272644843898ea21f20a40f483e3221d44462e184bf1a0d443e30f8d068b2f391c2cb51098cfa3edc68351078992421a880c4c10d52175a426c1db109943fe33e80b29edb3db423b4ddf8c2e377a831d03924b10ad683182b4a1eb13448c64fa99f52045425d50ef885610a43804f9d90e634441358d249eab2d8c5d983e717b5195e7ce924c8cab195c32a80d2988336f4620435f86be3d524cac9951326263c241898ca1cf0f9c7b750cf8c3602f417382cb20853f665918b071636120c57c4f6fa506205c9d64f6ba4ae45dc9d64e1b9c36314a694cb89074a2d72691c439100133266948cc91a4519ce224854f270e19ca436c86d16dd363e22484431399000e6c7946f00053da61d292009d9722bc02b821a9d83421c5a143a3873e0e8c4e7451da89214744374d9fa80e334a59dcb3d1fde2cea67eccfd1297252c1eb8d9e8bff164471485ff011a3b0267dccfb1d963a6278ac18b0a1e11d41f885069ac72e645c9862f17411a9635286a30731199635690ce8c0b02f405f86648bff197471486050bfe030c6b1481d903a0a8a780cf01171a0e7c1d18b629e030e841d18b449d970f3474d4bd3973e131c5e94d638b1e3b047ec866490db0e945ce46118c22358c4364391872212f270acb81073e2d5a708c3a107462cf26efd115182534f6368858b0bad345e9068d2103fd343e6878d168d0f15cc2b680fd0d0e329e214845a85870b0c96045338a6614bc177426d84da329a063c6c304a2031a69dd0cb14fd16f62de901299e733cc69e83cd07ae3dba679cf6b1a760f447b44c138b122322063c3e7018d2ffe5ff8ca7079a363c0018c130332377a464ccf311924ffa6f6d3071c220f3470a4deb883e10546a84cc987ae0f447984cc5998a3322609cdeb079a37b2523ca47088211245264a4794d6110c52345bf8a2a0eb2136c5bf04da304a69fc62314a134f669e83c91a7d391ea2683fb2721358e1f780d29a97352c6864cdd99ba391c96f8cde9a2b358c9f64d0f9a1e34541ec8f009a1f0f6c1ea8d0e9a973bcc1e88ef6800b001430548759a9621d46aa4ec18c1618340478e289b0341ec8f283789a17360497c8d0b04de3b2a6c0ceed1b023b02786c2af05c5345e68b8f0307ae3c523c7cf0d1a2d0b8e070826f00f70b8c3c7807a9beb37d48734f0d9e060f3478650e79a2a343c1e48d109beb37d41eb83d11dfd37d66fa8f0a9a47348c1e48d24a1ab037c0fe4e4787ae0f347234d33885215b2697c6230b9920064008d2f25c234ca867c6ab0731432e52783e714c543262208b6e9a5f4c0c1e48d2ea0af069c20644fb89f607a21c2c06b070a415a863c2711e491186265940f08c23e9a85ec4c91bf912e621a84b8a16b202c6704e0f88de1b3470750b38b561aa424b44858d261212858c50f031648b20bec17d281940fe22281e918a6372433a94490566074481f50af811a022415350ada1d63432854c57f0c5e44f2301c61d27d1180630e93f689b343ac8a382a8838f04bc0e3449b8c3a144430041c78412144c0e3809f0c06) (ReplayFast.packedGroup 6 0x19c41ad933d266a5204103853f1e6e4ba243dcec116a119c635e86d910961f743388853100a1f4443c8487210e048c5d38255260211849b8840c90f32e1c9b58b7a8eeb4fac03846719786421c5cf46418c0601c2312c61527ed172636b82ed0ce200a20fac1f51ffe01c20fac1f5033e095c03886bd0c02180c9a686d910961f742e486d715522a7454f8f6b210e229455245c980e2180c35e82570c021b6442587dd0fa2187436b8fdd03ee0e6c6ec9035157111e67619484871b2ae46568abc84af186403886b30dae06f4014838d1b3907de5588aa1073e373a0fac2570736185435e80710d661b5c9f0847903ea13e455c8a9d156207dc36d44798c2a01c435993e10dae11e49a786d700e211e40fa86150d664f8412b839b0d7a1b6442587dd210e4b9c5638879157e07de428871910961f4488741f584ae1854359802925ce1904884919280e301c40fb86250b921dd40fb807120ce07d40de88fb05da339c2e4877503ee1764038886904ca186435986d71a06228443d901910a20d1c40d89e32152278243dc87b168d228626186eb1b3a08540a88e0f0a2d21ee2ec86190d662e545cd935904a2280c5bf92d107ce36c23bac1f703ea176403886190d661b5c55a8a9d11be4d3c5018aaf0512067c95983e7257e2af22e4c1f500e207dc4348ce70b9206f447d887b0bb24d6c36c88490f3a214440d898f13c62784854877490f70d1c2e4477585da09946858d0302d646941a4835b26aa09445ca45c983ea01c40fb8869144a17244d141f78992339c3ba807103ee07d42ec886904ca0bb40de88df11f609e41a389c1131626fc2bf8d031a161aec0b586d9234a212c1ad88212126271a3bac4c903ee07d44cf8a2100e221a42e4c1bd11f621ea0fbcce70d7a01c40fa85d903ee17249a686d910a2206c0cf88a1134e26ac4d089890afe42a489e93770ee9228635e807103ea21a40fb85c9269a1b6442587d1037a024447d887b14465014514487b91be0bb42ec82650e07340c685816502d608ac8d2833910f517260fb81f50b92339c4c485d91356094435e819f09921b64428881b154e16dc30f905d136517260fb86bd03ea186435984c90db2212c3ee85c914460e7c38145c983ea01c443484c90bb2099417681bd11f622820fbcce700e2172435e81f50bb221a413281f709921b6442588530fa21f744028347114e26344c9839f0882121ca079301081a048c9bc48a785da06f48758d031a1605ac97441f780e2172435e81f510d2176430c86b309921b6442588490fa23eac1a381f7114e0a6c4c6839f088241cc0de48a784ca0bb40de88df21d6340c685816b234a1bac1a483390a2e400c28c847d163107de1a38a01133a07dc4ec45c9899201c40fa86bd0db2212c1a387dd0bb221a413286190d66280c17681bd21d61724450c4d31a1517264c6839f222507d60fa8d6100e207d42e4910b1571172635e807103ea17244508aa9224a1b641cf884b0fba421c563850b09a636a2450c1f50b920d1c4d782f30d7a1acc36d884b0fba18745018e5913e1172635e85c9068e07d45698aed1551172635e81f519ce28544fe89af13321b6c26382f310a2212440d879d0b92283c1288aa721520c3430f8a1d0692452a2e4c9af13aa27f42c0802707361c3a0facce700e207d42e48625114e0d1c544819f068e1acc30e8a03151a11941f388a11b0a2a4a453c9c1136a1acc30e8a03137211941f388a11b0a26fa450c581004e0e6c2649375273d17260fa80710b9218964538a8a8b9317240fa8347151e2a2426386df10961f442228e788b9307d436b89b51376131c22286df1952212c30e82d70fa228fa0fac1f5068e01c42e486bd114117260fa86bd0db6212c1a385c910a2206c3ee8ce70d6618944c689d3275a274430e85811406009c4e5839b220d396623288430aea009c1cd84c90901356e10a8cac8b931af40fa85c9068e01c4450d11b139117260fa86bd0db60d1c428871910361f0c6738625131a27344e984c7275a274430e85810b56115c1cd87a320fe3afc28c861f0c46172437d89d88c4b1af488d41f7873e1c3a0fac6bd0db6214438c8ce7033e3fec6ad81f51ed607dc4d089a7135611140f49363098e3fc430f8e59136507de673819f0d7a1b6c7fd8d5b03ea3dac36d80710dae4d3c859858103ee0e6c01341f790a6201442587dd0fa2121c0d281a92142468455041f5833e214c40288510e32227c45089890536288c26381e915d6314c312862703ee07d48144d5ba2421b5c6ad51219ff61af489047758c3e26cc3ba89a4a2430e6c36d807110961f74359911b0c3a13245018878a2371b6c7c2c84b0fa23e12859c6db10961f447c28aa49ff701c435e86db10961f4454e8f858c3a44626b0cffb152d229e1a389b690fb08542b84385883e0e1243cca9d210e2a7a381ca030e050a6e6b08a2880e3187424d807110fa17640de82ed10f2130c14d837906923e1435e86db10921e749aa83470996513a14dc83d053642ca43cc87d11be51340de90eb10f20bb44534a37868e274243ec071093621f451b8f8589960d1c4dd4a3790fa01c424d8a3709963e1251bc87d00e2126c2658a369bb311146ec4a378d7a1b6c42587d10c3a28dc88cc4431bb31b5c6ec487d90fa1b7c42887c30c3a1b5c7ee83ab103a51341cd849b08ae)) (q (ReplayFast.packedGroup 6 0xa24727834124d210c47a6438d8456004400a90191096202c28e838d0d6a25bc4a6451d80220054107822b155232b428e819e871b083c80c884b101614740cf871d071914769f1869d0d42185c71692310e220b9428e470385ca144c107828f1c0a070c19c91bb02ca41f473587868a3b185c14491a31b2a3f2c002422b8022005480c884b10161ae411582dd033e1c0c84242cb9ee23ac47f74015a03221247d5884b1042202c35c82cb0a3a00540cf924d0e062a2c51188cd15422aa411d871f063e4e3c31587729517202c4a6cce1033d1c0e80c884b1016214430d82ed25d64c9c30f868b087233845508a9f223a3fba00ac51d05960b74381912700291c0e80c88510e321ae4554871105120b5c3814015a03221247d588510e321c444578ecb05ae364c00a8aeb152e2b1c72e8f710692187c93440158e220b5c144901910a21c6435c8ad31ab20054545451d85964064429880510a21c64425882110162534548819f249a14743bfc3550efd2a46893894d85964064429880510a21c644258821101601c436b8a91033e4a649268a930a3b253451188cd153a2a84554823b098e147438f831f271e1dce28f82db0ee5253638e894d26c62ac2549c61b05da237c0de9327289a23ec30f862f0d1628bc07890fb269e50541198d0b1a060564368910095230b7446bd01910a21c6435c871105120b5c46b871105ae0a2480c88510e321ae44a68d59002a2bac545c629159d2536569848315710b2e165867091af2aa4381c0151ab218a4552467180e25172165c8df05da186c80c885105ba067c993861f0d1608541bc82cb06b20cd476d42dd85da1c42008c2dd002117e6176815485bb01c4551901910a21c6416e8acd06aa469c144819f26c61dfc56e42dda34e0a240cf82dd1ab62b7216ec2ed0ce100460388aa300224064428871900e22b3438182dd129a2b749b1844503d2067c986861f26ae2b6216ec0712032214438c8a8b00e228ac80c88491f56186c17688df037a4bac388944d11f62b04936819f1ee20f9c2fc86351dd2344c16e8ebc8e0701c40088acd11b2235c80c8853100a214438c8e510e0606544a6903f15b92536548901910923eac17688df22be0d2419c8e171cba14644a68ac08e0701c480c88510e321c0c545cadd26c62bac950819e8e0701c44d48a2b05da237c0de944d11f61c0a008c07100222a8a4b7c61712dd004603880110d6a14448d686eb15ba185c6ad819e802301c480c884b0fa21ae4008822b15ba356c0cf861722322b72115c513041e237c8d2930906920ce48cb8dda802301c480c88510e321ae40088add1ab6067c388828905ae00546ac862915b100464d48ab314560bb446f81bd289a23ec10a91a504560eb419c819b073e004251fc34713b11d8e1d294110ec5268e58f89a2945f2a941d28ab4941f18a49384a0b8d7a1b6c4d3c84b07423e1a4d1c4cb260211041d08ce10a36101485383dc93432974537848314a105f61d2817c93130e94902490d89924a2a47bc4cb260123d6505834715c123267088e14859f099c1678374914f34cc2b948a5a4e24e7c450c61f26a521ee23384d11add21e64398f9d1a090bde8d3910524520bda3bfc32d01710e361c6819e8647500c6a44071864e01c217bc115064508d617b82348eeb23249ff86ad0786130236cc53b252919c619692668c830854196837286a74c142f4425b84b600120fac32d03e9095e1ae86cf06a507d610a877e80e301c46c5807104ae07d4359861d0dd638b436b835b0ce24cf417285971b7a4cc22cbc6cb0bd107d60fa85970dae37bc0fa87750b2e095c03886030c8218740ca86df10962144424885310421c647d588050db221e49c7932d1da6188c16b82b103ba465433682a3069e03a420a82790f4e471c05a88f507ce23da43ccb2115fe2424483903e8db323fc4808af9207e2c6a320cb09165e2bec58e8b3726be2c520fac0710c3a13e4038861d0d7a1acc32081f50dd60d6c33882d70db119c633882a88db3356430f914a83eb19040fa85970eea19a435e861d0dae3f7433486db10a21c6442587d107361b640488a470cda103469f8a4a8db319a436d88510e32187415482d7148e19d2320c6bd00e207d43ba86410db6212c3f486d9208a296453e8a4d14c211949a246d980e207d42cb87750c821b5c0148a5914fa2a145268a6126be29aa338c1bb25d1165e300807086e3160c2cb41f580e23ffc038861d0d661af41b886db27c2212c3e881f504ae19c488c84cb167919c626481f486e3095c0fa84c30c3a01c471680730f0e329c12041f583ea187436b82571fb907d60fa80710eea187435986bd0db24f8442587d104ae19c41b8911916822cf47b5835b0f463e6c59f437180e21dd4338839b03ea190430e8e2d0d7a1b6442587dd210e21e45a7890d0d9a3dac5a6835f06e2310243cc6bd0db2212c0fa861d0fa2095c88c467183ea190403887750c3a1acc35e93e104ae1b6442587d10c3a19c488c8b47167a112459d467187361b6442588210fba187424090870d2619c45a78b5523fa28bca3846719f0a1b620fac0710eea187435981f50c824f8412b86bd0db2212c17986710736009c2ba86ab0d46160442191830d7a1b64428881b10f611945cf8879168521ee5e18bbb21522eda338c6bd0db2212c3ee819510f6) (q (ReplayFast.packedGroup 6 0x457c11b8349071a005438e8610802b164c35c90191f5a385c42588490846202c3ca879d249a00540cf8fd905e64d548aa90cd061e093c31c882b0ea24fea1c6c2ed040a457c008859318ce144c1078dd10f1a02741c691931cea35020eac5930dae07542f3457da01221247d586b9127649dc8fe457b85163d1a278c347138d120e7b888a125090d9e2c9945c862b2b6c91a819711b508162c9820509060d9c0088237062a433451b834713aa2734346834726ae387430f921f13b10c562418367002208dc18a86bd219a28dc0ea8646862b120c1b38314840b120c1b3868d040a120c1b384f1062a1af41798011046e48eca2385891f661b6c1a3857b0afa212c428887f13aa078c7c3871905ba468c70e804b1392187c4ec811f1f5a450c989866d0e1207741a5841501d21ce2102c20509060d9c346c3150d7a191e00882371f660d1c2bc89d2862b0d1c4da42058022184c2788d21115a18fc14982ed23260a0c3c68cd31f06008c1028315234a142c501852d067237e2278c48306ce004411b90cd146d120e1b3848315422a2435e8011046e1b6c425884910161fa47d5924d033e185c32385891f661a4c0ea8289002638749ab8aa907c62ab430f928509e24c4c54f834905ae0fc467b80591605120e323836715121af4008823709062aa47d986db0af221240cf8fab0512387430b9357155a085430f941909e1120e1b3848310961d144868a9c8c8f0d9c0088237219a2a92241c6d72032191c556436786ce0d1c4ca8011046e120c1d0859b101e214436d86df0d7a44aa241c011046e43342418fb30db615e4425819f1016166c1d282dd145e387455e4483a566399a1b3c011046e0d9c4ca8483129a282c0088237138e26ec86689bf0d960d6c70e90170dfa27044e1861f0d1a49324a6c011046e282c8da89c68907004411b8989129a267c241494d8d7a1b6c7d9884b0af225324c4c011046e268400882371312120e4db8483137526864cf89898d7a43344c486db109605f470e89e0931326244f4499fa566271a1b3c9951366267c35e8011046e0d9c0088237219a38744d54995802208dc4d3901892df008c38f453189a614c24b5c4c32319259e26f84be905b27dc1a38acc8beb212c42888210e3217d2308cad7157a120c556458d805e184211ac58d04691d8e35a91dc842f02dc10b45cf8d6a173a387c2bf10591c0e1768de68e030f3464640118dae01c400885ea8d233cdc151464b8512394c6e2445f91be117c0de46478c96191c2f3464ba48a0bb430d919319a6114c73b8c6488bf0d6c14091a51d6e39ec32590ef2325004600882ef86b64cf445c845f20a20bbc10883788ce319fc380425f9e42063c1a040118d223ffc12f86710e1e0044381871d934208fc38e8b5f168e2db42638fb08e3b08fc38e85791f2e3ecc35e832720991c765e7848317351c0e387825f0d220654008807114ea2d944b3896917922e3c26386df1096214442488530fa21c643ce88050e0640fc5f0470380e22d9430d81bd1c5a0244176861b12d6081c3bf91a516520d24790935504a22f64324868b08724f6a348c25f0ce21c3c008899500e2417c11f8347140228642bc84cb1f2d097e4b7825f00e2071a12fc7030ce21c3c12f8a5114ba2a0438e88110fc613243b1425f92de083c38186710e1e004411f825f16da15e47d986bd255e2bfa12fc20f0a26097c5cd8579249a40347d98809023a1a3c3f392f103824c6c5bf425f874a05f412f859b1096130c40986db04821e6c3488439060a16e408e80911c0925be381870f002225bc4ca823f201a268e08e925492df1c0c387801112de26561a3899c92df08fc51f834713d20e9490286bd042a4abc4e347038e1e0044038896f038e1c3c0388b65171e00443388a7512de2f744ca8be113460b5c38191a716521af47f4470396ca2e3c38189a392d641d483081551652495c42587e9134605ec0c593651769268e289820b232e3c8412084290f0d2656107851305da237c0de9309234a1dfca2690eb067213248cb8d0a92df01c482f46718e220bb433848cd8c2e1c4410d8e2d0112027c28e8f211a721aac714818723991c3e038945d0e1e06f404f861b1c5a237c0388285248a0bb436b820702aa46946c083491e423eb430f8e1f00660f0469e85e68e1f1c3c338471f802634e41f9470f91be09e4176871f2032212c40580110e221c3c975896f068e23344e9904b1319233680c884b10421ae44ca857922e2430c4664995a032214c40288510f86212c3e8880b134627ea4b7c0110e3e0bb4388870f25d64064429880500e20d1c4fb89cf13d6146c47b470fa032212c40580710e1e0d1c4ca823f249a166c4e983a513c51c3e0388347132a277c03889f7098e273c1d1870e82fb202c0be494d93c6265c1d288d7847e3e1a38fc71f0ce123361f389908e3f4914176861b042a46941a48fad0c3e1a2c669838d88a63c82115c6bd16190046008807115c22ab41158ad70e3e067c193838c8e3f449c3888e6705ae0bb457984451e8908ae008822b033e2ab40388ae1042a4abc1c6ce6725ed0b7635a896e84570b745798aad224e1c447339090802b29a4525848314ad0046008901910a21c64115838d002a067c38f8aa115521dce311907e8e3f406485a884a802b185c1c6822b0022005427c88d68a3b) (ReplayFast.packedGroup 6 0x115a5e5c3d907a63bc41348ef2942307440e68a111df638c477c83d309623bca342c1950332397c08786849773066419c8e5e96cf1c8c255c72d1b6900ee07b84ab24fa2d9c77c803b1727128477d403b81fa3b9415980f71a1a01940788da3010203ec74380d5084607444038765007637dc0d181f8807703ec74381d101e2368c04080f71a1a108c06a80fd1dca0acc5b38ef909563bc4032927d007602dc630805d029a38c424f84a701263f5c08093ff071e025c77a4b6789563bc407b8b2b87b23432364c3391dc512ae07b8d0d09563bcc3648ae787a63be253ccdb51bee123c633403b8102343401d8d031e491b2607d8e870d9228460e881cd1df6129471846c989563bcc21080fd1dca0acc30f80f71a1a03c46d1803b0102035479280f701fa02dc68185a700c20ec40198d3d09aa179a255c0fd1dca0acc07b8d0d01e2368c01d808101f63a1c06a80bf016e31841c38fe309561284254849f1df638c421181d11e4a024c68181011fae1b22255c0bf070e3f8c7e080fd1dca0acc07b8d0d01e2368c01d808101f63a1c6308a11096238c4255841d1dea3edc5e784df0a4e397c22b90e30bb24bcc6fb44ab839a0e1c06a80b71e4a024c681810109561b22508c0f71a1a03ec7438ef901fa3b94159806501e2368c04080d501763bec2a4842303a243a49e081950332137c7d48e5e9313343477b8d4b07ae3efc7784975831635f2380d36113651b1e12282471ed91a8e519834713351a067648af08b3332e482141c795ce4b0c0e3859906b61b1a2ccc1c7234a2b9c10392c2871b0a04152418d831a034c0c98f04838f2b9c0e392c284c7185c14492691c9e394c74484310c0a07be7e39042838f081c2cc81c705ca0de20e3c59917ce071c0678183067e329c1a086a7179633d414484490cc21bf42cc818306820a241318fa5194e2f2c19f86ad16562fa433d8f171eea0c2c72681ef236e3e8428d8bb8838f16641c681c717ca001630b919d05121aac00241c7871a2fa434081c717d216645f389751796384c5dc850f2796062c356820b236e14e406941c797ce2d9c22185130f122f5c0e389890ba50e362cc89751ef202fc1c686cd1ca91a062cc83e31c9e38ec5f28bb907ce2d9a306c6c10a3639122cccbe704c62cac1a4835706b62fa4360859917ae18345f286811276219438c86a314221acc30e93e120fe2f2a351c34715cd183630e8289134d16661ad8be906ae0d241318b2b12ea164c65486170512001435486ab0d3a1a8c2c8834302f629e430f860d0b324f84466818b030e2f2c7bd87011772126483b8b9294f315d41ad8be904c62cac360834915ce1bcc430880b1a3629e2654cbe706b62fa41318b2b0d820d245738be5127621844058ca8995709e432b4599a5862b9a242c5990fc61212654d04b14f10c968d281b1836246b2131c6d5234e0a1414082f506aa0cb41318324994f41d417685130f12178a48acfb7246e115c87883ad28a24ae448a4c9581be43a21a9c3530bcd31c636186bf1671319e2d383ac98cb27140908b0a988b0d1c5044bd994120d1c56f4bcf89fa50fa5dbcd9102fd2e563988db485ab0e0420082d5274202525b6c6bb1b05014673a808900a12c9659a801516492d86270908e96bf2d9c5b7906d16e50bde1aa832d05ed2d3636b8fff269d1d863598760968f406442588210fd2146c1f38e17250a3f941a4869302f64f0c1a04b41a7d6339a3d0c6c1061a1e848014b3f965e395212bc32f04ad2cee11b8010965f4fac32542d38bbe00a2114c61305120bb446f8cf71a5a32fc308805904523fac1698d3925b52c866558daf07a236ca581c247160509763fe825c963719fc146939084bb09742ef80290c324b4438182ed234a181c2fe868b1b0e414a58bc61917d60a2433f82a4962b091c12293fe889b040c226425d84ba2bfe23e939509de4c1257cc9ab23492bb6035808708321cea18ec31d1c492b665dc8b1704a2298a55ac63f0bcd2abe1ad851d0c952a9e8e686ab00251fae2bc8faf1c5e1faa552c3a124e249e42cd43ab88ce0ea41d58d72825f04bca3b44ab895e12ac7eb429f853e3f0a241c84b10921fa47d5848284b7036c62240cba452096c0654a979b320fd2549cea107e52a4605e9122951711b424b4a8980ca01ac698473d886e1cf251bcef3083e3bea517c6070ccd282e7058e07079238224e6cf551ae108d6142823490eb21d46ae49bf8c3a091c1d58fdc90eb21d41e883d71ef926ce30e8587048a16aa4b0c6a912c211b24d5d03d20850be621c85191c89046e17c811a934f160c0024817902e17da364c06127fd0dde364837702a631c2273c35505ef0bdc36984e69343048452d49778c46195a15dc9770c5250c40c0880910160aec7d5883720da19b4337851f284114a66f68cc489e7142c29484f3196d267e22193ae932b2dcc1d28ba09313164c1d08b60929b1124a1c44739f4643245e84107828233341ae90152812041c9099478823711cc08d490d851a508a456c0cd019e199a450c187068520ae350871d86b64f4499b93311faa1bf2380c61110611a362c985ea8a3b147467b46478e023252308c0351e6915ee9ea8f20802b164c00a945c871b1954934424f90a62014428871910961f448c7903e83ab15ec6ea4015840a4114102822d0cd2081417681d50022)))) (q (q (ReplayFast.packedGroup 6 0x154665425389be3eda0d9c0e503f1056e2128545000e094c743856903be305477c82ab0366076c718814f02b506ce77c8081084a023c01d80070366035c06d8d0d1dca029474283cb1de20e247db932f0bc24e441da41b3883e01ac0d993c084a7020420f806b007637dc00381d101b2068c87481fb05561da47c1875103ce0c0471841b9807637dc2a2819d03723be42b48e87105e42743b341b9807637dc082841f211e06ce26f8fb707963bc20a6d3fb1c6104460888d0c82270f5c0b48d0c821f0f5477c403b80763bc40d9825a817b043c4b9403b80763bcc0d98ef9079e0f4c14f8ef68077044c248803b017a375a089c14d1dee044c77981b31df2406c0adc3d31a1905360898ef30366051e1e78ef88273051c2b8411383663be408982531ded044e213805f000e148a088c3db1df102f605e814d1b4502f61c3810d1c62043c72f81d30226044408081b31df202f42a28c6102721d443b4882f1d0e056c68683db1dee109c42f419983320b520d9c4d301790536003827d0077053477881b31dee0f5c686803b02c63be201dc0bd0076368c0d981b90a26130c2b941b3829a02f4289800718c206cc93e90f7241506ce05e800718c206cc213865f08b506ce779814d1de2058c075414d8076368c0dc8e870366397c0e58057032a02f4003814d0b7a0a7414fd01b1a190a76779854518c2037c0fd87690ed61c9414f8eb900fa0f4c7728ef9053a434214fcc6105320a4c14f8ee51dc628dc485414d800e0534104d1451a19053603a803b1b4606e425680bc807702f40a68209095a0534686803b1de2017c05e8c610c723be424790d10b460eb231cc0070b7616f628984270a47426c982845a895b144c2b992970942352a104c209017906b677b8d0d07b6352c2548ef8829b00ec2568ef081fb3bf41598ee4807703f406b80d90076343207ec0bd01fa3be40a68e3102c6011c0ca85451a1a0f5c77b85691d0e0734725414d829a03f60d68e3107b203f226ac3cb1de506b60238195035a1cc41e58b2d012a3bcc77b84011dea483425f8427017a001c6308d9908b506b60ca80bd0a8a3f7c3b5810b0a46397c0d68e86876319a4344867d1dca3bf41599058829b053477c40f78556034a07ac43701a502f61d88163017a3bc400380f501ee49f21d8c0bd1de2096e77c825b165503de87d8ef6817b0ec407b8ef3017a001c2de81631a1a0eb426a83d11dee115c22c88b90052375a00bc5e90bce1a2400b45bd9df212b468680f70b770f4c77944ad80be001c7e443b1817a3fb207bc0bd00be43ca05ec0bd1dee03dc1298ef884b7001c6ff4253800e0f541ed8ef11a1a017c7e440fd8292343207cc2f30f4103de2478ef1017a3bdc07ac16301e70f5c68640bd800e02f477890fb01de058c93e40ef9de603ae1e58ef8817b12446308045a1ee115a01dc15b1d0d005e2d38d02800f00ec77b80bf18c2001c77c83db07aa0f3c6868ef11de603d407580f3070e09a47728da31d0e3bf4335854d056602f477d804503a2217c00b84ad00ce38c205ec03b1dee001c77c83db1a1a03d477283cf1de60f5477882691dfa0acc20b80f31d0e15340758da3010219ac06a80bb096238c403381cd0e2a0e5487483ff1bee1a1477a404580763bdc0038ef907aa3bc41ed8d0d00aa0f3c779838706f9005e01d8ef7082a020406a871527820ffc26f84bf1de9001e022803b1dee02fc07782690b863bc425484a1131207fc7188efb01ea03ac0798ef51966094c0338ee51b463a1c05e872b0f5a1fc4003876f002e0ab42f686ed21763b8a077c04500763bdc06a80bf18c23bf407b8efb01fa3bc47df83870b5a16f42548e3103b6096c77280ef01f2368c743854b072a37dc02f837c872b068c82090dc86fb02dc761425b816e096c6d1805b1d85096e01d8ef71dfa19ac1598efb00ce105c06a80bf01024af438787f71dde18e42f6833507ea49ea07ec0f71df600ec77b841701aa0f5c68680f501d603cc7728da31d0e19ac20180bd0a96420207bc4a1008b00ec77b80d51a963bcc07a80eb01e601ac20983c91dca368c7438ef1010203dc39680451dfa0acc1be404581ea3b94035803b1dee104c0798e8701d6368c04080f70e56422477787350fb61eb4837872d00aa035407e80451df6096c77a838312060fac26f85ed1876198c2a286691f9d096e07a8ee501e63a1c0758da30102422477780d518c2096c77182ad06fb1ce40e6829582ae38c2022c0f31d0e0744022425b8c0e0cd41ca85bb259103f601d8ef7017e0ffc77a838911660fd41d88ee30bda169c8e98eb881ef015405e83ff1dea0e2472483af091e37da05eccdb02c637da022c0eb1b4603cc74380f51dca03540b18df70346392444b87308077035463080fd01e203ec07b8ee51b463a1c686808100ca00ec77e804500fa255475c8a11179650ac33e80bd1de649f453c85a7052a1cb42f58ee3122a0ab477a84190e7102f601d8efd01fa03dc68680f11b4601144aa867d179650ac2e184d50bd1011601d8efd01ee343407d8e8701e2368c07e8ee5017e02f439087230e4a1eb43968a1117963be45b38df717ae3bec02282691de219f42e188b703fe19841be8ef50bda100420d83ea808b3434032808124fa28dc247908904b63bbc7718c671d722ee40224bd79a1a2f2c77c855d0cfa) (ReplayFast.packedGroup 6 0xa72004c0091b4600ec6fb80d903123bbc15f81cf024a3bec0f980311dea021c0b984b11de601ac25587388013002477881891dde0afc0928ef91df607cc01d800718c2056c779806b02be3bdc21489591f8611620afc1cf00623bd4043800701ce1534874819522c900260928ef900623bd401d8df708fe0f6468681ad00120464200815e835b00c477a8087024a3be40c48eef039e0afc1ec8d0d007637dc8758da301b2100460d8738831304940f9803b02f200ec6fb81251df206b4778847f1df600c477a800703123bf44908e751b46022c200815f020a397a0c4c03b1bee06b4778804b1df607c40038189085239f477181f300623bd415c81b31cda022c0448e5f037e36346d1886b08023e220d9c0311dea3b8c2f8803b1bee001c6308ee521b23ae410e8e191b4611640e5845a835b062414f8efb03e2001c0c484291cfa3b8c0928ef900623bd4043803b1bee037c1e98bcb1de63bf425882b9283a38c20c4c1251df23bdc0c483db1a1906260898118830b3be401d83cf1de6056e2588172824b3bec2508125022604646a541259df6001c9d34119a1d6368a08bc28f1dc5044e01d8df703460492027c0d901be42b46d140318062013c08b8b92809f013c6d181131d0e00ec6fb81a3024a056c018411782263a1c0e8804f1b4600ec6fb81a3024a109406c8031000e12a47188277072903be0328e3102ae3432027c1171dee013c778803101de12841e48ef281df044c74381171dee039c01d8df71df607442a590c501de1d9208bc1131d0e00c40038c61084a056c1c784bf291e2a5c87d411380620b1c77b804f1de2044c01840ef809e3bc4018874d0792148c779404f85aa00c601d80311b460614027818901de0a5477840ef822e06540c4838f085a03bc72f81191df6075c01d8df7020a3be487287430e6e2eda0c4cef91de6061401d83cb1de2096c1048ef6830b0f8c256411982323bc40188da31df206140278b2a830b0464778842f007637dc0778e5f020a00c46d18ef9000e02840ca90e50e861cdc0c48e87037606141fb84df02fe074c1ec8e31029e34320c4c03b1bee3be40778e5f020a43943a3827c830b31841db411998c231b41db944a81df03bc77b8ef907aa082477841178062368c1f188fb095903be0188da3000e3184212811909ee03bc0ca80a100460edc1fa40ef823213fc63080070062368c0778ef9022e061447d9167092a343208bc11909ee00ec2f080070062368c2128ef91bee3e0c08b80a122ce327c0118ef100220fd423f940113cd045e08c8c61000e00c46d180ef1df6109477c808f07c606bc0c48e8703a2045c1fa84ad0bda0aac02793ff0506086467c8ee304fe4fbc0d9411787120e3c08b4119884a3be496384bf022f135477840ef811e13f40f58bcf2552163c30b91a31f86195483840318062168c74340319df200c468685bb0062343477c83d9035a3bc2018c00718c203bc2b980ef007637dc6308125032a067472f81df029e0e3c2168fe30062349c65d819280630e3c2168fe303fe023c018801f0232045c25d8c131fcd03be01d80ef1de2096c2de45c58cfa3bf22dec03b1bee06a409245a387c612b401d8df71df2001c63081a3024a096c77883cb1de615ce1c7842d097e116c54b8458895b3be477a8d0d095a0f6c77b44ad800e109422c8d0d000e12b416f9236895b3be424ac3d91de111b621385ba85bf34342368eb90cd21a2433e8ee51a063bf407082b300fa1ca438982de88db001c63085a708da114c34184ad0dd511b62d3806100760eb456290f108da12542f544ad88b214441d642958712330425f4209879e06b47794125852a082409242959dee037414a8d0d095a3bd48f8872f1a961d44291c4a1029a3bea256c2d502490a560928ef7007637dc0b48e8702ae38c414a82d51de90a5606e804307fe0254397875121b9049677b803b1bee010c0038ef107ae2cb4686872f0e8e0f5477c8295209e04941818eb8852b00ec6fb81030529082677c8ef7000e0f6c104448f829e38c2225c1691d0d0ed60039144829b00ec6fb84a902990b560d682d51dee10940ad85c51d0d0b561c484391de60f3c6a58ef900aa13441d741ad800e06b416a8208835b001c77d81ad228a0ed20d6c389085a07fc01d8007097e137c27b81ad1dee48dc22c85d924aa0eb20d6c03b1bee001c21c8415035a38c4426844b0a9611042478e871b4606bc8b241ad807612a40d6900500aa0eba247c081007637dc003810303b6412418082ab0e9e30543968cdb1d0d0ed668682d503fe0e2400384bf1b9a234c87d83af075a3bdc03085db00e2176423942d5800e128477c83db1dee3edc27e8dcd28290b1e21285c4853b38c40e0c03b1bee43747ef8b9483734374718415b9de610940038c610372070468693dd08b6116477d815b04a7368c0e5c65f11f5070601d8df700ea037c0e087270ed6072c0ca81a31b46459c93e41cb884a001c22c85450aba07ec0e88efa838300ec6fb8075084a001c652927d08b60e2473286891a0506e677981f3007637dc72f8105032e072c0dc81c10ece1d6c0bf825324f907060f98ef30372343406f803b1bee397c0e58197084a001c13b81fa8373397c212803b000e4f7422c8efb0ac606e46d1804f0382028213ec03b1bee1d7486941b3858e06cc772425b8712)) (q (ReplayFast.packedGroup 6 0x112a00cc0091d0e05a480d80091d0e123c77c8ef1000e413c75c8119007637dc081806708fe00c477a8381009600247438087080201241d3804d00321c2438687130e9e1d249fd81291df608fc022404d80623bd41c08401007637dc23f804b00920e9c08180091d0e08f411d81290e861d2c3a6871327f60ec47e68efa809300ec6fb810300ce11fc0188ef50702012c0048e87010e1ecc3d787b10e261d34382874927f604a477d8239008b0ec47e6401780123a1c00b8153008a34345738ef2808b0024743814f002f011400b803b1bee38c40188ef51de60024743804d0e9e1f24396890300923bec2708e5f009e06540d78da300860262027c0091d0e077c0ed803b1bee040c0188ef50832021c0b48ef907960f3c7788ef7228e459c0b98ee515de368a024cef300623bd41c184191c62005c02783bf009a1d3c3e483eb0afe17b448184df0eaa1ea439685ad00123a1c00381e50092006c7718095014e3bbc0568e5f256a064a056c61f00623bd427190df0d860c2485540a7886e1be4a134095832a02546db8e5e812b06540048e87007637dc04581af1d06368c772804301b60252024cef300623bd41c184191c62005c02783bf009a1d3c3e483eb0afe240c3aa87a9008a00ec6fb810300d6021c0038efd24f618c42d886210c5e413c75c80490e12087c0538e5f03a6138c421879f00123a1c00380ad06923a5c1aa830d08520d6c8c98b36815b0d4477740a786723bbc0ec8350809b00c477a8ef31c62005c1c18419008a00ec6fb810300d6021c00386990216523477d8e5f1dde413c75c8049009a0fac3e5870b043a1b22026c007011639d4018804c809f00ec6fb810300623bd41c18419000e1ed43dc87c91fbe0fac34c810b291a3bec72f8eef011639d4026c33924f5011601d8df71a1a005c718810300623bd477983830832002474380871a960f4c77c85c71dfa011477d81db0d321d3c3ab87c90f7a0fac1df927b0c62412407080d71dca0a3c6d1404580123a1c00380a4802f3bcc00b8ef124fa0024743816901d5005e71880171dee3bcc0048e87000e01146d1804d1a1a029477d81db009e036c8a38ee4814b1584a0a404f809a343401d8df7020600c477a841900d6021c003830120921d448a380f71dca116c719842b1df9013657380d7007637dc08180311dea10640048e87010e001c2b48457282a3bec0ed80f72091011671880171dee3bcc0048e8718c2459c0dd901b1a1a0f4c77c85690089005e0188ef51de6002474383ff07fa368c778805b107a20cc0ca8e5f002e038c6868169028d005e0e9803b1bee040c77980091d0e00c477a80170e9e1d443ad8aed02fe0aac2708efb03ca39ec21b8efd05660ae408b8ee4802f074c01d83011bed002600b81131b46002403290ac8013002400b8ef70a96039c0188ef508360744043803b1bee01340d290e8809b0134778804f1c62029c1348efd0566029477240a7802e3bdc7798d4b079e057a052c0170226368c15c8116809f00ec6fb81030012005c77b854b01ce07440fe87690ea21a62026c0170226368c77b83d72159005e052804d002e3bc400480311dea00ec6fb804f1b4603642008cdb0e5e1cac3a880a921ba03ba027c0a5009a005c00481d100623bd401d8df7014e3bcc0278aed0ea202b2053c0a5009a00c477a80090836074404384a9029a38c47ef8067014e02d207ec4010f8d02b693e81570371029e06f90ac814b00c477a80171de2002401d8df7000e3be40528e5f0116056c0f383cb1de6109c0698a911df2005c77880311dea00ec6fb8009014a397c1ec8d0d02b6029c26f811503e6050a053cef900623bd400480171de2106c1ec8d0d0702001c63082e90fe60f2c3e483e91de6100421390fb04a6116a052c105032e13848728cbd1185013600b80fd1c62013405284a924f902960f9803b02f1013607e8e31007637dc0268105030a397a026c0fd1c62049477290db1d7202b405380171de200240e880311dea00ec6fb8007014a3b8c15b82b9043a3bbc77e804d0f0a19e43b5808b011215146c481fa814b03f471881251dca0aac00b8ef1011a029477e82bf1dde07b44208ef30796057e0ab8ef8814b00c477a8009083600ec6fb80a50cf2079c2a28e5f032e2d82092c00705620ab41598eef1dc63bf4046878481fb00ec6fb90dd01fa34340e0811881fb1d443b480a7002e00240e8800700ea49f4213845d01ef1a2433e80fc802f07cc01d8017203605ba00bc12500623bd4004841b03a2021c01d8df718c2406c6868065007a037c0af8e5f0116079c07b8ef90952062477984df070604540b98f25192a2bb42a287b7077e16b400b845721ee177c2df40f780ca00c477a80090836074404380070a9211b407b8c94831312a4779901b02be397c0c280311dea0e0c80d8d0d01be01940928009083607440438c9515da1ce43a085450f6e1f243fc83bf07da149431785c508ad06160f381738116001c15580d308563bf415f82b90d923bba0afcd0d01be00ec6fb812500623bd400481d109c2447c4614125807637dc0ca81a322ce368a004cefb024a00c477a800908323bcc258815b807607cc0b94009824a3bec0f98009030a3bda004c0091dfa049477c8bcb1a1a056c80d8ef082b7002477e81251df22f2c6868efb07963bcc8758da30962) (q (ReplayFast.packedGroup 6 0x151410a801d00e2169c05480bd01b619f4344859f02e644a42ec85df0c321acc0a69229244a32d46bd8369005240e404b831706260c643578d5321a205c20a6c0651e123a2c773814d1e2106260328f771efa3cc47528f7f01ca05360e880fd856645ac06e40db817a02a403280710b4e007410a86190cd203f406d80c90d162384860814d1eee3cc477f8ea5010e09bc15781d1204d053647080c9008205341eb8f3b1f163abc13782af010e0744792414d87ae3c2a06dc0a900e2169c2ec867f051a291406d8ccf1e160f5c77f40db842a01c42d380a91296007407e81d101b503f67be83d71f25036e10a80a900e2169c4a580a900ca151405e807105320a346ba801d0cfe036c10a8c0f100e03763b290d481b7359c0648f92817b0074007847c8153003c30c9223042a05cc67f801d1aaa074403885a71a86176433485451a9e036c04380a90d1219fc1468299148a35446ab8d1d1962249c68880dd05720532054c01d02e6036c6a780710b4e350c6aa821519fe186433485451a4a039405e8d510d160ff486084511a221f6403482af015102f603881731a9e085467f80e5017a17642ef856306a5011e0e89039008d02f610a817319fe00746aa81d10b4e350c89485450ae215b422a8513193e011e658804701fa066466380bd19dd025e6dd8f5715123a6c7ae8f291e96106c0e88096830b0d1c5644181942e27cc1f389d682e7007410a817321b2436c2b8816d24cd05ce0b986190d12525a0b9c01d042a396a017c5a70cca2c52015c2f50655007600e82150bb214cc017802b02e500be10a800f0c3215641bc80a70d1500ae33e90b8803b1864359802d003a00ac01780b71f921bac89f8fc30aae0ebc2ec92cf016505fe01480b7011a1c0a0b9c6190d161564982415f833e18bc57a415b98ca2a620a7d0ff02d620020a6c0690e2904de8998fc1026d051e2bf88170b6904de1c985aa825316142d541258ace04a206dcd550836353a007c00f16ee1acc06d850b2359036e00780db08a614bc12e836f1cb5036e2c18619258e2c6c2d5400f8d6618649f085830c86036c007812507e6008c0508b16801f003c2ec80db03fe160c32186b30c324f8422a8cd3026e4b1c58b88fb09a643fa09bc50b0a4e15ba007c0db0b06190ca3f82130bb207fc2c1864312da468c3228607001e305409b90bf1d4e0d120a1c35906f104a62ad887c824b1acc6cc41198d6616ca08bd28d286616da089c6eb0d420cf2087c2a50672070a082cfcb26ad02b6082945d021e067c2c180131a72468c30f811315e602b4164942f097e1a9c8a185192271044ea2e810f033e04461ad8b2e815b51742c18615020a2b1c0568ab915a63aec0759008821f02b40878ebb0bda1b7c42587e915a62ae40828ac708ca2aa4817935f267e2bca087c5ed020a5174359902f25662bcc35c8071015a2ae4563846511ce1b6c4258245048e1fa441084e51d26146457285810da244541e1847122710416a2e810515a6142c3c44105821e4e04082410f815a2ae426386df10a6201442587d1155226bc1cf84410217415ca074105815a2ae426386df10a620149808aa881ef160c0098245048e28e41f893fe81e70a041ab834081df11bc8eb40eb88ca120a073d127033d02b647386b51ffe004411b80ad15ba08148668ae5224e1b4c17a91a70c2232fc0cf822527fe15e41c5805d12d63e5a071c61f17d502b60568ad31552132c7ff86df10a6201447b851910961f442308441135e069c20483e3117e40bc06dc2892219035e901819e815b02b456e81f5002902b603885110d6a13342d486ea8133449c00a409586924b52027c6232641013612880068093023404786170c1d00ee04f82a48033013401d8b01009e128c00c82ed0c360124151944d008900665298b011562013c5c18095170215dc01d80191a361b1440487fb06b6497c3bc40959602013c251803b0666001c3808264809f00ec02785db1701013e59e803b009e2e1c22b84430b2638441d683331e9d013e2ee803a80930124026c3310075012658084a3196a00ec022c333000d00ee01d8049170100ee5c48a53167a00ec5808ab1008a2e2c35e86db10a20d1c40d871913ba4fac5c290a9170617640128b86808b2ac4022804917024fac7554049807600545c4404597122e1455880450d4e1b2c6768b8304f2351c5c390451d5501161ad86fd266210dc49294811e6e0de40228b8300762e245c28b0114a60bbc7b58b86808b084432d403b9712449c5c2803b06aa4414558834713ba0c943599495170241142bc8e91171500ee5c28307123e248c5c3803b171640649c7862310a2450c7d6871903ba0ac4336841501d2455a01dc925199a0d747f086cf15620d1c4ee82f5266e420c18e8f788063143c4ba401997062e2c48f8923170e18a400c8b89219a3eb48a4901926262db40ee8851055e09ac6ee401994a6524c5c1928103020cbc2518b00802f099c36592c080131aec638400780623bdc00b80071de2006468680091d0e0f644278ef88063001c778801901e5001e01d8df700323434032801700123a1c0188ef5010e09a477e80071dee038c02284a109523bec718814d0206076c3a891ed20760acc777836f1dc901160038ef700320442003c019002e001c21390fb05be116a00cc3b51de2006477b810f0012) (ReplayFast.packedGroup 6 0x18c0cf86170cd223542c180e715aa0114197825715ae032c314921906920dda022c063033e039c56a8a29151e391c02240e7818e214476640c7818e2b5406b8acf01c600545668a8f0d7a206c031819f0cd22fac9f5861f14520944766913d10921a543ce830d0692098a06bc063033e2b540718015159a387406b40e380c6039a063caa1018e2b34031819f0b061c643ea8617114a0e7c2ed8019159e283c07e40c79542018c0cf86170e321f544079293074215d44524063818e04240718acd018e1b5c03140e3818e469c14282f501c6176c56a85810d66235403882472859038e06380e302130cc456a40e3959e031c90d8d46818f28a455080e3159a042456a8a8f1ed62b3c92b88510e3200940638ad68213038c56681090e022a8454785ed0cd2176c56782650886115c51486211ede094478b83e70cba14d455f41099542038c566861d261e2afc1f380e3159a2a3c2ed8acf1ede28a207ec55f15ad038e00a93c881bb1764566404584a2011206bc0d70bb22b4a06bcad70d721b6c42887191542009493880e3033d031e2ec8ad30d964624938406395aa2a8403180d715ae1ae40638099033d035e666861f002208dc8668acf2906469c655819e80c72a8406b87bb159e0e8403140d781ae067c2bc8ad515ae2cec74840c795a6031c30f8623199a2b5a06bc09915a9018e0318ad4818f15e42f686db0bea035a026c04d038d02f6173838c80570d5401540af81ee2d02035c251000e330c167404b8c524c4a021c043009632ba023c443163e0e84943840c807308fc531401da89a408c151400f8d6618645018215001e17648948047017a01c4695801d1b3a067c1a391a51c6e27bc50c8a0d13c60d244e084651f5a13242d78676803b003c00e85d9017a34ac23e85df00d605fc0238071007208542d383b902e61864123930905da46947918d9f02860d5c64f8edb049615c40b28bfe80d7007410a92e906b619c201cd2b3017a44a42ec85df005200e44e489e113b630644f440398bbe00a405e80710b3e169c02391290bb2007410a80390fc6214c80c8a13028a404201cc039073e0ee44ec898d13a213248088851103642a432689b4807301ac0578039220e272a057c145222d01ae88389ec807301ac1dc85450afe18bc05788831102264426483bd077640442438481203a21bc425885108c604240ee88211036148474985f7215216dc3fa83e3044226e43858dd30daa00e46b940af87ce02bc8df8e92817b44a42ec85df003a085400781c7017a1bb401480c7142e275c4f389f303020e7c7498823104e1f7c3eb80ae818f003c2ef80bd0bb244a40e380dd03ea3f4c07e8b7d14b6031c58540fd873e0614317857f07ce3a4c95880fd104e067420540fd87ce38048fc8e9281bb44a42ef8b4516a611942ec81c7017a003c5b5862f0afe293c35f8aab01ba2bf412882f32155037602383b9003a193205ec0bd0bbe00a406dca1f068e2bd205ec21520ba19f429840afa746421c21c84c30ae102a635f80978c5e051a023c215003a011c04b86891cb5025e04b85d92252177c0b982150c321acc3458cd308a604dc899905d006600a4868897302e2045409f80f3045d025e00e82150cfa396a023c01d001e011c20783f7015e19f42e880c908223e4a023c5df0bb2025c0e3912902e6007410a800f008e19fc33e80a90ae202f40438d3b01b6332406e8875100237d40cb815902ca09bc157825119be379466340dd8bb24304434941281b7169c9b0941310f102f610a8173008e19fc0548619001e49b433e80970bb2177c00e85451e72353c7568f8d1f16065c1eb80fd1eee3c242d3826f055e3b5c462803f1e49011e10a8047003a396a023c5df0bb2025c0e3912902e6007410a800f0a8a10e495486890152011c03280db1e723cfc74a8f41010e34ec0cb80bd24523b9c4398251057a169c794873b22a205643a881651c72113470140bd810e3d0479f80651af63c7464a85f1032a2dac5de8b9909c20e7c3df80bd1cd1036e0238065042a05cc34480a9001e4aa404b85d90bbe007433480db1d5a3acc75a80871a76065c159827104de1cfc73f8e8b0fee407c9148ea31d1e1bbc31d40db808e003c95480970bb2177c00e80dd1f1a34ec138826f1dba3c3c06d8f5c81bb011c032821502e61a24054800f2552177c04b85d9038e15140cb80dd1f1e0acc07e8f0904de231453f80b50c5e44da07ed2291e3e242c3b590d481bb01942a28d3b04e209bc07e8edf1e223d7c06dc32d1969011e10a81730d1202a400792a90872025c89485d90bbe00742a28cff1aaa355c6a78d25032e0acc04380db219617c468e922910f234442d380691a8643a40ca804681b7021c6aa8b6b12f62ef45cc90e909c20e7c0ca8cef0f7e02f608a8f328153037467f80e51a49025e00e8215015202f406d867d0d1202bc04b80dd81c2037c74a40af815e106c2118f8e815f3e3420e8f98812f1acc03880bd01b6066434480a900ca176400e82150a8a02bc04b8eb31e1e3cfc80f8f73039e422406e40af8d6601c405e80db033202a42a28215003a169c33e868903120104334814d015e065c1718f3e8333020404380831b8e39c481c81b721c10536168814d057a3d020cbc2150c321acc0e881d703b6395c71393e102290536032880705a21d9486a8e94812f))))) (q (q (q (ReplayFast.packedGroup 6 0x208410691850fd2020c0438217224e524449f916f1ffe24b210bc84b041a20848c291271b4908364258219042e212c10c86b30fd2449c6d0821f129e280c106421fa24e1f440438081043b45ec48b421790421fa4083807f0106021c0428d47042e46540d5861f199a23cc17a91a706aa0a148eb896112660d1c8b7889d1222251210cc821224e257410b919519ae25a210bc107010e02148764213a49a45cc8c2420d8106021c49f916f09d224b428c8776841318a4310898083e345bc49441ed88ea016a087c0e70025041e0f68707021e041c44c410f83da01fc0f8810f12fa4f8c34e81ff9a7207ee30b82890af5043e0f8834903da144c1078087010a0d6c1ac835506ae261448286c11da2260c8d6861b05da1a840878edb013a4a5c028868a83e323b40f68513041e02140f88985234a1e244c188c512c608fc0fb897712f907de8cf93e283e307b4289807f052e083441593e083db4bd40f6835b11da0d1c0ff889883db4bd44768087010607b40f892f5128207dc498916f0fde219c4c281fb064e241436086f10c3e39741a483471132081c93491a512fa46a44c141ff83da07c497a8207010e020c4a081f7126245bc3f687d50102469448e917b130507ee0f681f125ea250428c851b266a26120fbd2f511da0a5c27c8347113107c697a895683db4bd40f8897d020e226428789570a6a020c043818b01e6082c0f68983235a14143508c4719d210bc66a41ed930a07b448e41f1820e226403f8f1503160a2446691cd10e2016476141ed810e0204042919922f5041e1a388ec818b0cb4083401b85da186c345801b0e05030e046808f0186031461941e7828209220f2c20b01e616320f1c3c30bd107763608d2e83b33f1415141d7899e48ba0e9cfff03831b3499a835b0a76150429f933d06ca3cdc6de821125d105c684582a8828300d430b8591050e06ea07ec61b05da2be202dc47927fd015602a81c105ea016c46e83c30daa119c35a8fd7248232fc1c5887a80b746e446e84330d6a4b641e3405580aa13447ff814105ea1b5423386b5231a124c09886e9215e207407e8231123501568dc88dd086613440a081c105ea119c8789451158a0e1c571891b27fe509437485cf00b6015449782a91b9605c20e5c2ed0bd5070617a8dfb028213444d641bb8c162a54307401f803e01849718499032506e661486ea81eb079407a41b5844e08948ef8fea83673c8419f41afa89a330c15141ad8b4e01843c685e4834f08fc1d283050f2e1e644078484833b0d2424541998552014c4234197832e3dfc1e98d4c832f0f2c1ec8d5683131f5c41440ad868e02b20c2c347026d0606870801082ff03142c5873c82e7160c6e189a70c0a16620b3d24d033d051e2e58cb4828b0e844cf41258aca0492065ca31201e051c0a280ca828f032c46081471482053617a86cf0e39051e54180cb028e0c1c00a801106b629c48af8789051a06d41a040cb950a032c97a8a8314e2051c08e8a312032212c59d81e281972a140a3811d14624fac53e814d14820bcc3608167046e45543c987e727d629f430e8a4d019629ac30184f914c24da452c4167a7d629f430e80cb149a29ac0388a830bb6180c27c8a7714c229642bf851b08ca0f9c897414d949a032c5359491066229845a38a82828f051c810814d09b62a0a0a6c14d028e408400a8d8b14e1053652682f5028e408428a8467277a401436a92ff09322a0c26185750dbe212c405929314e21224038414794624bd454180cb14b20d1c4cc8d6b028e290436f884b0fd25244882912714c205ec53e93651499051e06592f5150635ac51883471332051c54280cb0d7a1b74429880514d6293452388f71fde146468f8a60828f032c35e86dd10a6201453586cd149a4dcc47b4145a14a26641ad9232815f1af49bd404392da02ba01ec03d0085029607d80a4825f14540974137815a2bc2084c6d10ee900fe01f90c681fb11c41c840e78b1217fa071c0bb042d032e51880cb25ea2a0a06ec33309ba1d62065d00f041e144c3c48a71255e0052031c0630bbe00141a380cb13fd035e2d391650379018e2ec80c701ae1aec002806301ba1ff2031c0c701ae1aec002806301bb0d2406589bb289e48ec9aa4063818e035c35d806305da001405c91a522be05ac0ae81671376513c038878905e622141769245048e09142d3923b1516343c9aa8311003219f46f98d0903b213247898eed1b5a3c0c78d841d1aed035e06389f901970bb48af835b05a5031e1a38004808b15fc9254005a5ea2b540028ad3008a031c00a80dc808b28a497a8ad5159e1aec0638015159a035c0088245048e00145698a8f04a2011403188d50b4e032c8d287fd02d605740b38d0f151643ec9a7878e81af4bd456a800515a64c1428a8603169a1c6c0fb40cb86924bd456a80c7002a2b3400885a7159e28a45478251000a2b4c03182ed0c36032c15290eb2072464c68787890c3e130c80e84d115ae14d428b40cb86924bd456a835b05122b5c7a9819e818f00143bf8ad280c732d47d288de808b02e42a98006800b001456792f501ad00160228acd0196018c0cf940111aa0014362828926620d6c5578e53036e0d02002c0450b5a031c4328063033e185c3348ad70c5248641a48289233a001417d82e51a59032e56a80e3002901162d680c710ca) (ReplayFast.packedGroup 6 0x16ac35486eb19e2145c268849681fb0bbc16985a722ce06f206bc0fd0b4e06f433e82ef05a6176430e80d7115e506a07ec1ad0c3a0bbc169801b248a003c35989b301fa05b40b090eb037a091c375814f9516145a07ec1ad0c3a0bb417780a70bb203f4166867d2452003c00d814f086a0a24333414f85da19a46fa90ff1992053c03481591a020abc8d28cdd067230ec6b48875019208620d6c61d05da0bbc05385d901fa19f416980b926120ce419a8aa7058a501c21a80d710022b440cbd0eb037903f616685fd145d029e007801b05de0bb430e86b311be0a9487585d905a6169c64f903928361bac345910d0a2e345c26890fe8037180c30e86b30dd60bbc176801b24b21c0c14a85d90086506a00dc0fd0bb211bc177801b0672187417680a70a1217f43039426814f010c05340fd8c06187435986eb0036433c1a4800f25d60bbc92291930bb2177c21c8043066a1dfc10b8339050a018c58c851920b6238c0de81ad048e167c23b86b7095e03f426584c51ac6065a07ed0551fe2036a00dc603001e03f400d82cd1522464a00dc60301fa469405c82ef05da003c30e85d9052e1a2c00d88ad0a7a077c3038b188037003c30180b9234a0a5c14e821100350a7630e82ed001e02e48d282970d1605ac2ec82ef248a0a740219406853b054425c80d2852f03ec05290fb1bc50a56176906311bd0a1e15a8c1e843b03a420a821c850720847d5903284ff1dac05a4129875204a213ec46b21ad08d64b08245046906de369858103ea2fe435982f500e2091423b81b684f720048688d1484ef169437540c580aa0312135c4cb003107d61238070818b07d436f84c320321b5c062935884cf1acc19140179d02005c22f85e8802f18748578fb90c3a0d7c85786a70d421ab400b826704d60cd4998827706f2084407a42778c3a1a9c998835f215e09c61758dbc84d7187435686a106be005c1338659215e1a9c15182eb1881099e85786ab0d4e1bf42eb86fb066a0d84219869080ff01fc87e426580fe325212ec07f057500fe03f803e84b701fc81f425780fe0e12129c07f21d1003603f800c847b01fca10409380fe024a11dc07f1a6d08e603f8714846301fc754422f80fe4122112c07f0e8102d603f80b4844301fc403421f80fe1cea10ec07f0e7d086603f9046842701fc81441af996a06ba106d17f038d08261ec8d18822f094408b4199a1d606620fbcac3068e27b20f8c2510dc2001a0d8c279135502161ad80851c3a098a014c1b114ca4bd45e286df1096202c0148bb5159608fc9268099177d00a697a8bc503621b7c4a186b315960d1c4fa861d00524f845e18b55049e2eaa0dbc32d234e0d5448684e6836346045e284c916fe3ffc13d89f483570e3c1cb85d68347068c6d3418d82e2359208dc5a7073104464d08a32820f1b142cb40ef830e046a05ed33d0319021e50d8a170c46287a042c35b155e0a246e29269013a0d040f5865481070a244a8408180860b2203fc10700fe1b6c08386bb03561ae435e868f0102020c0438085064e23e4484906b06b614648a584ed0c3e193c9cd89008103041c05e80810d7a1ae429a8908817b041c03f8111017a3b3417a80ef035504460838099020e01fc80c86d911e6232c4c0823f0425020603f8080817b041c03f90190db225a2040c6db020d01fe4258821022202f40db81b1104201fc8c28107002a524404c8da480ff01fc04180870102021446c8347111a143c0c582970dd6304476a86a1188e310c21793cb1e420a4c71641b190961fa40838083010e07dc10481b1002a07c449b41b1810e020489391a7220a0d54149828d197e18441bc900703be30840d881928413212c3f48821020e082410c820d002908660418085126e25744898faf0d264922106c1f7220a32fc71b822d0581082630984f9224e041c00a821e83ef004408341b7820e257c04c8978817b212c3e881b703ee083410482ef041a010c08380710c3202f464f90390bb2506a05ec6b30c321bac0218217017a35e210bc4ef08f902f630c82ed054a02f4106810700e21acc375807f067213dc19d818f03222c0c3fe86c701a6035c1e086a4841b1724083420990961fa400780630412020c04388d109d2146c28c933511e508263e8808701020d1c8cd887e83ef239430e86b3010e02041a3889327c224648cd8952836f041c089c07106aa469c1468e8c8223212c083820d002a085c0fb811302221fa43e88087010206dc49f852b043906de041808722de074c49641139b4201fc4ae835b155e0a243258341036e044a0fbc84b042e041c00a88491f561f440438081041223f44ae89690d7a0a2410f8219069207dc4a4917b122508663798ec50431087e446834711b1086630f93390355082642587d1041246c4467420984121acc08380151096085c6d087d1010e020410c93e127d6087610e894e8433187c4288719068e19b4221887e82e70a240b942098412041c00a884b042e368410c82208413212c10b8851103615d42c18581120206ac104913d11790866359821927c2087a110cbeb033d086642587d1010e020410c917b0441087e1a3821e8443468c48b421f97d6224210ccbeb129d085e08380151042021c04291c70bf64d0c8ca86930356187c66c896911e6187435987e90106021c2758945068e4b9c44e420d9096)) (q (ReplayFast.packedGroup 6 0x27bc5f5861f1396462c36d406f80ae08144f5801b13e203e401489b90d7a1b6c4288719004a272a02bd127066227bc4f9805f01f2015c014405f80be26944f580f9013200a44f786b90af2430c4c8405f818a212c40583471582026459d816680af03144248fab1096208417a91b3036e07da020d44d22fd003600681f10dca525ca4c800c807f022c04780c120d100360068041096200fa020c05f00f60f64020403f80be01ec1ec86b30d6a015c170806f075a30e4006856118a2073410c867d19220acc070843309861a6c293895b1912107411d8231007e318c183814718b901be0f886e500dd015e02f807b07a6130c00682e103e21a6c372869f00fa12f402b806f8d1609a4a4540578d36017c26186b50d3e003403d83d300fa12f403786b307b20b841d690fb185603c402b80a480fb01bc2588c2d029631f203dc07b04a22fca03dc1f117f60b8403d805f098604d433e8c0d0566019c00684290d36037c2a285610406149c5fb895b01ca0734602841d01263f44129810100fa2fd206fc05f0c12300435986b10d6a057478040a583e21acc372849c80af07c437280571dd501ee02f82e103e21b943458c07079e0f5460182691801017e02f8bfd00be302400680a51806182460083c9180e12945f982e10cfa303421081f117f60acc0b5816517ee038c5f8405f8d661ad402f807b014a0eb464640a58942003203dc05f001a07c403d84a118e901ee02f83d700f600342508c9a80f703841eb800d00be10cc032851905c21a6c05284a118aa19f42588ca1187e0acc0e6807b0a8a080c293895b193210747e8809304ca3124080807d832a064a03dc6b30d621ad403d8f0080bf003428c86b30d621ad41d6805f00820f5c1e68f011926157403dcf491191010635986b5075a017c00682e103e209fc6398c87014a19f46288c91094a0acc2108c39012631ec081807c801b1acc35a800d00f601041d6805f8c8e0f6438b404181be0b840d4800d00f6182402f842700821acc35890a2808319a434d869f078e12ec2e5804107b201bc0a58c2a8083323463480411e19037e03d81f10d661ad463a83ad043101ee35a86b3075a134c00682e10352017c03d817902d607c4359869b0d621ad434f86e302b205940d180df03a23c0454890fb01e2004433e92cb037231e462f8c35184e108c64e810300c506e602086b30d6a4b2c119826f184a211460b41a380ca07c46278c311846038433e81db060231643a882b30846087a0bcc16b18a207440f88c7301c21a6c34f84d30dc6056487d8165187203c46158c1d21ba1d340d1407d82ca30aa03dc00d03520b840f88c770d661ac403d826f0bce31ac2e5827d192d01ee0f88c770cfa328c15986690c12323c020807a80bf01f400686b30d6a017c1d68c7b079a12a463e405f8372003435986b519020f641e98c7b18fa017c0bc41b9801a01f435986b502a632041ec8de080f7038403d407d835200341708c8303e230dc63781db0cfa3214159842300ca07c463780e104421c8405a8fdf0dce1b9403e83010476316c0dc81fd000d09f635986b5079a0eb4647400d8d361a7c12884bb04a2302c0d48bf317fa076c03381f117f60b840b5816517ee2fc418087510cfa3034211800c84a32ff40ac814b181201bc5f841a9850a07c417086e50d1609f414a8251053a326c25481a8853b07c417086e50d1609f414a82510d361a7c1eb829d04d212dc0d4c15903510a7664684a904fd0a5661e888704d2365a142c27d04a22fcc7678c0884ff321c64583d1180109f609a82e103e21b9434586b30d62221c135c5c30bcd094634d869f0986094409a84ba84a3094461e826b00de30ba135c14b18fd094635986b507b60f549dd421983e22fec1ec8c728413296c1d28a4e83fb017477041f185da0b8202fc05f212d06a663f83d118f9042e220839f0352121c3f087dd0faa1ffc08541a9888206940d4940f239610320d7c1af03e101ae2d6806a82e74fac0b941b1a71e188c6568fb505ae06c20fdc6231046218c72141df83f6162469c41ad86c60bd499b8b3e82bf0bec6bf415d899209aa083c7890bd503d697480d786b63eec1ad933d0422081c75b80f50d4e33b442b80d321de035c08340f586b64cf499886fd06ca03d20a7c27f03f903f687590db24b103e61ad933d0d9a520406d8f3722be0702071c1030125036e99986fe81af3b1c8c940ad815a281a054c37f06be0d6c835933d01c614da053c35b202d018e0ed822e80371dfc06b9193035a091c07e89b305de0b4c007801b248a187435986eb00c602e48d2816b02ba053a04bc4cb098a2df2031c0a70512029c00d82ef05a60d2430e86b30dd6035c8c981ad21b2167c11b80fd136610e42ec92290bbe09e40078063248a0cd4968851712c21abc35b81df1ff221ec87a84d104fa04741dc80971fee02a451d8e17148502a605482f322aa1e4c3cd8fab0f3a215472e830d20322b62054ca33144e132c3d54097812e1b6c425885110921e54410881b1f5602a48aa819f01b642a472e8ac281b700a457488ab155902a626580a909e22a6a054cfef162202a45894097838e036c59880971671036e12880db04320824317815f1e8603e2104c2091e0d086678c8f1b0c5e3d0a0efd0fb04fa21ea0d6c0d7232603f417782d3001e006c30e86b3037a) (q (ReplayFast.packedGroup 6 0x9ea070c06f046e1b7c4258097001a0094037859f0b4e134c36f8853100a1b5c0258347023a038c07590790aaa038428c84390892081c0a98801112a127c25390131fae0bf412381090bd103ae08e81f301d5038e08e802500de169c02580e301d705bc25484571001038e006806f01f200942cf85a700961b5c1038211040227f450088890bd21b441238245020a3d644fd83c31a46013a070c16f095233ea06fc06f0b4a009205ec443073e1dec04c90a70f890296075802081330e7c9cf4097827640b2044c09700de022486d8053004a496c04c816102da169c545409995a248e204bc06f048a0092044c06f004a169c006806f004a02242888276812708441008f2101790226044804b0dae115c26881e301650226025845700de009487a84d1025a24ac05984bf162a022492d8c571e7a36e4265890e80ff03e480c822b0db501ee00686ea80df01c4012406b868e06948d080048097006c012c06f002a0094035804b099620b2025c0f9002a417c00a83472012214c402884b0fa21e540088237137a27dc4e79155088223dca07811d1fde147c0108e2113be0e8c091804a80d70094037801501f201ac03d8b2880fb062c010407b81f22f247d38853100a212c3ee879509961b5c0088b65046e503c8aa81f3023a01ec9788079171d01ae01286d700f60574035407b845a17aa035c00d004a40244248fab10961f7400a945d0c3601ac9738b57003201e63bd8020804b00340128513041e01bc36b80792032212c3ca91ad00fa047403f8cad00f62c9203fc00d023a4f8c00a807b164501f60068513041e06048a9407b9676455203cc025002a03e403b8be116ca003407c801516521af49f186db10961f743e88bdd0a26083c91884431e8a0b5c83a80790042062c10584f31e4101e622193a30ef60e6c0978b8e80ef003432f402580de005407c905f00ee01bc1a3800d002a281480c884b10a21c6403c8511139e00948d68a0680f300344ef87dd140a273c012877b140e00848a08217235901de006806f002a03e430b82dd1406008482f86b900ee277c9b789ce80ef0d1c037d45d002a01bc00680f9002a2b8480c884b0fba186c501802115461dec3a28ab280df03e4570901910923eac00284cb00de26a4176861b059600849758ab302162a8a037c005099603e4570806b801a0bb430d82cb25ce0082020c61507f60102010d2f50041015e311819e80730d3c3d4821c8043008401c809900de01ac01c8021002a0314425880b00ae004411b924d17762d3c116817d16f101be03580390042005402b85f9158d01ae334868d004100a635c86db10923eac3158853100a1e74428871910961e5422484cb22aa41fc7a287a30aaa18b437780e3015d0086010861d00ae00a400693e0805300e407c802900de4064428871900d6006c03b8b49169e095498f4077807203e4014806f2032214438c806b00ee00945d2407780de01ac01c80f900524064428871926c624f4429880500ae06547ff8e6304b501be9f5805680d7003401c801b158e015c5a88071046e187407c80290d72406442588530fa220149f08ba71b162dec263902d0246095447b940f073e147c025c84508190086006803901f200a402b80210a26083c9f18baf195a46b45d84021974600e407c80290d7201ac5d886db10a21c640108baf26c62d2a010c03901f200a449c80570c2e0a249ea8083175a00847fa804a80d700345d189351272297c01c80f900521ae402b861b235a0bb4116801116962dd411b84c70dba21243ce806b175e49b45608611205a0ecc17f811f02461dfc587915f06923eb470b9355247a18cc31a851f049a01fc1178199073a0f9403c8d4480d7003411491ac806b40644248fab10a21c6435c893b271e4c7c9c2834d069608f2010c591006a008401c80f90052015c04c828b03aa2eb41a4878b1762184c0dd4039959201ac5d9803916a601ac5d983a100de2f042218145154a16e416b809119ee2ef431180f5005101be0068b5300d62ecc1d08ac900ae197c30d82ed045a2ea45be809708821f9408e82070b72024412581be80d7003402b93eb00362f045de806b0c462d4c30e93e117521114531931f106e20e441f87d10fba1f044028fff16fa025c1cf8e1b1b920f8420684870a3e01dc422406b801a187402b93e11752006c5e0802909f20d6c06b86cd012e0de437e933105ae187c28c867280bf187c314820c80af015c1a3805f1582006c563806b159203e401486b90db6214438c806f033e2fac30f9271153d01be0378057068e017c560806b159203e401486b900362b1c36d88491f56188c91f8cad265a50d4561836d0a3208040a88211275602f2037c057068e017c560801b158e01ac56480f90052130c037819f0afa015c1a3805f1582006c563806b159203e4014816b195901be01486b9158e2fac30f8dfd153d01ae30e8331245e176c5468a27035e2b0a02fc057068e017c97a8ac880bf164c02f820480af01bc4f98333134a015c03789f300f627ac03589ed132208fc2ee89f100fa0d241ba82d7028a272a03ec9a500de27cc02b807b13d601ac4f685dd13e2264411f89b91d0200a436093a913de185c144917f0c3e2a944e5406b93722644199806a80f748bc4dc89910bb627b4370806a80df015c4dc86bd040a27ac00d89f100de) (ReplayFast.packedGroup 6 0x1dc1a38a1d1432271c4f4802b87ce495c42587d10131005651f8aac802300040388247048a004436a800105ea06dc093802a8023000491882f50ec204ac077400b8016406442587dd0002003c30e813b004244fc0088015033e0d1c3bd89d2802b000430e800f2032212c005813b004244fc00887dd002a0d1c6ad877b13a90056000800f0dae356c09b4011a032212c41086d7172200441a3813703622a72008d019109620844f281b11391002e3008001800203e4027801511e900060278001002a4092000c04f002a1b5c00580c51ab60002005c0010022009403681251c6d0006012877f203221247d588510e321ae40278015006a02940128307015a18ac996938f263e24ec28f82db05b200044458038800340644288781002a0d1c1a787a50f4e1dc405a806900ca0004005824304e902b60278015015903160c28a06814b013c00a882c809f4d9c0124035806a031c9f5804f01f23fda01ac04f006a03e45404035814a022406288510e32031c0b1801b0196013c01a909f01f229ea052c0c70036032c027803501f2029451a88c7098e0d1c36f824f14a1029602780f914b9013e01a80c701ee010c00d80cb014a132c224804f14ae015404440f7818e1ae401a80210a36006c3d180ca814b031c30e8035098e402407b85830086029207bc0f7018e00d4263900910a6201442887190036032c0b488bb04b6292a0b4c6b9006a131c80488491f56031c00d80cb0c56214438c9363265a4c7c49d938f1152147c22782b1042503de0638071006a131c80488510e320d1c0b488a31446008407b801b033e4d8c0654169898e4024429880510961fa43ee8314818f05b400a80c701f229d2063c0c7006a4024429880502d20084287818b270221742a8834903e60d040e18293002105a6063900910a620144248fab10961fa43ee8015149222d401a851b1fde3dc446d885d1b9210ec22381cf057e032c05a87531ffa08b452a40c7806a00542638fff14a900d60ba8169006a003c14d4035806a449c8d38355018e03e40658169133a264c6ad8996818f00d4008828d0c82031a0bac16902db00542d04169a6ce00d60b6800514460054515800f0196288435e80f9146a227c0448a2502d200d40cf416d802a05b453380770b4105b61a380f90036032c0b6807727d622c451e8a6f006a29a20b6c01b019603e44ce887713161ae4044898d131e05a401a899682d3160c8d1861f2179005600a877f06cd05362808020828f347c010414188f626c206ecb3516624c9457e40778c02037403b85ea825b08dc008804d0a8e08fc104404d82822b7c622804d029a051c0b4861b025905a60a689cc809b01345ec414d8a6a0bbc4b2808517b62f7c56f8021068e28240a68b6301ae2c9c97482eb05ca29cc87381c71b7a41aa0a0cadf188a143c237818b236e47ec01881e5270504b65f18bc702da2d8c0968021139a08b49c48b8c809b29cc4b29127164e233430b80310512079c0a093d5013e00ec83d80830a3a0dac02641478a26051c0368bdf17b605a45f193d7164e1b04269878705f209020b7c4d1226105b62a285191a3e088a0b4c35b12ca14ac7dc80a900422c9c0e38b6301ae46945ef808517b6439c53941678c3604b20b1cbf905ea08d48eb416185660af4139400d801a07620a9c00d1525054600683b6821300340844147801a4f8a0a2c00d1bbd04ee0068a02826b0034161412f801a1a1a096c00d25cd0406006883081d7003444740e9801a3d62072c00d21310386006831a81bf003489a40b7801a339203ac00d280501b600691ac80a70034960404b801a1aba003c06f01be2b4403780250b4e037c36f8853100a21443e1804b00de01b400390db0dae01d4029815702923cb474f8f511c1a0abc07483c921d617a47ad8dc10b86100c6b68cdb0f221cca029c08901be038436f8853100a214438c884b0f2a012c037806d000e01a411b805302ea047404b9155068e04ec00c405380de037c82780d50dae012c2f490eb01121b7c42887c310a6201403a84391036212c036800721b6014c11b802502c6039405b81010792104c74c8e3d1e4e040c0e680ea82033ca474d8e3f1b760abc08181cd045e10f41ca40b7801a02dc2cf90130786089c88a40e58f2a03e45058097060a0ee424f810080eb01d41ef83b90efa055c0b180e521b2282a072c06d000e436c86c8e9d1e56390407282af0206073411790eb083e36fc2a7839481d70abc11740e181c205a491c806e81c31514037806d000e01a486d80f90096009436b8f2d0b4e413c86c82af1ea243ac56885e901aa3d8c6e08e9f08060f247ad85c31ece35b420b8b710c6e08e206fc06f004a037c0708d350b4e483c68a80eb1be200346f440eb804a01bc2d38d35241e012c22b40e181be0224037823700960094070807f1096214442488530f2a1c643ce8805025a2a240978019068e04ec17980eb026a054c6d580ae82772c2412d8af6825f00342d3827a825b01bc11b808901c201fc425879510921e7406f812d068e04bc8aa811d24e608540b78349026a02ba097c00d01124f844db412d8772022402580f901c201fc429880510a2206c425879500de08dc01280190952127c080834701d5040634a82f105e604645848b0d1c6a2c12075c305023a05bc0f982070aaa11244f240e3801a)))) (q (q (ReplayFast.packedGroup 6 0x186c00691a5024a01ea006c01b00c2049c00180770c3604ec176800d001e237c1528059049232fc0da400f85da186c345861f0036013413c91af156a00d2006c003248a114c22a8f208007000c006843905da457c030801b024e059c010804d248a179c00781df0069003e94c88110fae1f8c9d180e927620312006c2ed0006081c1bd861b02aa457c00e801b00c20eb40b3800f0d1603fc04980510bce05940ac863f0b8614a466e926d199237d443a81031a020abc06480628007018400d804d05da186c093807b0a2e000c345861f0bce18fc2e0846f006a4f4c00640038036179c0538003234a0a5c05c400380c2186c03d851705da000c82194151be60ce458c40038692018400d8127009a03ac01a929910261e6c3c18809102a1e747d583ad05da186c06a80f101f60a940de817106aa09e419c823722c646bc8b88003083a013c01e80bf008201948aa816105e61b04801811f00c60c3a007c01b0c36003c0cb40938d1609ac05940618e8a4bac176801b0c36024c030868b0bce170c61d816a80c34914176801b0c36061407881bd02e21e34308806110f5061600d941521f6179c0b5c46709a2453a049c0b9234a08b4975924505da006c2f382110126490c0b58649232650549d5418180d205f61a3806481d703ac922801b045104b60268657025a46ba0bcc201028505d61a380bc828315e413c9248800300040a040dd80020372026c0010099017e000805e82b700040ad416d80021a8a043c001010d0446000811082d30004340415f8002071a0aec00116bd054e0008994829f00042a34145800234a2099c00108e504ae000886c824f00047804123800219ea089c001271503f600088ee81f3000447440f78002226a077c001130d03a60008b4481c7000457e40cb80022aaa063c00116dd03160008b5c817f00044cd40bd8002275a05ac00113fd02be0008a1a815b000454c40a580022aea04bc001161502260008a6c80ff0004543407980022f42039c00117dd01c60008b7280df00045ea406d80022ce2035c001174101a60008af480cf000459a40658002287a02bc001149d013e00089b08097000451940418002271201ec00113cd00e60008b9c806b000401e8021006a2fb401c8077179a3d0c5b593891ffe2e6201ec19f000243e40b385eb000200d44bf861d027600e4287818b2162216401e802703ca01b201ec50f0316082c0e281ed1c4500e60008fd3142d00d60008035266a02fc4bf80d11b7900d6000897f01ae0d6c97494811e6d00ae0008af500ae04da012c4690041001e28d801880030004003802a800300948938000801f43ac86d818c800f001c00780248053312c2c486110e3e0a240098d390c2e0054696815f09ee01ea00ac2eb04be3cda007c2f500021624369800b809634e4009942f00260a240724007836e000400385c317d5001e00385d908ae0004020806f001e002c12382450b4e03e436881450d5a005405988010dc6010c8058e52802b43ac86d8cf6801f16243288d07085a4712005d3eb0001001e044800100de001c312829921b6169c10a80410c2a25b42c485ad0bda0544175828d0a164e440dd911103c23f2c09980e3016614a467e8df503920d640ac803d108a33cc66e8b2106160a1a003c0010c2a01bc02080350b4e0854312854506f60544285837922222fac32885c105124434152904301fa054c81c80d5066e02cc67e8df5199205642ab8069055e09bc43a8cd11bd6053a000c001007206dc044800b000203e4007801b00de08dc027834700ca006400393df13fa2c7436d884b16b61e543ee9155023a019a003c065001600e401a80f90002003c014804f068e006403586d100de091411b858103ea057436f800710961f7404b811d002a49d424080e926ba11c41e18ed90a321d7a035c9bb1402495c42887191b1e4c7a032c04f006a03e4000800b001e00e401480652032214438c877300d501b62878859189a2c52035c03501f20004005800f0072013c0328347005201bc11b81f5003601cc80c88491f56212c3ca86b900d62bec5a189d505e64554103811d25e2005401088431e5e17bc7b8406ba032214c402884b0fa21e54220846111ee3fbc0e885190042200c4e189e522aa048c1cf937c80cb0d1c014806f046e006c03293df17a628745cf86db205a212c5b8811d0fba019e10392f100f101961a386d726b211249ce8fa705b60b64428884910a61c643ce8805087e153c2aa81d103f21db43b287a904420d4403380af120d013e01a80f90002002c007803900521b5c00d8137000a013c26386df1096214442987dd0e3220143b988f115361af43d1844920fe4e7421f85550c4e0b6c0e8822504421fe43b281f900d62b6c292404f8016000400286d7003604dc01a80f9001e00e40148abd00fe188c20388508053398c0cf834700362ccc36d8853100a21243ce88510e32212c3ee87d10b5a01bc11b8029205a047417f804f017a2d643d1844920fe4e742aa82b328920b6c0e881f90eca0884a2388fe809f006c50a801506522da2014c06f046e00645cb8b9b00522c1a01cc0010057006c9f3401588ca4bbc010401183d24d8c9d9400f82260002005c00b0a161e24000400b8002002c00780f90dae008400880770936005401c81371536067c0158abc8073002c07c8001001e) (ReplayFast.packedGroup 6 0xd2430b81870306022c003804d119a00dc0ff823702be216c35480e72862218400f812b1f0d002e003804d001600943f6881f234e449c0544025801605ec0068025224e00d2005cfff000605ec0068007009a0bd428d80e9240e1fb43f7881f10ce05743698045006a16240054045818e035418f91ab0ded00961f38fe526ca3ffc00c400d800600340278025007703cc1058043002f005c010400d80e202b4003804d001a00d40028fff00d6054c23293a30fa620343ef940b12e10036012800d051200dc1a04025801a001c0c1807d004a0a242c48617006234e4307809d1b22184410d402580fa05ec003804d006a3ffc038806b02a602e2006c0710076013c03e815f000e01340018073015a003401a8123008a02c41f1802502a500ee02b803500060036003804d00e2185c0af857700de03bc03980ad001a20dc405859509f2054a006c289001a185c3368aeb0c3e0b5c01d8e6080af01c400383e7000601162f6804d02be15dc03980ad02464232017c3c3005d001e00380f8802f018c0348cd4800f362c00d80070da24c540af4007812e4d9c9f5801b002e16b40918077006a001c062805701c601c428d8116800f001c039807f21ce01b2003c3e7008a001c956409780ee005c9f5801b02be4d9c04f8133012d02b6039844500dd025e1228077006a115c1038d810b4e025c06b839f0159025e03580390032183404b40ad87ce0fe47c080ad086206aa04fc15f00ee005c9f580350036187455b839b0266081c06b80cb05ae0a8c1548379013e0cd406f40d7818e0314071860d00e1032e1f393a30f9e1f5c3f3883f0cea01cc03c8fdb0225005e36680172661007622b813301963d8200bc35b01ea035c366933d01b63cdc00e80e5002d03e6027878881e3012403d40e586b207ac0a1828d068102a60a080348067134c0728707134603e401e80fd017a0e7c078816908860124374811d01d603dc07d832d02b608540198065015203fc01a9357051216243298d390c3e30cc33683e3106e1f4420240ffa746338c98f40a982be011c873803480671b3405492e906b600cc1728e5481fb03944d18707023a03c40b480f901ee03ec196815b042a15b428c80e513461e240a88127025e013401a832125d2019207dc707042a41941bd902b21b6451c3748fdc81f31c1c1a3800481e31c1c00140eb822202fa072c11d09a6083c28980e5025e0de2072ce05048203c4289820f114e48c479040d5818e188c03840cb9eca138473740c9809a08fc0084025804a02aa05cc4650fd502de26f8542815b137c1fb40218a060082055c5070041029e2848020814b063c010409987e20082049c3ef0041024627b8020810b13d401040838a5a0082034c5390041018e29e802080bb0644010404f8a1e0082025c50d004101262858020808711bc01040379896077a019c2ef0109007e02e801e8063312c082402b8da205da00ecceb0e390016008803100220bbc09b80cb00660014222801d006a00ac026815f0c4202c40e9814e806700ac02680cb003a00d400882ef026e14ac01083e70066057c31083a122f100ce054801080570044015815f00631b2c07e80d726620d7c13892e88057032c02580110d9a0bbc09b801d006a18842bf861d005602b487384fb004204ec002402b8b5a0bbc0d640118092032c3348011009a00740158030802301a4065801b026e00442c0801d006a00ac01980ad05ea058c0528037016e008201bc3e724e2338c04c40338d82007401a8581026e032c30e80fd088649c42e68ff3106e20d41a485190fa23eac031800508ae01540218021009e1b440198ab7075602949a7810a80671b442c08247048a169c581803700660f0c084914f02ae1b8c4004063827644fc01080a5073e4e8a008c15f0196187403486690c5205cc01a804b0022001409d913f00420114052401182be15fc034862909f600440568837050620d2022c57f0d7e01141f3846510464ac484a92dc80b3004c727858906923b140af405580aa032c9fc8fff01490156027801d006a19a4376802b09be015417b80ac80ab0154052851b0a8a1b049c288610fd248d40cd934f04b1015622480550c1a02b200ec01d0093000c09b401d81fa19a40249127010a02b4034804b003a011e334815f033a098a00ec617051219a407e8049010a01a402f9127015a1b0400e93570b12194400983e3008e218437886f30a320d241a086d128fe045425f84c0809303f400e80210cd2185c14480f927d6013403b93d5010a2334002808300d208dc28d815f09ae0972023c66901fa011c0428068808f1fa400e8021008e3ffc052916f1fb605ec00285131af9011e3f487d1003a00840278047000a3f940d0917b0195011e3e882dd014a026406540438de2146428d81468063110c0349271106e1f441d085d3006a2a9411b8593039600c200ac61705121c4469c88cd002a25bc40e4031a0e602aa00ec0490436185c85780310e220a2402c801d0122010c0268589008e057a024c0490062018a024c66901260124042409385121aac67640638126185c33480c30512468c00983f100c6410c3e6809b0c0a3b0c2e080e4812708dc021804d0d5616248ce815f069250c40c040638c2e030c14480599a720052028d471235624ea00ec1750195003e2328f68801b0bf445040038006)) (q (ReplayFast.packedGroup 6 0x19a400580650512185c02f801705d602fc02393571f960d640128341054e05ec05282371b361e4c8aa4017800600540058617000e0194144805f064e010436086690f9a1c440128237069228b200ac013064e000c33485e90066001c1a3803d01ee019402080bf05e602f40d3804d0c3a03c400a8035073e4c5a00ac5810c3a000c144801500be08dc1828443248d000e0018137068e001c0574013800e0702007c5830102007c009400b864e001c03280410d8202d4001808701ee00d4006803d001e09e400b861d0032000402182470baa1bc4379851906920d0419e8f4700160294353814d01260e3c79b84c1096e26ac0ac83728033384c28d84650be6006200bc035000e003401e804100ca01342bc80170a36119400cd385104a015200bc035000e019407b8001046e2534026400f800e019402080f7001e208441b907e801f0c7c8e3934328e201341f1815f0aea1b44224860d0002010c01b82471ae60bf4017400b806a1ba4001800701160174042809100022c54123800502fa002c1dc83c302be15fc71a88191072003a005c5850235000600080bb019e02940d986ad0016012404180208017000405280cf017606cc35680cd002e00041ac80a50682000c005828f0522441405d80cf03660bec0668261051209e400286ab0d4e001c025820102da0064013801d04ce13641368064803300d402680c90cae0d1c043400b82f20006001800105ca0a0447582a2800300040018049020d0006002800300021aac00a802b003a178c003800500020bd400586ab002a00ac001801d00323b0c35386ad00a6008c00d86e91f220a8c04d833b01a61cf4053401b800e000c00280010d4e1aac00a82f50056007435680530046006401c802d01a5006602680350d561a9c356800305ae3cdc09a8023005a012c00c86230cde0d1c41b801b11ae02fa016c14d0e7a178a011d103241a39ca005c0010d56008c79b8d390015008e01180010d5a0014003802b006200e406980a1012600b415040398e22000c71580350d561a9c3568005003a013401c82a101da0de419b80ab00420f8c9068519255a03840af40398d5a000c0038279067602ac1f19171001a0d1c41380af016a02f400d818880631ba47c8881d01420cd47de400b8046000c000800505ea00ac00e803505fa1a9c35680071e6e024c00586e90096207400c82790c4604b2005c14d0016178a016c33b0155007601a80030bd21aac099802707360bd400280070b5a007400c931f068e20dc41c8835107e02d402080bd007a1f443ee87c11f5620149c281dd081a13142408c530a3e0d2c06c825707b9007630e8129137e3b0a000c003000a001c00c8005005a00c401a8007003a00dc02683470c4602fc000904b0cae203413c81fb234e1b0402040378086046200ec0350c46001c0af857f0d7e00741a3907f016900c60018289010242dc17580310bc500b6002802b800e05f2012c28924d2393c21883410c2e030c012802b014a02840118d9080570a249348e4f0862185c01881ee804b0a2419e82fd0682393c05d809b28be007e04c8ec2803b20dc41a88211f56014200dc03d074a02f2008c0e9024202f2007c011068e043c05e80b5015e021c0f4400d801a075c03085ea801b0034051800d001e169c87a400f8036075c007401b83ae003402585150dd2495400d8133064e02f402080af016a3f741cd859d003a074c032401d81fe146c36080351fe6187c8d1400f83a60d1c008400d801e00342d3816e801f003c30c800d00f500661a380ae801f075c233800f023217a2007c00d02de0ea409884d1001e50f44a38433003241f41be845a8033003c268943d128e10cc006816f075204c40e9803f1d85003e7ff810d001a0c9c098816f0752003c4b6837127fd003e098800d0032161c0074019801a05bc1d4813f02620524268810d03ae119c00c808b1d8635cc3b18119096612d441d8aff07ea4a3c2188123027204cc7ca8d5f07a63e7a00cc00d02de0ea4098810d001e00b402d400f82de0ea481b808d0c3a2072006c00d0a2a052c086848d0922012c28881d70036052422b813f0166517c4b384b1003900360eb848d135a006c24886e90b56012c288846703a617a4368863d005612ec03a810112ce0f1409e80c1016e012c834400b81a2014c0bf40098a360e7c80040078012001c17785ea801301dc004804f00fa00ea004c009001a0a2455391cd0682023c005400d800600d40078009001a01e400c910500cd006606383e70a36001c02685790d82007c34b82f1250a0cfc3f7834910ce3972007c00d0012001c026800f006a188c01280c507ce4f644118fff101a1f7c0a2801912e238041818004804b00d43118007009a15e428d93251ffe03a4232802504f240c49dc809501c5009628d866906820d0c1a482f105ea1bd436080dc801f19a4004861705124734061834100171aac0ff400980120224003800d02f6000c00480c9000a01e40268fff018a051400c88d70b36003c4308809006a1f9c9c680588013000c0bd800d000e01340058005001200d42bc80350a36037436082f3003e4c949c288610fd23ffc90380e8803f031c1f3912f08ca3ffc01c40098016003428d818302f6185c144801f1c9e49a41f1861f1fca1fbc43386f10012057c9ea8030803f000c005800d0a36) (q (ReplayFast.packedGroup 2 0xc1a3803d01ee02d400b8013001601940008019048e00440078445098a002200cc001000600541a380130016001c03283270082005c0758029008d00060018015068e004c0058617000e0194144805f016a03dc33480010e22086c28d82d7004a0d242b5401780260c9c00383470082005405a80f70006) (ReplayFast.packedGroup 0 0x25ea00340028015000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35286 : (runProg 6 (evenMask 217) (s35286,get4 s35286 0) p35286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u76 Z790 76) 96),Z5041,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨Z2748,Z7106,Z2748,Z2748⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z5189 u84 84),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6554 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2914,Z7406,Z2914,Z2914⟩⟩,⟨⟨Z387,Z4355,Z387,Z387⟩,⟨Z1296,Z5466,Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z6788,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7607,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4719,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z7803,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5073 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z6078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7174,Z2826,Z2826⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4127 u84 84) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5366 u90 90) u102 102),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u107 Z2220 107),Z6698,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2953 121),Z7453,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4562,Z459,Z459⟩,⟨Z1387,Z5493,Z1387,Z1387⟩,⟨(R Z2423 u43 43),(R Z6829 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4941 u90 90) u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u36 Z1724 36),Z5788,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2596,Z6954,Z2596,Z2596⟩,⟨Z3575,Z7847,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R Z5099 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z2041 36),Z6234,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2853,(R Z7252 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z324 71),(R Z4180 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5391 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2241 107),(R Z6738 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3031 57),Z7497,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4643,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5713 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2446 107),Z6852,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3390,Z7717,Z3390,Z3390⟩⟩,⟨⟨(R Z701 u94 94),Z4962,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u107 Z1802 107),Z5835,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2644 116),(R Z6997 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R Z5169 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6410 u28 28),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2874,Z7324,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z340 7),(R Z4299 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5407 u90 90),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2310,Z6759,Z2310,Z2310⟩,⟨(R u116 Z3117 116),Z7557,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z586 76),Z4686,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1589 96),(R Z5738 u102 102),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2489,Z6878,Z2489,Z2489⟩,⟨Z3449,(R Z7754 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),Z5016,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5861,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7061,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z797 76),Z5045,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6014,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R Z7130 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4096,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R Z5316 u90 90) u102 102),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨Z2164,Z6606,Z2164,Z2164⟩,⟨(R u116 Z2923 116),Z7415,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4367,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1353,Z5470,Z1353,Z1353⟩,⟨(R Z2347 u125 125),Z6801,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨Z632,(R (R Z4905 u84 84) u90 90),Z632,Z632⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,Z7814,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R (R Z5081 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z6130 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z7199,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4145 u84 84) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5370 u90 90) u102 102),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u107 Z2224 107),Z6716,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2961 121),Z7465,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4567,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨Z2429,Z6834,Z2429,Z2429⟩,⟨Z3357,(R Z7690 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z669 30),(R Z4946 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1746,Z5821,Z1746,Z1746⟩,⟨Z2605,Z6965,Z2605,Z2605⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5142 u84 84) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u36 Z2047 36),Z6278,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2857,Z7274,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z328 71),(R Z4186 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5395 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2256 36),Z6743,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3048 121),Z7517,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4651,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5725 u102 102),Z1553,Z1553⟩,⟨Z2461,Z6859,Z2461,Z2461⟩,⟨Z3417,(R Z7736 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z5002 u102 102),Z705,Z705⟩,⟨(R u36 Z1819 36),Z5842,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2648 116),Z7017,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5174 u84 84),Z969,Z969⟩,⟨(R u121 Z2115 121),Z6434,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z7346,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4305 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1217 96),(R Z5411 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6765,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7582,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4691,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1597,(R Z5747 u102 102),Z1597,Z1597⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,⟨Z3471,Z7769,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),Z5020,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z5868,Z1893,Z1893⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7072 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u76 Z801 76) 96),Z5049,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u7 Z1981 7),Z6038,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2771 u125 125),Z7147,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,Z4107,Z247,Z247⟩,⟨(R u86 Z1106 86),(R Z5321 u90 90),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2180,Z6626,Z2180,Z2180⟩,⟨(R u57 Z2941 57),(R Z7434 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4530 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5483,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),Z6811,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3325,Z7617,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z644 93),(R Z4913 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7823,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5085 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z6174,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,(R Z7217 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),(R Z4161 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5375 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2233 107),Z6724,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7470,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4583,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),Z5504,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2433 107),(R Z6841 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3376,Z7705,Z3376,Z3376⟩⟩,⟨⟨Z682,(R Z4950 u90 90),Z682,Z682⟩,⟨(R (R Z1761 u100 100) u102 102),Z5825,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2630,Z6976,Z2630,Z2630⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R (R Z5147 u84 84) u102 102),Z926,Z926⟩,⟨Z2054,Z6318,Z2054,Z2054⟩,⟨Z2863,Z7294,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),(R Z4283 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5399 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6748,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7526 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4662,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5729 u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6864,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3425,(R Z7744 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z5007 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1825 36),Z5850,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2656,Z7040,Z2656,Z2656⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3931 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5180 u84 84),Z982,Z982⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6498,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7377,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4309 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5415 u90 90),Z1235,Z1235⟩,⟨Z2325,Z6774,Z2325,Z2325⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7589 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4702,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1649 96),(R Z5751 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2505 u128 128),Z6890,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3491,Z7778,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),Z5033,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z5958,Z1914,Z1914⟩,⟨Z2735,Z7088,Z2735,Z2735⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5053,Z811,Z811⟩,⟨(R u7 Z1990 7),Z6058,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z7155,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z272 u22 22),Z4115,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1114 86),(R Z5325 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2187,Z6658,Z2187,Z2187⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7445 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4543 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5488,Z1376,Z1376⟩,⟨Z2401,Z6817,Z2401,Z2401⟩,⟨Z3335,Z7627,Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4918 u84 84),Z654,Z654⟩,⟨Z1706,Z5784,Z1706,Z1706⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6936 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3569,Z7831,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z866,(R Z5092 u84 84),Z866,Z866⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨Z2848,Z7241,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4172 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5379 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2237 107),Z6732,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 Z3019 57),(R Z7491 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4628,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u93 Z1487 93),Z5508,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2438 107),(R Z6847 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3384,Z7712,Z3384,Z3384⟩⟩,⟨⟨Z689,Z4958,Z689,Z689⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z6993 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R Z5154 u84 84),Z943,Z943⟩,⟨(R (R Z2078 u100 100) u102 102),Z6346,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2868,Z7304,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1189,(R Z5403 u90 90),Z1189,Z1189⟩,⟨(R u76 Z2281 76),Z6753,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7547,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4670,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5734 u102 102),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,⟨Z3441,(R Z7749 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z5011 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1833 36),Z5856,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2693 116),Z7055,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4051 u84 84),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z2136,Z6530,Z2136,Z2136⟩,⟨Z2907,Z7392,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z368 71),Z4339,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R Z5460 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,⟨Z3257,(R Z7593 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z598 76),Z4711,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5764,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7798,Z3501,Z3501⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5037,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1922 u102 102),Z5978,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7099,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z5042,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2749,Z7121,Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1053 86),(R Z5190 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6558 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z2916 116),Z7407,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1305 30),Z5467,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2344 u125 125),(R Z6796 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3263 u125 125),Z7608,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4723,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),Z6900,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z7808,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z6110,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,Z7185,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4128 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5367 u90 90) u102 102),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u107 Z2221 107),Z6706,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2955 121),Z7454,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,Z4563,Z460,Z460⟩,⟨Z1388,Z5495,Z1388,Z1388⟩,⟨(R Z2426 u43 43),Z6831,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4942 u90 90),Z663,Z663⟩,⟨(R u36 Z1726 36),Z5817,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2598 116),(R Z6961 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z889 u22 22),(R Z5100 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z2042 36),Z6246,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2854,Z7265,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5392 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6739,Z2242,Z2242⟩,⟨(R u57 Z3033 57),(R Z7512 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,Z4645,Z531,Z531⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5714 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2451,Z6856,Z2451,Z2451⟩,⟨Z3412,Z7723,Z3412,Z3412⟩⟩,⟨⟨(R Z702 u94 94),Z4963,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 Z1805 107),Z5836,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2645 116),Z7009,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z5170 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨Z2875,Z7329,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z341 7),(R Z4300 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u32 32),(R Z5408 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2313,Z6760,Z2313,Z2313⟩,⟨(R Z3120 u128 128),(R Z7568 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4687,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1592 93),(R Z5741 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2491,Z6880,Z2491,Z2491⟩,⟨Z3452,(R Z7759 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),Z5017,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7062,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u96 Z798 96),Z5046,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6018,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),(R Z7132 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4097,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5317 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2173,Z6610,Z2173,Z2173⟩,⟨(R Z2928 u128 128),Z7416,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4514 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z6802,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨(R u93 Z635 93),(R Z4906 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1694 65),Z5773,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7818,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5082 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,Z7202,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4147 u84 84) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5371 u90 90) u102 102),Z1129,Z1129⟩,⟨(R u107 Z2226 107),Z6719,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2962 121),Z7467,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4571,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨Z2430,Z6835,Z2430,Z2430⟩,⟨Z3372,(R Z7692 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z674 u46 46),(R Z4947 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1758,Z5822,Z1758,Z1758⟩,⟨Z2611,Z6966,Z2611,Z2611⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5144 u84 84) u102 102),Z917,Z917⟩,⟨(R u36 Z2048 36),Z6294,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2859,Z7283,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),(R Z4187 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5396 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2259 36),Z6744,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3055 121),Z7518,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4654,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1571,(R Z5726 u102 102),Z1571,Z1571⟩,⟨Z2463,Z6860,Z2463,Z2463⟩,⟨Z3418,(R Z7741 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z707 7),(R Z5004 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1820 36),Z5845,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2649 116),Z7018,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5175 u84 84),Z971,Z971⟩,⟨(R u121 Z2117 121),Z6438,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z7350,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z361 71),(R Z4306 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5412 u90 90),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7583,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4692,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 Z1637 96),(R Z5748 u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2501 u128 128),Z6887,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3472,Z7771,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,Z5869,Z1894,Z1894⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7074,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z802 76),Z5050,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1984 7),Z6042,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2800 126),Z7149,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z268 u22 22),Z4111,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1108 86),(R Z5322 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2183,Z6634,Z2183,Z2183⟩,⟨(R u57 Z2945 57),Z7436,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4531 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,Z5484,Z1369,Z1369⟩,⟨(R u126 Z2390 126),Z6812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,Z7619,Z3326,Z3326⟩⟩,⟨⟨Z647,(R Z4914 u84 84),Z647,Z647⟩,⟨(R u65 Z1701 65),Z5781,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,⟨Z3563,Z7824,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5086 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),Z6178,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2839,Z7220,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5376 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2234 107),Z6725,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7471,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4587,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5505,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u107 Z2434 107),(R Z6843 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z4951 u90 90),Z683,Z683⟩,⟨(R Z1762 u100 100),Z5826,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,Z6977,Z2632,Z2632⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,(R Z5150 u84 84),Z930,Z930⟩,⟨Z2064,Z6330,Z2064,Z2064⟩,⟨Z2864,(R Z7297 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),(R Z4286 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5400 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6749,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u121 Z3059 121),Z7532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4663,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1578 u32 32),(R Z5730 u102 102),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6865,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3427,(R Z7745 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z5008 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1827 36),Z5851,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2658,Z7042,Z2658,Z2658⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5181 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6502,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7378,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4311 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5416 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2326,Z6776,Z2326,Z2326⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7590 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4703,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5752 u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2506 u128 128),(R Z6891 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3495,Z7779,Z3495,Z3495⟩⟩,⟨⟨Z758,Z5034,Z758,Z758⟩,⟨(R Z1919 u102 102),Z5962,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2738,Z7090,Z2738,Z2738⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z6062 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u86 Z2813 86) 126),Z7159,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨(R u86 Z285 86),Z4116,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1115 86),(R Z5326 u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2188,Z6674,Z2188,Z2188⟩,⟨(R u121 Z2949 121),(R Z7446 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4546 u102 102),Z436,Z436⟩,⟨Z1378,Z5490,Z1378,Z1378⟩,⟨Z2404,Z6821,Z2404,Z2404⟩,⟨Z3337,Z7629,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z655 30),(R Z4919 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z868,(R Z5094 u84 84),Z868,Z868⟩,⟨Z2032,Z6206,Z2032,Z2032⟩,⟨Z2849,Z7245,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z320 71),(R Z4173 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5380 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2238 107),Z6733,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 Z3020 57),Z7494,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4631,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u93 Z1490 93),(R Z5709 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2439 107),Z6848,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3385,Z7713,Z3385,Z3385⟩⟩,⟨⟨Z693,Z4959,Z693,Z693⟩,⟨(R u36 Z1768 36),Z5832,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 Z2640 116),(R Z6994 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z5155 u84 84),Z954,Z954⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6362 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2869,Z7312,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4295 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1201,(R Z5404 u90 90),Z1201,Z1201⟩,⟨(R u76 Z2284 76),(R Z6754 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7548,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4675,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5735 u102 102),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2484,Z6874,Z2484,Z2484⟩,⟨Z3443,(R Z7750 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z5013,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1836 36),Z5858,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 Z2694 116),Z7057,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4057 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5186 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2140,(R Z6538 u28 28),Z2140,Z2140⟩,⟨Z2908,Z7398,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z369 71),Z4342,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5461 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4713,Z599,Z599⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5765,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 Z2515 57),Z6895,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u12 12),Z5038,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1923,Z5986,Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z7100,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z794 96),Z5043,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6006,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2758,Z7124,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4093,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z5191 u84 84),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6566 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z2917 116),Z7412,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4363,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5468,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6799,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,Z7609,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4731,Z629,Z629⟩,⟨(R u1 Z1674 1),Z5770,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z7809,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5078 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z6118,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2828,Z7188,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z304 7),(R Z4129 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5368 u90 90) u102 102),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u107 Z2222 107),Z6713,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2956 121),Z7461,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4564,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨(R Z2427 u43 43),Z6832,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3353,Z7672,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z664 30),(R Z4944 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1729,Z5819,Z1729,Z1729⟩,⟨(R u116 Z2599 116),Z6963,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z897 86),(R (R Z5138 u84 84) u102 102),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2044,Z6258,Z2044,Z2044⟩,⟨Z2855,Z7267,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),(R Z4183 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5393 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2253 36),Z6740,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z3045 121),Z7515,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4647,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5715 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,Z6857,Z2454,Z2454⟩,⟨Z3413,Z7727,Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),Z4964,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1808 107),Z5837,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2646 116),Z7011,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R Z5171 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2876,Z7337,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z342 7),(R Z4303 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5409 u90 90),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6761,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),(R Z7578 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4688,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1594 93),(R Z5742 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),Z5018,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1877,Z5864,Z1877,Z1877⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7068,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z5047,Z799,Z799⟩,⟨(R (R Z1950 u46 46) u54 54),Z6026,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),(R Z7133 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4099,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1103 86),(R Z5319 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2175,Z6614,Z2175,Z2175⟩,⟨(R u57 Z2939 57),Z7418,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4524 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5472,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2380 126),(R Z6808 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3323,Z7614,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4910 u84 84) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6922 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z7820,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z5083 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2834,Z7204,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z312 7),(R Z4150 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R (R Z5372 u90 90) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2230 107),(R Z6721 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2963 121),Z7468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4575,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5502,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2431,(R Z6839 u28 28),Z2431,Z2431⟩,⟨Z3373,(R Z7693 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z4948 u90 90),Z679,Z679⟩,⟨(R (R Z1759 u100 100) u102 102),Z5823,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2613,Z6967,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,(R (R Z5145 u84 84) u102 102),Z919,Z919⟩,⟨(R u36 Z2049 36),Z6298,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2860,Z7286,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4269 u90 90) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2269 107),Z6745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7523 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4655,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1572,(R Z5727 u102 102),Z1572,Z1572⟩,⟨Z2472,Z6862,Z2472,Z2472⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z5005 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1822 36),Z5848,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2651,Z7037,Z2651,Z2651⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7355 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4307 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5413 u90 90),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2321 u61 61),Z6771,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3211,Z7584,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z592 76),Z4695,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1638 96),(R Z5749 u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2503 u128 128),Z6888,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3473,Z7773,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z748 71),Z5031,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,Z5871,Z1897,Z1897⟩,⟨Z2719,Z7075,Z2719,Z2719⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 (R u76 Z803 76) 96),Z5051,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u7 Z1986 7),Z6046,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2803 126),Z7153,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,Z4112,Z269,Z269⟩,⟨(R u86 Z1109 86),(R Z5323 u90 90),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2185,Z6638,Z2185,Z2185⟩,⟨(R u57 Z2946 57),Z7437,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4535 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5485,Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6813,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,Z7623,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4915 u84 84),Z652,Z652⟩,⟨(R u65 Z1703 65),Z5782,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6932,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3564,Z7826,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5087 u84 84) u90 90),Z859,Z859⟩,⟨(R u71 Z2022 71),Z6190,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2840,Z7222,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),(R Z4165 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5377 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2235 107),Z6726,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7473,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4625,Z493,Z493⟩,⟨(R u93 Z1484 93),Z5506,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6844 u28 28),Z2435,Z2435⟩,⟨Z3380,Z7708,Z3380,Z3380⟩⟩,⟨⟨Z685,(R Z4955 u102 102),Z685,Z685⟩,⟨(R Z1763 u102 102),Z5827,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2634 u52 52),(R Z6982 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z5151 u84 84),Z938,Z938⟩,⟨Z2076,Z6334,Z2076,Z2076⟩,⟨Z2865,Z7299,Z2865,Z2865⟩⟩,⟨⟨Z334,(R Z4288 u90 90),Z334,Z334⟩,⟨Z1177,(R Z5401 u90 90),Z1177,Z1177⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6750,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7539,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4666,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5731 u102 102),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6866,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3428,(R Z7747 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z5009 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1829 36),Z5852,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2659,Z7047,Z2659,Z2659⟩,Z3675⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5182 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7379,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4325 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5417 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2328,Z6779,Z2328,Z2328⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7591 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4704,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5762,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,⟨Z3498,Z7790,Z3498,Z3498⟩⟩,⟨⟨Z762,Z5035,Z762,Z762⟩,⟨(R Z1920 u102 102),Z5966,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7091,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3792,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z5055,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z6070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7163,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u86 Z287 86),Z4119,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1118 86),(R (R Z5363 u90 90) u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u107 Z2216 107),Z6678,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2951 121),(R Z7448 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4547 u102 102),Z440,Z440⟩,⟨Z1381,Z5491,Z1381,Z1381⟩,⟨Z2409,Z6822,Z2409,Z2409⟩,⟨Z3339,Z7636,Z3339,Z3339⟩⟩,⟨⟨Z657,(R Z4920 u84 84),Z657,Z657⟩,⟨Z1717,Z5786,Z1717,Z1717⟩,⟨(R u116 Z2589 116),Z6939,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3572,Z7843,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R Z5095 u84 84),Z873,Z873⟩,⟨(R u36 Z2035 36),Z6214,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2850,(R Z7249 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z321 71),(R Z4175 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5381 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2239 107),Z6735,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z3022 57),Z7495,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4633,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5710 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2440 107),Z6849,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3386,Z7714,Z3386,Z3386⟩⟩,⟨⟨Z696,Z4960,Z696,Z696⟩,⟨(R u36 Z1771 36),Z5833,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2642 116),(R Z6995 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z956,(R Z5156 u84 84),Z956,Z956⟩,⟨(R Z2080 u102 102),Z6370,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2872,Z7316,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z338 7),(R Z4297 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5405 u90 90),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u76 Z2287 76),Z6756,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7549,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4679,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u96 Z1586 96),(R Z5736 u102 102),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,⟨Z3445,(R Z7751 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5859,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u116 Z2697 116),(R Z7058 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4059 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z5187 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2145,(R Z6542 u28 28),Z2145,Z2145⟩,⟨(R u116 Z2910 116),Z7400,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4347,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5462 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,Z6785,Z2336,Z2336⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),Z4715,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨(R u57 Z2516 57),Z6896,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3505,Z7800,Z3505,Z3505⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5039,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1925,(R Z5990 u28 28),Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z7102,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u76 Z796 76) 96),Z5044,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2761,(R Z7129 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1056 86),(R Z5192 u84 84),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6602,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2920,(R Z7413 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z395 1),Z4365,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z5469,Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z6800,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3318,Z7611,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z631 93),Z4732,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1689 65),Z5771,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z6918,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7812,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5080 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),Z6126,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2829,Z7195,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5369 u90 90) u102 102),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u107 Z2223 107),Z6715,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2957 121),Z7463,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4566,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨(R u107 Z2428 107),Z6833,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3355,(R Z7689 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u30 Z666 30),(R Z4945 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1737,Z5820,Z1737,Z1737⟩,⟨(R u116 Z2602 116),Z6964,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z909 86),(R (R Z5141 u84 84) u102 102),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z2045,Z6270,Z2045,Z2045⟩,⟨Z2856,Z7273,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z327 71),(R Z4185 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5394 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6741,Z2254,Z2254⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7516,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4650,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5716 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2459,Z6858,Z2459,Z2459⟩,⟨Z3415,(R Z7734 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z704 u94 94),Z4965,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1814 u100 100),Z5841,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),Z7016,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R Z5172 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6430,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2877,Z7338,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z343 7),(R Z4304 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u86 Z1212 86),(R Z5410 u90 90),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6764,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z7581,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4689,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1595 93),(R Z5745 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2495,Z6885,Z2495,Z2495⟩,⟨Z3470,(R Z7765 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7069,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z800 96),Z5048,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R Z2770 u125 125),Z7145,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4103,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1105 86),(R Z5320 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2177,Z6618,Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z7427,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4528 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5482,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),Z6810,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3324,Z7615,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z641 93),(R Z4911 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1698 65),Z5778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6924,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7822,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z5084 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z6150,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z7210,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5374 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2232 107),Z6723,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7469,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1427 96),Z5503,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2432 107),(R Z6840 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z4949 u90 90),Z680,Z680⟩,⟨(R (R Z1760 u100 100) u102 102),Z5824,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2625,Z6975,Z2625,Z2625⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,(R (R Z5146 u84 84) u102 102),Z922,Z922⟩,⟨Z2050,Z6306,Z2050,Z2050⟩,⟨Z2862,Z7293,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4271 u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5398 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2271 107),Z6747,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3057 121),(R Z7524 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4659,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5728 u102 102),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6863,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3424,(R Z7743 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z713 7),(R Z5006 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1823 36),Z5849,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2655,Z7038,Z2655,Z2655⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z5177 u84 84),Z976,Z976⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6494 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7357 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4308 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1228 96),(R Z5414 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2323,Z6772,Z2323,Z2323⟩,⟨Z3231,(R Z7588 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z593 76),Z4699,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1640 96),(R Z5750 u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2504 u128 128),Z6889,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3489,Z7777,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),Z5032,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1908,Z5872,Z1908,Z1908⟩,⟨Z2731,Z7078,Z2731,Z2731⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z804 96),Z5052,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1987 7),Z6050,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7154,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R Z270 u22 22),Z4114,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1112 86),(R Z5324 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2186,Z6642,Z2186,Z2186⟩,⟨(R u57 Z2947 57),Z7439,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R Z2396 u102 102),Z6814,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3333,Z7626,Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4917 u84 84),Z653,Z653⟩,⟨(R u65 Z1704 65),Z5783,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6933,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3568,Z7827,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5091 u84 84) u102 102),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z6194 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z7224,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4170 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5378 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2236 107),Z6731,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3018,Z7483,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u12 12),Z4627,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1485 93),Z5507,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2437,(R Z6845 u28 28),Z2437,Z2437⟩,⟨Z3382,Z7709,Z3382,Z3382⟩⟩,⟨⟨Z687,Z4956,Z687,Z687⟩,⟨(R (R Z1764 u100 100) u102 102),Z5829,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2635 u52 52),Z6985,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5153 u84 84),Z940,Z940⟩,⟨(R (R Z2077 u100 100) u102 102),Z6338,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2866,Z7300,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),(R Z4289 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5402 u90 90),Z1182,Z1182⟩,⟨Z2280,Z6751,Z2280,Z2280⟩,⟨Z3071,Z7546,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z581 76),Z4667,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5732 u102 102),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2481,Z6868,Z2481,Z2481⟩,⟨Z3430,(R Z7748 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z5010 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1831 36),Z5855,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2665,Z7054,Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4049 u84 84),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5184 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2128 121),Z6522,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z2905 116),Z7385,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4337,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5454 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z6780,Z2330,Z2330⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7592 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4707,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5763,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,Z7797,Z3500,Z3500⟩⟩,⟨⟨Z773,Z5036,Z773,Z773⟩,⟨(R Z1921 u102 102),Z5970,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z5056,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1995 7),Z6074,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7167,Z2825,Z2825⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4125 u84 84) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1121 86),(R (R Z5365 u90 90) u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u107 Z2217 107),Z6690,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2952 121),(R Z7449 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4561,Z450,Z450⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨Z2411,Z6824,Z2411,Z2411⟩,⟨Z3341,Z7667,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z658 30),(R Z4937 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u36 Z1723 36),Z5787,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2590 116),Z6941,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3574,Z7845,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z5097 u84 84),Z879,Z879⟩,⟨(R u36 Z2036 36),Z6218,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2852,(R Z7250 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),(R Z4176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5390 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2240 107),Z6737,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z3029 57),Z7496,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4635,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5712 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2444 107),Z6851,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3388,Z7715,Z3388,Z3388⟩⟩,⟨⟨(R Z699 u94 94),Z4961,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1791 u43 43),Z5834,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2643 116),(R Z6996 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5166 u84 84),Z958,Z958⟩,⟨(R Z2081 u100 100),Z6406,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2873,(R Z7322 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z339 7),(R Z4298 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u22 22),(R Z5406 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7551,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),Z4683,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u96 Z1588 96),(R Z5737 u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2487,Z6877,Z2487,Z2487⟩,⟨Z3446,(R Z7753 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5860,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u116 Z2703 116),Z7060,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3710⟩⟩,⟨⟨⟨Z194,(R Z4079 u102 102),Z194,Z194⟩,⟨(R Z1049 u29 29),(R Z5188 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2151,(R Z6550 u28 28),Z2151,Z2151⟩,⟨(R u116 Z2911 116),Z7404,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z386,Z4353,Z386,Z386⟩,⟨(R u30 Z1294 30),(R Z5463 u102 102),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨(R (R Z3260 u125 125) u128 128),Z7605,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4716,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5767,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3506,Z7802,Z3506,Z3506⟩⟩,⟨⟨Z788,Z5040,Z788,Z788⟩,⟨Z1928,Z5994,Z1928,Z1928⟩,⟨Z2746,Z7103,Z2746,Z2746⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35286 ok35286)
