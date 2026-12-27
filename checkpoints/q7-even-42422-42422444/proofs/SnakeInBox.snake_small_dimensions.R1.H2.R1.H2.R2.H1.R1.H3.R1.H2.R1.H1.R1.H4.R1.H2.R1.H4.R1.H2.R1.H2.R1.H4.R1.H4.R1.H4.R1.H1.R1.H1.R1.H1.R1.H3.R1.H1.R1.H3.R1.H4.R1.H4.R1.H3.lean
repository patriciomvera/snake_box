import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s21986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7516618792) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 7305703369191469744150) (lf 26941055131661) (lf 26941055131661)) (lf 6510288981) (lf 3522871)) (node (node (lf 85771571798154) (lf 119853881704492) (lf 85771571798154) (lf 85771571798154)) (node (lf 135802102669479) (lf 828759099599880230) (lf 135802102669479) (lf 135802102669479)) (lf 7181492323) (lf 3424633)) (node (node (lf 85771907383428) (lf 1117019159478976564) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161584323) (lf 7674755370644922777670) (lf 14161584323) (lf 14161584323)) (lf 69826572574827) (lf 139647037456428)) (node (node (lf 14966579351) (lf 7969885229540465754124) (lf 14966579351) (lf 14966579351)) (lf 14966989007) (lf 1720444884563640382) (lf 954868679756480536))) (node (node (node (lf 1138823) (lf 123152819290152) (lf 1138823) (lf 1138823)) (node (lf 7449600047) (lf 7305631313796454940698) (lf 7449600047) (lf 7449600047)) (lf 1558297154224275530) (lf 3391821)) (node (node (lf 1302663) (lf 136347495825452) (lf 1302663) (lf 1302663)) (node (lf 12819259563) (lf 7674737338654227218470) (lf 12819259563) (lf 12819259563)) (lf 61029942616103) (lf 100064618266635)) (node (node (lf 2214797335) (lf 1144030862041055308) (lf 2214797335) (lf 2214797335)) (node (lf 15503843527) (lf 8781650092559614853200) (lf 15503843527) (lf 15503843527)) (lf 62129454063665) (lf 7516618763)) (node (node (lf 1008894837821505680) (lf 828750302298767380) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 123159329751184) (lf 3211529) (lf 954848888546983964))) (node (node (node (lf 1409392645) (lf 100060658843692) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 891813892027105312) (lf 62126769446957) (lf 62126769446957)) (lf 12913153249393756454942) (lf 3318163)) (node (node (lf 5436088337) (lf 1035933474257109044) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672815) (lf 8560181059691454447664) (lf 69823216672815) (lf 69823216672815)) (lf 131407143526567) (lf 1116978478823964700)) (node (node (lf 18143888236565) (lf 828743704692031500) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 1728691) (lf 85765396856856)) (node (node (lf 12013887651) (lf 7969741118750436147220) (lf 12013887651) (lf 12013887651)) (lf 12544182333624451366932) (lf 3162391) (lf 864776894657495068))) (node (node (node (lf 106507) (lf 1144019866924613676) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 7969759141945038684196) (lf 1466531) (lf 1466531)) (lf 53332690018337) (lf 3260783)) (node (node (lf 12013707411) (lf 116555346772020) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 972891881070067792) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7047274537) (lf 105562444922924)) (node (node (lf 4228128799) (lf 7969687071156861091852) (lf 4228128799) (lf 4228128799)) (lf 1495239061920104516) (lf 2023655) (lf 7113900056)) (node (node (lf 1035927981531652230) (lf 7969885233938512265236) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14967054487) (lf 3195173) (lf 105557411594280)))) (node (node (node (node (lf 155659) (lf 100063074762792) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 936849887629803542) (lf 26941055082509) (lf 26941055082509)) (lf 66526426865689) (lf 3350935)) (node (node (lf 385055) (lf 1035951066443415596) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 855785095410728998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1859747) (lf 3539321)) (node (node (lf 1237015) (lf 139646433312820) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 7969930297422576746566) (lf 15235342531) (lf 15235342531)) (lf 69826438324271) (lf 105557411659787)) (node (node (lf 35736342732825) (lf 828744804740546580) (lf 35736342732825) (lf 35736342732825)) (lf 16040714443) (lf 140204243271870) (lf 1008922871206674456))) (node (node (node (lf 1204363) (lf 100059182432300) (lf 1204363) (lf 1204363)) (node (lf 16040468655) (lf 7305793443383040573466) (lf 16040468655) (lf 16040468655)) (lf 122610245066907) (lf 3375445)) (node (node (lf 1695903) (lf 100060658843700) (lf 1695903) (lf 1695903)) (node (lf 12752142490) (lf 8560226090190170095654) (lf 12752142490) (lf 12752142490)) (lf 108203214782563847118798886) (lf 9060057112)) (node (node (lf 5972959257) (lf 139646433312844) (lf 5972959257) (lf 5972959257)) (lf 7047094343) (lf 13577312605488242360368) (lf 136348770959412)) (node (node (lf 1008911880453062800) (lf 7969714097152671875092) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 5704933395) (lf 3178765) (lf 85769020833820))) (node (node (node (lf 13221601413) (lf 100062672109612) (lf 13221601413) (lf 13221601413)) (node (lf 91882494582086001678942224) (lf 7305793446681575456800) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 140202833862875) (lf 3440993)) (node (node (lf 14026940557) (lf 1144019866924613684) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070564040734) (lf 891817192172601406) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 131407143297191) (lf 100064618266664)) (node (node (lf 2214830093) (lf 7453151215494289850380) (lf 2214830093) (lf 2214830093)) (lf 99739700883462732043010058) (lf 8121147495) (lf 2953117720)) (node (node (lf 11074289796) (lf 936849887495585812) (lf 11074289796) (lf 11074289796)) (lf 119311307530389) (lf 3293463) (lf 1116978477548339228))) (node (node (node (lf 1155211) (lf 126450682921004) (lf 1155211) (lf 1155211)) (node (lf 30239992635415) (lf 7674638258362913259556) (lf 30239992635415) (lf 30239992635415)) (lf 1585320401457250336) (lf 3375473)) (node (node (lf 14161207443) (lf 1008926169741606964) (lf 14161207443) (lf 14161207443)) (node (lf 106115288670369) (lf 1044957171689521246) (lf 106115288670369) (lf 106115288670369)) (lf 8121032745) (lf 119855827861548)) (node (node (lf 6375596059) (lf 7305631306099873546252) (lf 6375596059) (lf 6375596059)) (lf 5436465227) (lf 1693419988264484952) (lf 100059182432280)) (node (node (lf 57727649128487) (lf 8560226080294565445652) (lf 57727649128487) (lf 57727649128487)) (lf 14967005335) (lf 3309863) (lf 123151745122344)))) (node (node (node (node (lf 548883) (lf 7516815400) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 7674737329858134196246) (lf 3288719399) (lf 3288719399)) (lf 8120901657) (lf 3260743)) (node (node (lf 1187979) (lf 1144037459110920236) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 936849888703545382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638225061) (lf 3359103)) (node (node (lf 1252030384833749010) (lf 100062672289846) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 5704818755) (lf 8191327255104513048646) (lf 5704818755) (lf 5704818755)) (lf 140203773452495) (lf 116557561364532)) (node (node (lf 87046201075363972919787536) (lf 6051225691885624573972) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1712209) (lf 3162371) (lf 1117009263874179096))) (node (node (node (lf 1597587) (lf 119852807651372) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 7969732118148251156512) (lf 12819226791) (lf 12819226791)) (lf 122060489179290) (lf 3490133)) (node (node (lf 139277) (lf 100062672109620) (lf 139277) (lf 139277)) (node (lf 532533) (lf 891813893100847152) (lf 532533) (lf 532533)) (lf 128108608643239) (lf 116557292929048)) (node (node (lf 10404368998033136959498) (lf 1035951067114553440) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 7047094341) (lf 811091) (lf 1008911878707740736)) (node (node (lf 2886000675) (lf 6493992585651732906004) (lf 2886000675) (lf 2886000675)) (lf 14295916691) (lf 3293453) (lf 864776894657429532))) (node (node (node (lf 882795696851353733) (lf 105558217064492) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879694480) (lf 7969885240535582031904) (lf 11879694480) (lf 11879694480)) (lf 140202833862863) (lf 3408231)) (node (node (lf 936845490254913676) (lf 126450682921012) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 140200686117023) (lf 1044942878038360132) (lf 140200686117023) (lf 140200686117023)) (lf 9076843046387410583718) (lf 126453166161960)) (node (node (lf 88521223348365) (lf 8559955859918876213260) (lf 88521223348365) (lf 88521223348365)) (lf 113263322349706) (lf 7986798647) (lf 3490021400)) (node (node (lf 10846928735012546469922) (lf 8560145015501272629268) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 118761551708308) (lf 3244315) (lf 864776897476165660))) (node (node (node (lf 1155085) (lf 139646433067052) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 7305793448880598712356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025113761) (lf 3482023)) (node (node (lf 1220629) (lf 1117012562409111604) (lf 1220629) (lf 1220629)) (node (lf 106115221553312) (lf 8560181067388035842110) (lf 106115221553312) (lf 106115221553312)) (lf 61030076604459) (lf 123151745122315)) (node (node (lf 10805829787) (lf 7305658327697637818380) (lf 10805829787) (lf 10805829787)) (lf 5302214727) (lf 136904835801273) (lf 119852807651352)) (node (node (lf 7046832169) (lf 828750302432985110) (lf 7046832169) (lf 7046832169)) (lf 16577519767) (lf 3244331) (lf 100059182432296)))) (node (node (node (node (lf 1138821) (lf 1144030862041055272) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 8560226081394077073430) (lf 4228243499) (lf 4228243499)) (lf 136904298930389) (lf 3490121)) (node (node (lf 1695889) (lf 1144040757645852716) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 1071957877524906022) (lf 136352328261814) (lf 136352328261814)) (lf 15637979301) (lf 3473791)) (node (node (lf 12282159251) (lf 8265096213702441074752) (lf 12282159251) (lf 12282159251)) (node (lf 116561454579844) (lf 8191291228506517274698) (lf 116561454579844) (lf 116561454579844)) (lf 1144045712428351662) (lf 123154631229492)) (node (node (lf 106113677893777) (lf 7969687075554907602964) (lf 106113677893777) (lf 106113677893777)) (lf 7584096337) (lf 3514795) (lf 85764860084252))) (node (node (node (lf 106501) (lf 7516618796) (lf 106501) (lf 106501)) (node (lf 35737416622121) (lf 7305676353091263610912) (lf 35737416622121) (lf 35737416622121)) (lf 69825498701915) (lf 3473755)) (node (node (lf 270353) (lf 105558217064500) (lf 270353) (lf 270353)) (node (lf 434205) (lf 7674728336952530599984) (lf 434205) (lf 434205)) (lf 135805324288199) (lf 9060614168)) (node (node (lf 14698127515) (lf 6051198665889813790732) (lf 14698127515) (lf 14698127515)) (lf 729169) (lf 2023635) (lf 1035951068658057312)) (node (node (lf 15235063971) (lf 828753600833699860) (lf 15235063971) (lf 15235063971)) (lf 14698569875) (lf 3260687) (lf 85769423519772))) (node (node (node (lf 204817) (lf 1035933474257109036) (lf 204817) (lf 204817)) (node (lf 3691421747) (lf 828753601907441700) (lf 3691421747) (lf 3691421747)) (lf 17114587343) (lf 3391851)) (node (node (lf 3422724115) (lf 139646433067060) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1044943977549987910) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 136348502523944)) (node (node (lf 87971467526284) (lf 6051225687487578062860) (lf 87971467526284) (lf 87971467526284)) (lf 44535388921925) (lf 16712130743) (lf 116553870049304)) (node (node (lf 127005875298467) (lf 8191237155624174780436) (lf 127005875298467) (lf 127005875298467)) (lf 14564352199) (lf 3178785) (lf 8486457122796149047324))) (node (node (node (lf 86321394720901) (lf 116555749425196) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015777091751) (lf 7969930278730879074340) (lf 105015777091751) (lf 105015777091751)) (lf 123709957996704) (lf 3424627)) (node (node (lf 46732801187861) (lf 123152819290164) (lf 46732801187861) (lf 46732801187861)) (node (lf 5570617411) (lf 7969930296323065118788) (lf 5570617411) (lf 5570617411)) (lf 1630361895557480490) (lf 9060614188)) (node (node (lf 10671579287) (lf 1044936278015803404) (lf 10671579287) (lf 10671579287)) (lf 7449731143) (lf 136904768684216) (lf 7516618776)) (node (node (lf 10994736874783047434250) (lf 7969732112650693017622) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1108004269683425430) (lf 3244337) (lf 119852807651368))))) (node (node (node (node (node (lf 155653) (lf 136347495333928) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 7969786155846221561878) (lf 3020251173) (lf 3020251173)) (lf 66526963769429) (lf 3244351)) (node (node (lf 253969) (lf 119854284357676) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 7305703377987562766374) (lf 105015642841239) (lf 105015642841239)) (lf 7181459491) (lf 3449251)) (node (node (lf 116558702747794) (lf 1144040757645852724) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235326147) (lf 7969903275824812474438) (lf 15235326147) (lf 15235326147)) (lf 69826572574823) (lf 139646432804875)) (node (node (lf 14966841503) (lf 5903633724897170210836) (lf 14966841503) (lf 14966841503)) (lf 16040730831) (lf 1720444884563509310) (lf 1144019866924613656))) (node (node (node (lf 1204359) (lf 1144037459110920232) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 7969714100451206758426) (lf 11879702699) (lf 11879702699)) (lf 1558297154224275482) (lf 3440973)) (node (node (lf 1433735) (lf 139646433361964) (lf 1433735) (lf 1433735)) (node (lf 12819259547) (lf 7969885243834116915238) (lf 12819259547) (lf 12819259547)) (lf 57731273252903) (lf 9060319243)) (node (node (lf 5972893719) (lf 119854284357708) (lf 5972893719) (lf 5972893719)) (lf 1035941177349128326) (lf 1657386792662138960) (lf 9329049652)) (node (node (lf 1008911880453079196) (lf 7231844334202947633172) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15034097808) (lf 3227913) (lf 981870486713860124))) (node (node (node (lf 2483134469) (lf 954863182198259756) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 936849888300892192) (lf 62126769446953) (lf 62126769446953)) (lf 12913288357932669026334) (lf 3342687)) (node (node (lf 5436219409) (lf 105560230330420) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672799) (lf 7969930285327948841008) (lf 69823216672799) (lf 69823216672799)) (lf 127008828350631) (lf 9060122664)) (node (node (lf 18143888236557) (lf 7010429357724455305228) (lf 18143888236557) (lf 18143888236557)) (lf 58829174317131) (lf 135255098540210) (lf 819740897712504856)) (node (node (lf 15235113123) (lf 7305703368091958116372) (lf 15235113123) (lf 15235113123)) (lf 1531270608053633044) (lf 3211543) (lf 1035913683047710748))) (node (node (node (lf 221195) (lf 116553870311468) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 828759099465662500) (lf 1466515) (lf 1466515)) (lf 53332689952801) (lf 3285391)) (node (node (lf 14161191059) (lf 116555749425204) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 1044949475108126800) (lf 106115691389105) (lf 106115691389105)) (lf 8121098345) (lf 9060319276)) (node (node (lf 6375612447) (lf 6051252709085342334988) (lf 6375612447) (lf 6375612447)) (lf 1495239061920104460) (lf 16577781943) (lf 7516553240)) (node (node (lf 8486322024707295297670) (lf 8191246162823429537812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16577667271) (lf 3162407) (lf 5100634152)))) (node (node (node (node (lf 286731) (lf 105560632983592) (lf 286731) (lf 286731)) (node (lf 3288702989) (lf 972878684648833046) (lf 3288702989) (lf 3288702989)) (lf 8120967257) (lf 3440961)) (node (node (lf 647199) (lf 123152416636972) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 882806693175001126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15504007331) (lf 3187075)) (node (node (lf 30238650343447) (lf 136347495825460) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 8191291226307494019142) (lf 14161633475) (lf 14161633475)) (lf 110620845065368920025317422) (lf 105562444922932)) (node (node (lf 53328528777241) (lf 7305586274501646270484) (lf 53328528777241) (lf 53328528777241)) (lf 14966972615) (lf 140204243140798) (lf 1035944469373550616))) (node (node (node (lf 1335435) (lf 105557411659820) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 6125057710773940551712) (lf 11745452199) (lf 11745452199)) (lf 122610245001371) (lf 3391829)) (node (node (lf 1695919) (lf 954863182198259764) (lf 1695919) (lf 1695919)) (node (lf 12752076954) (lf 8781587019075087368230) (lf 12752076954) (lf 12752076954)) (lf 108203214782563847118569510) (lf 9060122648)) (node (node (lf 1269787) (lf 9150593983432754987092) (lf 1269787) (lf 1269787)) (lf 663623) (lf 1657386792259289136) (lf 139646432870411)) (node (node (lf 1335331) (lf 8560009907512451268628) (lf 1335331) (lf 1335331)) (lf 1745107) (lf 3195149) (lf 85769423487004))) (node (node (node (lf 11074183301) (lf 100063074762796) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491159056) (lf 7674728328156437577760) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15101321423) (lf 3490145)) (node (node (lf 11879587985) (lf 116553870311476) (lf 11879587985) (lf 11879587985)) (node (lf 12953575607) (lf 891820490707484740) (lf 12953575607) (lf 12953575607)) (lf 135805189808295) (lf 100059182333963)) (node (node (lf 88521223397525) (lf 7674512144379207122956) (lf 88521223397525) (lf 88521223397525)) (lf 99740291179273090748661770) (lf 8121147447) (lf 3489988632)) (node (node (lf 1368103) (lf 1044936278552674324) (lf 1368103) (lf 1368103)) (lf 117112149942421) (lf 3326231) (lf 1144000075715215388))) (node (node (node (lf 1269899) (lf 7114162220) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 7969786163542802956324) (lf 34638307581975) (lf 34638307581975)) (lf 1585320401054597152) (lf 3408241)) (node (node (lf 12013756563) (lf 1035947767908483124) (lf 12013756563) (lf 12013756563)) (node (lf 106115624272048) (lf 7305793463174249873470) (lf 106115624272048) (lf 106115624272048)) (lf 16712016103) (lf 119852807585803)) (node (node (lf 4228112407) (lf 7969714092754625363980) (lf 4228112407) (lf 4228112407)) (lf 5436465223) (lf 206716307161192) (lf 105557411659800)) (node (node (lf 7046766631) (lf 8191327227616722354196) (lf 7046766631) (lf 7046766631)) (lf 14161600663) (lf 3326247) (lf 7113900072)))) (node (node (node (node (lf 548899) (lf 1008922871206674472) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 7969885235038023893014) (lf 4228259887) (lf 4228259887)) (lf 15101272277) (lf 3293511)) (node (node (lf 1187975) (lf 126450951569452) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 972878685722574886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859781) (lf 3383707)) (node (node (lf 1252030385236410391) (lf 1144014369366573110) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 5704884293) (lf 8560262136579375169606) (lf 5704884293) (lf 5704884293)) (lf 139654017630414) (lf 119852807651339)) (node (node (lf 106113677910173) (lf 6125012668180596998164) (lf 106113677910173) (lf 106113677910173)) (lf 6510223437) (lf 3195139) (lf 1144030862041055256))) (node (node (node (lf 1597603) (lf 123151745187884) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 6494001599448057430048) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3359067)) (node (node (lf 2214731789) (lf 100063074762804) (lf 2214731789) (lf 2214731789)) (node (lf 532525) (lf 972878686393663536) (lf 532525) (lf 532525)) (lf 135805726957799) (lf 119856096296984)) (node (node (lf 10671595675) (lf 5534689831825006821388) (lf 10671595675) (lf 10671595675)) (lf 663621) (lf 679987) (lf 1116998270033264704)) (node (node (lf 11208532131) (lf 7305649324896429572116) (lf 11208532131) (lf 11208532131)) (lf 1794259) (lf 3162383) (lf 85767007600668))) (node (node (node (lf 1237127) (lf 954868679756480556) (lf 1237127) (lf 1237127)) (node (lf 105564995960976) (lf 8560181050895361425440) (lf 105564995960976) (lf 105564995960976)) (lf 14967070927) (lf 3424615)) (node (node (lf 1204243) (lf 7114162228) (lf 1204243) (lf 1204243)) (node (lf 12819292319) (lf 936857586492899398) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266164902) (lf 9329000488)) (node (node (lf 87971467575444) (lf 8781316788803793485836) (lf 87971467575444) (lf 87971467575444)) (lf 119860593516682) (lf 17114800375) (lf 100059182366744)) (node (node (lf 10847144907794660253730) (lf 7305793440084505690132) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 972894631594852500) (lf 3277083) (lf 9371810766343270563868))) (node (node (node (lf 42334217707533) (lf 981901273039798316) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015777091763) (lf 7674728330355460833316) (lf 105015777091763) (lf 105015777091763)) (lf 123709622460577) (lf 3506545)) (node (node (lf 29139004497941) (lf 1144034160575987764) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 7674737355146901635140) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098570) (lf 123154631229484)) (node (node (lf 10805829783) (lf 7969759128750899150860) (lf 10805829783) (lf 10805829783)) (lf 6375989323) (lf 136905708339416) (lf 123151745187864)) (node (node (lf 1400875) (lf 7305631311597431685142) (lf 1400875) (lf 1400875)) (lf 1108007568621060294) (lf 3309867) (lf 105557411659816)))) (node (node (node (node (lf 1204357) (lf 1008926169741606952) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 6051252716781923729434) (lf 7449468971) (lf 7449468971)) (lf 136354476007636) (lf 3162443)) (node (node (lf 1302667) (lf 7517061164) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 7305793449980110340134) (lf 16644513974) (lf 16644513974)) (lf 1613989) (lf 3506559)) (node (node (lf 819742003734659206) (lf 9150539929242110165056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630279) (lf 8560262142076933308496) (lf 1630279) (lf 1630279)) (lf 1144045712428351662) (lf 126450682724363)) (node (node (lf 123705863938193) (lf 8781343814799604269076) (lf 123705863938193) (lf 123705863938193)) (lf 15034097870) (lf 3547567) (lf 85765396955164))) (node (node (node (lf 172037) (lf 136347495333932) (lf 172037) (lf 172037)) (node (lf 62125695688745) (lf 7305703374689027883040) (lf 62125695688745) (lf 62125695688745)) (lf 69825498701903) (lf 3490139)) (node (node (lf 401425) (lf 954868679756480564) (lf 401425) (lf 401425)) (node (lf 368669) (lf 7969876242132420296752) (lf 368669) (lf 368669)) (lf 135805324288167) (lf 136348502523928)) (node (node (lf 14698111123) (lf 6124985642184786214924) (lf 14698111123) (lf 14698111123)) (lf 860241) (lf 2023603) (lf 1117015861950873696)) (node (node (lf 11476983971) (lf 7231871355800711905300) (lf 11476983971) (lf 11476983971)) (lf 1744981) (lf 3293455) (lf 1116978477548273692))) (node (node (node (lf 335889) (lf 105560230330412) (lf 335889) (lf 335889)) (node (lf 1499315) (lf 7305658340891777351716) (lf 1499315) (lf 1499315)) (lf 9371954918371161129118) (lf 3441003)) (node (node (lf 1812127763) (lf 981901273039798324) (lf 1812127763) (lf 1812127763)) (node (lf 4362592305) (lf 936859785516154954) (lf 4362592305) (lf 4362592305)) (lf 7584161895) (lf 139647305891880)) (node (node (lf 1302559) (lf 6125012663782550487052) (lf 1302559) (lf 1302559)) (lf 44535388921869) (lf 17114783975) (lf 119852807585816)) (node (node (lf 819750800901554310) (lf 8560172037099036901396) (lf 819750800901554310) (lf 819750800901554310)) (lf 14564352151) (lf 3211553) (lf 1008892085954936860))) (node (node (node (lf 702640716170477700) (lf 1117009263874179116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105015777091735) (lf 8560226089090658467876) (lf 105015777091735) (lf 105015777091735)) (lf 1013431976446263456) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 1117015860944044084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6644359235) (lf 8191291225207982391364) (lf 6644359235) (lf 6644359235)) (lf 13355938164155175485482) (lf 7516553227)) (node (node (lf 12819095707) (lf 7305793435686459179020) (lf 12819095707) (lf 12819095707)) (lf 7449862223) (lf 2089087) (lf 136347495333912)) (node (node (lf 11745452195) (lf 828753600967917590) (lf 11745452195) (lf 11745452195)) (lf 1108007568620961942) (lf 3309873) (lf 123151745187880))))) (node (node (node (node (node (lf 286725) (lf 139646432870440) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 882806692101259286) (lf 24741897609229) (lf 24741897609229)) (lf 8120901717) (lf 3277119)) (node (node (lf 385041) (lf 1117012562409111596) (lf 385041) (lf 385041)) (node (lf 100617327796375) (lf 7674638259462424887334) (lf 100617327796375) (lf 100617327796375)) (lf 1892579) (lf 3473785)) (node (node (lf 116558232961156) (lf 7517061172) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 8191264204709729747014) (lf 13624729795) (lf 13624729795)) (lf 69826438324327) (lf 139647305891884)) (node (node (lf 8191210140627843104918) (lf 6124994653782087483412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13893198023) (lf 140203773386943) (lf 119852807847960))) (node (node (node (lf 1335431) (lf 136347495825448) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 828753601236353050) (lf 11879702695) (lf 11879702695)) (lf 1558297154224209946) (lf 3457357)) (node (node (lf 1695879) (lf 1144050653250650156) (lf 1695879) (lf 1695879)) (node (lf 12819194011) (lf 8560181054193896308774) (lf 12819194011) (lf 12819194011)) (lf 61029808365639) (lf 9060024344)) (node (node (lf 2214797333) (lf 126450951569484) (lf 2214797333) (lf 2214797333)) (lf 581701) (lf 1657386792662138928) (lf 136348502523956)) (node (node (lf 8265006124671624773776) (lf 7305631310497920057364) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1728595) (lf 3260681) (lf 1008892084880736284))) (node (node (node (lf 10000375941) (lf 981884780365135916) (lf 10000375941) (lf 10000375941)) (node (lf 62125695639569) (lf 1044936279357980704) (lf 62125695639569) (lf 62125695639569)) (lf 12913288357932668928030) (lf 3375457)) (node (node (lf 10805715085) (lf 105560632983604) (lf 10805715085) (lf 10805715085)) (node (lf 11732417495893667069982) (lf 8560226095687728234544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 135805726941383) (lf 3489988619)) (node (node (lf 15944730714125) (lf 7231790286609372577804) (lf 15944730714125) (lf 15944730714125)) (lf 58829979623499) (lf 2023543) (lf 864776894657298456)) (node (node (lf 1351717) (lf 7969786154746709934100) (lf 1351717) (lf 1351717)) (lf 1531272257522401300) (lf 3227927) (lf 85769020932124))) (node (node (node (lf 352267) (lf 119852807847980) (lf 352267) (lf 352267)) (node (lf 1387137825643986964) (lf 7305703376888051138596) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1585320401457315920) (lf 3309935)) (node (node (lf 10403111059) (lf 1117009263874179124) (lf 10403111059) (lf 10403111059)) (node (lf 106115691389089) (lf 1071971072872398928) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642281) (lf 5100634123)) (node (node (lf 2080595991) (lf 6125039685380314759180) (lf 2080595991) (lf 2080595991)) (lf 1495239061920055308) (lf 2023607) (lf 136347495268376)) (node (node (lf 2751782949) (lf 8560181044298291658772) (lf 2751782949) (lf 2751782949)) (lf 14564253847) (lf 3227943) (lf 116553870049320)))) (node (node (node (node (lf 548875) (lf 116553870311464) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 7305793441184017317910) (lf 1433647) (lf 1433647)) (lf 6510288921) (lf 3211591)) (node (node (lf 647215) (lf 123152819290156) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 891813892429758502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908963) (lf 3219847)) (node (node (lf 10256632915856673923090) (lf 139646433361972) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 8338874188302428700867) (lf 8560226107782356140102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 110621361578709332299202606) (lf 5100699659)) (node (node (lf 87045020344130017658339344) (lf 7674521155976508391444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16040714439) (lf 140203706269886) (lf 116555346771992))) (node (node (node (lf 1597579) (lf 5100699692) (lf 1597579) (lf 1597579)) (node (lf 12819226795) (lf 6493992592248802672672) (lf 12819226795) (lf 12819226795)) (lf 122060489244874) (lf 3424597)) (node (node (lf 7600842271574581133446) (lf 981884780365135924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11946770586) (lf 7969786166841337839658) (lf 11946770586) (lf 11946770586)) (lf 131407277777123) (lf 9328558104)) (node (node (lf 10404098780955983101962) (lf 1008926170815397978) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 729159) (lf 974947) (lf 1008906381149601846)) (node (node (lf 2617548835) (lf 8781370836397368541204) (lf 2617548835) (lf 2617548835)) (lf 14698586323) (lf 3244301) (lf 1144000075715117084))) (node (node (node (lf 13221666949) (lf 1116992771199516716) (lf 13221666949) (lf 13221666949)) (node (lf 105564995960976) (lf 8191237162221244547104) (lf 105564995960976) (lf 105564995960976)) (lf 17114603743) (lf 3514795)) (node (node (lf 14027071633) (lf 119852807847988) (lf 14027071633) (lf 14027071633)) (node (lf 17114341567) (lf 936856486981271620) (lf 17114341567) (lf 17114341567)) (lf 9076870068535266394310) (lf 116557292929064)) (node (node (lf 88521223397517) (lf 7969660049559096819724) (lf 88521223397517) (lf 88521223397517)) (lf 99740291233317385788735498) (lf 8523800679) (lf 116553870016536)) (node (node (lf 56628540153895) (lf 7305766418486741418004) (lf 56628540153895) (lf 56628540153895)) (lf 119311307415701) (lf 3162395) (lf 7822239228152575868956))) (node (node (node (lf 1400971) (lf 7516815404) (lf 1400971) (lf 1400971)) (node (lf 65424633159703) (lf 891813892295540772) (lf 65424633159703) (lf 65424633159703)) (lf 123710025179345) (lf 3441009)) (node (node (lf 14161240211) (lf 119853881704500) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272032) (lf 7674737351848366751806) (lf 106115624272032) (lf 106115624272032)) (lf 16644907238) (lf 119856096297004)) (node (node (lf 6375596055) (lf 7969732107153134878732) (lf 6375596055) (lf 6375596055)) (lf 6376005711) (lf 206716307161176) (lf 5100699672)) (node (node (lf 3288670245) (lf 8560262109091584475156) (lf 3288670245) (lf 3288670245)) (lf 16577716423) (lf 3162411) (lf 7516553256)))) (node (node (node (node (lf 9518817198302440800260) (lf 116555346772008) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 7449485359) (lf 8560181045397803286550) (lf 7449485359) (lf 7449485359)) (lf 16711885013) (lf 3342663)) (node (node (lf 1302673) (lf 126451354222636) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 999900283486847014) (lf 136902151184567) (lf 136902151184567)) (lf 1908933) (lf 3408255)) (node (node (lf 1252030385236402194) (lf 1144014369366818870) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 14295802051) (lf 8560289158177139441734) (lf 14295802051) (lf 14295802051)) (lf 139654017630382) (lf 119856096297012)) (node (node (lf 123705863954589) (lf 7231817312605183361044) (lf 123705863954589) (lf 123705863954589)) (lf 7583965261) (lf 3318163) (lf 1008926169741606936))) (node (node (node (lf 7158066364012550996100) (lf 126450682724396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 828753601639006240) (lf 16040583343) (lf 16040583343)) (lf 999919527894007962) (lf 3391835)) (node (node (lf 3288473613) (lf 1116992771199516724) (lf 3288473613) (lf 3288473613)) (node (lf 532509) (lf 1044936280431722544) (lf 532509) (lf 532509)) (lf 131407277777095) (lf 123154362794008)) (node (node (lf 10537361555) (lf 5682263784414951669772) (lf 10537361555) (lf 10537361555)) (lf 729157) (lf 1666396739890462770) (lf 9060614220)) (node (node (lf 11476967587) (lf 7674584206371291693076) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 3211535) (lf 1035913683047645212))) (node (node (node (lf 1368199) (lf 981890277923356716) (lf 1368199) (lf 1368199)) (node (lf 12886352016) (lf 7969930276531855818784) (lf 12886352016) (lf 12886352016)) (lf 17114587355) (lf 3457383)) (node (node (lf 1543675923) (lf 7516815412) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 972886383511928902) (lf 17114325175) (lf 17114325175)) (lf 9076870067985174806694) (lf 9060614184)) (node (node (lf 87971467575436) (lf 7305586270103599759372) (lf 87971467575436) (lf 87971467575436)) (lf 119860392116362) (lf 16712130791) (lf 105557411594264)) (node (node (lf 10847144912193109426215) (lf 7674728321559367811092) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 117112082825364) (lf 3293467) (lf 1008892084881031196))) (node (node (node (lf 80999653353768227677749252) (lf 1008922871206674476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 7674737337554715590692) (lf 101717107957927) (lf 101717107957927)) (lf 123709958062288) (lf 3359091)) (node (node (lf 46731190542357) (lf 1035951066443415604) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 7969885260326791331908) (lf 5033730115) (lf 5033730115)) (lf 1630363545429098538) (lf 126450682658827)) (node (node (lf 12819112095) (lf 7305703363693911605260) (lf 12819112095) (lf 12819112095)) (lf 7449731147) (lf 136905708339384) (lf 126450682724376)) (node (node (lf 10994466657705893576714) (lf 7674566193072293806102) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 999917878626533526) (lf 3178801) (lf 5100699688)))) (node (node (node (node (lf 1335429) (lf 119854284357672) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 6125039693076896153626) (lf 4228243495) (lf 4228243495)) (lf 1794139) (lf 3195211)) (node (node (lf 1433739) (lf 136347495776300) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 7674728331454972461094) (lf 136352328261814) (lf 136352328261814)) (lf 127558517031076) (lf 9059893259)) (node (node (lf 18143619768341) (lf 9371900858127027437632) (lf 18143619768341) (lf 18143619768341)) (node (lf 1468229558850871362) (lf 8781623070961850581072) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 62129856913457) (lf 7113965579)) (node (node (lf 123708011454621) (lf 6051252713483388846100) (lf 123708011454621) (lf 123708011454621)) (lf 123159329751184) (lf 3383707) (lf 864776894657396764))) (node (node (node (lf 303109) (lf 139646432870444) (lf 303109) (lf 303109)) (node (lf 35737416605737) (lf 7969786161343779700768) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701855) (lf 3162463)) (node (node (lf 663569) (lf 981890277923356724) (lf 663569) (lf 663569)) (node (lf 1564735) (lf 7674737344151785357360) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 139647037456408)) (node (node (lf 8043492070650799079562) (lf 6272559594774731063308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 860249) (lf 1859795) (lf 126452897808486)) (node (node (lf 12013854883) (lf 7305658332095684329492) (lf 12013854883) (lf 12013854883)) (lf 1531272257522516036) (lf 3326223) (lf 1144000075715149852))) (node (node (node (lf 335897) (lf 105560632983596) (lf 335897) (lf 335897)) (node (lf 12282388643) (lf 7674593222366639472676) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 3457387)) (node (node (lf 10134659219) (lf 1008922871206674484) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 999910180299456586) (lf 35738356162593) (lf 35738356162593)) (lf 62129454243881) (lf 3490021387)) (node (node (lf 2214846491) (lf 7231817308207136849932) (lf 2214846491) (lf 2214846491)) (lf 42336231399437) (lf 2089207) (lf 123151745122328)) (node (node (lf 1035923583015338118) (lf 7453376399873705295892) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14967054535) (lf 3244321) (lf 3490021416))) (node (node (node (lf 702640716170477700) (lf 1144030862041055276) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135802505339063) (lf 828755801064947750) (lf 135802505339063) (lf 135802505339063)) (lf 123709555343520) (lf 3375481)) (node (node (lf 117108525670547) (lf 1144037459110920244) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 8560226106682844512324) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 9329049644)) (node (node (lf 14966579355) (lf 7674728317161321299980) (lf 14966579355) (lf 14966579355)) (lf 14027448523) (lf 69826438225983) (lf 139646432870424)) (node (node (lf 95668988559498) (lf 7305658333195195957270) (lf 95668988559498) (lf 95668988559498)) (lf 1108007568218308758) (lf 3391797) (lf 126450682724392))))) (node (node (node (node (node (lf 548869) (lf 954863182198259752) (lf 548869) (lf 548869)) (node (lf 3020251149) (lf 891813891356016662) (lf 3020251149) (lf 3020251149)) (lf 5973385241) (lf 3309887)) (node (node (lf 647185) (lf 1144034160575987756) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 7969786164642314584102) (lf 105015642742935) (lf 105015642742935)) (lf 1859779) (lf 3506553)) (node (node (lf 116558702747780) (lf 136347495776308) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161600707) (lf 8560199086184591867974) (lf 14161600707) (lf 14161600707)) (lf 69826438324303) (lf 100059182432267)) (node (node (lf 1318945) (lf 6493929535256949604372) (lf 1318945) (lf 1318945)) (lf 14966972619) (lf 140204243271902) (lf 139646433067032))) (node (node (node (lf 1597575) (lf 139646433361960) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 1044936278955327514) (lf 12819243183) (lf 12819243183)) (lf 1558295504352788506) (lf 3490125)) (node (node (lf 1433759) (lf 864791188308672564) (lf 1433759) (lf 1433759)) (node (lf 12752142506) (lf 7969930279830390702118) (lf 12752142506) (lf 12752142506)) (lf 61029808136231) (lf 9328459800)) (node (node (lf 5972893717) (lf 7517061196) (lf 5972893717) (lf 5972893717)) (lf 5973352519) (lf 1657386792661942320) (lf 136347495333899)) (node (node (lf 1008911880453079184) (lf 7674566191972782178324) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6107603027) (lf 3293449) (lf 1035913683047612444))) (node (node (node (lf 11074117765) (lf 1008906378532012076) (lf 11074117765) (lf 11074117765)) (node (lf 91880723694654925561987088) (lf 7305766425083811184672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101321435) (lf 3408225)) (node (node (lf 11879456909) (lf 1116998268757737524) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608588390430) (lf 8781587024572645507120) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 135805726941351) (lf 9328558120)) (node (node (lf 18143888187405) (lf 7305577262904345001996) (lf 18143888187405) (lf 18143888187405)) (lf 58829979639883) (lf 8523817079) (lf 1035913683047514136)) (node (node (lf 10773096719422698307588) (lf 891813891221798932) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 119311307530437) (lf 3277079) (lf 85769423585308))) (node (node (node (lf 614411) (lf 123151745384492) (lf 614411) (lf 614411)) (node (lf 1499191) (lf 7453277329477995986980) (lf 1499191) (lf 1499191)) (lf 1585320401457315872) (lf 3342703)) (node (node (lf 12013723795) (lf 1144030862041055284) (lf 12013723795) (lf 12013723795)) (node (lf 106115691323553) (lf 1044953873154637912) (lf 106115691323553) (lf 106115691323553)) (lf 7584161833) (lf 9328754732)) (node (node (lf 4228112411) (lf 7231844329804901122060) (lf 4228112411) (lf 4228112411)) (lf 1695823) (lf 2039929) (lf 139646432804888)) (node (node (lf 3288670247) (lf 7969930269934786052116) (lf 3288670247) (lf 3288670247)) (lf 14967005383) (lf 3260711) (lf 119852807585832)))) (node (node (node (node (lf 286739) (lf 123151745384488) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 7674728322658879438870) (lf 3288719403) (lf 3288719403)) (lf 66526963769369) (lf 3227975)) (node (node (lf 9961593105864873607178) (lf 1117015860944044076) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 9076626847213796245654) (lf 909828290939273254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638225093) (lf 3416479)) (node (node (lf 1252017190694215698) (lf 1144050653250650164) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1613893) (lf 8781587036667273412678) (lf 1613893) (lf 1613893)) (lf 110621361574202983892762670) (lf 9328754740)) (node (node (lf 87046200935750735069642768) (lf 7969669061156398088212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16040845519) (lf 1148553160883421374) (lf 116555749425176))) (node (node (node (lf 1335443) (lf 116553870114860) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 7305649331493499338784) (lf 16040452267) (lf 16040452267)) (lf 122060489244826) (lf 3473749)) (node (node (lf 1187857) (lf 1008906378532012084) (lf 1187857) (lf 1187857)) (node (lf 104465551409306) (lf 7674737340853250474026) (lf 104465551409306) (lf 104465551409306)) (lf 128108608643271) (lf 100064618266648)) (node (node (lf 85232590831888008332066826) (lf 9150593986731289870426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 860231) (lf 974931) (lf 100064618741814)) (node (node (lf 2885984291) (lf 6125057704176870785044) (lf 2885984291) (lf 2885984291)) (lf 14295916739) (lf 3260685) (lf 85765396987932))) (node (node (node (lf 13221798021) (lf 1144014369366392876) (lf 13221798021) (lf 13221798021)) (node (lf 12886352046) (lf 7674737335355692335136) (lf 12886352046) (lf 12886352046)) (lf 15101321375) (lf 3359079)) (node (node (lf 14027202705) (lf 123151745384500) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117047) (lf 972885284000301124) (lf 140200686117047) (lf 140200686117047)) (lf 8781695141208057757862) (lf 123154362794024)) (node (node (lf 86322065875085) (lf 8191020978444014092300) (lf 86322065875085) (lf 86322065875085)) (lf 981897982089117834) (lf 8523800631) (lf 7516520472)) (node (node (lf 56628540203047) (lf 7674701299961603538964) (lf 56628540203047) (lf 56628540203047)) (lf 118761551708356) (lf 3195163) (lf 8486367050803601473564))) (node (node (node (lf 1663115) (lf 136347495530540) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 936849888569327652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025179297) (lf 3457393)) (node (node (lf 7748434236364146507923) (lf 119854284357684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624206496) (lf 7969885257028256448574) (lf 106115624206496) (lf 106115624206496)) (lf 61030076801099) (lf 123154362794028)) (node (node (lf 6375858207) (lf 828753600296828940) (lf 6375858207) (lf 6375858207)) (lf 7449747535) (lf 206716307046488) (lf 116553870114840)) (node (node (lf 7046766629) (lf 8560289130689348747284) (lf 7046766629) (lf 7046766629)) (lf 14966907031) (lf 3195179) (lf 139646432804904)))) (node (node (node (node (lf 1106053) (lf 116555749425192) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 7969930271034297679894) (lf 3154468903) (lf 3154468903)) (lf 16711950553) (lf 3457353)) (node (node (lf 1433745) (lf 1117019159478976556) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 1044936279760633894) (lf 12886417590) (lf 12886417590)) (lf 1908901) (lf 3441023)) (node (node (lf 100615985488019) (lf 1144014369366868022) (lf 100615985488019) (lf 100615985488019)) (node (lf 14295801989) (lf 7969930299621600002122) (lf 14295801989) (lf 14295801989)) (lf 131407076245678) (lf 123154362794036)) (node (node (lf 123708011454623) (lf 7305604288900155785236) (lf 123708011454623) (lf 123708011454623)) (lf 62128917192781) (lf 3482023) (lf 1117015860944044056))) (node (node (node (lf 1089541) (lf 7113965612) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 7305658338692754096160) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3440987)) (node (node (lf 5435957261) (lf 1144014369366392884) (lf 5435957261) (lf 5435957261)) (node (lf 434221) (lf 7305793455477668479024) (lf 434221) (lf 434221)) (lf 131407277777063) (lf 126452897726488)) (node (node (lf 120407060603027) (lf 5903624713299868942348) (lf 120407060603027) (lf 120407060603027)) (lf 860229) (lf 2023651) (lf 1008922873824018516)) (node (node (lf 12013838499) (lf 6494001592850987663380) (lf 12013838499) (lf 12013838499)) (lf 1728659) (lf 3244303) (lf 85769020866588))) (node (node (node (lf 1630343) (lf 1008911876090232876) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 6494001601647080685604) (lf 1466419) (lf 1466419)) (lf 140202699612367) (lf 3359083)) (node (node (lf 1812111379) (lf 136347495530548) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588483047582) (lf 999907981276201030) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1908841) (lf 9329049640)) (node (node (lf 86321998758028) (lf 7969669056758351577100) (lf 86321998758028) (lf 86321998758028)) (lf 981897982089117834) (lf 2040055) (lf 5100634136)) (node (node (lf 10847144912193109418018) (lf 7969876226739257507860) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14967054547) (lf 3326235) (lf 85769423781916))) (node (node (node (lf 81000833945388945089052676) (lf 116555346772012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 7969885242734605287460) (lf 101717107957911) (lf 101717107957911)) (lf 123709958062240) (lf 3391859)) (node (node (lf 46732801155093) (lf 123152416636980) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 8560181070686570725444) (lf 5033746499) (lf 5033746499)) (lf 1630363545428901930) (lf 7113900043)) (node (node (lf 14966595743) (lf 7969786150348663422988) (lf 14966595743) (lf 14966595743)) (lf 6375989319) (lf 136905708208312) (lf 7113965592)) (node (node (lf 90068884478223274941366282) (lf 7969714098252183502870) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1108007568621060246) (lf 3211569) (lf 116553870114856)))) (node (node (node (node (lf 1597573) (lf 123152416636968) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 7231844337501482516506) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 3342667)) (node (node (lf 1695883) (lf 139646433312812) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 7969876236634862157862) (lf 16644571321) (lf 16644571321)) (lf 1892455) (lf 9060024331)) (node (node (lf 1677910037) (lf 9150593972437638709312) (lf 1677910037) (lf 1677910037)) (node (lf 15503777987) (lf 8560289163674697580624) (lf 15503777987) (lf 15503777987)) (lf 62129856716849) (lf 9329000500)) (node (node (lf 864779649745649808) (lf 6125039689778361270292) (lf 864779649745649808) (lf 864779649745649808)) (lf 14027440272) (lf 3178761) (lf 85767007567900))) (node (node (node (lf 565253) (lf 864791188308672556) (lf 565253) (lf 565253)) (node (lf 62125695672361) (lf 882806692772347936) (lf 62125695672361) (lf 62125695672361)) (lf 69825364451407) (lf 3277151)) (node (node (lf 3288604689) (lf 1008911876090232884) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 7969885249331675054128) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526599) (lf 85771235426332)) (node (node (lf 1286173) (lf 6493920523659648335884) (lf 1286173) (lf 1286173)) (lf 12101532535098593296452) (lf 1859763) (lf 85764859985944)) (node (node (lf 15235080355) (lf 7674593213570546450452) (lf 15235080355) (lf 15235080355)) (lf 1531272257522515988) (lf 3195157) (lf 819740897712701468))) (node (node (node (lf 1188972293469110276) (lf 1116998268757737516) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 12282388627) (lf 7969741127546529169444) (lf 12282388627) (lf 12282388627)) (lf 53332690018385) (lf 3506539)) (node (node (lf 10403094675) (lf 1035944469373550644) (lf 10403094675) (lf 10403094675)) (node (lf 4362477601) (lf 1044946176573243466) (lf 4362477601) (lf 4362477601)) (lf 8121032807) (lf 105557411594251)) (node (node (lf 2214846487) (lf 7305604284502109274124) (lf 2214846487) (lf 2214846487)) (lf 44535388872717) (lf 17114783927) (lf 126450682658840)) (node (node (lf 1035927981061849222) (lf 7674737328758622568468) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16577716441) (lf 3277089) (lf 100059182366760))) (node (node (node (lf 79174300680324) (lf 1008926169741606956) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107859607) (lf 7674611237864660615206) (lf 101717107859607) (lf 101717107859607)) (lf 1859683) (lf 3408249)) (node (node (lf 117108525670533) (lf 126451354222644) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 8781587035567761784900) (lf 13624713411) (lf 13624713411)) (lf 62129856929895) (lf 136347495268363)) (node (node (lf 12819095703) (lf 7674737324360576057356) (lf 12819095703) (lf 12819095703)) (lf 14027448519) (lf 1720444884563640414) (lf 954863182198259736)) (node (node (lf 26941055131685) (lf 7969741119849947774998) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 3359031) (lf 7113965608))))))
set_option maxRecDepth 524288 in
private def p21986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c427642918aca0a2a144c2890a760a422dbc0550b6d17b610785ec8d1f01845dc468d80ae2d22345c15f173d1a0e1098bec8cf3019c5fc4675843a300a338c3731779199e02b8bf68ccb057c5fd466382be2fba32ec04b039104b6031812c83ef01940fb412f80c604ba098c063026101d603080748697019c1a5434980ce0d2203bc06100ed07e603281f8869b019c1a646538d0619e2326c6830ca5188634786208b671a2c2d945918d16164230dc68b0c35192e326864a8c77193431d46318c9a18c2313c64d0c4d186632686188caf19c432e46558ce21952312c6710c49185e33886168a6b1a4c29a464f8d26195a321c6930c9d182630486668c831824321463f8c8219922f0c6630c7d177e33185de802b1a3400a45938d1a178229ac6750a6900562c980148b23164400a4c2182ce08641624bab81b62eaa5e4c15d17912f6602a8bd8970f155c5c34b6780da2d9a5b2c06d16c92cfe0668b3e80ff01a403f4b2d80aa2cb20edc05503b50d46037835086ab01bc1aa41e380aa078a0efc05503bd077602a81dc83c301540f041fd80da07f2191c0570645046e029811a810301a40404b2580d62c9209ec06b02792c8e02a8b228bdb17b40fb4c0d82e62e960298ba49793018c06b8141025917de05d8bc880fb01a403e45f380a605cc08d45ef842602fc16e82468b6307dc2f785f30d1a19042fb85b1048e01d416c8c0c983f008c0188322983b11cc1d04c1b82ee11bc0d04c1988b60ecc2194c179776181e32086068c3f182430f45cd8d16173260ac061016a08240218074982701ac0be867a982305cc05645b989b62d8a047c5b9011d2fde067837f015919ee06785c5870202b22dbc08f0b6e19ec2e28bf70219303e0328bca981b04fc0cf46518cee19425fcc2f717f12eb65d6808e972b085c5ca460d8c1a1876346861c981701b411180ac86a701bc1a94baf811e2ebc0874c0988260c621abc06f06ad301e02a82250159300e0b380631805301613585e89807036c600c26b179516f62de808e97ff15f41644bfd879a106a5fdc121021d2fe6278834c97ef099c0ed45b38b66023a5cbcb9703a52fd62b882988cef1a3c33b853497e7079401e805e97e3168c2fc4bef824202e40f382110bd12fb616e824a97d7056c04a80a70afa0b1c5d1c2d904a517a65dd86410bd20744007800517452eee2d385c917752eb65d681d48c0b198c3024be9976217425f3c6410be51856304861497cb05445aa4be3808e06d40e445b58b6a023a5f0c567053519be02a866e97bf0e9c1de41f580ca07d25eec54717b710e4300460b8d02182a5ecc22503b52e0e1d38409170516662cc86308cdf08943374bd7882e0a6a5eac5470ad518d6347863496a72ec42f846818d061a022ddc5bb011d18ae347862a8bdb17b45a9824697a70674177407b818a01ea348c6930d22160a5e8c38301592e66029817f17312f3e34585ec979b0ac443045e58cf617922d1c67b0b452f260f38bc89797023c5d78114976f033423981a6849317bc5db8248979300ec02f45ab8d1a16aa5c8cb9104912f1e34685ee975b2eb42f24bc5833a0bc25e1c5b7011d183e33d860e978317a43208612977f06c40e94bbd85ee0c725ddc05f000604325dcc075048e16ac5dbc68d0bed2ed6037837d01592ece5d7808e8bf717ec0474bb18cf617125d7c5c5175b19ec2db45fb8b722d2c08645958b2a17ea03dc06902a201ea2e0c68b0b812e7e01e80b902422e3e02f808f171e167a2e9c6630ba5178e5cf85e2975705940864ba98d16178a2e7c68d0b9d2e9e2ec818e974b037408d45c78b8e198c2f34ba3821a017c5d0c5c1173f1a2c2cf45bf8d1a16fa5cec5950bd12e6e34a86598d1e19625ccc27b02352e5e2f4808f0b2a16ea5cac1b103a12e4e1238b91811e17d45c7c68b0b6501ee022807a971b0154118866f8366076a2cbc5970cdd2e2e2a3858117132ca42b44b2b803e00cc0e446498a8e2caa300c40b0732138c324459b8b3618025c3c4150aed2e160de81bf0a852e0e1df8b818c6215b42ccc5990d0d16762ce869096ff152426f85688b07151c2c145fd8d1e17f22cec59d0cfa15b25bec559052a15da5bdc5470ad92de60dc803496ef18b41df45ff8d2617fa5bac46516e718ac347864696e30e9c1df46798cf214d2316c6830c592dbe2a9858896db18a4319c6930c652dae0ce847c96d30aa4155826103f92d9e0e1822f03f92d9611581fc96c715fc2918b618d221a4c33446498ad20e8e23286810d0619221cdc39b01320e8a5afc01b00620c620dbc1b7036a0ab25aec2a9055a01b40da822d03f92d6e16682a896b30fbc1f380ee96af01bc1c2830506ad2d5606e810096a71a2c2fa4b51813202a40d04b4f80ae15841914b4d8c222d2e33185c696930c8c25784b90a852d1e04f80a5006906e60db81b90a852d162ab857296870e3c056463d8a6e14f41fb41a98d1618f20d1c1a9012a068a5a0c5530aed2cfe238853987020e821fdc0cb05d2094a1fac3fb0a720fd259ec3f707ea158459d434f80de0bfc1a74b3b86fe2ce602b82fd06452cde0bb84710702116a1a7c37d069d2cd62a58b33881e15b2598c34509ed2cbe1a28426965b13245914b2b8ad61604594c67d164f1a4c3484b2581da04f21d8c54b0ad90ebe1d783b100692c8e0dd822b03c5) (ReplayFast.packedGroup 6 0x15435789f11aa7352455349f18046005c4d081050e7201540298123024e2612357c6a90aae1abc39bc7371343015c02983ab07f11cde39b87398d6a10043584737880e103439b46c38e5a073439c46af8d860a54354805700a6008c00b8d49142e155c1fc8573075604144f3811f09d61a946a986ae8d8715dc354c6c30d5126264d08121024a26224d0c9a1023e27c26aec1d70b8e04526adc023002e0412361c4150046005c6a486c31ab604144e44d5b80a6356608f8a088d8715c402e86c29aaf140c59046ab8a9e1aaa6aac5570ae91aae2bf868f8d1e1a6a354c6ab056e1aa2366c121024a2632361c6c30d4a015c01180170d9a041407b89d193be0cbc4f449ab852a1b2435285710046005c090811f04d6105408289ab05ca27426a9c1cd0d6d354602b8055065e07ac5504d4f80aa014c16a8d4d84b60a4a6a5c05700a6281c0908a409a930294049839c94c7079c0f28a629a8f079c3524d4580ae015424284d09a87015c0f38ab098a305846284d4184222e5a69fc25b055134f60d68d3b843e074a69ccb47064534de1c683229a6b12f43064d33815202640d34d318132025c2c2851a9a5f0bfc1ab4d2d8abe1622695c215016a2f0a694cb8503b5349e20f813097ff05bc1108bfe9a4b059406d81149a4705b42dd4cfd842e075a66ec16b02290a0e2268bb91872104c6798cdd19fa11d4606828307560fcc1e78b3b097e150a690c19508f1347e32b86389a3b156c2c34d1b875634662b285429a2f157c167858a8a5f05d464e425588720954298852f09e62e6c2bf4255887209546884d158a8e15a2689c15502a6011403f4d1188721082687c4ff090213ca686ca8b064a2a32685ca7d151e13c454c4d09872e0d1456d4d078aa207342ed4d05872a148a681c5550ae9340601581da99ff105c2bb4cfd875611342ae83f699f72c9c2c04cf9886e13f42c64cf7820a055a67ac4fd0b1133ae034806b19d533ce2098c7699e3143431f85ba99df26740a1893899db13942b54ceb833a0552674c34508413396037806b19c9339e034806b02a933961d6843299c7006401581c88d1300e402f459b8d36192c23442718a9609c42b6859b0d1133863188cdf8d0e0ec266ec44d08ed336e21c84228aef155c2bb4cd9828a25aa66bc22b0376077266acba10219070e112860c838307040e1854299a7019410785ba8c1b06cc0ee434d86e20bdc18e860d069916460d6859099a30dd417b84a70639333e06d8bae999b019c1b985b2999707c454b4cc9843a05bc5e14cc78246044a22fc45f088933162a685809987032c0bb80ac99832b3c1998ae0997f088c0fe4cbd86fe0e7a348c6910cf932ee1d384229963014c6584c6d876631b2659ccb3053932e62928cb78b2e1a12659c55702ea32ca65ac94d024624ca659c1a7082e0a5c2bb4cb180ae0fd2657c38d0b0d32b606680c512952fee1728bfa995707fc0fa4ca980720d6c03b4ca7883e0d22652c04b0209328e26481e2825b059406d812c86970dd4278821b016e0d6c03b85a9179e186c1a5801303f13286238839c993f02f41b48bae993b01b411680ac9937035406d8934993308040d881f4992f013c01a4c958ac6150a63ec38518f92ece0af8bb30225324e27a82bd03e60a9a12ac63b0d3618e432b850109e614b42bf424f84aa025c1274c918596096c153443f887e141c2bf4c8999120bc2647c4dd0a4932362818c8b87322d8a644cc2f08f9321e325869a990b0ecc2174103820e006c0814c838a021602640c22d05ad31fe1d683ce98fb0c1419144678872119a63dc3ad07a131e62b283fc851b159414643d387560f4a63bc3ab07a131d628084f698e706741764c718c8e1192637c43908492dde5bb863698db04e42174c6b8912121c01a4c69875a10b20cac19b032a02b2633c6810761319632f862718c70e541b14c618c4a18e238dc06700c2318237ac6f5056e1c6a630c39706c5317e11b818705dd317631b8c5b8d0215b262cc2cd0b11315e1d384268c27184c3078b9d1786002c0e94c5580ce0dd42d94651803607222edc651095101d60c685db00e92d36024807c834b03340d245c582ee03342e246718ce22d3408a4c53828e01d2628c21305ba0b12627c21305ba16ec30382c495772aec55f8335156d2aee192832d1575313611382e3187910a62148b24989705e408d4c4982d609ac08641f783fe06bc0fb4c4784a202ac1cf4b05960a0db41bb8b00960b2c641b58b04988b12fc2628542860f0c24183854298870c0418c4c4186fe0c8a61fc3ab079d2d4e5a981f897db031c5f645e3835a2fcc2f181d0987b033c1294c3b8b3e0db42d94c398aba11342c54c378302046a5d3c5c1174d30d611482509823014c60841a588e20692619c2d71863096c1564c2f844e060c33d4b4383062d0a616c49f0645176e2d585da98570e3c6154b43846a2d0a615c585184530a61bf839c984f03141cf4c258b662e9a611c2350a3106de0db81c8980704fc08045b18176083c0328201007216c25fdc267052d2fe6172829684930e3405641f7841e09240fb4bf78b0a08d416b4bef819201fa2f6c06503fe06bc2f64303819a0682180c3030602150a5f6c04700fd2ef602f8ba117552ee62ae844d0b0d1a3e3258464808702d402182090d1d2e7e066839c96930e9c18983bc8d27)) (q (ReplayFast.packedGroup 6 0x1af24d9ca5d1961262e052809313152696197832b064a053465880a50126276c57e898b94ba0e720a6ccb1014a024c0138017029a0c641e6849506560cbc4f48c09073905364e38cb10086015c17d8a7313be1cd402b833b13ca270c2b88053131605b41b680bd00aa26f40a689dd1786179424c89b303ca06b434581d1134a099c135829905ca27320a6c05700a6262c4da841d00ae270c029898b02da0db405e814d132f16f43208440829b024c02b801700c2018c4a38997029a01f24e1c05500ae26f4108821d13862734697c2e314f12776052805700ce34bc4ee4a7394e632c26b4c05700a614f429b83fc8c33186419f49c785f632c402b89ef079a271c19589c89ac314ec1fe45998b320ef2658c043086e32c26a7c0bb03ce08445b9c5b3175e167c001805e84d309a45c54b1385d230f257acb1315ea0cf457b4b13866a0cdc5894b1b865a0cac1978b1a80872dcc0218d4e9ab706c45cb4d4f85f60cb4197832506562c6c24a8af896e7010c584c05700a60bec4ec89e316120cd419c8af3142212640918b7314e92c2602b89d916120ccc24a8af4977f085c5df45e383ca178a6a6c23703ce1ce25fec16b18092dfe3488bd495f708245c84ae18aa615ca53cc0a30126094a53bc55f1a9d0be61658bd280870be452e8042949729241958a4a949b2bec2398a4c94e70f346ad4a5d8826356a4f7c027002e0c6229ac53514f127ae2b28d4c93c7015c02a8aa306722a824f0ca77067229d24ecc9d906720cec58949d996120cf458642f985f2010e02189d885f30be402b82fb13be0ce44f089e300a6262c23789b5934a048402b833b13ca297402a89bd09322dcc4d942f9814a024c195832f065a0be44f689e913de11b41ce42f980860be46a489b48d9f079c36749b5864a0cac4da89d493b31ad402e86ce936b276424c89b493b301544df853583ca1b3a17cc325065a0cac17c42fb814a024c1cf42f9804e005c17c89eb1812276217cccf3004e005c17c831913a90be6013801708da0c644eb426d99e60c62134c4a7043e2f0c307831d00220bec17c8bcb04da09a42b485350cf9010e22e80428c2318443078b4b17860024087497d8d7615b45bf856f0a8a1adc26b8d448db314f429b83f88c33186434344d38146024c12840438e6a1aa402a805315c2134c36c8bfd14e635a419280431a922a746b08a0e80871aa45fe80a50146028404980550742292c54e83fb1ac606840a881e515720b6409f804312f935a605280a30142024c02b80551ad20e845508a4f03ca0fec6b181a102a22af416c813f12fe010e10880429ad30294049805700aa014c1d08aa1142235860f281210d4929ce6b0873514e60c9424b80a50126015c1d08a7494e7134c36c86a917fa1cd453986d90d522b8420d8d610922359e14d8a8584b6346a539c0a501260e8453946d99ac2135c39a8a85065a357c36c4d65843a301236cca85065a0c946b087350d520294049805507422a9c57c849914f2079436c4a858d522a1439a80a50126015c6b44d6189a61cd4052809300ae35846b2833d066e359c6b4c39d1611359e354805717fa35245794d6580ae35245864d618e6a02940498325065e35841ce8afc9ac30cb435484d317fa0cbc05280930e6a0e7458d44d38e6a02940498d6109a60cbc1ce89e889a71cd4052809300ae3592267c4d30a6e133a6b0c735014a024c02b8d611acb0e744ef4d618e6a0c941968d491ac227526b1c0a10126069a6b0c055137e135c3548499136a079436c8d5f874615ba570c735014a024c570839d13912b8639a8d5f0e6a02940498ae100ae1cd40528093065a0e745694ad595aa0cf41968ad895ab2b541978ae695c30e745704d5f8d520294049805708360f341d08d529aab0c9456c4d5395a628861928acc92bf257c510814512d1257e0a3814112bd2bae2e0810c8e6b0e4c1cc873494532bac33a8a289a97015c02989f3023e26926a1c69f0b65333e2a3857e96e707943524a858816103435d473d893e13b236ac2e5034d1b260b28cce8d8709ac10e86a117651aa635486c90d861cf42b88a850146024c02b805506562a3436a82531a852a162b880a10126069c35a832b1a951cf636186a90e7a028404981a715092bbe5b983c4950b015c029833b065628540908a529507154c2ba46c38d861cf635a873d0d5126ae1998a0c8d871b2402a8053135615c436182cb0511297602b832b0666274a528c05313111b0e364841513561aa43618a5094b70cac1998aca94a31b244d5857100aa014c011801713f6047c08289b89463156414a857493571b243548d550656015c02a80530676017455289ab14291cbe07b83c48d931cbc35485770d92296a361c6c30daa1b3a364cb7d00ae0154029832b14a2284c55182e514622bbc02e826b0d91296e0508093034e2946518805700a60cac509812114a128c635a873d87321ae236ac3990da9073e5f9859f039e16ca397c5570e6d1b0e27586c307321cbc0e6873c8e73015c02a8a5b03da2a0a357c05514ba07b454246a98d5e1aa45188d5313421ce26a9c6a50146024c6a981e71a92094c5614d5380aa354a518c0a10d5e024c0d386a91462014c09181291a9227d2518ca311a922952518c0530242352450b49f993f2048451849f183ce049c4d849a18aae2682357c5570d52) (q (ReplayFast.packedGroup 6 0x351a188c14702822582170c2e1004a047c35486ba85c30294049839d002a0cbc1958325065a015c0298b1b15f20fd421b8d5f00aa2a9c24c85348513192c235426d817e2eba06cc02501b2047c136801500a60cb4505426d804a03c406c8a51002a014c19586c31ab1036606c805b0d49036600a832f0656015c02a80d905f6354c5488ae317e6126453740d9802a0cbc19580a50126015c06c8ad515c6307413640d9892a0362136c2fb004a014c2cf85c1002a0cac5218a09038f057c0c7c0d5021d03ee0b6810e81b3167c2e0801506560c94196802500a62b3c5668a0501aa03642398665147d036600a8325065635245664015814a024c02b801501b22c2407d8a5b031d03ee584805701b20054052809301f62b6419d818f983a2b4a07dcb09004a014c02b80d9140e047c02a8a8d002a1b0c56980bd01f6167c0e340fb81b200940298057140e047c06a801516121b0c56980bd01f611bc56b816d06da063c1368ab105ce29e2136c05700aa2a340f382111a85071e5f9849914d9063e0298057140e015454682891592087413586a10bf503ee06c8057002a014c5038b090d862b4c26b83ff00aa2a3435487350e7603ec0c782bd04d60a24396418f80ae2ac40c38ac905ce1cc4170860b0add03ee02b80d9002a2c243618ad30e6a01543678a8c81b3005401280f1014a024c02b8027002e03ec06c818f038e2afc19c826d1579071e0c780d9002a009401d8591023e03540e3831113c617dc2d085bf0126009c00b807d063204fc35e41c78b22047c05d80f1014a024c02b8055038e27642c98693067a2a9458382110bee167c650865d16291a4e08f80bb014a024c02b805515462c0c10885f70b3e328432e8b108b27009c00b834f18f60c620e3c591023e00ec02b869313c6079c2fb85a10b2612644f081c712fe0ce44c041c7835a08240e3469381e202940498027002e09b6136839c8cbb05b4666459180ae014c509833905f62842188c0a5184d063e06c8025002a1b0c24a80fb00ae01540c7811f01aa1a7418882e51ac611bc2c8833b15422af458585f702da16c62cf85c1021d164608f805700aa2a945868ac1162a084405e85f702da30ea188c18f00ae01541888aa5161a2b045788211017a079c5fe431180ae015419d8d5115422af4576821101762ff20c7c05700a6284419d8a1481b3005402b818f15ea1b0c06c418f804a005417d818f023e03ec35284970d25063e02b80531356284207dc2e914f1036606c8333066e2c3206ccaf306762bda00ac02500ae036452080151476015c02989f301aa015451b80f11a96028c0498d2f148e05ac10e826b189217243038ba305890056012805700a603644f980d500aa28dc0788d4b0bee08442cf8bcf0b823124523801501f625a44af82a5193228e207dc02501b2197400ac05700a627cc06a80f11a96015451b85f70b3e16842df85ab017600ec07d83bb13de2924189831100ee00544b48a3917c628bc351859081b3009401d805700aa014c09282fb0b62134c0c7808902be058450389fd142228041998339067617dc0f38a0d142628542cf85a10ae22ea42df89ef077603ec00780d903a209c435d418f804a049402b805500a6063c5508a11157a1a7e06a869e831f009409280b90076015c02a833306761cd40c785dd0b46017c34987390bee2a6c24c8aa48e73015c55b849915811af61dd80fa8b6300940a3813f00ae024c02980170b6201f44aa45b1827e00940a380570126015400b85b100fa25c22d8c02501aa04fc0a3812500ae16c426989750d3f17dc2cf85c10cc91a4e6a680570e720794532465d827e16c6049801700f9005603281b1002910ee1d583d48793015c02a856109a10f0665b8522804b015c02a869307820ccc01282fb154105361358662808715841fe402587820ccc3498057004a05341e48043035a0bec32e8a748793015c17d89de829b0f04199814d014a024c02b839f1aa5010e1e0833706661a4c658805700a6010c50a8b0d0d86294c09080a30126015c35281e704a22b02021ccb107820ccc3498043086e029402b8053004e15c426982fb14222af41e4816d0176079c2d8869f093e35041b9835116090f2621b805700a6284455e8a4f08f205b4090841b0d3a1ad41e48d4f08760ff42ae86bc8d8711cc6a445b1814a028c050809300ae009c00b8025073e0d4428b81fd00fe2c045878aaf0b6225fa1e0c693029a32c4021805700a62b2c4e98a0d02da1b0c57980bd06da0cec57b857113160f0452489a500ae015454d84d3156e079c108897b0e7a074a4d2c05700aa2a6c01281ad0cba29c24bdc05700aa2a6c10885e51786018403d897a8b6313c42d843c180ae2bcc1b68053141a04841e0498b80ae2bcc1b680bd00a628344c58a4b08c6048435a498b80ae015454d8053141a028404981a703420b940a58a288d87352402b814d0d2632c402a8a9b00a628342398a4902421b0c0f586a48d870534349805700a628346588473149204841c88acb07fe2bdc19f85710c2e1aec342856e878305b41ff845d082e104c35d86b10ade19fc31583c107520e9c08784410c82172a349c32b064a053434980a501260e7c4ea4693808610dc4d2832b064a0534658805700a6262c56685711366106c1e483fd0ac21a4a134c0b902421a7435d86c304d2) (ReplayFast.packedGroup 6 0x1ec615b87b08f5f1ebc15987c08f770adc3dd4a018902141427949ad856a26b236fc6df0dca1a945004a07856e21da502c2b1056e214a500c13919ed27f615d883693e70adc42d49ad857620aa36fc02f00621b7a4cdc99b135a050c4a947cf85621f3a4f7c53b16b527a616a855f0b1527962b084cc93c70c144f0c38506a1189e313858a93bf15742a143af80de0ebc1e783d105fe277607e803493b71df459a88b693b302a408d49d58c6a31c23c1c2b10f05274e1cc84e70a45273607b80a584b20992013c0270149271e07b8b82923b0ac448e47d392161f4c47d42bf8a9e0afc2c049c38062007c08240a5814a0d5a2c7c2d50b1d26d61c885229367155c1f9458f8abe163a398c4810a9a1cc24b8c8db12e223824d5c547080631744af49a58f860ad446049a182f2039409e498b8a660efa2c6c2cd0b192606095897f859634fa4b8c97111cd1f4e4788255121d1cd63e9873492fb0af409582a88e4f13ac242872692f71964335852292d313ac4b449758a9a140c2bf4969946225a24b8c8e304aa23724b4c1db099d1c9e2aa84cc8bef1c9c2fb47d385720ac43e949318a02141449849618a02141447f495f874e34424aac0350fa3098c39ec3b70a851cee1d38c5716da0ef2322c6330c891ce620183c48e631cc427d46918d2215b227dc4810a0a13ea39bc50117151cd63e582b511911cc6329865a8bef1f1415a88c28b1b16342c5855b0bed1cb614d82ec8e57154c2c5472785620ae43e8472180c234aa22fc36d08bd19c60b686708e3b0864164471b8a7e0aa2386c3ff0e6d095628082548e1305a46934707819e32f2381c0cf04a11bfe0208c528df708640fa4683817e1a0a33cc3710cf11a860de86a0851305f414445bf82fa16fa141c55d05051bde1198ca28deb060c5fb46f181ca312a0d2c1770349036625880d88dd710544d0442982fa10a2352c6a500fe1b9600e801f0dbf07f405583508dbb04e421846b9827210bc2a082ac8d4b025c04c81fd00660d4227bc4f70d721a92367c1e503ce299a362c2bd17a51ad61cb846489ef1a9415b84f70ded189e29d82a68a8b15bc340862289ef1ad415b84f700ce0184032870318ca31d227bc2b10d6a0adc03380650dbe0b3436286270d0e197c2a28cf509ed189e21b806300ce189c31d871b084a1bc422486ea8a8b15142ad85530dea1bfc26c856a8d8b019c032858d0b1613f42a2855b0aa613dc37a86ff0cb61364340856a8d87067423c448b8272122a35ec4eb0ae60f7426646bb8366076a35cc2b70df51ad615b86e48d63096c14546a58e421a9436e823f0d891a9635287208d5f189c33946a58e3a1ac432c866b0d5e1c9c35c86f50aaa1ad439585010a4a1b7426b86a50ae91ae635886590cd61b1427f8c8e8d6b1b7435787270d4a13ac54146b18d5e1c9c03380651a1e31d437a872b09d62a0c35286dc8d5f1b1435786b10d6a13f438e850109fe1cac37a86b78ab6316235ac06700ca13dc38e46b18cb61a0427286b119da152c38346af8e120acc36e46a58d4a1b1439384e500ce019414f829b0d6213dc63a86ae8d63196c32c86810cd62f5429286af8e5613f41678d2c8d4b019c03086a50d5e197c3138c630e191abe033806509ee343c63a84fd0dea1cac2aa8c588d4b0acc38446a3844a0782350c27503bd1a7e0d981de8d3b0c1c62046938a7e134232ec52b196e15ba305c2e5196517be0ff85ee8bef0e2411785168b270e3c0c1858508b516460d88cfc8a6b15741d9845507e5145622a8c848a270ae415d883a86230c4466c8a2289bf2c6c4ec44d38b8e044a245c3ad085d11062a18301091600d221dc547171215fa17dc4b51a6d0b860dd8b6485130e1c215845a84d3032c12640fb8a2602ac28a40d98a6e14f45c2822503b900965f48130802f129c69d401585f6005400b802500a60cac19784951431009602983250656283a00bc01500ae0b8400b832506560bec06c8025149611bc526816d01f5009600a83250656005c17d8055153a009408f869f09a62ae206cc2e101b20054192832b065e005c17d8afd0ae20094078843b083503ee22e8025023e0054197832505c20ffc06a80f106ee03ec67985cb082e1ac432086bb0b26110200bc2e101b209a42b88025002e04742fb83ff00ae014c30586b5083625f41e386870c96119414d843718f1005e17080d904d215c426b85f707fe009402b8055002e0a2408f86bb093212142b084d50d4a1ae42b784fd0d0a165c29481e703da28aa144c0d905c209a42fb80250d86126408f8288879303c4679428989ae0c3c05186a507f614d42c886ae802f0b8406c82690ae2135c2fb83ff004a009c00b811f0d761adc2a485690d0e192c60483ff08d61ad2134c025023e0b8413484170d5109a613485f705c20ffc30586b512fa0a2434342698cba009408e82e107fe1a4c4be86870c961aec22e841b078e057c2fb8015014a024c02b805500a60e74232843706ee35a41fe83c90aca157435b84df04d22aa2349c2e1004e005c20a83188cbb009408e86b50c170b840138017181117de19580148b7f10ac09e426d82be09b22ccc1f517ce334a03ac0b300e9164e2b783a70b3116460f28a688a6b08dc02a81e715521abc24c8a9c85c30b8400a832b065a0bec01280d9014611f429a83fb158514d602a8aa7023e)))) (q (q (ReplayFast.packedGroup 6 0x103c21f8545148d10fe0138a42881f197c2cc402789b210dc013865f087e189c207844114960d1412a82b71141110615b886e881f0c5c18a83ab0a8e103c15b8aa5068a09541d786f90dfa12142b08440887f1364013865f086e28ec21f892d125e1e54280841109c610ea21fca3b09b2009c21f865f862e0c541d585570d5210541e880fd0c7600d45a3809b08b518ee13084890a85009e01384d9075610dc2cc83cf07ba0f7c31d86e30cbe103c525465f8cbe0adc43788a1068a095232fc3d501fe03f42a382b7154a0d1412a83af0df21bf4242830d0cbd1b8e31d8599149210fe21f865b856e223a31dc5991476189e31388f489b3136431d85450dc60adc38088a50e0a196a371c545056e1664452454594521b8c187840b056e228c4438871072e0d14271854506c11b9e271856e8dc728a42b38027056e1c04451888710e21c141cb834507560f5407f839b0d5e359c56d44d989b218ec01389230f0a1b8c15b86ed0dd2196c442444192d21102371c2b7147e09541a2886f0dce1b8c32d4785924618ec4fe84390f09248e31d80270736189c4ee840f881e0adc4418501072e102c557440f9246103c2808399155f138c1e08d1493bb151c21c82b7154a0d144ee4aa58c0221b2313c62713f9299e24085051926331226cc4d914ce0adc2cc888494cf136431d802708720adc3c28a3f04aa0d142cc886e947f10e4436834514cd1e1615b89f31136227450888490a9e21ac1cb87851126140c5b184dd0fd51e1644d84eb07361fac2738b1e89b3009c31d854709b20adc440888310ca14041cb87848d1f1a3c6674785875628fc1e7440f881e1e1226cc54708720adc26c8aa50a02095466783450d2e1a045998756954b0adc21c886d068a0ebc2428a8517c22b72533c39b13bb0e4c58c44d9856e10e444d886b072e13644498485150a21243b0840f07462cd226cc5470a0613645b148578a062d8a31dca430c762922357c53d0912121c4ee83d48c7728ec21f863b056e1bbc379888f0cb70c5c18a83ab1366105463b80fd0cb6155c32fc03504c2150a32dc489090a34e231dca3b087e0adc2cc888e8a5b14041a28b310a5a13cc0f982bd0a620aac0958b2e887f10fc18782b7111a219c2808345072a138c1b086af0a4510fe15882b7111a215c43383450a02151c31d843f108d18ee4bf8c91025607cc598865b0cbe1a0431d856d165e0ffc1d283ce94cb32e45ea496984c6150a2ccc3ab082a0f3a013c06f004e0e1c144845b094b029c0c18b688907072424e402789162d5c4d98026875f10e412a88371129009e15b848b004e2d5c2528341090622944518bcd12d2213c2a5835306aa02a40198031003e0c2c1d783ff0ada046c33f86591a1e010c44c4483856e120c2458027094a166444288830a8e14041aa88650066007c1cb83af147f0ffc2b686850b2e138c29145998916009c5ab834104aa22842a3859912d20d4c1aa80a9006600c400f830b075e0ffc2b6811b0d023584533459984aa0ac442e448389162d5c252872712d20adc423888d1122120c4d9888e890721fc1a0843f89c614042a78bd50c9219fc342867d05820b0c32c8597164e31d427985250a4610fc24180c30b3128660dc81c892d332441a98a1906a91c9e15b82b110ad14b628084f30a5a160236fc25b05aa0aa22c6c25b05aa0a9a252ca650b1a25a425286b98dbe1ae2252c96906822d5c51d8a3f06a60d54055837d071200cc0fe89f319222abc5148a0714ba0e5c15b8881113a21241d3843912be1c9c12c854f16162c8431b8893094a194a51fc96914760d0415b8877110226ac44f4969947e25a2220c03504c211024b4caa516ae28ec1a9835501560df41c480330b1a27f455782b713e621ac44e889f12d20e5c21c8d5711252abe15b889a8b1b16344f949fd856e22024d9c3ab1365189e15b89fc8b1b163431349158a8e152c48a4aa594762d5c4f9835306aa02ac054803300620c2c17f81fd19220f3c1ff82b710d6220444d8849072e152c08d856d0d0e192c232843907fa157444f49fd91362f7444f49f3856227ca3e2ca6513fa1f1251fc48b14c926ce20a89b2918f28fc46347cb907a0aec3e54aa185c20a9a53cc2b3107929d615682a914e708b40fe4a6f872611923e4c2b710b1144e28987c88f770ae43dd4a6d8ac2150a534c3ad009e012c1ea4a67887218dc34b8c6f12fb25f42c1455984b615642a14a0f856e21ea4d6c2b710e520de5008b9b14a11ec650788368f5f1ec44d687ae8f630ac415c87b094cb0adc15c87b694bb0adc4354a5391820acc41a4a4181ee0efa51dc2b7111528a615b889e91eb0adc44e44fb874e1204282854d140213ec32d86950ca628a42c0464f8c66193c47a4a158562290227dc481074e18d432c867718ae285427d48bf947622fa528c5050a9a15fa527c50506260e4c57f4a4d98b6188c1b04a4b856e2212524c2b710fd291e15b88a494870adc4484a41856e217a51fc2b3107528ee1598832947322f41598830946f28bc430c2b1056e2182517c83d05662322514c2bd04ae0a9a511c4090ee52866055803303f928560f9812b04ae0ab247aca0111d6257c47a4a138566231a313c2cd0c4d284612d8c910596156414a82e1051522e615988b8941f0acc4614a0d845e0a9a505c8fd0a0a23d23e0c5530b0d) (q (ReplayFast.packedGroup 6 0x21ac12c854b135610e462d856d0d2e19fc2bf84ef0ced24660138791056e223c433889110fe151c202831312132e045ef47918c8a26b415b887d10c621ec2a3843908161cee1c983a3874615b2386c70d0dc61e442c644579196236c470845711b91c36013870d0782246439d890911ae243c478890712bf0d14189839312be31841b04909921225c63b8805d0ff124264b88637121204ac4bf8a2f0f62189c1a2895e92e31a0447a856e92131c3c62b88d9068a242239dc8cf11d223dc1a283130e76260445f4919804e1f4e46588db0e3f23841a289708e1b1c3438f879714291c7e0138a0f142a25fc09586fd0cb60adc4528885113a21bc21c84568e2f054c0ab80c500fd1c36386871f12fe1e5c09587d3056e24644ed871709c6228a38bc4030e2d276e27188829233100c2b7867f0d0a18d42cb8919113e21c444389d9874e2cba48cc70f1102220c4328397117314042914829803a00cc18c47178a8e1c5a3e9c97f0256101415b886710fe1e54445471f8e1a1c7c3cbcc910f221b8a38fc0270e1a25fc0958645056e21dc439887d10c610e41a2839308160f7a386c71f0dbe04ac38682b705621c9c4f9885110aa100c3cac34506261cea3c8c55f05aa096c4f48d2d16ce0fa42a14725890a325238fc70d10c20adc158872713e6214442a8719868a26aa38bcc5d0e1d1c5621b8a508e1f0e9c66d470d804e2812380c45518d91bf620383548ddf285446346eb940a10ea356c23f14c9191615b887484df09642a5826e8b1f303459e44a58a7e122453a448b88162462241c1050b1d10ee41782b311750f061e088fb080223921e0c40b080a23721aac79708021e4216fc09b094904ce24188ee814701ac0108784804f04cc051839b062a10ec1aa8317004e0eac20a86eb0aae18ec37e848b0e461c7c38786ad0e2a0e642068345162d028e099843b062e0c5401383c10756157431d80a30e020b7c38686fc81471574166843f0b12116424a80a30dfa01ac3c242df89161c0437e8a7705be1c92245c7190e2e1bf221dc3ad091604e4219838709b10f0601381330f2a0f042498a85081610ea1e0c64507811abe484843911d919162088772826716640994457868a0e4c1ef429986a60e1c1c487c0826704cc14c8133004e115c1d583cf07aa0ffc32286ef118e0b7e16f84e3125d0b7e49786af0a960b7c51c46af914e197e159882885bf15a433f86850d0e1ec431085970c96189c1cb83450a5611ac1b182df041620aa322c8e9119e23dc41988fb11f222bc3e983450a960e544fe85688c4f22e4416430782560c1a241c83111da22f44758241073213fc56343df88ca19142124133804e197c1d6848b02720f3c1ea843707fe03fc2cc83df0c7629d429f825b078204cc26b84828267189c1cc86af0266243c45a84418a02153c5b141338266110445b46af920e2454300462791aa242c313890c878323ec3e983c08cbf166401383ab079e0ffc3ca86af087710ec3e984e311aa23bc4868779116610e432f443b88760f02357c3ab04b61594542863b0d5e01ac53a443b93ba276421d88f311b220f44ed8397068a27f633f86210cba082c1b1443b8a02345421d86850872165c46689ef8726148a4eec8d511de243421c86278c4e34524ecc905122a24245ed88ec8783233c47b88fd11f2140468a839507811abe1d583d501fe03f424484870d5e2d1c050845b1ad125a63f982b30fb924be41c82b31189066653a815302ae00740cc807e8b1f163c154817502a524b61118923818e094247ac4e309d220023e9c4e311f11e5648388f111ae0d143e941338a0210ea013c133062e0c5401383ab0aba18ec00a86fd00d61c04166878585520aac03686f8860f10dc183470580d601b415540a38146351428b47018122026c0d38ce68dfb1be401a813514e91be6130826300690c360338c9e8267009c099829988aa122a099c30d004e115c09983ab0b3211641ea835307361bbc15882988ddf1574166872d02960aac036854485330a6437746f385560aa4036853b0a891bb6055809904a104ce1d583cf082a009c1d583d501fa115c1868133060e0a642ae839b05621bb4377c2b713e621544288d0910b91bb65ab835313b20ff2183c9ef087d04ce1d583d501fe03f4013845700d604cc08d855d07fa18ec02b8035060e0a8c2c546e9859a1cb22c7c15302ae03140d3445784b60b54153845703fa1224542445785aa096c15386e3045e163c1d583e1079d0c36013830d075a3394245813908ae10cc1a8803314ea14ec3938545859a2da4155822f0b110c3601383ab0aba0f3c1ea863b01fa03fc2a2845907ba0d4c15b86ef0de61abc18680348a8b009c2ae85448dc7096c16a855f15420a4a2a2c727087f0b342c54027804e0eb42458139086e10cc1c384d90b320f3c1ef863b14ea096c21f8a43148e0adc451884f0883152c300443f804e0eb409c843309160e1c26c83cf07be18ec53a825b07fe166421b843f0a8a23d415b8441114221341cb86ab8a021aaa2a2ca7504b6151c2a282b7154a1b8c347c501072e1a3a371c84b0d531d8c32fcb350c4f0e4c1d145458ada1a1c15b864b14de21aa21fc02709160eb409c8433070e13642cc843e89b30bfc1a8443f886e0f3c1ff865b0a8e28ec2b6867d056e2c9c446840f8a02333a013c4d9004e) (ReplayFast.packedGroup 6 0xd8c15b884110da21a443884ff0aa2322a1b1c929124a249c488854f191909661cd84eb09ae284401382b704b20d8c2a982cd053210fc5b7843708b213f428b822905d60bbc2b88187078a120c1cb83ae890721e444183450726100458b43c58726226c1d7c52308d20ea6325867286c7135c07d8363075e0e5c1d48625110e14042008b1d0ae22b921d4c873075221f21d7c8a311060ea61a283ae86c70e4c44f888111362124449843905bf153c42b425990c621ac420886d10ca1f8c43483a704b2120427f8d0684af095c3808075004e0adc1588a0513e62144312885484af009c1e28483027210c425282df0752095c2a0826308660e1c1a8801f05fe0d8c38b43a98272081c01384a504b60ea42ac448380ea0adc158886113e62154428834504aa217221ec279054d0f1603a8207004e135c27582b7056221844f9885d10b214041cc854d16c610dc21c843110a90efe2a0826308660e1c138c351003e041438b4257855a32041544075840e009c03a855304e21c9c27c82cd087e04ac09c8b6f04ae2b841ff82b710ce222c43a879510fd095e1c784fd004e135c2758517045e0a9c12b82b7111621d442387e9111221fc0e684810aa20e9c2ed43a9877229d400e848286c7329424e427184b60b54371858d13d22dbc5b383e913bd01d6521820706c61c9c50884a5004e0ea451d82b710ce21d4446884704b2153c03a887f086210dc27d86950d2e17f431583bf111215542b983ff0eba03dc1e28265061e09c21dfc481106e194c1a0843c80eb0e9c1a28075111215542b983ff0eba03dc1df862f0c52195c59386330a5910f61d284328753081c3938a1109ae13ac15b8867111622343f48889108e24c40e683950a9a120429184a90c8619a21b1c207004e04ac09c8727142228ec32282b710ce224443f8847068a0e9c12c8c5700ea18dc444862d09d615542b983ff14821d72103c041027201c4103883b06c613e45094363808204e40138071040e242c47d88d7072e241c41d890f0862140421b836312fe22d427d86990b2e149c11f880286c701c44638207808204e428a8207004e010409c8071086210dc1b1897f0752100c21e84d50a12236445b83970a960e8a284c5470b3a103a26ac97f11a62454284443d8272129448685470b3a24142c18a51199e0af426a88fe875310dc46588e111ce238c2808547072e2d8c27287f686c710dc1b18187145e1ec4313892f072e166c207436385be05546898069012e02645b48c330d4a3062103c02700e22374511804102720d8c27c82070d2e1a04038897f076222ba1b1c071117d081e013804100e223e447b8431075223f2038c027008204e421e897f09f210c421b82070cb60adc44e886f114a2284426839709f61a5434d86210c9611a40c38155076601c4219834106c513ee280854f0afd135615582a909fa0b842a0853b09aa278c2194207804e010409c843d09f210c421b897f040e0adc27d84030a661804311854b0ada19f43438b270c96103c232839710e1188e420868f109d180642586a910d914ce48a889b10d614261cb83a289f710dc43b887d10c621e42a38501072e2d8c27287e4840f009c0208139087a13e42188437056e2244445888d0a8e103c34b8681040d13e616686f2887b10f450a44ef870e0d4221ec041027214540138041086210dc39388610a8e0ac415b860110b910c609c86b90861109e21b8c6c875310dc20742418a0209045324343836a32fa138c1c50939081e67687e880eb0e9c27d81f30e6101ce46788e911ee0c4c1d3834517be2db418340418082009c1e0870d09de01cc46b88e511e2241c1d3891880e70104013870d09de0f0427c8075119a22b441888ed07260acc45e807311e61e441d84073919a0e4c189871319c20ef439c85310a660ea421383430a9615b433f86870c421964325836508ca11ac0398207087a13d4284857d04e204745d7442786260d84633862280eb109c1d3831300ea2f7c1a2863119be22c22a2c3a706260e4c03a8bdf068a18ac3578c70884f22a42a586270a8a2364166856d0d0a165c46a839909c6180467c8522860f108418384268a8b152c21c860111a913e602080270e1a13bc1e088cb11b623844178393068a151429888450cfe188432c8363040e13e22a2c8e1068a20bc388867711ce1574422867f0c6a2cbc159812b0a8a22ea422c3b1115519de21c89d51a2113be1e088cf115e23ec46e890911d10106386813f09de21ec44782b70082221444e886f0c4b0e9c1a2840100eb0c4c1c9862480830ac415b84030cee2194422854b06260e4c2b6867f0d0e1884315864b06ca1ce4232846b008203dc0b180748cef100c15882b7074e19dc48483a7109224661898393068a18961de83610c4a18ba33bc84110a221ac12c854b0ada19fc33b848110d2156c21f84371549223e15b888f10ce211c43f840512130c4c2a5890890f713bc0138645140a0adc431887b1086152c20583930ada1e46343873b8c9615742328437087d13be013813f0f22246415b84ef110a2274437895f114913be15882b7080613bc4228865110e152c18983930ada19fc34386210c56192c1b2873908ca11ac02080f7087a01d2277c403056e13bc39d884f113e152c1898393068a293239dc4030a8e10e439d44ef874e100c15b884110e2))) (q (ReplayFast.packedGroup 6 0x1c42185c3b3061522561ed8d28908b210c0f68844912710e46674891809a2d52447ccf3082613d602683ce885f140427a40e381be038c217488d828e05044ad488b843a0752444c0fb0a2e0e3c2c5488588ea033423b487f90fe05140a0896690ff25740a38a1e90e721cc49d487b929a26640a189a890eb26540a189a290e7264c0a1899e8e3b1c7429548699a0202b2421c03d1085219e328810090cb04a40908a0290c7079c002486183c207741408b8490bb036c087485981b604ba42bc32d065e27b2423c04d020121165f88246908707b402f4841819e0e7a41bc09501520e7a26cc37d09b117b649f89390bda24f2220c36f04121102418c1bb0456076a417c00d00262e5a405c23303c11fb611b852a8fd310542b946ad8a8214ec1fb46498c921ab453247e199061ab615e86ac894b0db40b784a48d33195434c46198c3215a23e9c0c306da2e4a357c5010d5e0bbc11b8a6489e725ec27947b1809e08123cac4550db9014e029878501ca00d23c8c5c506fe0fca3c6c4bd1671063e0b6818e81af035c0ae812e8f0705b408a473d88da14e227cc43909f11c7665b856a8d5b08dc17544e589ca1ab238bc4c90ced071e0b3871c823b04740e346ff8aae1c5a059c0b30dfd1ce61108bea8e630584627472783ca27c21d4c55507511c7e2538cd117820752002c5e70b4a017c00281d28d93018c3644717882e15ca389c04d06311c461148cc28e1b04641fc869707ed0a3e08c828e814701ac036809b013a30cc05146fd8b9e1682379c4c70a851ba60ce8158875f15941d746e3888e321235ec7f70d570c4c3fa420580de1aaa100c201155a25dc1028a6a840308040ff820912e508064b6820114c10ee609b83b88d730ecc68c465f8562197a038c09500e11abe15e86488ca300bc32846ab85fe00d2354c01501591a9635289a90242263a352c11f024a27da185c30b06ad1a6e11881dc8d2f0e2c19140ef876e03ba34ac56304ba150a334c66914c62962340c5650e79097612e86808d2302a4191468f87b6150a334c1ed0cd11a0612f80348cef08cc0ee446b872611aa1aac6fd06aa1034495448b956a079c54b43c189160ac41e0428b8aca1504145448b8916246c200891e89171014245466994c62a0232ec04d0209196e07080e30a85195e2758d028ca707c40f58a808c9f039c1fc46438726190a1dcc3b9085d191e158880a8c8b0e4c46a46438626100457c46398f061df231bc50116c518ce208876e8c5b101420887588c531014208878c8c4f0fe461b83f28c47151c2a589168c37025c04a82d68c030adc3f545db856e1fe22cec01d020a05622cdc2d518710f161e283be8b07140465c8d14833711340cd8c388aff0b3461c4545888e31b20cdc41719fe11dc0cd860a8a672ddc211452d856e1fb228ac19d0dd110962798d1f0849142615882b70fc113e61d3867f0cfa18d4593897d084513562a38690894b084c0618b9289070b542af843288d3201422bc2b70fdd114e30d85a88883030c28f8215172110ee67d86688867096c55086b0886304ac0a9426384c629d21efc11f14050f16158892e877f231415b885c870f12042a884ff039a12a21b0cb6f071e1caa124c057049109c64f988c284af27cc3d84207872a0d82039c045020901061198d28804f01040138431040e04e425285570766114c2a1843304c609c2038c0a907390106013804100e2081c12b88dd117e1dcc203807284af154c1c384f9059a10fc0958b6f086e13f41e283bf04ad0f163b7840d08ad0efe1df8399078a32ec4b843c58c7218d42cb86470a4e317c23443bf91de189446a43878f6210ec1c38a388753121435e43878c4a189a1a9c3a908c904ce1c38352808304cc02043af876a150a16fc4e504b308fc32e42558a0229920ccc12b13b104ce038802704aa135c275813314220e6c3e98199119e23dc47488f911fa0d1450583950c9e19a4291419983321abc12bc8d306c623b20ccc0fb03322334479883111de23ac3fc88ad0726258411f81cd158e1a8c555419984ae066446c425792c210e40cc88d111aa1534645413384aa13ac0388027117e0e6c12780fb0266095c313425584b20954038862684b309540388027117e28e412bc19908750956038802704aa23f446788dd11d20c4c12b83ff1689095e47b8bdf0c5e18a432b8b270c6614b447c42559462095446c88a9119a232c4698439080223541cc86aa84ab25c438f819988021512038c02704ae01c403ac139086201d453a8199003a00bc082407582720efa038c07104ae096403a802705be09542a98ae109f210fc1ff812b086e0adc1d7839308ca0f7c32383450c6a32ec43b43af90e61d6c189839301ee2bbc232425585be009c03a82b704aa220443b889f08720d8e189839308022dd45ef425585be009c03a82b706c621f4439834504aa21e21b1c625056e1d6c02e87e685bf009c038825704b201d416f855315c213e421f83ff025610dc15b886310ca1d5c1d38cbb01ee2dda16fca5d14620adc420887110ca21b43f1854f087214041cc84e716c509661038257142201d401384d709d60e6c12c813909f2125407d8431086e0d8c15b82df075e0e5c1e2844111320c4c27f8afe888314041898afe878b21f42208842875f228c43c8a4f11290b7e1c9889f1136212416f889286c7) (q (ReplayFast.packedGroup 6 0x24e401e86110ca6250c0ba817f02f624dc4998c9b017216c402f4653837606f415e8653126e05c41574653837624f40d98611127200f405c805f0b4e16541e3c5ef078d184649c81ed078f246c49f405980b207564a68cb5025205cc49b405983aa016449b41d583aa25440538121126625041e3893b04fe07840ed84bb07b62e121e3c611024224cc1f289470172056c0bf8943044205e449a80631786179430783c7063a017445843c7894e0f1a02cc611014e05cc0b88175126624d44a18059128224ec33a80bb017a24fc589894a83ab194c49b8173196a07544a04653825225040ea894c8c230dec304894f030232d20eac60909ae13f405381d512760164499827f03b607840df83e513c918261bc837b128e0f744a741d5894207ac0ea8933065e0f1e1f2894683ab087c0ad8121126e05c40bb8175126a253c4a1806304d607545d685e7017618140e3c739127d016609089371282042465a805902ea250c1108177129e15f41bd8171126a018c0ad80a7011e16f43028609078e143424f81e119ae099c0e3893c878f02a404a80a707f624fc28f8c1d12950c6613380a703b620c40d9893d1272019410d865304ce20c449e821b00ca029c0ed81b3127207840be868b12a20de425e8946806705f44a880a70c22099c0ed81e1003a00cc0df81bd097a12ec2a18947064a2514196894d078e0c62308c17d12a202e44a180a70bf224e40f6893f1236254c1108611128e12f40ee8cd7127a1b04032894f06f62eca48dc095186918460ad822106f218445d980650d03003449e831d093e335a2fcc17d12a2029c69a8947064a12644a2417d82fa254c34081ef0bf224e2340c17d12a61a04133880b09920812340c0b902b61a0449c803d00be167c2e086a68d0305f44a985f98d020812297c60718a106164a182dd042602e435d8939108a07fc49e8b2d040905f605c894302b6029c2978185126a05f44a7857d123624fc28e81f112321a0c13385f90d76168c494c8431271246e05c8185126a05f429780a70142026c48d81ef127225040d986bb065e070c1408275128e130c2a180ed124f2344492c3371289246e4a7837b1236099c33789390d16247e41880651279246e4a1894f0172056c5dd86070e71246605c82dd03e2305c1634681814e13243064185830a08161978946830b061c084812b030a1b0429780a70b6e0dbc1ba894b1292246418280a70142008435d8337128a013c59d820504ba130c34045b781b6018c0ad80a70b6d14be0548095014e0284042821b0442085449e8943127e06ec297817f02f624dc499893502420b4c48cc939007a07bc5de88f384ce076a169c2d30cdd194e0ba8183126e194c4a748e98436254c107893f11d223ca461c8c31279245e1098221127e254c0678383180d2456418893c8bc3032c60844ef866e0c8c17e89448187254c28f836f0186127c10680ab0bc224cc0b581d7127608ac49e8cd30c7e142c28684f10afa2524277894e83af05ac135891117862f2c2f2800f03ad2446004800b1ab9178618f85e089df0c7c277490f92a60de41ba894713c62522484c3391299241e4788190850f24cc143894291d3132447448f3815e033c4a580cb126e23cc49d88fb812e24144a388fb03b9241606788fd8656252a47dc03301320c8a47bc36b06da251c360894e91e70194090815f042e07942f1868b1aca099c1b6836f1282250c4a7895305c61bd2478c12111db046c49948eb841e32aa474c947096e2396197895091c30fbc4a748db801e074a46bc32b065a252c236894c82c3058410985b28433019410c8bc291a707944a0827f127523461808c96919f250413f8932919b07fc49e48cb865632b2463c27f1281231635d8938918720c445fc279128121ee0328d5a83d312840f487e910d30194031893d054a24d23f4c211172e06ac0d88a7312791f664998cb518091cce19389408e5307b449c46db87c21986196894c864f198449b85f301ce039449a816902ce253c4a18b5907c2182c4a3894d064e32b2330c15d0de224d22f0c22106de0c8c1f783e5093e253c4a6857d02de143422f85e10cc10bce25382f306f20c721aac3550daf1014208840b0f111b1e1f183d90a851b061f383ed17091afe09181270252260a353c1210225194e1bd868a855b0ab40bd82a68aeb1d1c3ec80f70f85122e329848a8623155c3f44069862221ea010c02100d213a436b406989c600863608069005a00a400c802b1a72155426b8575004222ec14b4021805a02740108019005601ac26b8a311a06076c3c282e505c6339c0e487290d8e0ae435f44cd8a7614fc26640698d8222ec034469399de26420a2c963143605144ce40698d2601a414b469381360274034806d00d6135c54182d70aea14ec15740698042026c04f8091013a135c518886900d200a400c806d005601ac38282cd055a14ec349857505c60b9428d8ce70202072439486d30db61b4436386a70d7e1414079899a8e5307ac0f881ef14ad1b06360873319d6009a360c6c105721ca245ec14512c91cce39482b10e651a4e29d8692917701b40358c3089cb1404272407d818e01f23bfc7690efe03e43a148b5833a11da458c01303a522be0da87b0915b158c1494425868a10920e0c1c103f922a63b982b70eb90ea61d487c091470e542954711871e) (ReplayFast.packedGroup 6 0x4ac193808f1696334c31f802f02ba254c269849f097a2d5c4a889490a3a13c428544d3802624cc0b584c182fa034c0178bcb04ce077a0aec23309920572193c013005e0c9c37b825f01dd0c9e4a98375055f2d5c4a44017802624cc0b5806502fa17442e98bb1011e005c49d82af0466243a157c367002624cc0698023005200bc00880ad02ba13244a9836f195a199449b415d83c6099c69240178baa181c5f385d10bca06c413586fb03a208f4610401382ba004c4a9822f01ca08d400b401382ba004c49f80e5044e088c00bc0e7055d004e07480e7005e004c49d8017128e130c08c81de802f004c49d894101ce03a4017827f0962077a009c1e7017613044a7837b064e039449a806302fa2f0c30785bb173a134c4a384a70026005a269c15d015603a407380310d1a25441f284cb867a2532260c3ef0db6251a193c15d012e039449a8169129e0fbc4a3832b11ae14e44a5415d81ca24d42fc894702ba05a4470415d8052008c0088327015a057449b8cad0b6e254c2f0893f06de16c405784d31286130449d80e5126a018c2f787e882bb16dc4a984cb02b917be2fc8947064e00c4616415d81ca24d40ae80e5126a018c0be80290046004419380ad015e023c2e985ef1292034c0188131083a0d5a2fcc5b712a616c4014802300220c9c05680af098224ec072893500c605f42538379119624dc0ae8613172e004e009831c8bdf16dc4a983750052008c0088327015a02bc072893500c6039c0be80d30bf2251c5ac85ef129d16de2db832709a6250c07480e70062308c62289470bf20d444a445f98052008c0088327015a02bc072893502fa034c1b885f90ca71b6c4a74611919624da2fcc0630bdd16de014802300220c9c05680af09a6250c072893500c605f406980310b0a253c0b4835112920dcc2db45b1864e130449d80e901ce00c40f589510b621a344a345b18052008c0088327015a130449d81e7120a24fa193c5b1064d17be0b485b7811e174c38445b189a6250c00880bd12960dfc4a380bb017224fc49b82e7176e19822d3cc4d12810c9e26989430b4e250413d83268b4f169c1c2837d0b29169e072893500c605f41b3808f0ba6034c4a48709129e0e2c1c0859591fa251a286c0230052004405780bd015a0e0c4a544d381ca0af407382a88997039c072837b06f2253c5ac89468983231c26044c38986132c2a144b18ac2150c25888e4898300bc0ed417d89a6083401781db09a613044a9822102f91306014820d0046134c018801b005e1be41db81dd09821bca269c20d005e24ec10b81fd127912ee1f2828487f71f0414e43c782de0c9c13d8942837f06f40df86c712110c661b7837906ea252c4a3894900de199a163c57b126e057c13380af012224fc1198011024203444a082791286245c16e8919058e254430184b70b46183449442d382d6168c05e8219127a167c00485b3043a24ec66b84c9050b0cac4a340d986560cec19c894712a2253406c86c6838705ac05e8001000600f408689391762070c19589470992254c129c36f04422f0a0e3c94302d624cc1938277054d05ee1148bd082eb09ac269888a80b32e742c84011906e252c05e81c7128e004449d80a906720ccc19d894d128a254459c83dd093e12d41f2894f12a624cc0ba8059043e075c364894302f624d20ecc2fb12a107561ee894c838f20dc47e417586ee05d44a34177969619920bac37b06e6254c4a4830505f5045e60e893681431be42a1409b8176210a02dc9451676251a008c05b014e004402c81d512a6250413f81e1098e2252008c09b00b605cc49b80b902fe250c0088095014e017c2d385950142076c41881b3127a24e42f782528143231c02d409b80b6029c050809b007a00fc49c8945036607740ed8563050a045c468405b802224cc0bb895300b6016418c817482fb22fc4a1415b897a077202dc17712a624cc008815b014e01640ba80b900b625346638b4b0b4a017c19e832d007a25444a38d35127105de329817d126604842d84175926e05d44a18177129e05c449a80a702fa076c329826712a62eac1bd82210b9216dc30380bb038d05f649b817502e206f40dd82ae80b7004405c812100b6254c32981b3037624e449e803d00be167c2d385c10b2a05f41e3894282fb056c0bd8c9b021d016e09080b90022056c304831900b60004001803d0bf624e410a85f905a624fa02dc12100220c6405c815b00b6017c0048cd480b70164008815b01720c645de8b8f126a08840bd894280230174008403386f2254a008c15b014e004430681dd19ae078449c8611127a099c0f688d312a6019410d893f1266250402d8279187a00cc4a5893711ee02f40b88c9b0bf500460be895102b60254053849f096e12f425d8953128e0de4008893302fe05e40c08173128624d44a78937044215f403180b9064a16d42dd8945178e18fc28681d903b620c40d5893d0df608fc129c251127d0766050809b03b2234c142811711a224e2008c17d12a212dc4a984bd128e0de40088095014e076c0d9893903da24fc129805b928207b449f82e905c600cc49b4011928e254c24f815b04ce044c2e58615063a016c00680110bf6088410d88c3128505f605381ef03e224e44a0893f0d7609fc13c893302fa0fec49b4653814e077425b89510e2e08122d8c15b0366))))) (q (q (q (ReplayFast.packedGroup 6 0x20c05e80bb129624fc1648229044604544a9893d0b8618740fa40eb826e03bc49a80ed01d6005c258894683eb03bc49a8017128e10742158679129104de09b8225127e02ec00989330462250c0b5822b127a01942604137826e078e00b828482bb10ac1ab4137801a253c02180131266008c014894b0b8a24dc0af8121001a253c0778935002e251c009893302fa034c5d78067064a25244a2842b069d010e0118029002202bc05e80ad0702252a006c02f02ba24ec006823111e6057449d800d0462004c499816d01de24d40be80d300862f2c03281f4808700bc09b400d82ba24ec0178043001a02ec49f8225026f04dc24f81dc801b250c1fd8017128e034c009893300861e0c2e586151762057449d816d01de24d4075817d005e2f2c10c800d127a0c74115849f051a078a1fdc017128e034c009893300861e0c2e586151762057449d816d02fa0fec5e582190d010fee077893501da02ec49f822510c2127c09b404382ba24ec1338013002e10dc077893501da00bc02181de82bb004c499815d04d60fec4a1415d897e24fc00b8947098a254c253815d002624cc0b6817d01a604dc4888bca87f712fc49f8017128e13144a984a702ba10dc008826712820b8c1fd82d682bb004c49980d30446089c49e894304d605743c144c5897e24fc009893302da03bc49a817d01a60044114850d07122f2c262826b126e250c17380cb026a067a1c4c0ef126a00c41c444c5897e24fc114850d002624cc0b6817d01a604845d744c3894e079c25c44bf8176004c499816d002e251c077893502fa00c40f384b9094e128c4a98951097e0e260338949071204ec1ab44bf802624cc0be816d1282034c5d78bcb024232d4133826b126e250c1728bf48973184c417831c81df00a40118013025600c400d86f901dd04de00b8947002624cc06980230052004405780bd015a252c1c0837d129e19c44a44111917e076a087c37f1295005e00989330062005c0b68165129e24d41c580eb01da1a341ee84cb12a1005e00989330222005c49d894104d6250c0878137093e099c0be80310036008c0148011098612e449f82e305ae156c37c84bf03d607944a88939095e150c0768b5c897f00c401480230036004c499811104d6250c0be8137093e043c2618011097224fc37c8667129602f443d893d054a03ba25cc137097212fc26287d0897302ec087801312660444135894312a607a44a88137097212bc3e844c3844e08b449f893d0176079c43d40178222099c0178bd91062076c49f893d046202ec00b8942821f04dc00980310036008c014802f0986043c65a860912a6131425f895489870d9c09b811104ce004c4998029005e0044261809709a625440f881eb127e301c49d44d3897a12d449d895304d6079c1b78943127e169c4a544c38022076c49d81eb03ce254449f84b50632254a087c087011604dc24f8013126605f4069810f1696001449d84c9097a254c4a883478c12132a164c0131266008c0148011059104de018813706450b2661780cf1286301c135893a83eb0a9449e41378222099c009893302fa034c01780ab01320d9c1c5838506fe078c4a78949129624ec0b68067017a09ac4a18941175e182c09089368223004c499817d01a604441b3838b070a0dfc4a78949129605b403380bd1795044609b893f03ea252c01883b70646004c49980d302220f744a7816d022a2d2c1648121126e32b460e42c98176127c009893302fa218c49d84c3099203ac4a9893506f61b22088c137127e02ec0188323093e0edc5a7801302fa25341fb8cb502222d2c431893b097a0cf44a8413783ea252c0118029002204dc067817b121d07d60fa82af929e0f7448441f5817a00c4191849f076e004c499817d01a605b41b68bcb00c6244449a893b01d6130a0d2c78d12a10446009893301a60f7465a8110826f004c49980d3006204dc1128227044624ec4a1893d0646127c66e815d8b8e164209bc013126605f40698031004600a400880ad0cce02bc065894b126e04840af85fb00c624d407580ed06761a344a8401780ca004c499817d01a600a4017801102d6005c49f8137127608940ae8c07019624dc09081a50bf60c644a984c903b90696112802f11e5057600b893f026e24ec1128013126605ac032817d005e0d9c1c58385071a023c2dd894f1292254c302863f09e22ffc2be82670a1e127c0f14137802624cc0b5806502fa09ac09b836707160e34047894f12a618145ff4137802624cc13581b1002e24fc0b5806502fa034c0118029002205742f88603178607e4164857b0a0e254c11480ad0a36032c25a893712a204840f585e8802f004c499816b00ca05f40698017126a07d44a482af127609ac0ae860317860b141648c5106d20dcc16c857b126e252c4a781a5026e2cda157c017126a03b40758013126605ac01784c3055e02ac1b3838b071a078c669894f12a6099c3038bfe855f005c49a80eb01da130c60f41f5802e24d407680eb00620e140fa893b09860c8a0fac013126605ac0be80d3036209ac0ae85f10c0607d4162823d172a179c5a58cdc82bb2ec408a4017802624cc0b580d3002e04c420e82af01a6004c499816b002e04c40be8065083a057449d826b03622f2c692834716a50c9e1c58385129e107c4a4415d80ca05f4009893302d6) (ReplayFast.packedGroup 6 0x2744a383e507de25344a7836d06f6252c4a9833d010502760068011022a099c4768109022a02744a1801102da057c4a789371282235c36a410b84ce0034008810b11d90456195894b004a015449d821103ce0cbc0418953064a251438f815a8223129c251808312a5042601280551276084405d810912a60de426141098656252c076c32f010502760b5893304ce1cca02ac05512960a1402a894b021202ac04e878d02f9027602a813712950156084822b127a08cc4a98025017603b44a881f10a3a015449c81f709e2252426c892480ab03b44a881b30212027402a800d066e2514027803505fa0812076c109045624f41198953004a03b44a384bd188231f4184894909e2044434f83af0d422502088c93d127207b408840ed822a03b40adc4d9129103b6084822b127a08cc4a984f1022a08c44a180ab004a02ec11b80ed093217b416e8175126d03b60f680ec822b0c944a2411183fe1faa084c055002204444a58bb5129204540848946822b04444a5805500220dfc056802d0042254425e8c40821304444a58109129e0e0446b83a0821304444a58025001a0044197832d010625344a98115042a0bdc1b8806701762f0c307831d042a02ec62a859f001a004424f860d1272210c0a68937021223c20a6c473073504560ad816d11d9044609b81150509009649f811102f6252c012893b044a053202cc4f103f1009601281e5037e24e2012c17b129602f449f811100ae01640088941004a302c0df836707160e141c68939129e25244a981ad00ce34f410f8b9d03c62e5a012c94102f6252c05e893f0222015c02c802512a2004449e8065042e2efc2f28b9d038e075c0568367071616ec4a781e3878e348c49941d7927a01bc36881d71291071e49e8065017a08a411389531286071c12941d7896a254c27886d2837f05ec4a5893f004a25440c2c49902fb0ccc4a2417b927e1c1c088c111073e16520bac32d074211cc4a6411181560942087c8f1126d016602c893b093e30d412889530156129c4a38b39128a0ccc383894a80b3089412840258042009424f8059127604441028225029a043a02cc0250042004425084a312a6251c1148248804b009402b8204804b0084006802503d607bc49d8939128219bc0d9828104ea249a012c02512a6008426b801102f605f449d84cf02ea302c056893d00b2089c0328bbf1286179419e894d07ba1824664894e82fb05ec0108011180e0c84102417b82ea13bc102417580420044055832f128e199c0ba40258042004401281758676252a0aec2fd066225120adc16d02de0a1a0a6c115026f0cec4a84115837e056a088c01111f6301a084c121119d03be4a0827501b103ae499816b0fb1016e196833500b5020e0888083127e25441c189410212045449d81e7042224dc05d800d002203ac24f84b5095a12cc4a380ef129a0c944a28499127206b40e98ba90b3e210c09088f1126609dc34740ef81de2542075c9510706250407584ed0ae2253208ac097096e078428c827f058e24ca088c383073d042608480ef129904260668383183903be1c180ea81db126449c40eb866a0cb44a28947096a2ce2043c2fd05f5020e1c1884080b3081405d893f044a24ec0f5822912a61284111893d177e179c302822712860164006801102360fbc1338bff129d016605c8937017624fc05e894b002224cc4a082e900b22edc65a4059817624fc112893b044e250c0f5822912a61284041817480870894088402982c63332012c0cf02f5005e00a80230022005c114867a804700340158019005a01bc010894912a20dc44a384b51a71005e49b893f00260d9c00880ad002e24ec0118029058e00942368519099212dc42b8946804b099c49b801301160d9c008845b0086107464d8935004a1a9a014c94305ba004c0908087011a061435d8951127212dc4228b231199008e49b80171276004c2c280290046010e144894906e2251c26486c103b9008e64d8023126900a6084836708da30ac26484c7128e0dc44a4830b07f1005e0098121010e022c046800d0022198c0a6826712861bd416c8017193624d4011845d120e30ac2ef849f10c5008e0458593083a009433240178b0a0d9c00880ad001a0a8c00b894906e2251c1f38c451a61005e14486e90b7d004e1198235127605344a1400d8062005c4a380ef126a00341b3837706e203ac4a7400d81de24d4009893302fa034c0118029002200344a780590086254c1c4838f015a078c4a58cad182624dc49f812104d903ae0ae894880870164006894f004603bc49a8043127e304c0f1894a8087005c4a380eb1276129c006894f00b2010c009893302fa008c01481e70972057c49b85c511f90166075893b002e251c009893302fa03b402c813712a6129c0eb8943044e08b449f893d03ce0cac5df894b0bd6185466882f312920d3c4a24059815603ac49d800d129e005c4a380131266034c04180bd0176252c49f82c90452088c08a8953127a17242538058826f03ac49d8013126605f40698235045e250c49e816b04d6303a076c0eb127600344a780ef126a004c499817d01a610ac4a4806701da04dc4a98235128605ac600413781da03bc49a800d129e10ac4a4841d01d624ec00b8947002624cc0be84a703ae0d344a184f1045a24f2076c0ab001a253c009893301a6)) (q (ReplayFast.packedGroup 6 0x24fc00080090e5100fe0008013019e00cc4a540298002005c4a3808b000a24cc00980af04ce00a449d803f06de0da44a98949060a01540658937024217a40f581d880ab00041338029127600fc1b6894f002e251c04580051266004c057893f03ce17a41ee8cb4807f00144998013129632b406789370cc624fa014c267011600144998013015e00a449c8033129632b40678937127e0484421859f0b82044a019c017128e0db415740298026025c00b89471a6a25440d981dd09920d1c4a94017800a24cc009836b06f20ddc4a58cad001b254c00b894e801306cc009809703ba002449f81f112a234d425b8033128d002600980970022033c18c894b12a60dac264894680030004004893b001a009645f8013012e07845c6893903da07bc49f8951019e12f42ca400d801224ec0008005126600340908941126e09e45fc400d80ae0032011c1af11d500360008009127621a40028933002602bc5c78003007a17ec49c8267007d00260068939035a004c0578001001200942cf8ba903a200a45e78023127e23ac49e81d3000a24cc43482a5039e059449a4029801a24e40d68009004a167c5d481d10002004c057810b10d216ca012c00d127206b401e8009000200144998013015e026402f8121128224dc65680cb06660cac49f8945128e015459c849f1a822fec488400d800a24cc0098093001a00a40908937195a0ccc4a28025173a01640328067127a22bc4a44059802600144998121126e32b465a80af1a46253c1ee8284804b00240098005126600a40908937195a0ccc4a2804f00b2032c49f800112820b9465a80af03a6074424f826702162fd40128951128e07a40ae8d3712a5016619989450026024c048800d035600d419582fd128d00a6000886900ae00a202ac013000a24cc0af893700aa32b202bc013000a24cc0af8937195a05b44a7832b067207544a34029804624fc0028d4f1265008e004800110d200144998013019624dc0af80af16e5002600981e703d6079449f8951004624e2000c0051266004c057894302d6000449f80cb126e0484004893b04d635940f585e312a2015c49c4009800224fc004800f8026033c4a58bd9037a0362000c009000207b40f38083127206cc49d4001802602bc0028933128605ac0008bc30bca2ec4014893b04d602740078cdc80530024014803d127200fe0d98013012e076a014c009000a24cc4a1816b002602bc00085b30b3e002c4a2800d00222e3c478893700b232b2005c03f00b500060048943000a24cc00980970126003403280670002002c49e8949005224e40da87b1128a020c02d859f1752027435d893a813b09ac0e840838026025c0f381db1275016e00980af001a0044199805f195a043a014c009000a24cc4a181ed005224ec13586ca8053247c004c0051266250c0b58013015e024c0068267005224ec041806500ce002449e8949037602744a287b11272016c4a58cad019e24dc49f812101590166009809900b102b60868ba110850276009809d127e033c199894a813b020c0048267000a24cc0b58013066632b449b8121021a14bc2e4408384ce020c02d817c8107004c057894b195a033c49b8731127d016e0098099072203bc06880599196251c19d81a480af008c0094029800a072c4f54023819e06144a5400580260014067894b067212ec4a64005927e008c49d81e700ae251c1f283eb07e22534002859f00520ce44a54029802602bc0498091001a033449b81291086017c02d8939006e0c7c5bc400580ae251c1f2894d127e008c49d821103ce004c0578339129632b4014893700b6177c094849f000900a60d48057128e0fbc4a783e5129a24fc011893b0422004c05780cd126e04a40b18461005206444a4894105b20b744a1827b0c3615ec221841d16ad015e49f80231276194c10881e700260ddc01281630c21009600980af0972044447e4023801a0044463811a8027004c011894b013a251c012893300ab05b415740258046252c04e894707ca2422009c023129605f402c893d00da008c4a58013013a251c02b802500aa24ec10880bb00220bf40418bc300ce25241c28c9d015a250c11780c3013a251c0338949070a2ce2041c059127a01b4011894b013a251c02b80250022020c1918c9d015a250c11780c28107179401280bb0026015449d8211013a251c1c2894900ce16d42e781e70716253c66685f50046252c1c689530a3e092c16c80ab00b224f40088083128603ac2bd82d704ce0a940e88935001e0c9c09840eb804a015449d82110176004c04e8947070a252403385bd0c82008c4a5838b129e02ac02c893d08be25341ec83e30381020e01280551276084405d8013013a251c1c2894900ce16f432081e70716253c66685f50046252c1c689530a3e092c16c857d0d06111449b845d1a650166011894b002602744a3802500aa24ec10881e7017606c443d8cd3093e2f9c199894505fa31f469b894900b2254a011c09d197a251a009c90f0212253c01280551276084405d81e70106004c0758943013a251c02b80231685042601280551276084405d81e70106004c0758943013a251c02b801106da0dec1b9894b12a6252411a8bb48027020c4998367013a251c02b8025002218244a98109129e0db41b9894b12922ed40098116821302741ee89468107) (q (ReplayFast.packedGroup 6 0xadc42989c70a8a2152127c567053a0c1402a82bf078a090c127841315650c162b3829d00aa08b4184870b06090c261168567053a015415b86e1060b104c05084ed15cd0c062098ae685bb0ac416e42f78562017415a879a85e71d1415c876a85bb0ad43a0420f8a02160c39b840f094a148a04fc0ab013d076e242820e813f027c0ed4161817e0582001c1690005014e382805285af0adc41f42d3880a10443c042d18a860c041e58712859f1014208879282af01840ab42c9880a10443c742c78816104445442bf8a1225a2102c2050f92294a157cb7108ce2f2438741a98a0206a2151c22712450a362268c3905ca11ea144c64f0a850a1e15c87a0850b23e420188e28503269415c87ce84ff21cc44688bd143909ee1d38ce884c704ec1314279832609de3cc82b70f35064e15c82bb0fb9060e01883b50c4d05fe0c982ef030605fc1fa413786f604da124c447018508d611a824883eb103c63a843703e9028624285610756104c0ba8c3f062a028213ac5670536104c089425180921ba20a2c14504a20aec3e342698ace0f02132c7f305721e7212ec19d004d085e1db821684a30adc0a2424b84b6299a124c8350576009c3e14235856e0ae401387b484672354085834511dd08b6274822c845f15b433f862b0bfa262c132422d91ea138c296422b8c8e2002112c0a7012a0942111c801043f0ae43d540098d72002210ec2170201086644c82b71205085e2b2870c84270ae43d3421183b2346a107c48700bd08161588a528013096c1658027001107fe12d82cb001325fc64889a1001107e627a83d083ef151c21c83a283eb0d0463441f1846e1b12061c3ab018507be2098c3e818733cc20980c28227067467581131169071e0e38b7e83d72684149415d91121622071c0e302b907a64328a3c80ab009c3d74015802a0152050c015014105ae00a816a822700540894011802a00420f1c0150d29077600a8c6a83b700543c841d9802a09720ebc0150df1075600a8784832b00540ca4035802a00d20e9c1390dbd074622a83b30e560b4468b855307721e5408d89e307f9015e00a855b1a3a015c2c584fd046a26d469041cf891e150a0b8c1710296067a0e4c2e704d1071e21b88b4838726dc0f289b083830f7c4e241bf824e048c4c340178252005a0dec3cd0cb906ee27f8522836b0eb459241458f720ae441c4055859a1c1402a40418a7e14ec2a084d1008213320a0c693028a051c0a0895883670f3408141b1805a1bf401d41a987622ca415f405f835218f201dc03b0172049402f406580ca083c5e141af8abe11242c541ad835a103420388dc835b1dcc200876e82fb157417e817d064506ae0818175020106a634b86d880c7018c20f8373132d06960588688830b09dc1fc417d88b232ba0bdc4e30c3105de3828b6881b3153406c400f84be003a06bc1e7199500b60a080d6803300b400c41758756223a051c0c91699006600c80a2818b0dfc062416b80962de20aec1010206013463f415b82ca21720abc0b515f504de0b7857d19e104c652d8ad2825f08c40f041178c5e13f42cb89ee81a3140c068411588520fe2089cc8918e504461d38b710846043e0788430821b16045b0852682171ffc02e87768213155407cc4eb0ae503be3f682f081db10145a440c381860f3a075c4eb1461037e442839f08e9036624085050951034621d8522818b11cc5cf40c388ea163c23b40bb890a29b2056c0cb034d02761fc80dd0c4d024e0f08231054d023626e8386811701341e68b5f0209022651a812113f5020e20c857880b70ac43a84055859a015421f4059880210343ac40578ab61144288858680ab0bb417587110b11011e2ba804701ea03e43ba40478f1603cc46f4043818a020201fc37d06ad00f61b98ca6806f055402281528067012c023815680530dfc1fa402581be04f2011c25b0e49005e00b81ed03ca28ca00bca2d03ce28aa009c3ef0db90046635849c801f25fc64882cb01ca335c149400d890a2a12005c2cf1871002617088ac800f00c400f8100800b282408f89c880070db405b835b083e04bc2eb85d30c3e16bc1a4800700ed00060058267001a24ec00289330002004c001866f127223a448a40038012000400180128017002400080130016000e49f80d1042a000c4a980ed128d002e006893b000200144998013001e250c005893d11d224e40d980428017003c4a1800d1276002c0028933001224dc0908013015e06ec1528935177a00dc01e81c91271003e00980cf1296003449d800b000a24cc0048937024200040468089015e08840e1895300be167c1698aea801b2504000821d12860844006893e80170004005893b0422087449f894312820036171824e801700040098091002200944a18213122e24fc4a580ef001d002600980cb127e000c4658946800700041098943041e24f410a8953042224ec45f8b2c8003004c0008009000600cc6564009807e24fc0f380091275000e000803f002603440058949126e005c4a380051266008c49d80030b3e17045d48c7d093e236c332400b800a24cc1ba83730019000e49b8023127600144998121007e004c068893f0052000400b8947015e017c0058003128a2cec24f817710c5008e0148013012e23140028933024200fc49f8013015e210c2cf8bcf05c2008c49e4009807e) (ReplayFast.packedGroup 6 0xccc59c8a8a852328d40448125174a26e2147c7a10fee03cc3a641d983b20a42140c901056e225a13ec0b9184901de1f983f5076e17ca01ec2f506ba00f4229807683bb15940ee427b8f76144a13ac19d17a60a940aa4265882e0992127c3ab082a155c2cc83d1062a0cc404e42478aa60a5400a4209845a09520c4c24f0f3902fe05f8209182a0624123427389ce228a132c44708ed02d61f683e70371019605a806484b3196c6524123824e1c9c091898484af1afc3524017802e0c62128c3470e85092e097880b16dd09064d3811f13e908c654683771529087634d867716dd07e62b281f880eb136c03a4217804e0202102c3ad14d22862027c04f006907fe2328c8712e907f628185b883f3097c14741eb8736279a0f4c4070e5d07862af81e083c7104413241e185aa1ac20eec2cb0d61020604087ca8393101431941698062085a031c16900c504de110813682eb009c0a2415d844e0722071c0e318f504ee15c87ac81030adc15c87bc80eb140c6824051856e1f92021c1e104620baa007c04300ea0034007402399ca0eb40f1400f8046159c007829f090601d2011c00f008608b409d80750046095c37583c5146e0afc2c187370626139416d8850804715bc33f862b01020e940114043801e015402880750086057400781ef19e605d418a80fd003208420aec00f00ea096c116813b146e15bc33e8b270cfe196412b8a67040904ee31482d305920b3c120862c81030ef437540438086014603a855f04b60b546968a0d02b9010e021800f0e69010e03a800f045a2f5433f867d0cb22c9c2fb873504960a02008c317062a0842007c011004e004400782d70086067405540438022009c007801105ae01d40218563090a067412d80810a850046008848500a201d2008c04300ea004412d82cb086614dc68d40118086004403a4043801e01d42b38c91197e20a424482ac801f010c00740ab882611f2007c075001e1214028408188f20f5c23e405184b61ae40ff400f801e010e03a82f9004d003e03a825900ea003c008c56504b60b2c45d8c9112fe0d9c0f5813b04b62a142b2801103ba0a4c37283e118d100461d58c7703f2001c10e400f8022009c00880750ace1594007897f192222ec165825b05c20a4c20d810313420ecc35c863b090e07740fe809701560204191839d00a2123c26f401180220be403a40118ace01d40f48103059622ec177804309da0ab429b8051001e00420f4c07516be07a45e28bd304e609f432e8251188507a641480750aca124c0f4825b0d7107a612d81e90a85096616582ea80eb0e24013838900ae159c28a838900ae067403a822d04b209bc15b810b0d5e22da137c8490d5e213a12cc8b3038f0adc425407580ea04ce013838880eb0e242b380570a2a01d41168057026614b4300838f08ad04ce0858805071e2002088ca01014223fa03ac389004e0e2402b827500e903be1cc81f680eb096415b8389004e015c07783ff16d60e4403a88b5026610dc2b3851504b2152c116856b0cfe19f431a85ff02220e8c38e823717a60af413781c70d9e21c41a2889e8223226c436887904f6220a077c5670712015c013851500ea067412c854b045a15a415b867f0d0a18ac31a8597076a0e8c1d7838900ae06741168567022210dc23c839101dd0ed644d886d10f2043c44143af90fa0e3c43b43a391020e3c44342598712009c1c48057021608b42b3829b18e62f1408982bd05ae0ffc361843716fe14541d1883d04b22432087c9d9021e2dc21d1c82d11aa139446c438f8ace140414d8648871b0ae43cf438b85721e921c4c27900ba0dc2077c29b01dd09661ca8258870f11cc5224385872a23621c0c41106e30dc415c82b70e7d0dc63a882bb0e810dae15d82b910650da61c987d686cf335c21e42ad89da1272153ccbf05c60a9a145c55f05160ab41494365964a26841fb41e994ea07a4592435f8d460bba1adc399072a1f52000c87f10ea0002156c3b707d22e642c5402594ea00940f4c0a703fa0ab2090c12113f208240f4435782522912068c54d01a10cc634b8323063f0cc41fb430b863e0c2a1a9c47d08ee033c1c0839e869312bc3634347839a1d1a014cb3f00520e7a198c0a917490c9e53d81ed158909fe13f83930732204213fc821072a203a090c957024225aa0a0c14103ca09fa192ca93024627ea190cae315a20d7c4bc431f86720cd454e431d951a0cac5484319863207940f38a6a86332a1c0f68a5e83830c640f381c08633270408f89fe86172a7c1998aa6861319bc5c682ea860b2a7c1928aa285ef025c05381a085670e6415942f387fe0cd41968abb03da29c216bc0cf188d0a7614e833b06662b42098c13114b62882159c3530a5508a61148516829305241b2429d95c60cdc566421183ba08420d7c2d5035d09c63ca89e30a6902362808d0480af015c02d808c84cb102c3b940578822015c08582b100ae09c20d4c2b70215015e02b865f05ae229a02bc1a900ae0b7417941a98352015c17b424f85621e6a0d4c05700ba099202bc0570352016e159805a8353015c046c755056e1daa02bc22d0a9615a4342859700aa015c1e282bf0486149427e82b103522ee453c405780aa093c116854b0ad21a142cb8655077e0a74182808d0e1620ac46084e51192113402b4305849e01543f9829d8a96)))) (q (q (ReplayFast.packedGroup 6 0x19c001841f036200b42e985cd011e1764106818d00df0b64036c239187a2a02032c021137204fc0a380a312dd01160228063952600d419c832d152232f45464045952a0f7418e8a95006a1cf201fc0211372051c01f403980722a44022809a80c30b4c549403f807e2a4c19c8a90807f2a441998a8b016e0c7401f83dd151e2a5465485ad1762013e01089b900060f940c789fa808b00fc04c8039152100fe17f89e080730df401f402180722a3401082c8807300e4548837f007f00d41cf4039812e0086010806d007225bc0228bef007225bc0a8803f004100e60108039007e00f601e8a8b006a32f4546849500c100fe23e847907ba0c7201cc03d1516013409f80210296289401c89fb0dc600fc548833900c900fe058845d000611c4239834f152a2a4c547832d00c6107c546820d0d660dfc0ca40398006059401c8471152a056c2e185cf10b2107420f834f151d00e601c8a91016216a46548a8f06720bfc6048a92807b0c3c01a8333152232f468640398b9a04b2010c039151602cc01c8035004100e601e80390cb900f65af803987362a4404b839b15220f3404d402198523432001c035009e28d40018a9100de2a4c192812702e626e460685650042069c5be83550756027c5cf4021809e28d40018a9100de0c945498127137230342b2803501ba06ac044813f00f61b8c2388a95144a00844b780390162270c32e8a8b007a00fc547408988e20eac04f80de80f707740b8406f809e28d4001814d15210086010800307362a42030c32f152d00860278a35004205444dc8003152211cc037402180062a440278a35006a00840d0847315260c940938061137100860278a3502e600844fd406d8826040a010c11f00d9000e04c8003009e28d4010806d80f626e2030c04517c9008608f8127011227ea001c333151600844fd800301520c9408f89b901320bf45a78323090a196c0de400380420c941998a8b00c200844fd896f009e28d401a811f137201340ae806d033e02b40b8813f08de289454a80db00062a3c17f81d480db013c51a83331516018401089fb023e26e40ae83cd009a01b4639810680db013c51a8035004e0682010c04f146a05cc0108ba500d901be0938a9280430084036c9b90722049c032c065152500860fc804f146a01841998a8b12de013401080bf016a01b40378a7d151e300c01c8391069602bc54c40bf87220bf418e402186662a2c030804f146a2a5c01080b505fa0ca454640b5809a05740ec4061812e0e4403089fb00cb0f9418e406180ca0ccc545804f146a047c4dc814b144a0594048896f07220c745408061010e126454c8a590cd21102032c33315162a041c880650a3e148454c8a97015f021c18e406586662a2c0328a93064a049c44889b880cb0cec54b8333151602d40278a35006a306c54a836d06762a5c1998a8b150225bc1c8831d010e2a6410a80af02ae0192027c187009d02be0b683e513f5026e1998a8a81330cac546408987ca2a4a01ac0351522022404bc3391525022601a8a910112024619d8a968113025c01a8099011212d414f4089812e00d454880af0132026c54a80bf15162ce417e849f06920f944fd816d01922a0406380cb12de28d4044846301a626e4026809081a7051c5d3811c812302440eb40c9812203244b7804903ad032601a8a911532147c10a8a9506de02bc04c80611a4604dc31f8a890a160a841a88d0a817f00d4059c3331521026e1ee8097806a0c72032c49914b100d606780c9150225bc05f80650136069452c8035055a343201ac0351532033c54080c912de02fc03281a501ae026404b816080cb00d454c80cd146a03244b780cf1502026404b859f0b42168c2d5812902862a4c05989b902be01940698a8b066e2a5c0b0c4b50a2d034e1e682fd0e2501960308a8d1a1a08c4197816100ca2a5c5448a7d093229640698c1482bf050c549846d0735050e19a833d065a2a2c54b8087151904a60b1815f05222a544fd8a93065a0fbc54640d382860a9451240b38b4216ac10580b2817f033451a804f82522a4c044812513720f9406e81bd1a1900d60278d0d05b62a4c01a83dd152900d616d8a93009e033c5408215019225bc01c8061019a28d4057837b02c616d42d985ab0bb234341708b8f006a26e40a380b3047a063201ac0cd146a058c064896f00c20dec05780cf1502085416d8a93009e343417080bf0122012c1f289fb07b20f8c13681b901a62cac01a42e1819a0f9404442db809e0b4e19a8a8a812b0a9453e404f809e2a3404a82c9865a2a4a156c49901ad02fe03085b30bea16d42d58039150219a452c80bf171d02560668a35012a0a460b1815f152a0f844fd4095809e2a341bc80cf15020854064896f007201840668a35015e025439085a3055a2e3c01d8089052226e408c81bc855b033c54080d7016b1264334404f819e2a0410a80c912de00e403080cd146a02bc04c809105fa2d3c05a83dd07ca0f6454a89fb01120dec0b18b8f04da19a406981b9009d02d604c82fd169e033c5408215019225bc01c8061019a28d45498129055a0fbc4fd80b506ea136454740b582be0bf40578091171e09b433480d3016a013a156c0cd146a2a4c09480cf15020854064896f00c202bc04a8a9508c20dec0b18c25132e04fc0a1841d06ca289214fca91063a) (q (ReplayFast.packedGroup 6 0x894191817e808b2df424f824f00ba1d8c3ac8753039a01143ae839900b21d5c1cd8aa70c8620a40ef40458aae15cc26b8063116a1d9c21b80450ec1017e06e805f0cb502d65be819d02a61bc412b409396461a8404940b3860a0cd41968a9a804b00bc07e80e1004902c60df81c0815f070c0f681e7135d02b61d5809c815715341cc81fc813f0e9c1b18313080210dc1de81170b0d026e116856a8133090c1044097881a101c0104095851e03d407b879a8123285c08f803a81130134080848f0cb5021e00982b70e91021615c87f280f714b4400406380c633fa037c023121500a6066802880cf08ac1118067100201bc40b807b053601fe0ce82cb19222f4c65f81fb0e0602aa03dc22300ce20945e28c73044e003c24b849b045a1c0c4088bed064101be037882500cf105c5be874f00ce2022037c21f0afe1514413881d0a8e271c3a740678446099c0ce806702a61bc44c48bd704ad019e13380f100d6205c037882500ce10243188b710a8a2072037c0f1033a105c23e8265116a207421b806d874e00dc203812b0a6501ae20981ef02260a6c24a86fe80cf1a1c41284090761018e37f8bb9082e018c14640438ff600f602e8012807727242b889e68073090c13940358d46010a009c779006a1dec01d8311007a00d43bd803b0eda00e43ba80670e961dcc26e83970ede1db4009839b06262bf45548829043900e601d80350ef61db4009810b00721dac37f82dd00d61c0414c403d806a1dec009803b15c2154c3b681cb007a1214268810b13c60c4401c876b082e01ae3b780130ee618943b8879505b900f60e580350ef600ec3ba803d00d9019e009841715c100f60098ae10aa627a416a825b07c20a4a01dc013006a1dec2a9876d09d61d2c3ba803d0e562dbc21b84fd00d6072c0e6876904b600ec0f0829308fe1c6c2b8818107de039429a8067027901ae00984eb007a2dbc27e872b086e0e543ba874b09ae01ac12387690ea2154411f85290cda19cc326864b09560cb461c86b50ee501ae00984eb007a1d2c3b5824300d601bc66b858c80df096c5b7872b06c213ac2a9803b00060a4c247857107de08a455d406b852e092c001403d8eea1d2c00982cd05aa1da414b824b007900ee2ac82d504b60a2a009c06f002600ec3b940138aae01ac20a83ab0ef21df43b6839701f21dd42a681fd086e10e44d983f70ee231f400980e280d701ac0e481ad0ef600ee03d803a80d71db43bc839500f61df43a5807f0ee6021c042877503fe01ac1b840878efa1dcc3bc876b056a090c3a0806b0565021603d876d0ef20e5403784eb00fe0e6c3b7831315fa20a43a580eb09361d4453d83270406079465f8bd914fd01fe03d806f007701fc01d877480ff1db43bc83950efa153406881fd00b60dc415e84370ed62f4c16b86c280f71de4273874a80df1dec01a877880db1da40e6874a80d710dc21c8c6d0ee1019e16a825b0216074c1548771025610943b64065893607ba01ac76d09c6019434285971a0a13f401a406589c61b9c0e481e305062f543be40358eda0e54271852b006a1dac08584ff011a1dd435b877c80c72d042a9844d1872018c5cc80e900620bec1f9406387ea1ab425a869c8097012c43340618eca0adc3bd404f864604c2024c02f04c50116528869901b100fe07a80f3115500de0aa803717dd008e0858023008a0a14116856f0cfe18d402488f911c600fc47783a711aa08cc38c8307121901260118045050a08b42b7867f0c6a015c12d88f9007e23bc47184f9121a23540cc86de808b0f14116803f046615fc486854711aa008c47188ef074e05140ce856b0cfe18ac31a8421021e10dc1ff88b4807f051401f854511f100fe0228427007d011601188e3080608b42b786870c9619fc31088d50f8e0c4c1c9814908d500fe01188e3080608b42b786870c9629bc46a402382ea008c2088778804700fc477800f008a012453484851656008a024c049121a2dec33e8b270cfe196401f88ef11fe013c63487150215013e1a08a0102150126022803f035e23ba022c03f049223ba01fc283121a2dec33f8659083a1c8c0858233022100f60e68002807300e401dc4eb0dfd00e63a58773035a0ea427e87790732274c39d8672806b090c3a5402d84fe2c72010c81300ba1e22001c03b005a28d401a800315160cd41998a9315220dfc60e4003804226e401d802d146a00e45478067000600d401f8087153200f454880bd00c60f741f28a9513f6013c06a816d17620c34129820d042a2a2454082e7049900fe01d802d146a2a5c0488a91067a0314549403b81322a44546802d146a0cb40a68a92805b00b401f896f00762a2c01a804900fd00ee059802d805a3434030803b00722a3c022837302c6019c0278b4b0172023a030c02d00c100ee016803b13f601841f28d0c807700844dc811d169616945d885dd010a083401089b9005a01140b18003006a00ec686837f074211740378190805b01140b180211372000c032802d13f604745d88b4b0bba1694035820d010a063416c806d007501ae022802d13f600844dc80d500722a3c1b9816300ce000c05c8bae805b019401c8a8f008a0dcc0b18067000600b4512817900d609f422e839a80d701ac01a820d0d520e0c54c822104360254544402d817200844dc806500722a3c022837302c6) (ReplayFast.packedGroup 6 0x6d41ea4057806e019c15f4033806606da01bc057002a00dc021880500f609e40ce8068806f0adc02b801505b21f7c3f7807b045a00dc3f54047885a00a2017c0ff07a900862b281850a850076007856700ae0074274829b0042126c184829d005e1c1c2454021892e003a00ec01d0822021a00ec22d001a003c031807b00a607142b7867f0bfa00740238547010e00844064047922624844e68786803b15bc34285970cfe18ac310801d0a8e023403a8a07072a0c4c0768047069a05ea00ec56f0cfe18ac02982b710fa00743b3406380ae159c037856f0cfa2c9c029829b0fe220142a5810b0fc20952023c313040d00360078065001e2cac67186510ace0a6c006839b00c60e0424c84ed008e3304098856107ca0eac0b5800506e1018e1cd822d15c6011e03182b906b60da43ed400d845a011c02b806d00e2042c00984110ade1a142cb800d00e60e1416f880480e715bc34285970b0622e439b82370d8a018a038c00f045a0714038854b0ad619fc2fe80a501e233cc013407180da015c1168047056e0974137406d8ace01bc0e3856700de003c0e2822d008e188c2b5867f0bfa02941e4817480d7085c3e28a67046900a6014805d00260adc3ad403797aa19f459386850b2e151c6418209117213ec16182c1006d01a6085822d0d5d019e165802718e62f4c12e825b192225fc153892d026a01fc2ce4063805a010a02cc2b50109014e029801500a9014e2cd8047802a015a022c02704f500562ae80150f2e2f8201fc0710605003641e808d1059002e116809b0a922f54005803f05060864006800a807f08b4163856e801708b42b7800b04d2166c1168bd5001615bc01f84090c7100fe1168bd511ce08b45ea891d0017002c11686d70add002e1168bd500160b3c2b7403b89ee083a01bc4f70fa500c627b808e805f3554568402d87321912014c5db0fcd008607b822e803f0b940d1401b812a021a00bc6cd0481001e080811904be15940d981db05a1000600080170036007c22e85570ae6021c5be84eb073601ec20683990052008400383d302fa00ba003c00700b100a60438103012a279a010c07b042604ec055843708720ae407187a2803f155c2b9801f07160a1c2ab81ef011233ca00fc3bb0206021c07b8b7d00f60e3420383bb072a0c4c4f389d7106e2d7c08d802904ad007618981e88037005c000801b010e007c07b8b7d0aae15cc00e819d116a02d4132844f174a06740438b6b116a10dc05a849700da0d4c01b84070fce053c090401d96fa0074043881f101e0084138829910360d141cd809704fe2c5a010c0870aae15cc5be881f00f60074411850109d60e6c07d80970059007e5be801d0aae15cc26b8021100e22d45b5819b00ce10dc1c888190a9e18dc40a401d8aae15cc275824e8037005c2ab857300022df400d84eb049e014200dc001002e006c15b87e28037021c07b83bb081a11742ab857309ae2df41c983130e5e18bc30b833f0636060c00d871303d5006e22e839b0c85005e0008b7d0aae15cc00b87f50036010c3f884d700f60e5c08487fd003a20140e887f9013e093c3fb401d8a9e140c5b18437087231b43fc401b802e2df4043819d116a2dac05a8265086e03c403587f900da1fda00bc5570ae62df400b805909d6001a00bc79b0aae15cc0438b7d002e006c3fb8095080e00ec3fa83950445006e2ab8cf30fea010c1c9818b081a024452a801f0be5005e00d80a30f36155c2b9808716fa007400b802f0fee101c0348b3f00ed00be1d58627003e0fe200ec4eb1675006e04383d30fee025420386ab13ad00060848000802f1bc408a83f48003005c5be85570ae60004078801b003a12641e98047005e073418580b316563102017c77f007e1f3407b87be803f039c00f401d81e215dc00e82e9005e095c1b8402f8aee00741718b7d0de20aac1548261197d007600d80f1005e00741b8402f8aee2df40188b7d0de200bc0738a74803f0edc0e783d2803715dc5be8092800315dc5be80930aae15cc00b8045003e125c0008b7d0aee155c02c80af05c6006c313854100a60fd421482a880a702bc2bb82e316fa014a00dc01b00f9014e37882a880032df42bb855700b2014c00082e90ae60894039848d00c501ce313811b07662c9412b814104a100065be857705d2155c02c85730932124403186270766089408d8b250001018e1db828880a72df42ab80590ae6125c057400184ae000412840318be62e64177401f8aae005c5be801f000f001c08183230d2e0eac18f401f80c62df42bb801f0de200c408d8b99014e05da018c02f0062194405782e300a5007e00d801f0d22046a031c0450aee018c12b82e903ce02c2031c017008a2df4009805f85720942000c001066a01a2022c557002e01140318b3b05fa01cc02f884680e7270419c89be80c7155c5be805913820cb44de4045802e01140594059815a040a022c30b1882001c4dd83351381005e0848016803b048c18c4017803a009c5be85570ae600f40ce88b516d6112c03c839f019e125c00b82b70ebd007624f8b7d0aae093c00e80631386027402c8697174a0fda00ec045093e15dc2ab83b70a8214f45be824f00c60964168810500e6007401382a7116a09d410083e705e5018e0138063116901e6097835e80c7112c5b586e9073e01e45f740598152))) (q (ReplayFast.packedGroup 5 0x420b839a800b001c08189890012001c0818001082e2d445cf8004801b011c47f84e70ff9002e32b80098012012c02e800c8013002c01c4007801200e40138283000e33ac00c4007801207bc24a8007014200ec14d80470089002620a8001000e0a5c5c34007800e16640038415001213ac0b483ab062e0c542478211005634e40108b868013001c20a85650ae5001e004800f006e33cc00380fd19d60042007c015001e0eac1ea8025020100560f78026801f0eac18b802f0071002e15b800f00ce009c0ce872d004e00cc033801500620af4166801d0016153c0248bc5046e0e54086400f80460ac4007404980ce0a6a023c4db09c201ea022c083009601240228ae706ae049c23889cb01862ba41e5800709b2052c56f8047083e289a022c045070d012657183390601011604183cd009604944e54029886a00a2003c04d000d0096024802480130024022404b8012018201dc009050100e6004827a806f00243774033801221ba018c0091141008e004885e803b0024452401580122132007c00910750036004880280170024450889d0a022292004c01d001a003c005825b090a0022005c25b002a0034029800b0cfa2c9c33f865900d500560068026801f0154006c01d001a003c0338053146d003e006805301010036007800d0f5d003e16c800d045a2f5433e8b270d0a165c2a380150ace0514007810b0412320c20788b9046e091411d82bd02de0db401882eb0c0a0a6c13382c4801f003415c8036801b008c1168bd50cfa2c9c34285970a8e0054019800d01320824641808d03e22142006c00f045a2f5434285970cfe18ac00a886b0072216c0288067005200340768876806713940d440238066008c0068067078900ce028800e804700a4011822d001e2f5433f8635056e21e4436889b13b204ac0194037828a005401b84e50f8900de1168bd50d0a165c3db808d0f65005601b8469002a0afa01bc0370076100c5bd867f0cfa1a1c3158635164e192c025802908720abc38789ab03ee224c23384d50ba6059c1ba8221018200c2025c00f0326014413b403b801e064c025879b00a200ec0144051827200ca025c03b00520144007800d0aca081201dc037081603bc03d4037806e016402b8188806f01ec01b8c9112fe0b2c0f9804b00c6005416c8037001619f459386850b2e08b415d82b9100a042c3fb8087081200ea031c01500f6015c01b800b0d0a165c33f86590c5608b43d687a90f4210bc45c8c750a621e7c1ac801b0785012e0f9801500f6015c01b800b0cfa2c9c33f865900961eb43d481f518ea00a41a2879e8097015c007834306d60bbc24d804b032e) (q (ReplayFast.packedGroup 3 0x24003800b000a0174508803500be000a006c279000f097400482ed05e20a8c000800701160562003c0090cae0bc416b86ed05da0a8c00381591386013a002c0090002105c021802d00122844004803d000200141f283db001a1ff42758010801b00240858001007a01ec00286f1000e1fdc00683e107b60ffc27f8481037613cc33583410c5600a40078bde801b002426b8a31000200141f283db001a004602080ba800b00140048001082e009a007c0070d790016009805d0012004c0008417000a003c00f82f70ae20a5400381030aae006c3f8803f139e27444c6826b07b234a44df400f8026001c08180170012) (ReplayFast.packedGroup 1 0x402e80028003004c02d82b700021d52001c2bf0003002400080030ae21bfc0994003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21986 : (runProg 6 (evenMask 217) (s21986,get4 s21986 0) p21986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have good : Claims4 f s21986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,Z7241,Z1079,Z1079⟩,(R u36 Z2253 36),Z3579⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5288 u86 86) u117 117),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1376,(R Z7578 u28 28),Z1376,Z1376⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5410 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),Z7818,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2827,(R Z4250 u86 86)⟩,⟨⟨(R u71 Z749 71),Z7018,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2012 71),(R (R Z3233 u61 61) u64 64),(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5175 u84 84) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1149 7),Z7300,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2316 u46 46) u61 61),Z3672⟩,⟨⟨(R u71 Z327 71),(R (R Z5310 u86 86) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1484 93),Z7613,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2620,Z3915⟩,⟨⟨(R u4 Z551 4),(R Z5716 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u107 Z1808 107),Z7847,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2897,(R (R Z4303 u90 90) u120 120)⟩,⟨⟨(R Z806 u76 76),(R Z7072 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z2081 u100 100) u120 120),Z3352,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5211 u86 86) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,(R Z7446 u28 28),Z1197,Z1197⟩,(R Z2423 u43 43),Z3756⟩,⟨⟨(R u7 Z343 7),(R Z5347 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1571,Z7716,Z1571,Z1571⟩,Z2652,Z4116⟩,⟨⟨Z653,(R Z6891 u28 28),Z653,Z653⟩,Z1871,(R u121 Z2963 121),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u65 Z854 65),Z7103,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2160 u58 58),Z3422,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5246 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7508,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2461,Z3822⟩,⟨⟨(R u65 Z421 65),(R (R Z5378 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7759 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u36 Z2676 36),(R Z4204 u86 86)⟩,⟨⟨(R u7 Z713 7),Z6928,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1945 u46 46) u54 54),(R u121 (R u107 Z3058 107) 121),(R (R (R Z4780 u76 76) u86 86) u117 117)⟩,⟨⟨(R Z968 u84 84),Z7154,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u107 Z2222 107),Z3489,(R (R Z5060 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5099 u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z7252 u28 28),Z1088,Z1088⟩,Z2258,Z3613⟩,⟨⟨(R u7 Z314 7),(R Z5293 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,(R Z7588 u28 28),Z1388,Z1388⟩,(R u121 (R u114 Z2542 114) 121),Z3864⟩,⟨⟨Z493,(R (R Z5414 u90 90) u117 117),Z493,Z493⟩,⟨(R u65 Z1701 65),Z7823,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2840,(R Z4263 u90 90)⟩,⟨⟨Z770,(R Z7043 u28 28),Z770,Z770⟩,(R u71 Z2019 71),(R (R Z3259 u125 125) u128 128),(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5193 u86 86) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1165 71),Z7370,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2334,Z3707⟩,⟨⟨(R u71 Z331 71),(R (R Z5316 u90 90) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7625,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2635,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u4 Z564 4),(R (R Z5749 u102 102) u117 117),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u36 Z1824 36),(R Z2903 u64 64),(R Z4308 u90 90)⟩,⟨⟨(R Z810 u76 76),Z7078,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u57 Z2093 57),Z3372,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5218 u86 86) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,Z7461,Z1205,Z1205⟩,Z2430,Z3760⟩,⟨⟨(R u71 Z364 71),(R Z5351 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u29 29),(R Z7734 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2658,(R Z4130 u84 84)⟩,⟨⟨(R u30 Z666 30),Z6895,(R u30 Z666 30),(R u30 Z666 30)⟩,Z1893,(R u57 Z3020 57),(R (R (R Z4751 u76 76) u84 84) u86 86)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z7132 u28 28),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2166,Z3428,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5263 u86 86) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1355,Z7517,Z1355,Z1355⟩,(R (R Z2478 u46 46) u64 64),Z3826⟩,⟨⟨(R u65 Z428 65),(R Z5390 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1649,(R Z7766 u28 28),Z1649,Z1649⟩,(R u36 Z2686 36),(R Z4222 u86 86)⟩,⟨⟨(R u7 Z720 7),Z6939,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1981 7),(R (R Z3092 u58 58) u64 64),(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z977,Z7165,Z977,Z977⟩,(R u107 Z2228 107),Z3505,(R (R Z5066 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5145 u84 84) u102 102) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z7273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2262 36),Z3647⟩,⟨⟨(R u71 Z318 71),(R Z5297 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,(R Z7592 u28 28),Z1392,Z1392⟩,(R u114 Z2590 114),Z3880⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z5460 u102 102) u117 117),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u36 Z1714 36),Z7827,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2868,(R Z4276 u90 90)⟩,⟨⟨Z783,Z7054,Z783,Z783⟩,Z2030,Z3317,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5200 u86 86) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),Z7407,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2345 u110 110) u125 125),Z3713⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5323 u90 90) u117 117),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7690 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2643,(R Z4010 u76 76)⟩,⟨⟨(R Z625 u29 29),(R Z5844 u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u36 Z1830 36),(R u57 Z2945 57),Z4442⟩,⟨⟨(R u1 Z823 1),Z7084,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2119 121),Z3378,(R Z4924 u86 86)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5236 u86 86) u102 102),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z7470,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,Z2435,Z3786⟩,⟨⟨(R Z386 u68 68),(R (R Z5368 u90 90) u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1589,(R Z7746 u28 28),Z1589,Z1589⟩,Z2663,(R Z4172 u84 84)⟩,⟨⟨Z689,Z6899,Z689,Z689⟩,(R (R Z1920 u102 102) u117 117),(R u57 Z3033 57),(R (R (R Z4768 u76 76) u86 86) u90 90)⟩,⟨⟨(R Z938 u3 3),Z7143,(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z2185 u110 110) u122 122),Z3445,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5267 u86 86) u102 102),Z247,Z247⟩,⟨(R Z1364 u28 28),Z7539,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2489,Z3830⟩,⟨⟨Z440,(R Z5395 u90 90),Z440,Z440⟩,⟨(R (R Z1658 u94 94) u128 128),Z7780,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2735,(R Z4227 u86 86)⟩,⟨⟨(R u71 Z733 71),Z6964,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1990 7),Z3117,(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R u4 Z989 4),(R Z7192 u28 28),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u107 Z2235 107),Z3521,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5156 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),Z7285,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2280,Z3658⟩,⟨⟨(R u71 Z322 71),(R Z5306 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7596 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u114 Z2602 114),Z3884⟩,⟨⟨(R u107 Z535 107),Z5610,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7834,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2876 u120 120),(R Z4288 u90 90)⟩,⟨⟨Z798,Z7064,Z798,Z798⟩,(R u36 Z2047 36),Z3337,(R (R Z4904 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5205 u86 86) u90 90) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1187,Z7427,Z1187,Z1187⟩,Z2404,Z3738⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5341 u90 90) u102 102),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7707,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2647,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u93 Z635 93),Z6887,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u36 (R u4 Z1836 4) 36),(R u121 Z2956 121),Z4654⟩,⟨⟨(R u65 Z847 65),(R Z7097 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2128 121),Z3386,(R (R Z4934 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),(R Z5242 u86 86),(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨(R u57 Z1239 57),(R Z7491 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2444 107),Z3803⟩,⟨⟨(R u1 Z395 1),(R (R Z5372 u90 90) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1606,(R Z7752 u28 28),Z1606,Z1606⟩,Z2671,(R Z4182 u84 84)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6918,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1925,(R u121 Z3048 121),(R (R Z4774 u76 76) u86 86)⟩,⟨⟨Z958,Z7149,Z958,Z958⟩,(R u107 Z2217 107),Z3469,Z5016⟩⟩,⟨⟨⟨Z284,(R (R Z5274 u86 86) u120 120),Z284,Z284⟩,⟨Z1372,Z7557,Z1372,Z1372⟩,(R (R Z2504 u110 110) u128 128),Z3837⟩,⟨⟨Z459,(R (R Z5400 u90 90) u120 120),Z459,Z459⟩,⟨(R u1 Z1674 1),Z7808,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4242 u86 86) u120 120)⟩,⟨⟨(R u71 Z742 71),(R Z6999 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1996 7),(R (R Z3123 u122 122) u128 128),(R (R (R Z4796 u76 76) u90 90) u120 120)⟩,⟨⟨(R Z1049 u29 29),Z7211,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u107 Z2239 107),Z3547,(R (R Z5080 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5086 u84 84) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1081 30),Z7244,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2254,Z3609⟩,⟨⟨(R u7 Z304 7),(R (R Z5289 u86 86) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,Z7581,Z1379,Z1379⟩,(R u57 Z2525 57),Z3861⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5411 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),Z7819,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2830,(R Z4251 u86 86)⟩,⟨⟨(R u71 Z751 71),Z7038,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2013 71),(R (R Z3234 u61 61) u64 64),(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5177 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),Z7303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2318 u46 46) u61 61),Z3674⟩,⟨⟨(R u71 Z328 71),(R (R Z5311 u86 86) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1485 93),Z7614,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2623,(R Z3931 u102 102)⟩,⟨⟨(R u4 Z555 4),(R (R Z5729 u102 102) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1814 u100 100),(R (R Z2899 u54 54) u64 64),(R (R Z4304 u90 90) u120 120)⟩,⟨⟨(R Z807 u76 76),Z7074,(R Z807 u76 76),(R Z807 u76 76)⟩,(R (R (R Z2082 u100 100) u102 102) u120 120),Z3353,(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5212 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R Z7448 u28 28),Z1200,Z1200⟩,(R Z2424 u43 43),Z3757⟩,⟨⟨(R u7 Z344 7),(R (R Z5348 u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1572,Z7723,Z1572,Z1572⟩,Z2655,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z654,Z6892,Z654,Z654⟩,Z1874,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4736 u76 76)⟩,⟨⟨(R u65 Z856 65),Z7121,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2161 u46 46) u58 58),Z3424,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5258 u86 86) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7512 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2463,Z3823⟩,⟨⟨(R u65 Z422 65),(R (R Z5379 u90 90) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,(R Z7761 u28 28),Z1637,Z1637⟩,(R u36 Z2683 36),(R (R Z4210 u86 86) u102 102)⟩,⟨⟨(R u7 Z714 7),Z6932,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1948 u46 46) u54 54),(R u121 Z3059 121),(R (R (R Z4781 u76 76) u86 86) u120 120)⟩,⟨⟨Z969,Z7155,Z969,Z969⟩,(R u107 Z2223 107),Z3498,(R (R (R Z5062 u84 84) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5124 u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1090 30),(R Z7253 u28 28),(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u36 Z2259 36),Z3616⟩,⟨⟨(R u7 Z315 7),(R (R Z5294 u86 86) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,(R Z7589 u28 28),Z1389,Z1389⟩,(R u121 Z2548 121),Z3866⟩,⟨⟨Z499,(R (R Z5415 u90 90) u120 120),Z499,Z499⟩,⟨(R u65 Z1703 65),Z7824,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2848,(R Z4264 u90 90)⟩,⟨⟨Z771,Z7046,Z771,Z771⟩,(R u71 Z2021 71),(R (R Z3260 u125 125) u128 128),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5195 u86 86) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1167 71),Z7398,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2336,Z3708⟩,⟨⟨(R u71 Z332 71),(R Z5317 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7626,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2638,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z599,Z5772,Z599,Z599⟩,(R u36 (R u4 Z1825 4) 36),(R (R Z2904 u54 54) u64 64),(R Z4311 u90 90)⟩,⟨⟨Z811,Z7080,Z811,Z811⟩,(R u121 (R u107 Z2112 107) 121),Z3373,(R (R Z4918 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5219 u86 86) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1207,Z7463,Z1207,Z1207⟩,(R u107 Z2432 107),Z3762⟩,⟨⟨(R u71 Z368 71),(R (R Z5363 u90 90) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1580 93),(R Z7741 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2659,(R Z4131 u84 84)⟩,⟨⟨Z679,Z6896,Z679,Z679⟩,Z1894,(R u57 Z3022 57),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z917,(R Z7135 u28 28),Z917,Z917⟩,Z2171,Z3430,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z7518,Z1358,Z1358⟩,(R (R Z2480 u46 46) u64 64),Z3827⟩,⟨⟨(R u65 Z430 65),(R Z5392 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7769,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u114 Z2694 114),(R Z4223 u86 86)⟩,⟨⟨(R u7 Z722 7),Z6942,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1984 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R u4 Z980 4),Z7167,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u107 Z2230 107),Z3506,(R (R (R Z5069 u84 84) u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z7274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2269 107),Z3649⟩,⟨⟨(R u71 Z319 71),(R (R Z5303 u86 86) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,(R Z7593 u28 28),Z1393,Z1393⟩,(R u118 (R u114 Z2592 114) 118),Z3881⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z5463 u102 102),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u36 Z1723 36),Z7828,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2872 u117 117) u120 120),(R Z4283 u90 90)⟩,⟨⟨Z787,Z7055,Z787,Z787⟩,(R u36 Z2041 36),Z3319,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5201 u86 86) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),Z7412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3733⟩,⟨⟨(R u7 Z336 7),(R (R Z5324 u90 90) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7693 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2644,(R Z4020 u76 76)⟩,⟨⟨(R u93 Z628 93),Z6884,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u36 (R u4 Z1831 4) 36),(R u57 Z2947 57),Z4464⟩,⟨⟨(R u65 Z840 65),Z7088,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 (R u107 Z2121 107) 121),Z3382,(R (R Z4926 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5237 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7472,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u107 Z2438 107),Z3787⟩,⟨⟨Z387,(R (R (R Z5369 u90 90) u102 102) u117 117),Z387,Z387⟩,⟨(R u93 Z1591 93),(R Z7749 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2664,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6900,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1921 u102 102) u117 117),(R u121 Z3045 121),(R (R Z4769 u76 76) u86 86)⟩,⟨⟨(R Z940 u3 3),Z7145,(R Z940 u3 3),(R Z940 u3 3)⟩,(R Z2186 u122 122),Z3446,Z4990⟩⟩,⟨⟨⟨Z263,(R Z5269 u86 86),Z263,Z263⟩,⟨Z1368,Z7541,Z1368,Z1368⟩,Z2498,Z3831⟩,⟨⟨Z452,(R Z5396 u90 90),Z452,Z452⟩,⟨(R u1 Z1663 1),Z7798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2740 u54 54) u61 61),(R Z4228 u86 86)⟩,⟨⟨(R u71 Z736 71),Z6978,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1992 7),(R (R Z3118 u122 122) u128 128),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1023,Z7195,Z1023,Z1023⟩,(R u107 Z2236 107),Z3524,(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5165 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),Z7293,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2294 u76 76) u100 100),Z3661⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7605,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u118 (R u114 Z2605 114) 118),Z3885⟩,⟨⟨(R Z540 u76 76),Z5615,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1765,Z7844,Z1765,Z1765⟩,(R Z2877 u117 117),(R Z4295 u90 90)⟩,⟨⟨Z799,Z7067,Z799,Z799⟩,(R (R (R Z2077 u100 100) u102 102) u120 120),Z3339,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5206 u86 86) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1189,Z7437,Z1189,Z1189⟩,Z2409,Z3739⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z5342 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7708,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2648,(R Z4042 u76 76)⟩,⟨⟨(R u93 Z644 93),Z6888,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u36 (R u4 Z1837 4) 36),(R u121 Z2957 121),Z4666⟩,⟨⟨(R u65 Z849 65),Z7099,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2136,Z3388,(R Z4935 u86 86)⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),(R (R Z5243 u86 86) u117 117),(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7494,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2451,Z3805⟩,⟨⟨(R u1 Z398 1),(R Z5374 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1608 30),(R Z7754 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u36 Z2672 36),(R Z4188 u84 84)⟩,⟨⟨Z705,Z6919,Z705,Z705⟩,Z1928,(R u121 Z3055 121),(R (R Z4776 u76 76) u86 86)⟩,⟨⟨(R Z964 u84 84),Z7150,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u107 Z2219 107),Z3470,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z5275 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1373,Z7559,Z1373,Z1373⟩,(R Z2505 u128 128),Z3854⟩,⟨⟨Z462,(R Z5401 u90 90),Z462,Z462⟩,⟨(R u1 Z1675 1),Z7809,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2745 u61 61),(R (R Z4243 u86 86) u120 120)⟩,⟨⟨(R u71 Z745 71),Z7009,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1997 7),Z3211,(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u93 Z1060 93),(R Z7217 u28 28),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u107 Z2240 107),Z3550,(R (R Z5081 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5087 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z7249 u28 28),Z1082,Z1082⟩,(R u36 Z2256 36),Z3610⟩,⟨⟨(R u7 Z305 7),(R Z5290 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1381,Z7583,Z1381,Z1381⟩,(R u121 (R u114 Z2535 114) 121),Z3862⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5412 u90 90) u117 117) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z7820,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2836,(R Z4252 u86 86)⟩,⟨⟨Z754,Z7040,Z754,Z754⟩,(R u71 Z2016 71),Z3257,(R (R Z4851 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5190 u84 84) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),(R Z7322 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2319 u46 46) u61 61),Z3675⟩,⟨⟨(R u71 Z329 71),(R Z5312 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1487 93),Z7616,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2625,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u4 Z557 4),(R (R Z5743 u102 102) u117 117),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u36 (R u4 Z1822 4) 36),(R (R Z2900 u54 54) u64 64),(R Z4306 u90 90)⟩,⟨⟨Z808,Z7075,Z808,Z808⟩,Z2083,Z3355,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5214 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R Z7451 u28 28),Z1201,Z1201⟩,(R Z2426 u43 43),Z3758⟩,⟨⟨(R u71 Z362 71),(R (R Z5349 u90 90) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1574 u29 29),Z7725,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2656,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z657,Z6893,Z657,Z657⟩,Z1879,Z3018,(R Z4738 u76 76)⟩,⟨⟨Z864,Z7124,Z864,Z864⟩,(R (R Z2162 u46 46) u58 58),Z3425,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5260 u86 86) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7515,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2475 u46 46) u64 64),Z3824⟩,⟨⟨(R u65 Z424 65),(R Z5380 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1638,(R Z7762 u28 28),Z1638,Z1638⟩,Z2684,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨(R u7 Z716 7),Z6933,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1950 u46 46) u54 54),(R u121 (R u107 Z3060 107) 121),(R (R Z4782 u76 76) u86 86)⟩,⟨⟨(R u4 Z973 4),Z7156,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u107 Z2224 107),Z3501,(R (R Z5063 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5138 u84 84) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z7265,Z1129,Z1129⟩,(R u36 Z2260 36),Z3644⟩,⟨⟨(R u7 Z316 7),(R (R Z5295 u86 86) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R Z7590 u28 28),Z1390,Z1390⟩,(R u118 (R u114 Z2587 114) 118),Z3868⟩,⟨⟨(R Z514 u3 3),(R (R Z5416 u90 90) u120 120),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1706,Z7825,Z1706,Z1706⟩,Z2850,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z779,Z7048,Z779,Z779⟩,(R u71 Z2022 71),(R (R Z3261 u125 125) u128 128),(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5197 u86 86) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1169 71),Z7400,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2342 u110 110) u125 125),Z3710⟩,⟨⟨(R u71 Z333 71),(R Z5319 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7639,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2640,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z620 u29 29),(R Z5820 u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u36 (R u4 Z1827 4) 36),(R u57 Z2939 57),Z4342⟩,⟨⟨(R u1 Z814 1),Z7081,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2115 121),Z3375,(R Z4920 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5220 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u84 84) u86 86),Z7465,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,(R u107 Z2433 107),Z3763⟩,⟨⟨(R u71 Z369 71),(R (R Z5365 u90 90) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1583 93),(R Z7743 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2660,(R Z4150 u84 84)⟩,⟨⟨Z680,Z6897,Z680,Z680⟩,Z1897,(R u57 Z3029 57),(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z926,Z7138,Z926,Z926⟩,Z2177,Z3441,Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1361,(R Z7524 u28 28),Z1361,Z1361⟩,Z2485,Z3828⟩,⟨⟨(R u65 Z431 65),(R (R Z5393 u90 90) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7777,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4224 u86 86)⟩,⟨⟨(R u7 Z723 7),Z6955,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1986 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4788 u76 76) u90 90) u102 102)⟩,⟨⟨(R u4 Z982 4),Z7168,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u107 Z2232 107),Z3517,(R (R (R Z5070 u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5153 u84 84) u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u7 Z1139 7),Z7276,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2271 107),Z3651⟩,⟨⟨(R u71 Z320 71),(R (R Z5304 u86 86) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,(R Z7594 u28 28),Z1427,Z1427⟩,(R u118 (R u114 Z2598 114) 118),Z3882⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z5505 u117 117),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u114 Z1746 114),Z7830,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R Z2873 u117 117) u120 120),(R Z4284 u90 90)⟩,⟨⟨Z788,Z7060,Z788,Z788⟩,(R u36 Z2042 36),Z3326,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5203 u86 86) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1175 71),(R Z7413 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2347 u125 125),Z3735⟩,⟨⟨(R u7 Z337 7),(R Z5325 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7695 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2645,(R Z4022 u76 76)⟩,⟨⟨(R u93 Z631 93),Z6885,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u36 (R u4 Z1833 4) 36),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4542 u102 102) u120 120)⟩,⟨⟨(R u65 Z843 65),Z7090,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 (R u107 Z2123 107) 121),Z3384,(R Z4932 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5239 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z7479,(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,(R u107 Z2439 107),Z3789⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5370 u90 90) u102 102) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1592 93),(R Z7750 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2665,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6910,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R Z1922 u102 102) u117 117),(R u121 Z3046 121),(R (R Z4771 u76 76) u86 86)⟩,⟨⟨(R Z942 u3 3),Z7147,(R Z942 u3 3),(R Z942 u3 3)⟩,(R (R Z2187 u110 110) u122 122),Z3447,(R Z5005 u102 102)⟩⟩,⟨⟨⟨Z268,(R Z5270 u86 86),Z268,Z268⟩,⟨Z1369,Z7547,Z1369,Z1369⟩,(R (R Z2501 u110 110) u128 128),Z3833⟩,⟨⟨Z453,(R Z5398 u90 90),Z453,Z453⟩,⟨(R u1 Z1666 1),Z7799,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2741 u54 54) u61 61),(R Z4235 u86 86)⟩,⟨⟨(R u71 Z739 71),Z6985,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1993 7),(R (R Z3119 u122 122) u128 128),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R Z1044 u29 29),Z7197,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u107 Z2237 107),Z3545,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5169 u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z7294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2295,Z3663⟩,⟨⟨(R u71 Z325 71),(R (R Z5308 u86 86) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7607,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R u114 Z2610 114) u122 122),(R Z3895 u76 76)⟩,⟨⟨Z547,Z5616,Z547,Z547⟩,⟨(R (R Z1791 u3 3) u43 43),Z7845,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,Z2885,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z800,Z7068,Z800,Z800⟩,(R (R Z2078 u100 100) u102 102),Z3341,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5207 u86 86) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1193,Z7440,Z1193,Z1193⟩,Z2411,Z3750⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5344 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1553,Z7713,Z1553,Z1553⟩,Z2649,(R Z4046 u76 76)⟩,⟨⟨Z647,Z6889,Z647,Z647⟩,(R u36 (R u4 Z1838 4) 36),(R u121 Z2961 121),(R Z4698 u120 120)⟩,⟨⟨(R u65 Z851 65),Z7100,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2157 u46 46) u58 58),Z3390,(R Z4936 u86 86)⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),(R (R Z5244 u86 86) u120 120),(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨(R u121 Z1276 121),Z7496,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,Z3806⟩,⟨⟨(R u65 Z415 65),(R Z5375 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,(R Z7756 u28 28),Z1614,Z1614⟩,Z2673,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u7 Z707 7),Z6924,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1931,(R u121 (R u107 Z3056 107) 121),(R (R Z4777 u76 76) u86 86)⟩,⟨⟨(R Z966 u84 84),Z7152,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u107 Z2220 107),Z3471,(R (R (R Z5057 u84 84) u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5276 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1374,(R Z7568 u28 28),Z1374,Z1374⟩,(R (R Z2506 u110 110) u128 128),Z3858⟩,⟨⟨Z473,(R Z5402 u90 90),Z473,Z473⟩,⟨(R u65 Z1689 65),Z7810,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,(R (R Z4244 u86 86) u120 120)⟩,⟨⟨(R u71 Z746 71),Z7011,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2007 71),Z3231,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),Z7220,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R u107 Z2241 107),Z3564,(R (R Z5083 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5092 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1084 30),(R Z7250 u28 28),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R u36 Z2257 36),Z3611⟩,⟨⟨(R u7 Z306 7),(R Z5291 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,Z7584,Z1384,Z1384⟩,(R u121 (R u114 Z2541 114) 121),Z3863⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5413 u90 90) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),Z7821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2839,(R Z4255 u90 90)⟩,⟨⟨Z758,Z7042,Z758,Z758⟩,(R u71 Z2018 71),(R (R Z3258 u125 125) u128 128),(R (R Z4858 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5191 u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1163 71),(R Z7360 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2320 u46 46) u61 61),Z3677⟩,⟨⟨(R u71 Z330 71),(R Z5314 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7623,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2632,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5747 u102 102) u117 117) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u36 Z1823 36),(R (R Z2902 u54 54) u64 64),(R Z4307 u90 90)⟩,⟨⟨(R Z809 u76 76),Z7077,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u57 Z2089 57),Z3357,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5215 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z7454,Z1203,Z1203⟩,(R u107 Z2428 107),Z3759⟩,⟨⟨(R u71 Z363 71),(R Z5350 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1578,Z7726,Z1578,Z1578⟩,Z2657,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z663,Z6894,Z663,Z663⟩,Z1885,(R u57 Z3019 57),(R Z4746 u76 76)⟩,⟨⟨(R Z887 u50 50),(R Z7130 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,Z2164,Z3427,(R (R Z4949 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5261 u86 86) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z7516,Z1341,Z1341⟩,(R (R Z2477 u46 46) u64 64),Z3825⟩,⟨⟨(R u65 Z427 65),(R Z5381 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1640,(R Z7764 u28 28),Z1640,Z1640⟩,(R u36 Z2685 36),(R (R Z4212 u86 86) u102 102)⟩,⟨⟨(R u7 Z719 7),Z6938,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1977,Z3071,(R (R Z4783 u76 76) u86 86)⟩,⟨⟨(R u4 Z976 4),Z7163,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u107 Z2226 107),Z3503,(R (R Z5065 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5141 u84 84) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z7267,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2261,Z3645⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5296 u86 86),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1391,(R Z7591 u28 28),Z1391,Z1391⟩,(R u114 Z2589 114),Z3875⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z5417 u90 90),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1712,Z7826,Z1712,Z1712⟩,Z2851,(R (R Z4272 u90 90) u102 102)⟩,⟨⟨Z780,Z7049,Z780,Z780⟩,(R u71 Z2023 71),(R Z3263 u125 125),(R (R Z4865 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5198 u86 86) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),Z7404,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2344 u110 110) u125 125),Z3712⟩,⟨⟨Z334,(R Z5320 u90 90),Z334,Z334⟩,⟨(R (R u93 Z1499 93) u125 125),Z7668,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2642,(R Z3990 u76 76)⟩,⟨⟨Z621,Z5821,Z621,Z621⟩,(R u36 (R u4 Z1828 4) 36),(R u57 Z2940 57),(R Z4358 u120 120)⟩,⟨⟨(R u1 Z817 1),Z7082,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2117 121),Z3376,(R (R Z4921 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5221 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z7469,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,(R u107 Z2434 107),Z3784⟩,⟨⟨(R u71 Z370 71),(R (R Z5366 u90 90) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1586,(R Z7744 u28 28),Z1586,Z1586⟩,Z2662,(R Z4162 u84 84)⟩,⟨⟨Z683,Z6898,Z683,Z683⟩,(R Z1919 u102 102),(R u57 Z3031 57),(R (R (R Z4765 u76 76) u84 84) u120 120)⟩,⟨⟨Z935,Z7140,Z935,Z935⟩,(R (R Z2183 u110 110) u122 122),Z3443,Z4986⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5266 u86 86) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z7526 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2487,Z3829⟩,⟨⟨Z436,(R (R Z5394 u90 90) u120 120),Z436,Z436⟩,⟨(R (R Z1656 u94 94) u128 128),Z7778,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2731,(R Z4226 u86 86)⟩,⟨⟨(R u7 Z725 7),(R Z6961 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1987 7),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R u4 Z986 4),Z7170,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u107 Z2233 107),Z3519,(R (R Z5072 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5154 u84 84) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z7283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u107 Z2274 107),Z3656⟩,⟨⟨(R u71 Z321 71),(R Z5305 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7595 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u118 (R u114 Z2599 114) 118),Z3883⟩,⟨⟨Z531,(R Z5507 u120 120),Z531,Z531⟩,⟨(R u114 Z1758 114),Z7833,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z2874 u117 117) u120 120),(R Z4286 u90 90)⟩,⟨⟨Z794,Z7061,Z794,Z794⟩,Z2044,Z3335,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5204 u86 86) u90 90) u117 117),Z35,Z35⟩,⟨Z1182,Z7416,Z1182,Z1182⟩,Z2401,Z3737⟩,⟨⟨(R u7 Z338 7),(R Z5326 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7705,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2646,(R Z4030 u76 76)⟩,⟨⟨Z632,Z6886,Z632,Z632⟩,(R u36 (R u4 Z1834 4) 36),(R u121 Z2955 121),Z4562⟩,⟨⟨(R u65 Z845 65),Z7096,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 (R u107 Z2125 107) 121),Z3385,(R (R Z4933 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5240 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z7490,Z1235,Z1235⟩,Z2441,Z3801⟩,⟨⟨(R u1 Z392 1),(R (R Z5371 u90 90) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1604,(R Z7751 u28 28),Z1604,Z1604⟩,Z2666,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6913,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R Z1923 u117 117),(R u121 (R u107 Z3047 107) 121),(R (R (R Z4773 u76 76) u86 86) u102 102)⟩,⟨⟨(R Z943 u3 3),Z7148,(R Z943 u3 3),(R Z943 u3 3)⟩,(R u107 Z2216 107),Z3449,(R (R Z5009 u102 102) u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z5273 u86 86) u117 117),Z269,Z269⟩,⟨Z1370,Z7548,Z1370,Z1370⟩,(R (R Z2503 u110 110) u128 128),Z3835⟩,⟨⟨Z456,(R (R Z5399 u90 90) u117 117),Z456,Z456⟩,⟨(R u1 Z1672 1),Z7801,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u71 Z740 71),Z6988,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1995 7),(R (R Z3120 u122 122) u128 128),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z1046,Z7198,Z1046,Z1046⟩,(R u107 Z2238 107),Z3546,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5174 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z7299,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,Z3670⟩,⟨⟨(R u71 Z326 71),(R (R Z5309 u86 86) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7608,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2613,(R Z3903 u84 84)⟩,⟨⟨(R u4 Z548 4),Z5636,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u107 Z1805 107),Z7846,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2888,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R Z805 u76 76),Z7069,(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R (R Z2079 u100 100) u102 102) u120 120),Z3351,(R (R Z4910 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5209 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1195,(R Z7445 u28 28),Z1195,Z1195⟩,Z2415,Z3754⟩,⟨⟨(R u7 Z342 7),(R Z5345 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,Z7714,Z1560,Z1560⟩,Z2651,(R Z4052 u84 84)⟩,⟨⟨Z652,Z6890,Z652,Z652⟩,(R u36 Z1839 36),(R u121 Z2962 121),(R (R Z4734 u76 76) u86 86)⟩,⟨⟨(R u65 Z853 65),Z7102,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2159 u46 46) u58 58),Z3413,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z5245 u86 86),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u121 Z1277 121),Z7497,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2459,Z3808⟩,⟨⟨(R u65 Z418 65),(R Z5377 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1620 30),(R Z7757 u28 28),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u36 Z2674 36),(R Z4203 u86 86)⟩,⟨⟨(R u7 Z710 7),Z6925,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1937,(R u121 Z3057 121),(R (R Z4779 u76 76) u86 86)⟩,⟨⟨(R Z967 u84 84),Z7153,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u107 Z2221 107),Z3472,(R (R Z5058 u84 84) u86 86)⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5285 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1375,Z7573,Z1375,Z1375⟩,Z2507,Z3859⟩,⟨⟨Z484,(R (R Z5409 u90 90) u120 120),Z484,Z484⟩,⟨(R u65 Z1692 65),Z7811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2826,(R Z4247 u86 86)⟩,⟨⟨(R u71 Z748 71),Z7017,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2010 71),(R (R Z3232 u61 61) u64 64),(R Z4803 u76 76)⟩,⟨⟨Z1077,Z7223,Z1077,Z1077⟩,Z2242,Z3572,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21986 ok21986)
