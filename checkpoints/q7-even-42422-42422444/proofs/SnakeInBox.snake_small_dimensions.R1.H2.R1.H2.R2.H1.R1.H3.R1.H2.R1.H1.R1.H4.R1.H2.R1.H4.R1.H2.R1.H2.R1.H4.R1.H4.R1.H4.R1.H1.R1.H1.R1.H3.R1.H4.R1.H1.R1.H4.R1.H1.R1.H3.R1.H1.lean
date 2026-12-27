import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 7305793446681575456800) (lf 57349)) (node (lf 11476983971) (lf 1053959969609433174) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9150485875051465343020) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 1103475376589717516) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13490069641) (lf 3359091) (lf 130854635290686) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 125354795368472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502109321) (lf 1053962171652587572) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574823) (lf 16443326538) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027202705) (lf 98966516621364) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 128657491050520) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948559) (lf 8486403099391829803072) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 7969885227341442498568) (lf 1859763) (lf 1859763))) (node (node (lf 10671595675) (lf 900819990092513334) (lf 10671595675) (lf 10671595675)) (node (lf 12416639157) (lf 1035937875927810120) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 8486529212276024311894) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 108861583835156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3424585) (lf 7674728330355460833316) (lf 1597573)) (node (lf 10773348923200854310916) (lf 131956026171504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 8634103141776224976940) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219142) (lf 1103469879702585366) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731940485) (lf 3359103) (lf 8781623065464292442182) (lf 9731940485)) (node (lf 11068262641749675245580) (lf 1144008871808172056) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15772377291) (lf 9372026952319524274228) (lf 15772377291) (lf 15772377291)) (node (lf 132507192090799) (lf 828743704423596040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 128653330300939) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 1117024657037197336) (lf 3691405331) (lf 3691405331)) (node (lf 679955) (lf 1117012567241195584) (lf 679955) (lf 679955)) (node (lf 7986667575) (lf 8191048000041778364428) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971467575436) (lf 1116992771199516683) (lf 87971467575436) (lf 87971467575436)) (node (lf 12752076954) (lf 136354072854648) (lf 12752076954) (lf 12752076954)) (node (lf 69825364418639) (lf 1080989269525135460) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 7305649325995941199894) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1117018060974129252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 8412535051706494795828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1103475378200330276) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 10469179403) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1026920777309929496) (lf 7449485359) (lf 7449485359)) (node (lf 129756332376204) (lf 9150485880549023481910) (lf 129756332376204) (lf 129756332376204)) (node (lf 9372026984762365821102) (lf 6125039683181291503624) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 864790094971142196) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257321074708) (lf 8412679177889687191624) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 25233924184) (lf 118756651761676) (lf 25233924184) (lf 25233924184))) (node (node (lf 12819112095) (lf 1080969472745799744) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 1144050655263965304) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612367) (lf 9371981942711529554020) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 999900282413105174) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3424615) (lf 12752191550) (lf 73735)) (node (lf 11208532105) (lf 1117021359509012586) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 981894682009731124) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 1103478677137915946) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5435957261) (lf 125351036649483) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 119860189790232) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 8634103147273783115830) (lf 14966989007) (lf 14966989007)) (node (lf 132506990543024) (lf 96766150443016) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 963870386419851398) (lf 119858847449099) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437512784544503578646) (lf 1053942378832674870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 9371972920119112007752) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 828753600833699860) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 106113677893777) (lf 1035937874518523976) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 9150404810258172526636) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 1103458883646619656) (lf 6778806307) (lf 6778806307)) (node (lf 3440941) (lf 122055857782806) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 7674737335355692335136) (lf 548869)) (node (lf 15235113123) (lf 1144031962157006934) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8486466138791496826924) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 16442818572) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 3539315) (lf 108864805060676) (lf 221195)) (node (lf 11611234467) (lf 136349911810072) (lf 11611234467) (lf 11611234467)) (node (lf 936859236700815496) (lf 8486529193584326639668) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574767) (lf 16443490398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570207763) (lf 105563586355264) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1035953265466703896) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712329) (lf 9371846814931498893376) (lf 1712329) (lf 1712329)) (node (lf 2007269) (lf 118756383326216) (lf 2007269) (lf 2007269))) (node (node (lf 14698127515) (lf 119858982346806) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 1144024266984898632) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9371972927815693402198) (lf 16711885015) (lf 16711885015)) (node (lf 3227913) (lf 130851816718356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3178833) (lf 891813892429758502) (lf 1597575)) (node (lf 15369281699) (lf 136354072682616) (lf 15369281699) (lf 15369281699)) (node (lf 15369543813) (lf 8855473077860397006892) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 1103492969447112726) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 3473791) (lf 118761215164496) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 963869282075574296) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027415749) (lf 981890284097372214) (lf 14027415749) (lf 14027415749)) (node (lf 140203907735759) (lf 8191020976244990836744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677893651) (lf 139648446816382) (lf 1677893651) (lf 1677893651)) (node (lf 12148170915) (lf 819749700650844204) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 8855464081656258527296) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 7305658327697637818380) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 963875882433953856) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 1080989265364385892) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 1080990369036763238) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 7674593214670058078230) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 130853293113386) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1144039658134208523) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 9150404814656219037748) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 1103490771363348516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695883) (lf 98965375057944) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 1116992771199516696) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 8486466144289054965814) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 87970057289736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 1053936877918584843) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 1026919681556774964) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 9150548940839411433544) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 828744804740546580) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966579355) (lf 1116998269764829248) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 981883686356418604) (lf 12819292319) (lf 12819292319)) (node (lf 14967054545) (lf 9150666049822886068324) (lf 14967054545) (lf 14967054545)) (node (lf 3162407) (lf 7969849206241004863510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3441003) (lf 999906881764573252) (lf 1122439)) (node (lf 12416589989) (lf 1117024658043895920) (lf 12416589989) (lf 12416589989)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 16443113520) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288604689) (lf 128651921014808) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 1080973869248479256) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 8634112154473037873206) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 936849886690279432) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 1035926877187244043) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 900825489059938368) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 8855491107652069310536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204243140798) (lf 828755799856988180) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 864779649745649808) (lf 1080973871060746312) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115288670369) (lf 981890283426283564) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459491) (lf 1103472077786349576) (lf 7181459491) (lf 7181459491)) (node (lf 3211569) (lf 828753601639006240) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 130852622024736) (lf 286739)) (node (lf 55528357404707) (lf 125358956118027) (lf 55528357404707) (lf 55528357404707)) (node (lf 8338874188302428700867) (lf 9371909854331165917228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1103473178103300116) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1269899) (lf 3424633) (lf 118760409858116) (lf 1269899)) (node (lf 15772016811) (lf 864785690750451736) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 5903588682303826657288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422773267) (lf 109961632899144) (lf 3422773267) (lf 3422773267)) (node (lf 16174817457) (lf 1144039658134208536) (lf 16174817457) (lf 16174817457)) (node (lf 16174948497) (lf 8634040102376557953088) (lf 16174948497) (lf 16174948497)) (node (lf 8121147495) (lf 5682272791614206427148) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1026920779659116598) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 1053959971018719318) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 9371981935014948159574) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3375445) (lf 12349390886) (lf 1335443)) (node (lf 15369347237) (lf 139652607565950) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 9371999926323713490988) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1103473178505953306) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 10470088715) (lf 130856380121176) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 1053941275965161496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624713357) (lf 8855301946572114755638) (lf 13624713357) (lf 13624713357)) (node (lf 131407411994799) (lf 6124994647185017716744) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941829) (lf 864785690750451723) (lf 3556941829) (lf 3556941829)) (node (lf 12282388627) (lf 119858311430188) (lf 12282388627) (lf 12282388627)) (node (lf 729171) (lf 9150620994035402981440) (lf 729171) (lf 729171)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 119859652853771) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 1080990364876013670) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967038159) (lf 1117021365079048298) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 7305703369191469744150) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 108863462883376) (lf 11074084997)) (node (lf 12282290339) (lf 1117019160485757030) (lf 12282290339) (lf 12282290339)) (node (lf 8486466154191170060422) (lf 981890283963154484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900334251) (lf 16443015204) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1433759) (lf 109955994812423) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 119859652853784) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 9371909859828724056118) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 828753600028393480) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517546408279848181766) (lf 819754097288069172) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296204436) (lf 1116991674104348724) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 1053962172994764872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 82473304375316) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1144019866924613643) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 9371756731943835041836) (lf 140200551833775) (lf 140200551833775)) (node (lf 14899937488) (lf 9150639029324633423974) (lf 14899937488) (lf 14899937488)) (node (lf 3309863) (lf 7674728322658879438870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3309935) (lf 13289062470) (lf 1122313)) (node (lf 828759099600830600) (lf 1144050653250650123) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101460473106039078920) (lf 8412679166894570913844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941733) (lf 16443228222) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 136348502523928) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 1026938369496236056) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 9150639002936354357302) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1071957875511640072) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 1080962874132037643) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 1035933477881299008) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9372026963314640552008) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 1144024264971190283) (lf 2886000675) (lf 2886000675)) (node (lf 106115221553312) (lf 9150449846254446313516) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 1103489669972656136) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 7969786161343779700768) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 828759099465662500) (lf 1106053)) (node (lf 55528357404677) (lf 126458468065382) (lf 55528357404677) (lf 55528357404677)) (node (lf 6778593349) (lf 1080983768879988780) (lf 6778593349) (lf 6778593349)) (node (lf 61029808365607) (lf 1103486372243030036) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 7969930297422576746566) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 1026915279751708696) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 8855491096656953032756) (lf 14698537163) (lf 14698537163)) (node (lf 110620845065368920025317422) (lf 7231754255613330292744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 125354795655268) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1144040757645852696) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1026940574693621824) (lf 16174948497) (lf 16174948497)) (node (lf 8523800663) (lf 82472767504396) (lf 8523800663) (lf 8523800663))) (node (node (lf 86322065875085) (lf 1053942377423388726) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 125358956576868) (lf 12819194011) (lf 12819194011)) (node (lf 122060489244826) (lf 9150666042126304673878) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 7969714098252183502870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8191291208715307974694) (lf 1089541)) (node (lf 99517413499013) (lf 1053967664244621323) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 7084369478396991160372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 1103486373048336416) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 126452897726475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 864791188308672536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906513037) (lf 8412616117599299239990) (lf 15906513037) (lf 15906513037)) (node (lf 140203773452463) (lf 7010438362724686807048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85771907383428) (lf 119858310512647) (lf 85771907383428) (lf 85771907383428)) (node (lf 29140480991253) (lf 1080958479038808108) (lf 29140480991253) (lf 29140480991253)) (node (lf 729157) (lf 9371999937318829768768) (lf 729157) (lf 729157)) (node (lf 2039929) (lf 96766418878476) (lf 2039929) (lf 2039929))) (node (node (lf 6375596055) (lf 1035933476472012864) (lf 6375596055) (lf 6375596055)) (node (lf 12953575607) (lf 1117021360918298730) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 1144050659424714872) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 882806692101259286) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 882809992917844030) (lf 11074183301)) (node (lf 15503646887) (lf 1144040757645852683) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 8855301945472603127860) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 1103496269055787046) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 14630838296) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1080969471201902616) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 1080983769551077430) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990160) (lf 91268592222216) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118209782210711) (lf 900818886352863243) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 963870386285101110) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 8486529204579442917448) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884563509310) (lf 7969714097152671875092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1297054836638023696) (lf 119860190306376) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356162593) (lf 981884785868062764) (lf 35738356162593) (lf 35738356162593)) (node (lf 14497218720) (lf 9150666053121420951658) (lf 14497218720) (lf 14497218720)) (node (lf 3244331) (lf 8191246163922941165590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 14497022040) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 105563585773592) (lf 101166882275464) (lf 101166882275464)) (node (lf 119311039013063) (lf 9150548929844295155764) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856929895) (lf 16443277380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 94568470077484) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1117010363385823256) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513271052884099088) (lf 9372062982216054931510) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2023651) (lf 7969876220142187741192) (lf 2023651) (lf 2023651))) (node (node (lf 10330573011789929414664) (lf 1144013270459334708) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 1144019868938387520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 1053962173934288982) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 12349243412) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 1026938369496236043) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 16442785800) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 972878685319921696) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7674728328156437577760) (lf 90117)) (node (lf 12013854883) (lf 1080981567373705302) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9371846803936382615596) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1103478675124649996) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 900799099506311300) (lf 3391859) (lf 7674737355146901635140) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 126454307012632) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311039013001) (lf 1080983769416859700) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856897103) (lf 16443375696) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 100066028216374) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 131956025983000) (lf 12953460909) (lf 12953460909)) (node (lf 14027448521) (lf 8633977051981774651456) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 108860778528776) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 900819990360948790) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 1053952274437324872) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901657) (lf 8634103164865969160278) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 114359142055956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3457353) (lf 7674737337554715590692) (lf 1138823)) (node (lf 10773348927599370608644) (lf 131956025982987) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15369576645) (lf 9150611975841031946284) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219110) (lf 1103473178237517846) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95118293082253) (lf 3383707) (lf 122059079008326) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 819754091852234776) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314800843) (lf 9372062981116543303732) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735783) (lf 7010429355525432049672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 131951865233419) (lf 14161240211) (lf 14161240211)) (node (lf 11289650596080848748562) (lf 1144046255204073496) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5839151171) (lf 1144034165005467712) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 828752500785184780) (lf 17114800375) (lf 17114800375))) (node (node (lf 86321998758028) (lf 1144014369970962486) (lf 86321998758028) (lf 86321998758028)) (node (lf 11946770586) (lf 139652607737982) (lf 11946770586) (lf 11946770586)) (node (lf 1576312102153994270) (lf 1117018066544164964) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326223) (lf 90170020102166) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 96768432144426) (lf 1409392645)) (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 8486322028001467220020) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801067) (lf 1103478676735262756) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695889) (lf 10470121496) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1035927976698888216) (lf 3154468903) (lf 3154468903)) (node (lf 129755929673868) (lf 9371846809433940754486) (lf 129755929673868) (lf 129755929673868)) (node (lf 9372026984762097385646) (lf 6493974564656153624584) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 30238247673875) (lf 1026915282100977708) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740197) (lf 900818891990171700) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 8486466154184659615816) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 130851279847436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595743) (lf 1080969471201902603) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 6715425585324827770924) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 8855491123045232099428) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178789) (lf 12349259798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3457383) (lf 891820490707484740) (lf 188423)) (node (lf 12416589991) (lf 1117021358502264843) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 8412616116499787612212) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 16443064362) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731785) (lf 126452897726488) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1026930672914726936) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 8855464076158700388406) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 855785093397463048) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 119858848161844) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 1080963976596946998) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 8634112164368642523208) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203773386943) (lf 7305658332095684329492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805813393) (lf 1035937872303685643) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389105) (lf 9371765739143089799212) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1103463281693196296) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 130851950936086) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 8191246169420499304480) (lf 286727)) (node (lf 8338730055520019054755) (lf 1144031961552699403) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8634040091381441675308) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 1103464382010146836) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 352267) (lf 3252619) (lf 7969930296323065118788) (lf 352267)) (node (lf 129204227498147) (lf 139648446742552) (lf 129204227498147) (lf 129204227498147)) (node (lf 972888033719779464) (lf 8634103146174271488052) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324327) (lf 1103512765488545886) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 105563585773579) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1053967664244621336) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 981902379396546624) (lf 16174948553) (lf 16174948553)) (node (lf 2007221) (lf 122054918258696) (lf 2007221) (lf 2007221))) (node (node (lf 10671579283) (lf 119858981683211) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 119861130002518) (lf 12953526453) (lf 12953526453)) (node (lf 136903762043081) (lf 8634112172065223917654) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260681) (lf 7305604289999667413014) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3211601) (lf 936849888703545382) (lf 1204363)) (node (lf 125905692565667) (lf 136354072559627) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 9150620983040286703660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 127008828350631) (lf 16442900502) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537246853) (lf 3506559) (lf 8781623070961850581072) (lf 10537246853)) (node (lf 97318390292645) (lf 119858847449112) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513099) (lf 8412580088802280210486) (lf 15906513099) (lf 15906513099)) (node (lf 140203907735727) (lf 81372987424776) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556941843) (lf 139648446742539) (lf 3556941843) (lf 3556941843)) (node (lf 12148170899) (lf 864785696924631084) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 9150611986836148224064) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 8191102043237306908684) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 963875882702389312) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 1117018062383415396) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967070927) (lf 1117019166055792742) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 972878686393663536) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1053968765702455398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 9371765743541136310324) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545428901930) (lf 1103492970386636836) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302663) (lf 100064618266648) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 1144014369366392856) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 8634040096878999814198) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 6272631650169745866760) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47832447049751) (lf 1080958476085460999) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098979476296319140) (lf 1035926880811532340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641470487) (lf 9371909869724328706120) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905573990584) (lf 7305586274501646270484) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12819095703) (lf 1116998268757737483) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 8412526040109193527340) (lf 17114325175) (lf 17114325175)) (node (lf 14967054497) (lf 9372026978707803340900) (lf 14967054497) (lf 14967054497)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3457387) (lf 13154844740) (lf 1237127)) (node (lf 11879620745) (lf 1117024657037197323) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 9150485879449511854132) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 1103512762401538096) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 128649974185995) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 1117002666804314136) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 9150620988537844842550) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 972878683709308936) (lf 811059) (lf 811059))) (node (node (lf 18143619768329) (lf 1053941277911760948) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 963875883843240000) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 9150639012831959007304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203706269886) (lf 828759098391920660) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1335331) (lf 1117002667811340360) (lf 1335331) (lf 1335331)) (node (lf 106115624272048) (lf 8412580083304722071596) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 1103473177297993736) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7305658338692754096160) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 828755800930730020) (lf 548883)) (node (lf 55528894275619) (lf 125358956437604) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1026940573351444524) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1103475377126588436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 3449251) (lf 122058944790596) (lf 1400971)) (node (lf 15771984035) (lf 900814488306286616) (lf 15771984035) (lf 15771984035)) (node (lf 1486230763019452426) (lf 8634112153373526245428) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 69826438324271) (lf 6051162634893771505672) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 117658214260822) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1053968763756265496) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 8855401031261475225664) (lf 16174948553) (lf 16174948553)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 1026920777309929483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1116998273120780468) (lf 1080981568782991446) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610245001371) (lf 8855491115348650704982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7674737338654227218470) (lf 1597587)) (node (lf 12148056197) (lf 139652607492107) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 9150666019036560490540) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 16442933274) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139271) (lf 98965106622475) (lf 130856782774366) (lf 139271)) (node (lf 1062946280693907620) (lf 1080962874132037656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906463885) (lf 9150449851752004452406) (lf 15906463885) (lf 15906463885)) (node (lf 140203773485263) (lf 6272568599774962565128) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626131) (lf 900814492534374444) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 1026915283510263852) (lf 1466531) (lf 1466531)) (node (lf 5973368853) (lf 9371981922920320254016) (lf 5973368853) (lf 5973368853)) (node (lf 16577781943) (lf 93467883945996) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 119859653468224) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 1117019161895043174) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 1144042962843320426) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 7969786155846221561878) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 118759067680816) (lf 13221568645)) (node (lf 15503515811) (lf 1117019159478976523) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 8412580087702768582708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307900137643) (lf 1103512761596231716) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695903) (lf 109960223064088) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 1026926274868150296) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1026940574022533174) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107185) (lf 7305658325498614562824) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279781031942) (lf 864790093561856052) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1144013271868620852) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1080983770759037000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 6125039689778361270292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342749209) (lf 963880277192015879) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551833759) (lf 7084369473998944649260) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060287901856) (lf 9371999958209550696550) (lf 122060287901856) (lf 122060287901856)) (node (lf 3326247) (lf 8191237156723686408214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 13557497930) (lf 40133852274697)) (node (lf 101166882275492) (lf 94568469331992) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614661) (lf 8486466143189543338036) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 1103512763341062206) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 136347495104523) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 1035945568885194776) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434569) (lf 9371999931821271629878) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 104462731952136) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 1080962875944468532) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 1053947876390813760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 9372062992111659581512) (lf 5973401673) (lf 5973401673)) (node (lf 3227907) (lf 936849887495585812) (lf 3227907) (lf 3227907))) (node (node (lf 3422871587) (lf 119861129830486) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 9371810775139363586092) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 1103490769484300296) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 855785095008075808) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 7010555471708161441828) (lf 1138821)) (node (lf 55528894275589) (lf 128657491050507) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778560517) (lf 1117012565899018284) (lf 6778560517) (lf 6778560517)) (node (lf 56631493189671) (lf 1103496267847827476) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1206973497100812292) (lf 3187075) (lf 8191291226307494019142) (lf 1206973497100812292)) (node (lf 26941055131661) (lf 1053936877918584856) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 9150639001836842729524) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090855) (lf 5534689829625983565832) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 125354795368459) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1080992560946429976) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1035947773948379200) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 6272586616372495335436) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 1053942377691824182) (lf 88521223348365) (lf 88521223348365)) (node (lf 12013887643) (lf 126458468204646) (lf 12013887643) (lf 12013887643)) (node (lf 122060489179290) (lf 9372026971011221946454) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 87970996813846) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3359063) (lf 118758396592166) (lf 872488965)) (node (lf 125906229502117) (lf 1080989262411497479) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986883) (lf 7379517383576880857140) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108012517094375590) (lf 1103489671583268896) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187979) (lf 128651921014795) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 900819985864507416) (lf 3288719403) (lf 3288719403)) (node (lf 15906414733) (lf 8486403093894271664182) (lf 15906414733) (lf 15906414733)) (node (lf 9372026984762366017742) (lf 7305586267904576503816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 98966516703378) (lf 119858311258156) (lf 98966516703378) (lf 98966516703378)) (node (lf 169328347856932) (lf 1116987276057837612) (lf 169328347856932) (lf 169328347856932)) (node (lf 729109) (lf 9150666030031676768320) (lf 729109) (lf 729109)) (node (lf 206716307161176) (lf 891813890684928012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375858207) (lf 1035933474257109003) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1144042958682570858) (lf 12953575599) (lf 12953575599)) (node (lf 122610245099727) (lf 8634112179761805312100) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 891817192172601406) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1080992560946429959) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9150449850652492824628) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 1103503965637296166) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 14630871064) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1116998268757737496) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1117012566570106934) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 6494019600652427411464) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 819742003734659206) (lf 963869285364187188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 119858982518838) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 8634103157169387765832) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884026638398) (lf 87970862596116) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 106113677910173) (lf 119860189790219) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 8412535047308448284716) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 9372026982006338224234) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 108861718052886) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 15973417070) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 109961632350232) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614601) (lf 9371909858729212428340) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574827) (lf 1103500669249847366) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 94568469331979) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1144031961552699416) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 7896107289032050409536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421454856) (lf 1144013269854748683) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651826838) (lf 963880281889751112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 1080983771698561110) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 1071957876316946452) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 1035945568885194759) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 8486403088396713525292) (lf 6644359235) (lf 6644359235)) (node (lf 15772442787) (lf 1103464381473275916) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 999900283084193824) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 8191237162221244547104) (lf 155653)) (node (lf 15235080355) (lf 1080981567642140758) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 981902378054369324) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1103486371706159116) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1138699) (lf 3424627) (lf 7969885260326791331908) (lf 1138699)) (node (lf 11745468587) (lf 128653330300952) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819716) (lf 1117012566435889204) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856897071) (lf 16443441240) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 100066027552779) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 136354072559640) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 8855337980866691924032) (lf 132505178595529) (lf 132505178595529)) (node (lf 1108019663920054450) (lf 7969930263337716285448) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537361555) (lf 963870384875814966) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 1080973872201597000) (lf 12953526455) (lf 12953526455)) (node (lf 66526426767385) (lf 8855464093750886432854) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 118757188632596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3162443) (lf 118758262374436) (lf 1204359)) (node (lf 11611185315) (lf 131956026204272) (lf 11611185315) (lf 11611185315)) (node (lf 13490495621) (lf 9371972904725949218860) (lf 13490495621) (lf 13490495621)) (node (lf 13208400238163494748198) (lf 1103486372377247766) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10537279629) (lf 3408255) (lf 130855172161606) (lf 10537279629)) (node (lf 1351106279510458380) (lf 864790088797028376) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 7379562420672666271798) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058063) (lf 7305577260705321746440) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 136349911933048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1144050653250650136) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 8486529200181396406336) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971467526284) (lf 1144014369366392843) (lf 87971467526284) (lf 87971467526284)) (node (lf 104465551409306) (lf 1035953269090599012) (lf 104465551409306) (lf 104465551409306)) (node (lf 1576329145188204574) (lf 1144039664308437092) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3162391) (lf 828753600967917590) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 12349423658) (lf 2483134469)) (node (lf 56628540137507) (lf 1117018061242564708) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023060679) (lf 8633895980591412068404) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 1103486373316771876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 94567060045848) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1053942375476805656) (lf 7449468971) (lf 7449468971)) (node (lf 129756332327052) (lf 981902378725457974) (lf 129756332327052) (lf 129756332327052)) (node (lf 9372022478413690945710) (lf 828750301493461000) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47830433718291) (lf 1026915279751708683) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 963869286773473332) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 8634040106774604464200) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437720) (lf 5903633724897170210836) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579287) (lf 1080969473014235200) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 7379508371979579588652) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699579599) (lf 9150639028225121796196) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195173) (lf 1071957876451164182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3359083) (lf 936856486981271620) (lf 319495)) (node (lf 11879637129) (lf 1117021359777448042) (lf 11879637129) (lf 11879637129)) (node (lf 48933703852101) (lf 8486403092794760036404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 1103490772168654896) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 126450682494987) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 1035937872303685656) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 9150611981338590085174) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 882806691161735176) (lf 974931) (lf 974931))) (node (node (lf 18143619768341) (lf 1026919680147488820) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503480342) (lf 1116992773615976502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 8855473093253559795784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204243271902) (lf 8191102047635353419796) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12953329821) (lf 1053952273028038728) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389089) (lf 7379562415175108132908) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024035) (lf 1103464381204840456) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 972878684917268506) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 108862389141536) (lf 286731)) (node (lf 1351717) (lf 125358956118023) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8855401020266358947884) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 1103469879568367636) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 614411) (lf 3375481) (lf 8191291225207982391364) (lf 614411)) (node (lf 15772000427) (lf 810742494416699416) (lf 15772000427) (lf 15772000427)) (node (lf 972891882211819656) (lf 8855464075059188760628) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076833871) (lf 16443621486) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422740499) (lf 105563586388032) (lf 3422740499) (lf 3422740499)) (node (lf 132503030833297) (lf 1080989262411497496) (lf 132503030833297) (lf 132503030833297)) (node (lf 1974481) (lf 8412679173491640680512) (lf 1974481) (lf 1974481)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 119858982379574) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 1026938373254447190) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885001) (lf 8855473100950141190230) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 7674539171474529533974) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3244369) (lf 972878685722574886) (lf 1335435)) (node (lf 12148121765) (lf 136354072715384) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 8855491092258906521644) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 1103512760656707606) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11610988677) (lf 3539327) (lf 130855843250256) (lf 11610988677)) (node (lf 97318390292621) (lf 1026919677798285336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415693) (lf 8486367065097252634678) (lf 14027415693) (lf 14027415693)) (node (lf 140203773485287) (lf 8781316786604770230280) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1677893637) (lf 810742494416699403) (lf 1677893637) (lf 1677893637)) (node (lf 1499315) (lf 900814493943660588) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 9371972915721065496640) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 828755799320117260) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128799) (lf 119859652853767) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 1144039660147687524) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587355) (lf 1144040763820064870) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 6494019608349008805910) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 12349472816) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1053968763756265483) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7896134315035445444742) (lf 7379562419573154644020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630361895557480490) (lf 1103500666968145956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 100064886702104) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 900825483422728216) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 8855401025763917086774) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 6493992579054663139336) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84022336846697872777953286) (lf 1116987274648551468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 1053941279321047092) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 1026940575230492744) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 7674521155976508391444) (lf 2007277) (lf 2007277))) (node (node (lf 14966579351) (lf 1144019866924613639) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 8633886968994110799916) (lf 17114325167) (lf 17114325167)) (node (lf 14966988961) (lf 9372063007504822370404) (lf 14966988961) (lf 14966988961)) (node (lf 3227943) (lf 104463671476246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3539307) (lf 936857586492899398) (lf 1368199)) (node (lf 12416491657) (lf 1144050653250650119) (lf 12416491657) (lf 12416491657)) (node (lf 12101460469257547055112) (lf 9371846808334429126708) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974509) (lf 134704671424600) (lf 1974509) (lf 1974509))) (node (node (lf 5436219409) (lf 128652189450264) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 1144024264971190296) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 9371981917422762115126) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 999900281473581064) (lf 679987) (lf 679987))) (node (node (lf 48930482233367) (lf 1053941275965161483) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107859607) (lf 119859653607488) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 9371999941716876279880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 96766955749396) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1117002668079775816) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272032) (lf 8633941012189639344172) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772459235) (lf 1103478674856214536) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7674593220167616217120) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7010528450110397169700) (lf 548899)) (node (lf 29140078338053) (lf 126458468032614) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899512387) (lf 1035947772606201900) (lf 4899512387) (lf 4899512387)) (node (lf 1099008066820014244) (lf 1103478675661520916) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1663115) (lf 3473785) (lf 130855037943876) (lf 1663115)) (node (lf 8633859947400709554314) (lf 963864884028997656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328513094792527882) (lf 8855473082258443518004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826438291535) (lf 6272523563778688778248) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 14631010311) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1080990361923141656) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027399313) (lf 9150548936441364922432) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 6272568601973985820684) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223397525) (lf 1035927978913873974) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819259563) (lf 1117010365802020950) (lf 12819259563) (lf 12819259563)) (node (lf 120410684874907) (lf 9150639020528540401750) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7010483406417541988374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3473749) (lf 8191246172719034187814) (lf 1597603)) (node (lf 15369412773) (lf 139652607598718) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 9372026947921477763116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 1103472079396962336) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 117656804573195) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 1116991671687872536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906513093) (lf 7896107283534492270646) (lf 15906513093) (lf 15906513093)) (node (lf 140203773485231) (lf 6493929528659879837704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626117) (lf 963864887317676076) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466515) (lf 1035922482765021228) (lf 1466515) (lf 1466515)) (node (lf 680005) (lf 8855491103254022799424) (lf 680005) (lf 680005)) (node (lf 16577650871) (lf 828759097855049740) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596059) (lf 1026926277217255488) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 1144040759659315302) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967038111) (lf 1117024663613931632) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 96767089967126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 8781623053369664536624) (lf 10000375941)) (node (lf 12282355879) (lf 1117019160754192486) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489704943750) (lf 8486367063997741006900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 1103475378334548006) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 109955994812427) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1035933474257109016) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1035947773277290550) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 7674593206973476683784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 864790088797028363) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 864791194482769974) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 1117012567778066504) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640414) (lf 6493974571253223391252) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 35736342700049) (lf 963880280480464968) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588483047582) (lf 7379517379178834346028) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14899937440) (lf 9150666050922397696102) (lf 14899937440) (lf 14899937440)) (node (lf 3162411) (lf 107762206408726) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 972891881070067792) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 98966515908632) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502125765) (lf 8634040095779488186420) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941677) (lf 1103490773510832196) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 139647037456408) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333661712) (lf 1053959967663112216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1513254010252492816) (lf 9150666024534118629430) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 1116991672695062580) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 1080969474155085888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 1026940576170016854) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 972878684514615316) (lf 3293443) (lf 3293443))) (node (node (lf 6644097059) (lf 119861129863254) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 7896107278036934131756) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1103492968507588616) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 882806692772347936) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 96768029491236) (lf 1204357)) (node (lf 10773132750418740527108) (lf 128657491320938) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495683) (lf 1144034163663290412) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 16442884116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 114362497499206) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 1080958476085461016) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 9371999930721760002100) (lf 14698504387) (lf 14698504387)) (node (lf 140203907735787) (lf 5903624711100845686792) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 126454307283046) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1117021358502264856) (lf 3557187603) (lf 3557187603)) (node (lf 712787) (lf 1053962172457893952) (lf 712787) (lf 712787)) (node (lf 7986798679) (lf 7305604284502109274124) (lf 7986798679) (lf 7986798679))) (node (node (lf 720662262378037388) (lf 1080963975187660854) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752142506) (lf 128657491460202) (lf 12752142506) (lf 12752142506)) (node (lf 120410617757850) (lf 1035953273251348580) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 6272631657866327261206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 130853024677926) (lf 1409359877)) (node (lf 125905692565637) (lf 1080989263955099748) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 7896026217641687826484) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720617126) (lf 16442982432) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187975) (lf 136348502523915) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 963870381587218456) (lf 3288719399) (lf 3288719399)) (node (lf 129756332376260) (lf 8633977046484216512566) (lf 129756332376260) (lf 129756332376260)) (node (lf 9372026984762366017710) (lf 7969669054559328321544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966046916740) (lf 119858310512651) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347856916) (lf 1144008873822109740) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973254165) (lf 9372062987713613070400) (lf 5973254165) (lf 5973254165)) (node (lf 25233924214) (lf 972878683977744396) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805829787) (lf 1053947873035026439) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 1117024659453182064) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612375) (lf 8855473108646722584676) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211553) (lf 936849887629803542) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 936853188446388286) (lf 13221798021)) (node (lf 11879637157) (lf 1080992560946429963) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 16443031590) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 125351036649479) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1144019866924613656) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1144034164334379062) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 93467615510536) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963857191810515078) (lf 119858847449095) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437260579116744491030) (lf 1026920781068402742) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415303) (lf 8855464086054305038408) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884494345342271550) (lf 6272631656766815633428) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805829789) (lf 119860190339144) (lf 10805829789) (lf 10805829789)) (node (lf 175926223028256) (lf 8633895976193365557292) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 9372063010803357253738) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 114359276273686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9731907717) (lf 3482023) (lf 107764890763326) (lf 9731907717)) (node (lf 1400875) (lf 117658213859352) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1026940573888315444) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856929871) (lf 1103503967784779846) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879587985) (lf 98966516588596) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 125358956118040) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052884049936) (lf 981894682815037504) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023603) (lf 107761266884616) (lf 2023603) (lf 2023603))) (node (node (lf 10330573015638421438472) (lf 864791193073483830) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 119860190478408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 1117012568717590614) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 104463537258516) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1035945571099918422) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 8633977040986658373676) (lf 5570650179) (lf 5570650179)) (node (lf 8634112179769926238370) (lf 1103472078054785036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 12349341728) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 107762877497376) (lf 286725)) (node (lf 12013887651) (lf 1117010364392734806) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8412679162496524402732) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 1103490769752735756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 3506547) (lf 8191246189211708604484) (lf 106507)) (node (lf 129204361732267) (lf 131951865233432) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 1144034164200161332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 1103512765085892696) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 100066028249142) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 139652607492120) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 9150485886046581620800) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 114358336749576) (lf 2040053) (lf 2040053))) (node (node (lf 120407060603027) (lf 119858981683207) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 1117002669220626504) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 9150611998930776129622) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 122055723565076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3195211) (lf 130852890460196) (lf 1335431)) (node (lf 12148056227) (lf 136354072559623) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 8634112148975479734316) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11611021453) (lf 3441023) (lf 8781623067663315697738) (lf 11611021453)) (node (lf 1351104630041640972) (lf 900818886352863256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 7896071254737473241142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058031) (lf 7969660047360073564168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 136349911810059) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 810742501396086828) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 8634103152771341254720) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 90169349013516) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 900825487650652224) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1053967667600113764) (lf 1564735) (lf 1564735)) (node (lf 12913288357382309134366) (lf 1053968771272491110) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3244383) (lf 118758665027626) (lf 4630618117)) (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 8855256909476329340980) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098570) (lf 1103489671851704356) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433739) (lf 98965106622488) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 1080963973643681816) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 8412679167994082541622) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969714090555602108424) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 1035922479140667403) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 119858848301108) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 8855401035659521736776) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905708437688) (lf 6493929535256949604372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12819095707) (lf 1116998268757737479) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 9371950412022486253726) (lf 9371999957110039068772) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227941) (lf 7305766419586253045782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3391851) (lf 972885284000301124) (lf 581639)) (node (lf 12416508041) (lf 1144042956669141003) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 8633977045384704884788) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 1103496269726875696) (lf 1941739) (lf 1941739))) (node (node (lf 5435957257) (lf 128649974185991) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 1053952271081603096) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 9371972910223507357750) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 891813890416492552) (lf 974899) (lf 974899))) (node (node (lf 13745439023113) (lf 1026919677798285323) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 1144014371380248630) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 9371981927318366765128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204243271870) (lf 6494019607249497178132) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12953329809) (lf 1080973870792310856) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 7896071249239915102252) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459523) (lf 1103469878763061256) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 6125057710773940551712) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 118757993938976) (lf 548875)) (node (lf 29140078338083) (lf 125358956404836) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 1103472078591655956) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155211) (lf 3408249) (lf 114362363281476) (lf 1155211)) (node (lf 11745452195) (lf 819749693805658136) (lf 11745452195) (lf 11745452195)) (node (lf 972891882211803272) (lf 9150611980239078457396) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076833839) (lf 5460866824533992112136) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 109961632866376) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 1117018059967332376) (lf 12953460881) (lf 12953460881)) (node (lf 1712273) (lf 8486466149786613104704) (lf 1712273) (lf 1712273)) (node (lf 8523817079) (lf 81373255860236) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 1026920777309929479) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 1035945572509204566) (lf 16711622837) (lf 16711622837)) (node (lf 136354006221000) (lf 9150621006130030886998) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326217) (lf 6125039690877872898070) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3342673) (lf 999900283486847014) (lf 1597579)) (node (lf 11611185285) (lf 139652607492103) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 9150638997438796218412) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941351) (lf 1103472078994309146) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11611119757) (lf 9059893259) (lf 122060286967896) (lf 11611119757)) (node (lf 95119232770189) (lf 1035926877187244056) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906463941) (lf 8633941017687197483062) (lf 15906463941) (lf 15906463941)) (node (lf 131407411994831) (lf 5903633718300100444168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3556974613) (lf 819749693805658123) (lf 3556974613) (lf 3556974613)) (node (lf 12282388643) (lf 963864888726962220) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 8634112159970596012096) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114783927) (lf 7010528436916257636364) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612447) (lf 119859653435456) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 1053968767111741542) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070879) (lf 1080992568060018794) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 7305676347593705472022) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 107763951239216) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 1080990361923141643) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 7896071253637961613364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 1103503965503078436) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695879) (lf 105562176487448) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 963875879145439256) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 9150548930943806783542) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792661942320) (lf 90169080578056) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517438318590189256710) (lf 1116987273641295883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 1080962877085319220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1035947774485250120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1999084) (lf 7969669061156398088212) (lf 1999084) (lf 1999084))) (node (node (lf 14966841503) (lf 1144019867529101376) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 9150395803058917769260) (lf 17114325151) (lf 17114325151)) (node (lf 14564335777) (lf 8855491124144743727206) (lf 14564335777) (lf 14564335777)) (node (lf 3260711) (lf 7305793441184017317910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3285391) (lf 972886383511928902) (lf 1630343)) (node (lf 12416589961) (lf 1144050653854679160) (lf 12416589961) (lf 12416589961)) (node (lf 12101460473106039095304) (lf 981902378591240244) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175177901) (lf 2007224) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 131950455947288) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 119861129429016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 8855491097756464660534) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 12349145096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945346057) (lf 1053941278180196404) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669463) (lf 1026926278626541632) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 855785094202769428) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 1144024265575612488) (lf 2885984291) (lf 2885984291)) (node (lf 106115624206496) (lf 8855301941074556616748) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789635) (lf 1103486371437723656) (lf 15369789635) (lf 15369789635)) (node (lf 3195187) (lf 8191102054232423186464) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 93469494558756) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 126458467762187) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560579) (lf 1053962171115716652) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 134702523645972) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3506553) (lf 111063962566726) (lf 1155085)) (node (lf 1417261) (lf 119858310512664) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9371981916323250487348) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291503) (lf 6493884492663606050824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 14631010315) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1117019159478976536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178546321) (lf 9371909865326282195008) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800679) (lf 6493929530858903093260) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397517) (lf 1035927976698888203) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259547) (lf 1144031963566293078) (lf 12819259547) (lf 12819259547)) (node (lf 122060489244874) (lf 9371999949413457674326) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293453) (lf 7305631311597431685142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 1035953265466703883) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1103473178908606496) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 125353386082315) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 1144013269854748696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027366541) (lf 981894682143948854) (lf 14027366541) (lf 14027366541)) (node (lf 140203773452495) (lf 828744803935240200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810733704834072708) (lf 963864887586111532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 1053936881274535980) (lf 1482805) (lf 1482805)) (node (lf 679957) (lf 9150639008433912496192) (lf 679957) (lf 679957)) (node (lf 9372063017957162926262) (lf 7010555458514021908492) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 4228112407) (lf 1026926274868150283) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070564040734) (lf 1080992563899269226) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587343) (lf 1144046261378203760) (lf 17114587343) (lf 17114587343)) (node (lf 3162395) (lf 855785094336987158) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 130853695766576) (lf 13221601413)) (node (lf 15503581351) (lf 1144040758250029158) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 8633941016587685855284) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 1103486373450989606) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 117656804573208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1053947873035026456) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 1053962171786805302) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 8191102041038283653128) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 900818890580885556) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680279) (lf 900819991501799478) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748119) (lf 1144034165542338632) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563640382) (lf 828750302298767380) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10625612834976808763408) (lf 963880277192015883) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1581121) (lf 7896026213243641315372) (lf 1581121) (lf 1581121)) (node (lf 14899871904) (lf 9372063008604333998182) (lf 14899871904) (lf 14899871904)) (node (lf 3195179) (lf 7674737329858134196246) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 13960151120) (lf 79791760533807327459983364)) (node (lf 101166211170440) (lf 100066027552792) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 8855401024664405458996) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1103500669115629636) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 139646432641035) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1080981565829988376) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226540187664) (lf 9372026953419035902006) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007219) (lf 7674728314962298044424) (lf 2007219) (lf 2007219))) (node (node (lf 10330573015638421454868) (lf 1116991671687872523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925142) (lf 1116998271174115392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 1035947775424774230) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 3422904355) (lf 1026938371845161046) (lf 3422904355) (lf 3422904355)) (node (lf 5570601027) (lf 981894681472860204) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 1103503963624030216) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 891813892027105312) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7305793448880598712356) (lf 1335429)) (node (lf 10773348927599370608674) (lf 131956025982983) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571876035) (lf 8486529189186280128556) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 1103512760522489876) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 118760544075846) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 1116987273641295896) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 9150666023434607001652) (lf 15772246211) (lf 15772246211)) (node (lf 132507192090831) (lf 6493920521460625080328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 126454307012619) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 1144042956669141016) (lf 3691405347) (lf 3691405347)) (node (lf 680003) (lf 1080983770222166080) (lf 680003) (lf 680003)) (node (lf 7986798647) (lf 7453178237092054122508) (lf 7986798647) (lf 7986798647))) (node (node (lf 87971467575444) (lf 1116992772206690358) (lf 87971467575444) (lf 87971467575444)) (node (lf 12752142490) (lf 131956026343536) (lf 12752142490) (lf 12752142490)) (node (lf 1826911) (lf 1053967671760863332) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 6493992586751244533782) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 828759099868315690) (lf 2483101701)) (node (lf 125906229436549) (lf 1080989262411497483) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 981884786404933684) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 1103473179177041956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 10470088728) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 119858981683224) (lf 4228259887) (lf 4228259887)) (node (lf 114362766885004) (lf 8855337975369133785142) (lf 114362766885004) (lf 114362766885004)) (node (lf 8855513644349823500462) (lf 82472499068936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 98966516703364) (lf 119858311290924) (lf 98966516703364) (lf 98966516703364)) (node (lf 1387137825643986964) (lf 819754098697355316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 565269) (lf 981902379933417544) (lf 565269) (lf 565269)) (node (lf 206716307161176) (lf 12349177868) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829783) (lf 1053947873035026443) (lf 10805829783) (lf 10805829783)) (node (lf 17114341567) (lf 1144046257217454192) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099679) (lf 9150621013826612281444) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 972878684648833046) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3408231) (lf 972881985465417790) (lf 1105927)) (node (lf 12416508069) (lf 1117021358502264839) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 7896107282434980642868) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 1103512761730449446) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 125353386082328) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 963880277192015896) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 8486529194683838267446) (lf 14027448519) (lf 14027448519)) (node (lf 132507124760752) (lf 7969786148149640167432) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 963870385950048390) (lf 119858848129076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578662) (lf 1035927980323160118) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 9150611991234194735176) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310388927) (lf 6493992585651732906004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12953329823) (lf 1026930675263766600) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047604256) (lf 8855256905078282829868) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 9372063014101892137072) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 118757322850326) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490004101) (lf 3539313) (lf 114361960628286) (lf 13490004101)) (node (lf 10994466657705893576714) (lf 14631010328) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 1035947773143072820) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929839) (lf 16443293766) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027071633) (lf 98966515908619) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 126458467762200) (lf 16174686383) (lf 16174686383)) (node (lf 1712335) (lf 8412616123096857378880) (lf 1712335) (lf 1712335)) (node (lf 1859795) (lf 7674737322161552801800) (lf 1859795) (lf 1859795))) (node (node (lf 1270031589404983306) (lf 864791188308672523) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115288719541) (lf 1026930676673052744) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901705) (lf 1144034166481862742) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 107762072190996) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 1035945568885194763) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 8855337969871575646252) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1103473177566429196) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 1071957877122252832) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p38386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64e048819288a301bc228445380de114a226c06f08994826392911ea1e31c2c87850ef880e43ba870c05321c142de03690b6a40f12e43a7520585be4692901c6710e9d4806089813c83af075c03a51ff837e1f3e03587cea3fb17e401b51fb854e47e63fb87e390fa1f8a8c7c0e5231d47de03581bf02b51d1633a82b28b17162c3938744a2f30afc07483d905dd1f5e8bc87d6900f19d425e43b7900e0eda22ac06f08a947d6292859c800b06dc00251f38f221ede44d87b68fa3021c06f829f008a02623bac0170eea1f428f8c10502ca05323cfc3ff085511fe029847e8497019412540b98f3e02e28f7c10109be035a8f6c1011853138406b409d985202728f5c2fd01ad47a617f80d6a3cf172c2b551e5902e1e128f1c81510260f8242fc6211106217a8b8d171017145461619150904f2274413481b81260b3406b479980c202e43cc889b0f0a01e400391528f3b0c3406b400981721e643ce889b11161e1440d80090869129e04a84a6a3c301b416780d6a3bf143437051dd8d9213da004c00900f1476e1ad8004a3a7474c25351d9807602728ebc7890fb14756264806107f2118421b51d38052035a8e8c0f30dc1473e28880d68f471e8c05c51cd81721e6444d878500f1472e3cc80b8a3930c441f75153a2a6092a403c8070171220e44f88830ddd471603091c4a38f05ac03dc0e300c201ea8e2c03f00e9470e0b580e3057a00128b0c06122d51eb61ec82f2800b0184002884b0fa20924008800722c10016030878d0f5a00128b8d171049d201e3cf886f100d1ee63d487b8a2cb005c05c91650ee11f6e42587daa38301ac0e6855b02b946fe08991a2903f202440f4c29985202e23cdc79b017120a605c882909e946f605c84fb105320a43cc51bb85a61b628dcd1b507c1075e8ce81d6a36f1e243ca427f811609fa3cbc7db10961e5a8dac891101d1dde3bb882ea3672d348d8c12f15091dd642587748eff1dfc41b51af8e1e1cf2448c89311211e863d080b89157210442788aa9067227c41951ad82ca0cf28d5d139067546a60f283eea34f143436e48a19146228489f51a589c6035a5dac0ef1769452e05f80c52295468e03581cb06d6056a8d0c3e501ee07a28cfc281017245943eb47d591361f523e6c88b0f9946763df878991161e228c7c065231d45ce03180b922e6054a8cdc40109894666043829f0139465e19d9195a2721cf28c9c7d722f20bc28c8c6c919dd43ce02790f2a31f00f403a513ba2761cf23c9c89d0f251f9e3f382f0a31b4304428515b8dde456c428518b8f96462644e87d6a2e345c43e6517f83ca0fc28b7c06522fd30a63cc889b0f212ed6047804d01611f2633d8bb48ef319ec614477781721de43d1476f8f921f443b787770f0a20748b751878f3a02e28b7d16f00f1461605c84370f3a460e445881aa3031f44425881ca2ff07c4125400580ea00140a6517d81320bbc8bdc79322f322743f45177812a45d626e80d68f53222c3d451738f5245c6445879c8fdb1ddc3f6516f801210da3d2c89b0f4945b6031803f01c605ac8b5c075229b02e48a68784a2bb45743e45169836205328b3c89b0f91205e44d8816a2cb22743cd51638f7607623e7c11302b51eae3d5886f0f9d45860a6807522bf1e948aec89b0f09456e4518880a1db025487651598eee1f428abc1e50bad45564528867913e219a8a9c7d101721ddc3d0515183e209228a7c2ef0fcf02e43f3914d91361e628a5c055016121ee45486cd0efb1df443d51498b3e175a8a3c70f0f061d5a8a2c4f10979431638790c4900b142436c47818d461d9a102c7811009080e10182050e091dfe3bf88968f071e0c4505143814a13128a0c7110e7544fe3878758a27b1cfc89dc33d2273223c3f9c89f0fe544ce38591328ef722443bd880f07b51e0e3c1888d0e7d44de17083daa26b1c74217854ea2670c941a647478e0e1d1a898c70f0e7d44be38d8758a25b202c3fec8a30ff91fd63fa83dd0ef6203a895c8a111461fc2894c31b0679449e0a48360a24b1c1c1c88748910b221437751238e461d9a890c5b706291ece3bf87b2a23f1c1c3a2511d83ca176288dc77b10020d8241dc8a3107544661cf83a106660a5288bc8930fe90c5618a830101ad445601880330bf9444e05281e30341444610482d90529443e0f080a5034144360a48550a2171bcc3a7510985da07541f0510785aa0a52882c667094212f2881c8a1114621d2880c71b075a0d7a87fc39f074643f604981fb05ae0a5287dc3bf073d43e604a84e5080e129a87bc70b07160d2a87ac45f1e0543ce03480f7010543c6193834a83ff024c1d141fd83fa07fc38250ef80de139422650ed89ce129a875c06901fe120c04150e98db21b8416990e789de035a872c1190a5d438e37c86ff0ad1438607b80690902020a422c89b1089437e08981388e9716343a550dd8e0e1d2a86dc0fd062d436627a88171053226c414456d85a61b0a2b3c56d0df6159a86bc70b046a185286ac4df00de11cc1ff844ea1a701a426f847b089d11fe03480fb08fe020a868c6f50e9d433e39e8605219b223c429c89f10a5432e37a90c98cea1d3a863c5030a2a035a862c73d0eae430e44690c19146228285fc7130afa1cfa091c123032542f638a873ea1771b9c19d50b985d21b4285bc20105aa096a85ac2e90545) (ReplayFast.packedGroup 6 0xd82472d2b90b062392976c8650fb9278e4f1850922094bae0c492e989421672973d2ad14994b9614683a2a5c72934970c67b0c954b7e05384c0a5bb17b432c52db874e06241cf92d98dee1d3a96bc1e507d94b562508596a5a712742cb52c18be200da95cc59522622962798c31107e13c8621184c49e3b1c249014f11867a1b9c39f49978b5a4b023cec08d0116192a17dc2fb0f3916562ca8a1691734b1c2eb4595932e4ae496986fb0eca1aa4355876911720214044808d010e022c29585250a5a11544ff85950a1a175c0e092a31e423c742a6815d1e21165637d87650d521aac3b48595038e035c28c83990bae4a8c79852d3942e247c95c92d183121662967c6ab0d52035c96385190bad4b3635580d6a5971c4c39f92c9a36a0f72963c1e303ba035a962c1d10bad265e95c89972582285a961c2e905494b0625092bb0b2d4ae62d68a16932f4ae44cb86fb0b2e285a4cbca4d149e023404587690eca0e9c33b82df0c961afc434886d09c6224440985d70ba20efc0e8857113760f7c1e582e9132e251c85e86752446294a95cca4d25721da43b284e9257f0b7c35f52b98de21c34396872313fe294c2ba873f111e219c95c52bd8fca0a9a95dc6f523b14ae69569203146d4ade1d383dca56b0a3432d52b3851a0e72958c1fb05294abe3338671149a28dc956c08d01164a92955c89110d14aa618183eaa54f1d841cf51cf89c2473a952c5df0c992076032881d230645648c3800d04954a8e04780f101ad4a861ff84750899466e8cd84a6a53f10dc8f280789853070c07f8c28a53b1e943c8529b8be6196294cc2d30daa138c35f5297812216dc2d680d7004a064a94ac5bb252714942cb52918cea130a947c59102454a362f986c0a51707140ad52898a4a16a42cb52398cca48e28c9c29903de464a943c78500f1226e44d87ca86cf157c23c815f06ce48a2942c0af03414a0e01f8078a46f1b0c91b86c0a3fb17ec8fe46278c4e18b438252818a160c5a93fc2d1062d49f62d985d0a4f707040f4436786ce0dbc93cc40b08121c1293bd15d049549d626f844ea4e711e422952718d521d92937c06f01ad49b60f691c522ba0922935c325069549a63c29267899a2092932c06b0396035a931c72d0b661da227dc78f105e13ea92fc1bf24bd49860e6815aa4bf0fa40f4525d85a6492418b525b8cce197a92cc7c30439495e2f6860ca4ab198c929c69d0cb9493e92783d4a45b00ec91646d78dae1d3a928c10b02fd06ce0d9817ea49f0cb41d1524d877a035a925c2d1039e47b2924c66d0e9d491e0e790e6a48b1b0c36092438be6197a920c3f3086948fe34f80d6a40b072c0359204a47b0574019844c8f7b076404d87930f7948ee202842aa45f13bc91750e785be439a91cc5ed0cbd48de2f9863aa46b198c32f5233a33a0762918c4eb089948be3b192208f2f0a743cb522d913a01d2915c42b0ce21302914c4df0899489e19d87f3101a0f6a912c59d0b8d488e383874ea2c720948b1522185be1b0a90fc0310481487632f85ed0bf6090290dc3ff08a948662e5911ea42f07f412052158f1201e2909c4ed07fe113a908c70b0e0e0e4a907c7730fe148361f984368f9f072c3e7520b8bba433a8f8c4ed01ad47be28586e0a3270aec8c98280a3b3199c3a751d78ec60b7c1ea51cb884619c4885860ca38719a415a4797808a07bc04c8797050146068eb8078a2fb204c1ee4405880a100c3825171836a20928b4c07522be45a28b6c72d0b661d928a9c35f21eb1ff43f8488b81be011414f888a91470d2444fc059027922763c3889b8f26026a1bdc0df057a01140f6829f04921f2c3c9809886e70dcc37e837a9127460421b488b810e45f204ec087013922260329152910f01948b8476f80ce1dba442c1ab22d91eb615f87ac83ff02440ff4881835647c243ec06f23dd21ce0d591c290e3021c8ec486f88d643d23a5c7070e9501e6030807880eb018403a407780c201da124c0650491027e043809e8503022c140417f811205fa21bc067086d02660438098886b019c21a443980ce10e2126c0650499093e032824e82a7018c0a9414f80c6053a0a8c06302a10536031814c89270234249409b810e026a141c08b0505125604684948b171c1c2c548619126221242ac89310c120fe449883e9043224c410480191262002427c89310a91f7e44f87de802f222c00b47c791161f1a412c89b23951db644d876c902b226c4124813902a204a3fdc8150ff51f9640a87e48f6b20543da4841909e210241bc84f106d21ae43e886a90c721f4431482390fa208a42bc87d10ad1dce451877290cb228c432485d91462172404c80910e52136404884c905f2024417484b909621c2424c86f10911f0643787c0864722741914771913a1dc23e2c89d0f891bbe44486ee8fdf221c377477391021bba191c7ef0645005e3b980168ee31dc400b476d8eda005a0ebc0e300c2075a8a8c06522a145a6085806322d146860e091a0a223024c88851078126441a307c7090c1d0d3e385834e84b701b412d429581260a52227c06f089d056e035815a82c301ac0b0416380d6058a041c069010502c604780b082bf01ac0af415d80d60572306c7090c19185638486148c231c2430846138e12184a1a6c70b06990d46385835086971c2c1a547498e0e1d22091c0910245)) (q (ReplayFast.packedGroup 6 0xeb41ee5243812a024c921539d87d60b84366539b909e21e29ccc5df0c0a4b9e973885a8477023c049867304760ada9cbc22d05614e561168350a4ef49dc03c539390624e4641d8550a4570254047802f003648ac25f47818e561e029c7c3a70ecd3cb614f8f2ca71b4bb4151538b812a02442cd53898e4a1d1a9b0c58926c14df68608756a47302540499239011e00bc00d866726f9494e3319252a70f19ac3a7538586221b82330c65f0cc2198c36153838cee1d5a9c0c2350c1d4dfe2c1812f22794dd63369374a6fb130c260850908554dee302937990ae1fda9bbc08f01260c2c9b6536f811e02440d1501b811e02449b74f37853a0a6479b4f259e4a0a6c80d5375812a023c28684c0a6e7177c3025371812a02442d6859aa6df07940d048c3918604bc48051278e42449a9b6c66f0569494e04a809324a54dae38a936aa237446c453536b86c21cfc1028898a3eb025404891f4a6d31c2c3a753678a1217629b2c08f26c702440d053618e4e1d229afc861114d4d762d985d4a6b71a7436e53598dc61ba42a74207840e0824382535781160aec3d0535580ca07b43b65353827e129a9a8c08d09a620929a7c2c70376461a748c0df01d23a429a6c1ed04394d2e38b8756a68f03f498dc1c101ad12be257874e8ebb03f4369c1c301ad158e276845280a30144041440ba66a07040f486d32636102c2b1872d0ec9158e0e0840b24ba0e4c19383a703a20f5406380cd05b60b4416b83a3032a065c0c2834f23ee08341368233044e08b411a80370eba158c824c66d0db5158e2b190491b5a46bc447889910a6204c9a383dd1a494d1e30583dd08323402824c71120921cf4447889910a6204c51b83dd1a594126388873d218a223c44c868110a6204c51b83dd1a51158e2b18daa8ebb1cc42fa86368ac736e42b186811b69158e82b8f891e863f8c78690490536059c54f440b87260c9c38581c1074e07442cf85a90b6617342e583d50e9e031c06682db05a20b5c36f83a3032a06141a791f7041a08cc113822d046a00dc293840b0ad61be438687310cce158c3ae857f26921cfc9a388a1914222329a4d0b12076187484f53479ba637042ef90ce8ebb36c43ae8dd71baa34c4615867b05d2415a3aecdb90bc61d74345875910a2229443386470922104420986091b45158e2b18d54a663182c905d0cd0e79158e2b1858315c6482c57245638e7e223444c90c110261d641ee8d228817149c2b1840b0e094c6e99a8393064e07040f48587268e16cc2e683d5018e033416b83a3032a06141a7931b0466089c998848ca68f161c9a385030ba14d1e93781c126864c9406383a3032a06141a791f70466089c2b39331887a00da937c06b26611b4e0e081e9266a0e4c19382df23ae0f54396925d0da6161c2e884e32686008c035926ea4bb149496846d383824cd41c983270da607a2507c22d04e91b4e0e0870b0e9e0b7c1ea925d0d521a8c33586d3268601a40368275041a283a9a0c5df0c1149760e082df07aa1cb4385874f23ae49743398665046a0c5c9a0834f2686065487986b7074642dc13a4a0f942a26245148a0f0e3e482a92ec1c105be0f54396870b0e9e475c333867524ba4d049a184e909c61adc9a383a321fe42dc1a790f304e94d1e3858195032e0d3c25f934580ba48ea9a1d32501ae02441d1534180d601b403780cf0ade1afc99fc6ff0c754cf69558648a6771b3499cc77d11294cde96490bca66b1c9c99553338bba178c670531b84da0d3c98d526f879a16cc3b285d10ace138c937533180de159a1b2c4ed0ec90d761ae86e706c94cbe14c827ea3271b243229192a65b18c412d525183624942995c589223d45ee022917aa65300ec04d51b7a36e0262993c6710c194c9604982d701ad4c8e333865aa6430cd401b531f8ee21e1a98ec05d006d4c6e1c993198e4e447a98bc5f5262b1ccc3825313818603043b186c0a6230c2433a930f814e0ad23ebc2bb05de1f5c13f530d857607bc14c8280a2f70a7c04c917b05e14c2e0e2811b02c54c262ac930389d6114a979c4e526050e0e39483830e911d7634585e3218221943ae92e38c924abe1d38a5984fa0e72529c3b9065a0e72527c0af034929361f8924b0bb121ee43d8756946f177430249bb90ba21424b4c39121b9247e116834a827f14942cc413b827e007409d48e58cf61d5a2cac91f11ca294c38385950e9d251e16b83d48b2b4c24527859514b2021c0458969146e19cc9718665128e21b44358a4d0fca22a433d82a50b2a29644728a5305c20ba44dd839107d61d1c1d3870d0ead25a633a8947255e4c2452788e514a6021c045886d0fca0a9c15292f3042e0b844dd896903ca0e341f8530991ca294c983c70724914c16331874ea607101c22753018c06213c43452ff867e4bf63758608a5f721b43f290b4a5ef447c37c860ea5cf1fec19d52db83a217524f1c4a1251123964f1888f11c9278e97b8a3710ce278c9734a178dd6180a4ffc3270745278e97b8a3710ce4abc50b84a113fe104c20c89e293ff4bdc51b859514b21c3c50b928913fe15d439d888d2182214c30185db123e196433b92db0ead4bde472888f10ce4bda97cc41322094bde97192f58e121d3a979c08701164b0a971c59514b20234045866b0cca4b8c52752f1815e06240d152ef8a26176295cc31b075a) (q (ReplayFast.packedGroup 6 0xd6c4394e7ba8b201042338e7b1cee07d4037806b1fb642740dc85cf201a517e071923382d622ee9198074916f22f445b8741111e199c43392ad1175517633593a6a8b31ddc73d806f2111423644a87409cf7118422e8777211e11743bb8e7b1cee11743bb85cf211a05ac803541d82d63f52846c77708ba07d473b84d71cf6153446b81b90ae216244788741111e20cc2a08521029e1ebe2d1884d0f5d39ee0358fd48eef115c8468e770eee45cca0e8f83096e173c7878e7b1eb545ce0358f50802310e4008824522e51ddea2c806908c23aaa27cc77709f1516603794591f01516e0f68248a8b3115c84654578d0218823bfc77f0e815156037806b0dfe1be42b754538d020eb49a54e7b82d639ea41cc8390ff60d02a1dc7030dfa15ba916c7130e7d39ee071922c9cef50ec22b90871cee01bc0358fdb210e01bca29816f1cf5514e84381f50b3e49bca29854711ad514e0378e7b9cf61d3c25a944ea8a301bc0348f02a86b01a4a249434a89f4224234909ea89b11742319090a893118ca24543b80de01a4a26886f289e50ec77f544f88c63c1aa26d44d289250eaa26c0691e11512623090a8a6b319d418b41f583ea4d64a24846108c642a473ec4571cef11742318e771cfa4242a25c1f111113f3e10b834126f2182a73bcfcf1ced51260fa935900de3e1c0fa806f2892427a8b7c2c322dd51269ac846900de422473f8e7ca88f29a417489c8a87701bc7c3535983ea01bc03493591e0601a4a1acf0900d2117c7835431914246ba3f4c7c50fd1426e84d8f02a7db19bc3a7535983ea421e0348f09210e01bc0348f0300d2426e22d8efca10f115c25a90659f9e1d3a811c715203f46548944fcf80520064384842a9cfb12d43a741f580d239f40fa85c91e1507d60fa8e7d1f9e115c80f845900d250ec8018efca043009400c870b0279407e73e900b80d23c1a804c18927b5400639793ec9fa34d643104fcf80d239f40378f029cfb07d47e7845d08ce104c037806b200217242e78fd9201639f40b5874f08323f42800c06f00d6009400c943521363f5c2e5813d20120d24071816b035640148114fd388c241c27e7c1f52862172422b806f005200647e79087282a41927e7c1f5286217242e590011fa63f3a7e8c67111bd3f3e071845700de01ac0128019027a1c2c1a4874f20063f442308fcf288e407a7e8c0e300d63f44810944783564012801c029003219c4215500188ae01bc0148019210e40042309002a863115c849908d80520064843c42b0ce250ea802d23323893f4e22b802900323f4c78e842a9fa701bc0358fd308c2421c7e785cb28613f4e7e9908d1fa2172c0b590029fa717242e78fd302d64012a22c88f0fe644a27c3d09d08d6427a0fac1f500de3e020fad41d08c2118c7c28f830b923e1a0f9c1f503e61dcaa21c73b28831dcc446543f8bd6183aa1ec6ff0df215aaa1dc02500324da409e461f857a017c3cd87a127ba1dc48ac861f0c36043408782490ee6050c446873b11e150e624988270f95476e16391da8c7b1fcc1a046398c7a1be431c5437807645aa7facfb902d63fd2a1ad06d28671174832543182d64002a17d3bd0e8150b63878754a857128432c54298cea02bc262542783da4f729f7c72b27dd50963f9833aa84717743015421842e182aa0fd4151dcd50760348eaaa8370e24a0053938e4214749c98540a53f0054003929ea83301ac0348ebea82f0c2c1f8540380d601a4a014143828e050c8b2541588c2119c83154138e520e1c3a354118ce61d3aa07c06f00d21232913c31b244d50369738a36a8171c8c88f54098cce1afa946c63b251a18f2a03ceeb02da3adaa01cf5728063a840358069280b059475b540380d63d5c0348ec49eaf3d5c0b581711e913d5e7ab81671f253fee0b58ffaa167428c30e90b2a80301b40358729065a0de29ffc3ad225e4ff61ed93fb902622b29fcc019004e19c433a8240a7ef06240cf53f58fe60cf29f9c20d27e30b8413a53ef80de01b4351863ca77f4efc45f53ed80da01ac1e5832d06f94fae0a48994a7d301bc03580691f763b9c0b58ff6a7cf01b4035832506f14f96037806d27c717ac31d53e18e461d1a9efc06d00d60f041b953dd857a22223b7c76f04954f6e196839ea42b07b4416c2c9049506c627a92151059013602680ef0105054e3978766821706c40858152a7b3018c0dc87a0a7af03c40cb80b0a7ab149c9e9c40f0e094a5624c9294a79f4b243a04a05940a498c8b6871507961c442d98b6324ba4f3a9e8c5870ba249bc86353cf85be33646d48a21144a0f4c35b80d7279a2e7a502c7110e261c543868ccd140628146c68d7b0b5a1da43b283d107a61adc06b8b93279b143c45c53cba33613029e4c38507d94f1e0ae837ca78b079c28785d6a787124432353c1969204bc54053bf825e23f29dec88f10a6180a9ddc6a327731cac3b253b78e6a1c1297fc7290e930e243a446e988324bfc2a086e90dda18249bc833ca5ff20d441c88570ff64bfa9dac4192767177c30153b18e5e0f043b453af8a4a165c979856ea75b4eb442b86050dc61bac39e9139067d4eb63fb8895067e1b9c39e53ab83824c929d4c3910e8d4e9e2f5860ca74b1cd42b24a17942e0cf29d1c67b2603177c9808646a74319e42f18646884f19d405782b4883f107c2138036a73f) (ReplayFast.packedGroup 6 0x52a620c9330a94f1c3c86754a58462183aa51c011121d528695592e0a93f515c31c549d8ed61da43959448a9371c8c3b45499860a0ae2a4bc285031e035aa4ac6ed0679515e16c86c0a89f1c3c38a8c4a8363039c0d84f378e2e515a792cf371e494d3e032934ea52f072494b54358e2650d29abc4f126ad03be04780ee9df719a477d4e7780ca39daa26d44d289d524e070809aa68f0b449a354918cda47ba3d6c0e90f59425e0e490969cf703cc73d532d85ba4cb2a47c3ad225d475e0e791d6a517046c945525f81fa497a440c063110121c606d8870a5bb0c9c1ce528f8cca4b72888c1c9251d195632a9110a91b09bc36f548b8312166aa44c189290f166438183a2a90b13bc16c80d6a90713ac2ac92a0a9031bf41ce547f85c20fbaa3ec217054d51eea3d89450cca2522a3dc6730cd228e295ed2e1149125ee448873c92e31d1c88f86370c6a13ac2ac92a104be18424b3d2ad042e4af44364959865a0dd2325c64b12b219c4333896712da4ab4434884f2769192e325866d12e219d449682e912aa51e44bb896105c223fc28481e52352175c1d3859f0b5a50c44bd547987221d2aa38c39127c1192e043808b0c9625c433786630cd624b44b68967255a22ce43687e50549192e4598085011a021c045866712da51c42ca94790c964b84956864d0cee25ec4b385db0e564ee433986370c6a1d9c12b820109d6073c06b904301e63ccaa3cc86d0fca021c04582a50cea24b2a38c66712da023433c9471274151de2c6911ea8eb0efc3b354738782054aa38c86728df21dc366546d803a00cc215546ba5561cfaa34c7010c75519e2f686650c1d476e0d5816b23b5519636893390e815186072876ea8bf1c0c1bc440b87ca102aa28c327073d45e614c9178a89313a416c86570d7d1dbe94f876ea0e716f409f5045a0e641ec3229044a86b15d4a04c51d0aa54ef638e87130e32375a9abc46128bd49a68db8d670cf235b28dbc6810cf6358a7c3c3a3055643fa437cf871e0e21bc7844f87a8923e1a03ac03b00e9468e30590e7a7361b32077c06901de439a883c1ed058e0922832c5f7006d1e0e387878284030804883407581b646dc03a50518236468a785c6670bf2127c32c46bd83f2096a35dc6bb01aa1af277dc28d05653a663408757114e200442a835f0dd6188a73ec7c50f9539ee156882d80ae02c2411c7110bba4ef439e4471a8821cf221cc61d105907d606780cd0cda5022008c06b1cf607d4008941908c63f7a008c1f5002210e423885c90b9e01ac41188bb035e3f8245dc06b1f35208e2e7806b1f3605c4071803d117511c6035806903ea3afa21cc1f5283239ec0fa806b08c23f720face7b03ea11742309065211e39f42e7801103ea059c73d845d20ca39f42e4900701c63a620face7d002207d40b2847109e210e230fc6f50de215ba238d0650c3d07d68328e7d1cf601a423888f10b1207d446b85c90a9a3c2a238ce7d08ae1ce42c790650022041473d847108b2132c2a1806911b216a477d81b920a111c673e85710e822254411847108323c7446f52338b32129a21cc06908723c1a832c45720c91e0e3c18754a0cb400c832518f8ef61d023dec1ab01ba1ef284bc5930325424e13f87db26ad3a660d581051d321ea4843c7bf03b13a6674c9092a06f14bc3824e7d9cf650d481b8e7d1cf541463d78e98a06f39ec84394349d3306e42a6814e9cf701bc8388e9900de48cc828926928c23a6400894511cf6059c072806f00da017c7c384a9206e425c15e918f0f0a173485181b926a149a600894511d32173c9345199853e07b415e888b23320f5c3ca87c70f9a4d34124833706a60e4aa31c4bb0e9d49a69198e7b02ce22bc2e5816700de01b402f9037213a414485182bd01ce463c0dc9268a8c33a64a28806f289e173ca2f535985d20f82919d35924661d3a9acc3e926b1517e844846721394d6606680bd0cda4d62919c06f1cfd3a6674c806f20193a66a28801101c600f474c8e7aa01705c401e81d78356075a74cc1ab24653a462c984c09d1f06aca2f4e7b80d601bc7ed4e77811607c43b848b78086037404d481f8cda183a3bbc8950e75187e03780691e0607d677e84591e0d004673d87771cee01bc03480111e0601a477e806903ea10e62e78ec883eb116480540119cf601a47778e7b00de01a478181f50b3e074473d94650bae01a421c84b900223a3a2d3c06f00da1cc431d44399cf607d403580690872153475f443983ea167c0e887771cf651942eb8069087212e40088e98887339dc3bb8e7b03ea518430f8025003204f41a2859f03a251942eb84d7035e15c406680bd004e0fcc28686750ce2199c25c88b7052a0e7421c85a707c60c5a2d3c1d100d2017c2d387a31d22037474b45a7857a518a21cc4d7035e033c0668069103e213421c85a70c2e18743a886c31e19519673d8edd0e9d3b8622c8efc9dbb01a401280190e1604f46f14ecfa6721b2a30fc0690e0e162477e8419240627da008ce7b00d2009400c8011071e011e09e8eaa80231ddc73d80691dfa037404381f51cee39eca3081af2832153426b857100d2017c1f980471d9e09a477082bd0f46187c40f80109d9f011c06e84d7035e0334034805f004e37e4767874f0cea199c14a8edd05860a7404e546385863b6aa30ce7b1db301b40348ed8a8b3)))) (q (q (ReplayFast.packedGroup 6 0x13a48cd80af1732177c3238869109e4ed45be830723dd570602e842aab7f1a2c38b8754a8870c6ca2154cf84b2533a85dd11721751376a8a84dd094d56f65f18c1102922a82addc295073956e62b8848caa970cb41d1954b032556de37886f30c690c36336830cab6b0efca4055b38b021ba2ad8c27d14a50e1e1968a5307721ca41c3820106e956be1e49324ab5b063c1e795ab8b321bec3b455a98ae21742186d2f5061923e6388857f0bc610bc47c873ea5db217444648f9912a218c310430d91f2559caaa93bb061a4bb45a68b37174e2ebc5b095a3842e558e2ee9557a6f655c2976d5a30cee559caab955509321244ab193bb2b52177c3238869109e4bb45958b7116aa085c38f831b268214d443052ed8bbe191c436881310d2213c44893bb25da56ac28685d729364ade0e892b6a5db085c28692ecab572cd459d8b290e3e1cf2ad4cba516ba178c38f831b0c8e21a488b88610a6e0cf2ab1c4911692177c3238869112223f49dd80950a1a175c2e885712ac62d44a4d93470dc1569e2ee8711219d569618d871f0ee5568ea6a8764aac742f4ab155a18bc61a2ca6652c18c2a183c21492c0a26f0e9c89b559d86220faaacbd379068123e697a88f8a37746ec3705595a7fa5482ac6c73306f123e618688f92ace5654acb959d042e56349118bb8ab1b143424885df2b19567e06881e8ab3b488c59d5597a4462d42acad56724462eaaaa4c5df06361c6cab887f70fe2215c3b98535268125960978a7a91f30c344b288f90a1a1744ab3857117762cdc5d3870f042e1cfc44792fd90a61fcc1a0833b0a7e4bf28f1c2171233552485e48f992ca1264186809523c614342eb95671232177c2868095092223e410b958dab2a4bb247cc8f92b2e2caa48cc50d0bae2dbc48c958ca3570c6c8d5873ea3c7124428685d10bae15c40e895672b3a177c8f1559d975a1c3c39f889910260f84acdc2e10dc1566639f888f10a61fcc9a0853f068125964b295671699259624c89650a1a175cab3809511fa2d04acbc6e103be0c524b2c499061a12444b2850d0ba2175c2b881d12ace2d4ca998b3e92cb25942ef850d0bae07448f1c6d90dc219dc17091e2a5db177c9a08413098a1b6437080970cee0b8432392ed0551565642888650c8e19dc36c4965865a55645a48965031252241cf82d707920a549a1801f2b27029409e81a2ab2308044ac558d8e9e4f1437b958cab1f0c4436e558d83be0c5406b86dd0776561aac5c50d0bad56260e883e0ab0f0b641ce55858a1a1742ac1c50d0db147a618991e8ab031cc42228564aaff1ca41c48746aafb1c8c3b2557b8e221cf28f1d1e30c8d55e633b86dcaaef0b8436f55758c7209942445573842e55c618d833aa7a710349e9425da87e18e412e86deaadf0834a1f54c78a26531aab6c5e30d16191a9c1d3830db155ae3e3821caad3063c2cc55678312551e3a786f50b31550e19683b9073d533e399895889bb1374a5ac4e90db10c3624c8095061a521c0c781892a86551aa4bc30b0dc10c3604a9559093a0a2418684992446533c3a786f50de21664a4b806b00de15bca5a54cf812a556424e8289061a533c28685d7219616640c781e8aab70c6caad5565a6f20cfaab1d1411885558612c863aaabf1c4c68b555d874e0f6aaadc20d0675478e8f1886caab314b40c88598aaaf0efca6b55558796554e3978768aa13542464e5551a2fa22b2aa7c23105655206a408768aa9b14746ba554b865a0f241ce5549863646aaaa3c50d0bae1d3c37b839d2a8e02f40f4554785f64c3c16f86dcaa8b02b415a554386160ad425686e0a61f0bec98780d6aa7702fca9d55418e5a1c12a9fc7250c7d53aea75873ea27344e43a0553d81a60f52a9dc193018600cc2535539870a0dcaa9bc869109e4ecaa9ac01113d5269e00889a6aa670eb499b54df802227921cac2852a3e49c43b484a7072a0f3c2009343014e537aa98c033004204f2a97c68b1b3954b618d833eaa3f00a4a8f552b83a20f72a94c6ff0c69549e2938036aa4b0b841f051b9a3721cfaa91c20d060e0ae2a90c71b075a1d5aa8fc0cf094d547620784a6aa37104ca14551985f61b72238c5e30e2211c2a8bc72b0c7d545620784010c1951ae388946b2741544ea7d94b7a96e229a9d3c423274d54462f58634aa1f1a048a3550d86ee542e0e2811b032554261d68c44aa0f46ac3a0549d877e5272a82c5090bad25ee387897b10d1540e9ea84a6aa0317aca7c54ff90ce53f643b86caa9f71c5c3408754a9f31c9431a54f79a6a1a0469754f5a22e0d02a79c67b0d163592a78c12f151553be33d868b192953b618386dca9d718f444754e9806e0cd4a73c5290e095396a6a9270a9c70e9ca1854e1825e29e2a6fc511098953761e794d6a9b746d439e54d98a1a466aa6bc76929ab1bc43a754d38a0213a436e53cd85ae4f3499254d186120ae2a67c18921961662450c8a10e7d53362178620a9970c0c15c51b7a36e35a2a64c509298f16342e854c5a18252caa61c67b228d530621284c4a88b511485e54bfa5c219eca5ec86b11521d5a11ec429047a184aa5dc50b2973108c24454b7912246ba186c0bd014e0c3401b54b58a1a0c2c2e894910b1d52ce340934aa96306f406b54af86161b72186c511061a131402e82b8a95b00444ab52aba5564502a55c2310c29) (ReplayFast.packedGroup 6 0x1b6c92586d88f2320543c8508d90ae4232b7cc2992d855bde9248db4adeb04d4119834eaa6f54dcb6150cda19a1d02849c2bb21255bce07686c905821f9ab78c3812b99510e38a9442ab3309f433b8648aa47566429c853b2a455bbe18d833eaddb33c461796290636085c913833b074e1fdc1d087e304fa0a8ab75c73b219b43349b943158d560c54b74d60d01ad5b9e28e920ea6fb4df443a5595875a19ecaca55b5867a56d42a856e58d02468ab71c0b91092168aad9c12f2b655b862228638ab9b0cb4ae68958ad3f216c429881310ee0f6cb4f86cc867f177c28e877310a21fc49a0853f067d4ff617493fcac5f00c4b1756b38bbe229445488530fbe219c3be93410552191cb5986cea41f1c849079570adbf1dcc4289372adbb1c8418d920ea3a702548e9539382924e4ab6dc31b025e0cf2b6ccc192ae63362b6bc31b0e422182b6ac38d0e8d5b4e985815f00620cd4ae5521f80b2487ab68c39127115b3e8c69372ad9b124425f56cba7364ecab59c09708261244b5956c98e321c6c66356c7a91e44acab85655842e5952a5ed4bd2d855b1601a80310a5d5b0e2ef8648ad830ba49ff47798d161de2af7c2172bde0a9ab5fc217054e4dccb5ec7e510b557ee0c4832728a240b44a395fb0382166cb5dc4b303415ae61c883eca6f355c49bc9372ad6f0c6c9ccc21727315ad617490b910220f6ab59c4f1097d5ac66cf8c171b5e182c42783dead5f448c277949a8b83170424c859aad5b04bc10b86e8ad570e3c9f056a9ab960e8c01880350a5e081ab46c327071a5a32b53c19f03425a9602a813c90231df440849718bd625c2b51c11f02bd5a863958766ad3f19dc1d39122ad3b0e9c13e92dcaa83149caa0514589224512b4dc71114ad5a6611a8610ad2f149c38256958cf65812b49c199069d5a46093834cad1f124420984bcad1b43fc1a5568b911e223443390c125c5412e193902d006e412c06683d525b908fe09a823f069d5a262408276ad0f167c1d3949aad0b19eca9049478746251c1cf56838e2e350ab40c2e90d9959fe17382e3017159f60978340acf70b341ce56798cf61c6c3aa5623877e588ab3bc3d5223159d6b019339228159ce44a88630c4559c635485050db159be129863aacdb07ecb12566b8bd61842b34c59f0ed159963999664accf19aca1f5665888a18eab31c72d2c35598633d86caacbf014c13a53158e1217ac98a565d846e1852b2dc5bd24b9596617494dcacaf00444ec533da67a1cf2b2ad1fb0675510638885e328824502b29c4230c1959462f1868b0c913a6638d8e988eff1dfc2a0564f86361c541af564d80d201b413c564b818a57eab24c01111a5008e04880232c6958ee990839ca0bf009c105828f01ad412eb1d9630a05b024401695ca800b3efc8168eeb20963dd482f82c706b6059c072800499db1c3c38a871119d9591eaa183b9030205741b95645830a43fab21c5f10c19590627384e92af958fe2f186790c9158f631d863504ae1b02b1dc0cd052958e61f6826907dd58de0e0819eac6b0e7c1d08093264158ce0488093074158c699080372c5f0614ae5561fabd60614af5961f03020572990c333264158b638a8713194d588e1d0839f01261bf4b11562b877e0fb2a23d447129958a66ec82e9185d2f5e1748bd6ac4f0ba41ed5625859a0a52b11c3bf22320e84b10c2d90ecd587e19683cb0e5e57341be561d873a1954382561b877e1da2b0cc709270d585e387913cac2b19eca1656138e120ccc2f88704ac23097c3a352e38bc61a2c971934aac1f0ba4685560d83c20fbab05c73304b217ac31b5609abee0e9cb03d3fd0ead4f1e1dc832d278d581699d91aeac071a043655601865a2962affc63b0c6e57f6276844cabf703440e79118a74f19c49d355f9aa420eb49fe55f78e520cb4afac39d073e08040c08185278d57ce3f0880f07b60f841d381d1073a069413e95f1812e0a92af7d4f50fc10f7e17487e1101e42d4154827d012e0e740d283a703a20f7aaf6c7e310220f6aaf5c32d07960e7aaf4c32d07960e729d6c2172bb614fc9d6559194a60ee4ac855e7842e1c3caee55e58e7a1a0476755b58fe620f2a4ed49d2b69578e387871519e557866d78d1d182e367c66b95df85d2085c9135139a2720d02aeed1af284b433c44786eb2849576e10b93312842576637392e6abaf1f7c44755d582b615baae9c6770db5574660d957319b5573e66d8d21075a36e2ae6c2010739552e196954b022a0e8aae5c3a3073e0b5c14a55c98e020e72ae3c41324155716866873a92f725ecab655c3824e44a2ac4c5f10452183aa94c7310e09548eacb9340a6f74dec1a0551f81d2509aa72c68b2ada45549a554af8cde52baa6ec77b0e79535e1ea839ca96b0cb41d253d7842e4f361d69226a55754a42b2520ba4164eca26ec2e12b110e56955956c861b0c3428684dd0cda0e549e6530f8a3a35f21cac66d061a547c04a874f29ca535ca6e86f1079a0e5498744dd8cda488c18684dd27ae0c346d994b50a1a305c6408d9f1b62085c38785d10ae22c04a76c12f29d552d618693d70a1a36cc6408db1173a1c3c2e88571160204bc39f888f015e1fcca918340a7af0c3426e94ed061a14349e6c5d7296a547c04a84a723360084078874f27ae02c437b83a3073e07749e654ed861a124428694ed0cee)) (q (ReplayFast.packedGroup 6 0x57b4152482ba05a20acb07866d26d25aa4afc866d26d214340528097183628a46be8c850e324e0c0c0819721d2175a9c1c217073e0e8c1d3827d054e1f748609382ad5319b40c488b3004e572ab07c82b2c1e4bee6908c1b1afa36d417487190cf65aa464282172d661d5c1d3839d04fa4becb6156a99afa1c6460d8d212c5e5a441d395cf073e0e740c0820102ba0e041b956918cf6595e1749606ac1f20ac0c4839f2b960e8c1d3827d04020b5c104835501a616bc1e486c125a2522c37d849129ca4a9443588a92c121d5c33d86371ba9582638c871b199d20ae537882b0cda22cc6dc55f98cda1434260830d2157139c8cd48b38312559c1cf83a3222616ac2d79324905730dc69e8ddf05d236e43adc189073e0e8c13e82d706aa16bc0ee948b0342124404b88b325490e1e983882b03ca0e1c20793930eb642ac6d9517d871a0fb2855cd511602305c20c90ab2d5a3202855cdaf03ca0e34b6a83f106961c94170820d2dca369a3adc1e5272642ac0f29393260e1d6c60c8d7b1aa6336438c851d276a5b7c4288c8321822194b6a92e30e4a36a23adc1e5272619ec8be8419276a54dc428885304fa430443b839d0d960e9c278875b2bef167c8ab517d996e34fc5fb871b22fa318410b96eea2fb19ec1c683ed07e20d2c1d382e1041a5c12855ccdd1aae35fc60e872108324ed428e88592dbe20dc6438541071a5a4241ac8672df120ae9119735260e5d2c8558d79182e347428e882b1aa210648be81270a8220d442b860b28420834b2b8c80a2fb305cb58820d042e0d3c640482b9b5e20ac34097451b4d42aeba592232e6a4c1c383902d0bbe41548558d1f183235ec5108d530e32147420c95f90e5257dc1e383c92d520e9c2e0917d0bae167c3ac88a52d9e20ccb0481270a8145f60e881952c124d048be885aac13083410b834f190557e69838d7b1832347c9118cd9075a483c64196d316065c840a4859f2bf2175c25a838f1f7157e60e881dd07ba251c406819510a60d3c1068608a1574c1c82a867b215610649da953710a2214c13e90c110ee0e7436683a70eae1c64b078c04a15733f469f8bf70e320ba4afc9609196d429e1d690a1aaa2548282ac82b0d1619ecba28da8905753249c981c30b8e13ac27784e7098e14242c6845720aa429c85590a101da0fe427a8493104e20aa82ac58d29924e4c0e181e30b8e0354277831720a95d2e9119735260e35fc6d98c1d1a4636dc28e82e92e92355c20c93b510b2213c41b8541024e57caba4cdb7183a348c174858d29924e4c0e181e30b8e0354277831720aa19e46d697458e4a51dab9ac18903fa0e7cb98c3c707920d52b46c1e52d1a5a9ab97c59f0b82455ab6fc5df042e0c6cb6f5657871e0d2a9c9c58d26cd21e606185c6881f06241cf83bb077a0d5681681892b96444c01380d7093216aca4541fdac5e0624afd894703ba5a9a014d6dd205a103401481e5077e5d141f740298b7634846d88c1b1afa177c28e80290de21c34397872b2dee336c6d582e90cf21b3443b887910fe220c42a88130c460d541ed40298b7635f428e8db10bbe28a4b6e962f205a587c2fe8c850e165bd4b5480292e621c1424b83cd081e167c2db96312a3a07f4b97834f0826049c9c9440d8b7658bc81687070e465aa4014840d00d201bcb9a9656881b1c1c3919731079a103438253939afa336c9c98b04ae7b18741ae56dd879e06041cf4497ae8217042eb85d1032a4b1c2c7834f2e26107424b972ea797143496785b701ae02949e555d1879a1aac3b345fd99b65b74ae8440d83021c1c2dd902d081e5cf4ba385fd003e10ac20657478b1a502a967d2cf0ec95d161ce82cd052a009cba1c5c122ae16dcb945741879a0e7416c876aae7f065c260573d830217042fb963101565cec2db92c72a3a069402d972eae771d942eb86b7258d5ce61df838b07d95cde2e092c4881f1014207972eae6b1634b99c50909195cc6b0e8766881b5cbcb2084a68053060437d852f00521014206972f2c430f34b10839cae5f170425f8197014a175c2db80d68b83143c27f80d68b7740b40c485ad073e572cad683cd004e444c2e080d6840f062429297170b76572c1d187350e16081a18ac3bf2c461d9c0c08314ae5b14e429d9564ae57335c8f18c16aacb085cab29340ae530c3c06b55d9abb21812b93c7310e0a41962fa9064acdf17dcb375725842e548ab91c189073d16ee2dd9716ae431c640a4948f115722ac2a8571f84fa219cb6148a18e1e2282846d08d0c095c761c29590ab3b0e14ace571b97b2301428e9442a70b19b42859384ab27223c446886721824a9489f84910b3e166a2ddd62f031249741cf95cb0b7e16ec1e3801f004e564c9a1571783125c5c92e52e7a5ce4d02907c2170636483a887d02d031243fcae583a30402443ab8cc3cb0e5e5732b2ac31b2ca95c5e2df8946ae2b1c4c38a8cc4ae27089c1198036ae231ccc12c85f5087e18eab87d0ff032a0d325f1cbd128862f8ab86ccdd0e2a433cb85c20d21ed5c261ea82df05b618e2b78c3a72de1443e0c483a304120e7c1de925d0b76443c82f5707888a1212b82d6b30ead5c0e33684c4ac8f0c9cb179646a62f149c98b5701870243c2b23ca5307720dfc10095cd0e6a591ab7fc67b2cf2455432456fd831243fc87b43158d520c52b7dc6a32776) (q (ReplayFast.packedGroup 6 0x451c89883a7111e5c7c1ce41eb83d60d5c6d78cd7182e347438a90bd05d22254446889928ca1df441d881309e21b349ac8b010cee07448b685d7092f35e42cf851d22190d5e0f596dd2c5e40b439c89ad06ae281466c8a21217a223c446885310762c0c9da8d530a12443c6bd851d029215442cf84970bae0e7c0e883a7266d0d5e2ef833706ae24e449e8bd90e2a42f4b75888f2416106c20b853511060c7c190876d24b10d5eb6e83571312261c38687112e2a33542d997410b825cea4c3c98b130e0ba439d888f112a2264429877d10262afc9da90b90d9a4d6488481d30cfa19fc414435785d2177c38a90bd2dd6223c44a889711322244af9920b28ca08643be87b31026049c20c85350d9a0f6c44186770cfa19e41d3835703621d9c0bc872b15fd26b62ef8be9136232a44d687150e765bac4478897041a086410888530f660d3c56893b52766049c67e84170a6a443c4418d0b064205243b6817702f21e1407180789e7b1cccb7883da908319ec3add33b22611a26846820d27051806209882285d721040d041eb8796498cb0f41118052062487f834b073e0d3c8df812707460b5c13e95cb03d60e9c2dd820706aa069c2d781dd07924b44a4581a10a36124425680970e82223c44688991066219c86087fd10261504952841b082e04446188c2d17da302c4a48bdd15365484a5986890d0e0f740a481d511120d72088d5e30fbe0a9c1528601110617f48a3913f0582136c1758111021a0c848c88f8c85d70bac52e8a5b1a6a1dc4173879a85d70ba417589bf137a45922fecddb05d234e219fc2e90eb500a601486f7249200a482a832d067e081c2fe8db1040e4974acd4ca38b0e4d9a2fec33f040e0cb41938c850bfa1fba420c74f0972175a3f7cd211836336c6da95cf2bbd17f61968327066a1bf438185b322da498c1e683cf072e444c973815b27a215bca9a91f0867f0cb419386f706321c0c2fe81e50e9e1fbc4208c791b6236e4b048c1b1afa085c19f4c7983125aec2ce4841adf236c42ef8c1b1afa336c10b96e68fdf326c63c8c490bbe147439087730fde214442093b518d614248ab8ab50b3e44322fec32d064e0c64381968d18b6058c2fe85df1b61058e1968327066a1c0c0c492d10b3a16bc04a849d02c659dc066932107265a9c01c80ab0b96173479e90751f7e3f94a4991f324a1316e62d8c9b193e31e46248ca30bbe19ec28e87192c1d5a36b7c8db12acb32142ef85fd9afa14742fe52e7803604f49b750558dfa4cac82a52198cf64ed48c69520a0ab0cd497390552aca1bdc924832d2d1a4864af0cd1d1b66335c1d695e0ad1b0cb4193870318ae31d464e8c4519021474968859f2e422ac29ebc2e927ad559637b9249064e1bf438196f92aca07941df96b8aacb51dc6408d1d182e36bc6a8821705d21064b4f860aa0ab0cd482a92e783ca5a341cb96b8a0ab1bdc924832d064e0c64ab292190bbe5c1c82a92e7180a2f645f48c19183a1474b6b52e7842e4b9cba4c2171aae552465b5055a0aa5d22b83cc8720aa5d3aab2c32d064e0c6438196f92e8e177cab28c0517b25c1c5fb5565ae9e085c9bc8cb7157e10640979564ae9f177c6378c3f18c25c1e28e872122b64ed2b7cc5ad25a15b5eb6b867b114e5482b07d35f2a41533633c94cca433488c37e870303124b442ce84b324320682afcc58725dd49761df9262a21f16ccb6e974127a1081e2d4925c805300a499a8207221e57e46d846e9825e1ba2afcd5f9040e443cb0796f90a1a14246dc959b1aaa36d452984190cf609f4a9b56f9a21e07942ec85871836321458296ad1aa957e6103910f1b62081cb07910f2c8e1c2c924959b9b7236d466d867b2b3613c42848d55276a53f642994fcab3707948ab85d90b3e161cb3c8d55114a53d642993b4840f583c1038db12c1e081ca7a850d0cda49249b495f9012e306c64282172df2355420c934110b61f94acd82a8adf3161c9778e4d032e43faa7ad60f040e306cb0782072df20f7e69082071b7232146da821705d219ec8d18d550a120f7a8d1c41923450f7e1748c85042e161c1ef809705521f844278a37268236ac209970687bf3214ba685d9032a2c141ef812f29e95d36b1795cb0346007c09e574b88261212b7ccc1b2df213c42848d212e0b36e46da8d5505d219ec9da939b0d9d5be6b4896f78e6a1c2cb17902d14520e041a6834b21fe5c4c0cc93d5080a12fab48cd211b72573c66d8db50e365a42b77c71b2dcb0eb4b4856dfa05a0e7cae583a306d2082482f56b1871e4d82b07c5b32cb6498caaa960f1b6240b42d996dd2e82498c9e895552c1e596cb5896b39836321466d8d55042e0c6c973c41925cd5ac62d992632aaa583cb6e902d2e824f441df916d0cee596c38596f71a42306c6aa82e921ce4ed2205c1e3032a102c1a6560f8b124d842ea95ed83c6102a9c1c381069520ae2c692ee870f1ca4a3b402980520e1c41581e5081e4e0c28685d7271a171c277850d0cda563a9c6c1812c954e0e415840f1b6220ac2078db9081e079460d8d7d1b6a1c6433d9383190a085c19f831b19b6294c1dc827d07de5b0c170938ca707103c6be851d03ca591c5828cdb02924e0c2cf91570baa14242c753838e3222ac3aa482b905634dc6d896a92c5230bc0c4839f2b960e8c1d3828f04fa0d540ee81a1012e) (ReplayFast.packedGroup 6 0x6042e35075864e2fb41a6838f1f1b303c6ed8f8d2095415682a8a950ae62a4a82ac5810aee2fd2825c5810aee35127f2cae915da2aecb778acc9f1b16042bb8cfb1a8e32d4b778d4a881b0c9c81680290ae25b7420685b32e8249bc3b64ddb95d615cc57c4d9b805215c42848d9b1e7a102cb5885d30b3e376c6788d371bba58a49ff4ddb840e5a4460d440b8a123cf4193962f03ba2fb44a3834d069e102c1368ddb25ba0a3cb7a904b087a123279ec5d9064e07745f68947069e06246ed80d50b8e17426edc3d525624b726cdc509005215c493e840c981f303c2bb8a9e881b00a420683270b76365a206c3270819365e6be8577160933de2b592610ac933b622e817898f31c3c38a8cf698bb085caee4c31802224ca616c27d146530460c4859c97e7009c9924bed83ba06544a34be38e2e363a50fccf11a6e37741d68a1e946712443264a21818202fc1ea4a1f985e326c6788dd92bbe34da138c20d04e10bae4a3964b03ba0baa49dc8350edb17042fec5d10bb216dc963450787fe114224bc5070a324d0a18ac5df0c8d07ae13c805104e5058e289848c82234bec6dc4029822228bc0b1811103ca00a40f583150e061bdc3a78c790bf90c5620785fc860307941df83ef2c4606041ce82cd052a009c80d974283d7058c0888029064e103c0f595e31602335c6d99131111a20ec1808d5108325c2c998430183ca1424651849722ad0826676873a82c7058c37b92490222058c37b874f065a0c9c37e83190e0607940148c7904121db449d42098bbe49741df83ef0ece0b8433b8741111e22543be86cd140a220c28e8d7a82c704440f2802902c6103c1048301062a287c60e870f0bbe2f24b8d95f90e7e2fdca7a888e943f0c042078a210e1e287cb928c3e943f1c3c80d91e3143d288664391e319b90c560f283b923910c0680d81e5077e28841ce83ef0de20c0418a8835804e0a52104c11102c6103c0f28029041224ec2078a2f0edb079441a91e319061db46434a2f83ca1a261dc93c88413044480d81e500525b741df839d07de09f410082cd052a1d0410481fb111e219cb6186770ed616dc187905e82c704440f2868902c5288680d81e52dba0efc1ce83ef06021b5c14a9157004e4482344c38b1e61058e0b1811103ca00a434481eb127730643b68c1c8d13591c0f2868903d620d666c8cdd0edb530c42083a728fd1a260f587152c8e177c344873b2dd65c34420888f0cf620d2344c715203607945108db721ee1cfc87f9639111a06041d383bb21825cbc3ac41eb83ca5ce20b1d6fd022300a40888327065a07ac0b185fc83d704441968327063200a40f586892732177c5ec8715288614d490546898bbe30fc38a90bd2416223c29a888283d7044401481638e065be439c820702c504460f5811100521a2410c96a90cda143468e8db3182e1c3c64082170e7e53ac44881270dc20b84af9468983d6044481680292d521a2460e893b0e1e1cfc447888d10a6219c860866d0a1a4ed49718bf70eda3052344c029022207acb548219205a1a2438797250e1e287e39f895f0a1a19b4447888d10a6219c86093b525c6318463f876d900a46ec33b86a5285a4b1c8a446898bbe1a24643475b888a161c245433f85a20f520f5c111005216ec10c833f03d617f6b958c8083d70cfc10c96dd0b7640b42ef85fd179224ec0f5971a8bfb17f461f8989042e07acb8a95228bfb42f444788530fe64ed4ab98c6112be144c924866d0de246ec9e5433f8e5e0f2c93195f484331c2c92441eb8b661cb49674111805204440f5833f043230646d78c83042e548c3878db6843307ac19f802902221db43ad85fd043126b695796c28bfb177c34482e91082321a19fc1eb022200a419f8a05183236bcb928c82867f07ac0888029067e17f43adcc81275a305a2fed02d0bbe17f45e48741111e214c9d993b50a6a2fdca21910f2c3e2f622fec5df05d21a2481685fd0b66443caaa8c61187e106438a920a8bfb31bc389873b112a22643be88130d9a19dc33c85fd18fd1a2610b908c8bfb1cacaae8766867f00a40f5811118a234745f48217219907ae0888029031216ec103839f07465d341d3827d012e07ac19f9131111e564c3ef8c9928fa30b219fcca1186a376c6cd82170e26548a0f5c029022206242dd8207073e0e9c1d1827d2e9a025cae5828f004e58bc81681eb067e17f4898888d218244fc2cf948b09324b1cb5345fd986217f46cb871329b90cfe0c483a32b960a3c1cf83a7040e16ec2ef94c3067e30441aa851d07922f8a0f5c1eb18ae34e45f6947d2bae44c20f5d4c318ba5afc5f94111805204440f542118cf60ba43ad41ebac5e40b40f5876d042236dc6d78a21143e3064511870f0bbe2c0c39f888f111a214c43390c1276a4b8c6a98da90d1233641c09711130f5c4c1a546898e1e1cfc44c8813111a20ec3fe90c1111e54cc1d6948f2a420d5c0ea81d30d261a44b3f87a1109245642d1851d0292220ca1a835d063e10e2108c2111b66305c89882e9112a22643be88130d9a1a046d383571e7a335a1abc3ad07b50846108821986ae3072108c5df04221a2466e870f130d084617485df0e2a5bbc85e96eb145e28cc44788951132482ca32821904221df440984170a6a1b349ac8883160e19f433f80eb03a60c848b2476d9a46347468f83578cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x47ce2ae9278a08300dc0c29634a07f1cd4b4b49ada77a26b280ac6a10cb5404e2d4813e9eaf3d5c76294051d413cbe39894e69e5b40fc79690129e4b3c948208f2f053e405275ec0951d7947c60e7839e986f18e483a90ee830f061c61b51e38a4a4eda8e9c2cd05a6196a8e4c3a721893e660e2815c9eb301743064f4f864e0d3275ec401006d3a9e75e8f591d4e05ac7a74ec7820a053a75ecec71d7a05c47cc4ec782ca059c76351bf86f20dd40e5815c8feb1fd419d4879817e21e25f1d3bd17c51b1616f86c4a3231c6c95c513f864a4eda87ad57121ea4ae20c1c1830b3144861bc910f823e1c12855c73529cd415630787010bde17c41a7904b826600da816c329065600da7f2c32f066200da3f2cebf0a9a3c0a0fec1fd0fc93e3639a852906621c1279ec59f1069376e05784c09b3720044534d97822e04643824d3386620dd2637c5ed0cd2529261bc52d0b3126b63888d9090fb19a414680af04620ada41ad4b728591d7e3af87048edb0eec92647498cd21d3a207c0a306120ad2180d70f06950bae58385811aad07f62ba8583159d04460888a2f005215c408881fd05d615fc2b881e50baa16cc9c6859f0bb213fc287901b06020fbc20787030dee1bf43a784b903424a2c2b582fd10f9103e1f7839d059a20d440d43018a120e9c1dd943113de1702175c1e50baa4e342ec84ff0a1e1434175901b03ca0efc18083ef0dfa1c048f0876705a61afc1efc87d0c7507f6014811103fa081c1ef83831b610f7e0148571022207942ea81fd0b66081c2ec850d2b360e0e1c8936083fb15c40f285d5271a176427f81fd05d7171c0c4840f03421bdc90341fd83ca17549c685d90a12406c1df83ef07da0e4418095350dfa1db41698766822300a42b881fd065a40b417581110cda14342ec85d103c6077420581972b96009c87442a3935a2392088c02903fa0a8c08885710b060bac5804111805215c40fe82eb02221cd41518db10e9200a2151c1fd00520e0c1ef857105460bac61b43df8b0615c415182eb1606160c56882e90a724ecc58388530cf651ba1c1c1fd022200a42b882eb0706306c39a8748870700a40fe838302221cd42b882a305d60cb41ef87498ae21d22206c21726f50446014857103fa0bac088840d187e36c2088c02903fa15c417582a3022215d46198d7e98bb13ac2464111805207f42b882a305d60cb4088857125fd30fe2ba858315e90bae196818905d6444c1d195cb073e13fc01395ae97e715d42c18aee85d706241d195cb05d60a3c1aa440d805215c497f81fc870715c45f9840d0706306a5f9c571081a0e0c6d8857107062fcc62d8c5d081a0a8c1c18c3f09e25c1262ecd070b022b6a62dcddb0b0215dc6a4440d865a06242069451222643fc27f83c92dbe0d2a5f9c57117e6142461fc40d07060cb4b7b4bf38ae2142420682a307060cb4088493b964215dc6cc47e59a2a15dc56d440d865a0624a2882eb078e0d52151c32d205a57a41e581532dba0b6449d41fd805215c40fe866d0a1a49242ec85d10dee0774b5482a3128e065c205d0ab09810a8e92486f72d5207740f186f10a1a19b4ae885b723a65cfc5f941fd83fa00a4151840b081a1f9460b8c37986630723f2c2070fc9103620581fd081a00a250fc3ad21891036151840d040e287caf185831562317458f4a1f943e30ce38785392415287e2c18b068817287c0fe80290816302e2bf85831525287e0fe80290546102c50f8adf8afe160c5734a1f8afe160c7f2440b805207f41518a1f0ae2102c6514a1f8ae23cf428488518afe15d42c18ade85470a8c2b887e50b66498c93783cf079a1db43f7c02b25cd1f9620685bb8aea160c54a440d8aea160c57a8aa92d6e2af2151c571064e40b4b6e87e5054616ec20647e58b6649f4ba0926f0b8110362bf85751a7d0a8e19396dd205a5bd428485d10bb216dc0f18bf3032a0d341a7826d044e123c246841d00de58c20fec029081a366c0fe8a1f0bbe0a8c61b8bf118662f3c5f083ad06361c6c47288a50a62220a151c2a3040e1fbc64242a38fca0a8c284953510a21c0c37b8c11116712ac3a74851ae6a22ca3f2d565143d0baeb2581dd0ba50a8e2b885d1271a365c50f8189128e0c64b968c5a83fb366c151802903fa0bac1038c1685d70a8c014840d1b3607f460582eb0ae62ff20fec571263207f482a94772726532437e81dd0b3e171c06a83d5073a09f42ef8c19183a5bfc5ec41fda44607f437e947720a90a8e01485712632366c206802905463e34175d22328ee1bf4b9a95e119010a8e2b8904b0546488cb9a82eb2e9215cc2c08aee85d731842b98c6e8547488c383850928ee4e4ca6486fd0e4a07742cf82eb2e6a065c2e380d509ce0f5425f839d082609f461f82172682214442d88650fca1fecb6182a32db20ba433d86791a6530fe2ef8c83187e5bfc643504b8dfa447a6cdc40d0052366c8258c9b1a6e5bb40c48db0a097412c284910f0e065be4b59510fa09614242dd96b2a09715c493e85d10b5a365a5f9c39f2b962fcc1d14f8da0962bd42b98ae69b3700a42b8940a881b00a46cd840d1f1a5ac48878c2f17e230dc6198be124323002887c40d0052366c7c696b1040e36c420680291b363e34b5882072d2141d639886369f1b15c483a8f8d1e7a13fc193870b244657ec17585d5221b) (ReplayFast.packedGroup 6 0x1564877578b9b2e00dabc4c2592f0f1ab42f9872b0c6d5e1610690f0a71f0f6c33b938eaf0719dca395781841a433abbfc2310ce6183a449c8932af93f967f28036a92713bca49577d8d5a55f2bbdc4a129155de61c98272a3e307248f857778e12518abbac06100c6019c75d488b87b20afc44548ab8e3222ac3ac5773a76a15fcae250978cf61922090c669051a0e841ce87010242425c32f577189de501a8eec4cf23b95dbe3e587930fa15db63388614aed7045408c8598aed3143425e57678d364a6abb2c09305b253d2bb1d18d1649363e6c78577162d5d86398966f2e6a00dabafc0db00f15d7635d86bf09de1da2badc4df08a55c3e1c2970ea8ff51fc3b4483f900220fc1b097598dda154a9fdd3fb273d5d5e2e880ff0ba910e626c8438aeab58c4368540785be1b027d9d40702ea05ac7df4edf9dbe05d40b58fb29dbf3ad40b68edeadef3e0c2308f8089eb20bc27a443787f2134421b52b9839a058274fd6f725723a7a78dc08b01123c6a3ebc1ef05321f5a989c66d0cce4c4a23fc05308fe020c24085d8aea719a49114f9982363e6240ec04f027913960b0815f017e0074041445589ca101c22a400f903a10dc007801511115bd633296f4aea3018c0328362ae9f1ea400b85231d8d5d362d68598ae93044c0af574383960582ba0c12f27e9576686385d2a84b509437195d8a84b509439e573f80ba0902b9dc38f046a0d2c37e8746ae7308d41a557358bea112431d535fa6be1d62b97c7030dfa15a2607c5bb181d5cb63339222a73b1a0451b918d10a60e9c43b939cae571b2c9cdd39b0c0555768629605074e5572873c68121ce28dab92c7332e3f17cc31b469fa9a61a7c32c571b90c622a2935c23524d55c3e12c8272a31b52cc8c68a36a4d70dfc935570d81da13348a755fb8bbe215c43595fb0c09472633d91c907de0b84b0254ffa9fe191ab83c05d1d794a4e2de9292ae0b01acb1a811b006d43d638d90f4a8c30af4a30511b8e36446c89756ff873e1bdc1d080930e9e199c33a9118adfb30a426f8564a2eb06f404880ff22e9477607691dca39b01848e6529d89a20fe421a48b7916e4a7444054578cae515ab7bc17102d63d1ab7ac5ed0cb55bc634e86daad7f1a7432d427185c209c28d5c7152d7e46aab34c3a72cd15bb61208274adcf039403c56df874e57cab6cc5f325695b5e0c48703073d4a9e37e86fb03124a9c96856bf841a09d24cac9a30e562652b5dc2470c455ae69f883da9ff726a41d689849ddb3f047fd8eecad6f13640f68438ad6b00444ea56b38966068ab58c0cf019a19a433786bead531bec968549d8cda5272b4bc51d0a9d5a4630e8782a33b467403b568d91061ffc1b15677882613c4243565d88ba423ab29c43108664592b25c20d146d591e396806f00d61494b23502f8e6a40bab23c5bd0add58c699c873cac5f1ccc817c38127cd40a6037806d2052153481756298bda1994b294ec982ce0594764561f80da01ac38086f906f1583e01f81b0a50f00fc9aa9286ac13132c0d8531fa63e01e2752c06f00d215340b58ea4abf75b0c106827d056557d6337830b0db552ee0378069297557ce037806d00d61ccc92c870106f9578e39993e6aabb0b841f554e780de01b431c54d9a56a0a34ae452b58cd24ad2a16c41309e21222948c66d29b11dd60f68775220d39b60b28e6ca33302bc948423d8cea08f2892c673295503be0e780ee845719cc115500581b646620a1c063028525c6071900491271c944b844398c3a224c21c4e6d83563b1a184c30905f2035a4ccd42d2aba39b4391899929ce266e391876505be526a4ccc50d19de39b44cc899b0b8216e48928caf29360e9c27896b517ba578633a9222a9cf172488f51259cda1c8c28784ff13362664a3f949b0b924492736cac50a125784665850d19de143c27f84f1285a266c4cc8cf1217e22543be86d105c239b4a3f83ee9cdb33c46778cbd199642fc44a877d0af632bca7390b9066e2f741c986750e9e163c73655e193362664931916d05be17040e3901319ad57760278082abaf1b2c99c90beab9f1cac35c8766ab5f5bec3c054e799de311438590b929cd566e195834caabb55742eb55938b72175aa7ac0ff234950b6aae942d0eca1da416f899b133253d4aae9593285a1da40e08765018613a40f4948b19ad564ea16955d2c35559638590c8aa471d9c16c9621074204840c9542185d25a7ca1054b783ce51faa16d4b719de50b4a91876b2abb16b466b55239336266435486ab29eb4b1c5b054b78e4633c4a5b8caf0e1a1bc40e8873d1132204c9ac94e7a1922f72a68d2c90e7950b61d3872319e252dc657872b19d21cb40e8942d25924502a5bc1e516c14b3635492cca94b0faca49c2d30eb951fe1e283c301ad51be2d685d6a85b15d466553818bd64e027bacf751dd6059c7df5405814653429e5c0c101861b029e4c0d101a61b029dec08f012a130a9dbc091012a16729ccd44d1e114e360ab943ca7070c4c139537b86ee097c1be4fe59fca42aa927c66b08525972011c09101260314063924f00454d9e39982592bfd4bee0f28f30a5cf34043458d02a57305c40b28eb484a309441054be38e1e2f8a317c62f0e094abe2cf85d4a4b31ccc31d45f18fe659f2115c5f10456183a926c1a50342045444f521980b604f2903c1c10339)) (q (ReplayFast.packedGroup 6 0x16cc93183a707a60dc457089dd13b2160cb9b93ce86e31c3422285870ace4e941b8933e93eb19dc35c86b710fe26cc3898d3f07961c4c4fa89f30e1a1b8c3b485b901ae2fcc3a088950efa1b3417082e9180a0964bff80811aea423613a8a59841a42324d9c7130e2a296438a85b324c657649d883d313664f4467e55d9a4c616cc4c68989196e32a42c383c5296e5762b95c3c124c521fe389871510fe35e466b8f398b66555243fc6b70d721c5443f8f392e564974654572ba4c616cc9d883d3136626bcb9588b916d95cae4d789b30b813ce643f86b70d721c4c38a8a59998a27cc4fa8d0b07824ec42dc80d714b2079c1f64a598e261c541c28cc494330804bca487f8d6e1ae433b87130e2a1b8c43f9263198a0cb450c87410b0a2bba50cc88f10ce2964324487f8ec60e9c43f85d11432175a43fc3a70cee1c5437184f10d9621dc43f88671026192413e96270cee13c4365887710a60f2c1e7898d13122f6406b8f05276a03d415a867319a528662b8972a942b405c38987110e2a286466a8d770b66498c9d883a705be346c50a86bf09c63ce46a7857f0bae5cae0e893ce9e73498c1e985b327a12856388871519aa1c4c6bb85b324c60f4c50a8a192f3a146479c50178e261c4438a86ad0d6a1acc50c8cd5142a35dc2d9926307a6035c2878f398bae078c5cd46d3825e2d3a273c09509ce1b4a793d0171e723c9c14c8f329f7b14242624f759f7a3dcc0b38ee882e73dd4b958f4902e63adab95c16f02d23a828fcc30b07d53c0677c84671e01422e2ee972a83f301b40fc4fb38586422a762cfb31d890a8615091f90675603e33c86cab01b1994149841f24ad602e07487e6b013104c2489198aaef44c41d68899228e204c33b957707b5601e2ef9442b00b0c6cba0888f217d600e334828d0cbd6006250925a9bb719d46ed57ff8ce608c4a1f57fd899a06ec412531b85be4c6a906c13b1ead410e074920ca03b19c49115017a02e410c14e901ca02f0a7c14d9016a40f071c90357fb85a61b5418b526781d6499abfcc6bb0d8613a432f51c5864e0d3a125c1ef0495457e0a6915f238907e60fc92768f5750f42d3424d849a00fc3d5520d8582461a8d2c4cb08b24832309c5ed0c253c1608091a48f333c143cc57f7adce001c12457f586b60922bf9c62b0c661c12317c667253518a6314862eafe31d9437c8658829f06bc0a757c9909a1f4a8d2c2d32349512e071817500ed4cbe0108082a63b116492051bd86b6441a8aec55f0b1d443e08e910e8f57457403c424b85764cba0a7c4cd2379004e0098015029e1eac125424fa2ba093a93bc405263949460e6815ca3cf039c03c508b8116512a782c003001a49da3dcd1e70add042e08587b924a13be67828ef908c2422a782c45908ba3c127fcc34b2266016409c4f938cde0c1cbe4455d8aba155438246bd8d7a09ea762cff91d8a05bc7c94f9fa17a339a7a2c16f02e605d47a24f179f3e0a7414c8f169f3f3c4c14d8f9eafdf056439a8568afdb29cc0978b269feb3fd477244fb89f601e20a8c16b02a149c62db9270afd73a3473f861d1cb9209e4138494afaf5f5c15b57a980ae5ea2b8fc40108551a6e34d971eafd30e8c0e3839cafcf2a0c0978b4aa9e353c45a957e5841a3beaa9fc5f32a7d5f8e07d95dcad071c64b414ee188c23b82900c05b24015f863319222afbf02540499234afbb02540498091074a1c0c2ce53818ce24e02bedc2352ccd5f5e00d802d2fad5f6607687d6a7f74feca4757d7860e0902402c66d10093d7e14e829b1ebd4db618386da9fe719a49214f6f811e024c9b64ecda48a197274bcff302d63eda74ac1671edd3a4e74a8ecd1d260a6474b4ecd85360a7476654b58ce250faa34c2670c753b6e37e94689d97024c04883cb2969198606480c7012a024c33049ff812602444ff4e959d2a3b2c14f8edaafab0254047850909815f4e8c5916ea58319c496055c5ab8a4ecabe8c2ad05a20e8c0e380d6a7471314260841309224e8abe7d7cd051258eabe6c037032258d2be5c4990b56165a17cc67505f20c242e0849909815f2611682b2af8b37e4be28e82ad7b0aa4b5e8608af2f1c1c3859797193d5ef623084672f7949f62c3927caac31bcc37884452ac15f1e3a686e0af7b5ef473f57c588c239fabe1c70b119604bc4a84e6781ce039473351e1a3c218da126c1ed0499465638a91952ae15f060c49542add30c24b7457bf860e52421bdce691ca238241bd8e5caaf307942ea54f5851a294a9aed5790ea9456e8ad86028787498c8b6927d26ba0f0c1e294f4af7b39e402e97a8af7711a473c4e6b85920af473557b9857a092abdbc4cd03615ed62398e78af671774ad257b18b9a1232bd7c5b50ba94056379874d20295e76966916ca9a31c54a6856fdaf4a5e7437886f52dfa035abd6c74d0db246ecbce86f10dea43a406b84ed0ac95eae029879eaf531c243cf57a780fe109424757a58de21bd40e181bf0ad15e8e0978b50af43049c385936f1185110637886f508821594270848caf3f1bdc0ff579d8de21bd4035806f0ad55e6ea4986d8af33160c5785797825e2c82bcac73306f95b3eb6788e4ad5f19a42f9865aa0c340c47e1835b20c14cf62f18679267952961df96af29365294891579387364444b0e579187224aa2a52d4a52c555e3e17095faaf1b) (q (ReplayFast.packedGroup 6 0x22543be967519261b4436582e105ca0bb43438887169a0744057924d05713f1684c8c99193a15c464d870f0e7e22543be9410979b42e45e64c8b92da15c43838b4d0e9e3c7433a8029191531d639285eb287e5844aff496d92da315cabc8b4c92db3f1464d92db0786327484c8c990e1e1cf455888950efa31d436886cb05ca0bb434394b7110f3274387873d1132204c30b896d07ba0ec4a8483ad0ea61d3c44382591cb552de84c8c99078632747e28c9b0e1e1cf444a877d1562504685c867517991e56ab587949f8b482463acab1078632746498fc518ea326a7e2d09919321c5caf24c75a132326464e86810e2e4df497f950898cf204c1ab4ab19562319c63a983b1699319e5a684f10bae074484c8c9903ca315c6338ecf99361c1c86492230ce204446454c67a17e22644099359179a19d4ab38c80988b1c24a0843c392d625bc6228c9b2936266c1e183cf0b810f0e1e18c451936162463a957d0cee16346338ecf188a326c4cd896b12de6102767d8132c82324c38e842f1d9e322c2ee8419307226ec3014ecf8ce212f4bbb84c0988b3b3c27885d7188a31d49318fc5074e07441e1857112d625bca5b93cf18ad3f1694a8c80988b3b3c27885d715623f141e1845703a215c485f888d112e20ec3d991ef18ae6114622814929b561163978769074e4f3aa6dd43502ee05ec2659313825a06c28f7c1e516993f161e185430e72163a767c3c31f8a311439787650cee426464c85711d9e1d027e2c3c31f8a19dc38a9099193215c4767873a9f8b0f0c2b8876b22da4ee46499141111a1ff441d8ab118ea0e9c38a83530e720524ba1835d224e1bb42a9861d077e0e4c7e243c3a13225ac4b785d109e247bc62b83c3156231d41df8c9929361dac64d86772bad47be2e884f1213247bc2e885d52eae25ac4b79843262655f464d531392de25acbab85d50ba2610c3b2870d29b64c4ac21c4e326354c4e95b85d4a3df3264a4d87690ed6326c38686772625426698390991935210e2a9817b0f6a210a84cd0992b0a47bc39c8b4d0b1e60ee1038c80a3df19b4289909912d625bc8f786d9237660ec64085d701fa035c27490d10b2d610645c8b4cb07f0b7413c583ba1322d340ee958aa133143433686d9260e326c2cf8677213215c4c1d983d8b5a3202c1dc78319394266336896b12de4262c1cc5dd0c4142668cf85d89e033c0484c554f8ce60c0caa758378856015c2605835842e5032c19d8331baa1a2c6ec58338cf61a046e84fff9bae377c33c8ddc9d2f3a5c7714ef19ffe3f140b58ef0a86f021c03080db286d60c6398856ab05f178c3458622b05b06bc0d688a0830716fc0c1582b8a26163ac14c58315f55c6e2ee94fb2e363cdaa7ec67b29fa4ecac13c65f0cb25e6e16c86c2a6fb4df4365508b8d02422a8cfd79b0dc13e76045919e9e2f016c2154f159f3a3c5c78a5825870204eac11c56b022633dac10c14906c5607e0c495caab2f565c51b581d8e521d1ac0dcfe91f4a05ac768581985b6096ac0bc1c707a95b561c6834b0dfa5b52896d12d06bd60463409604ac630efc9b1d8112c35184e3328612a62758c436552fd842e4bf291ad8010dfe4ba2748d1fd24691eae989874d0f564d8c16f81cf0ec606840d280911d221c243a6870b0b82328c7d684c49d2302440e788790b823a42989c7ab26c64c4c3a755f9861e0fc23d5c1a1034a1d8c0e784ef0f564cd4c0b47aba0421b143b181cf05be0e9c277859f0f5657e4c0bc1890b8d57e6037806d0e6257e491b47ab802201bc035953513de592445085710afa1eac4ea46c58ec613bc91793050d894d8e9b1924683af05ac0eb58158ab64ae2c09c72b0b6e1adc3b2519788465db27e8c711232d217638e883b10ba3f42c08c3ed07d6524c3b34fad80b654c42154f9d812e3c5c7ce829f1f595e7604b829b1e595cde93c844cae2b007c0188138ab3f0304acf55d9806200d4960842aab6304d40999064aa5f016c91d55278cf65b0aa4bc72b0ed150be0d08055033d50ae08c9526a7a304540c953a5a4f211429c1c5af03054cfe333942aa4cb1bc4864523f8bf66002895c669051a0ada855cda52a5e367a11cc1350471405e34e87669a7f55c4895952097e719bca4b46a58d4248fa1b8c6a506e245b43898715198a1c3450ac3cb0ecd281618282748d4b0dc43878b070b061c3c3888dad0e2a33743898d7f0d4a1b8e22282590c711a9638786a51b4a1b8c6ab8419285d27d63a081770f66225a4d9c5f5089218d2352c70f0e2a3374388960b1b590dc61b886a48d4f0c1c33791de8d4b1c3c3528c870dce2c1c2c187412e82223a352c7150e1e33741c0870f0e2236b44d98db70d4a1a9c38a8cdd146a1c4c6bf8a310e1a0c9412c837506f25cd40ab92652e264e0a4d9c7150e1e3374192870b146a1c446d687131afe28c44d985f3207e42ac4fa971321e127d638a870f070233724d9c6c70e2a1c3c66e8325279626cc6ab83810e1e1c4c6bf85870e2236b451a871519ba28c4386844504b20dd431d92470dfe15924d9c70f160e16143888dad0e2a337433b8741112a1df4366838105c2115c12c81ea86e3405c50a86a306e2281243fc22d2e0114a6ad88648847308e48e243718e2a1c3443f83712e2a32dc2d99263088a161c2b38565039614a40ad43718d721adc43f89b313ea) (ReplayFast.packedGroup 6 0x233e3a580cd01964f841ea8011119e26024dac0cf019a01bc0368725251926be2789754935301b40348276934f19bc9b4495380de01b49a449098bba59ca467c06d00d641820fac9a71212273c0fa89c127de26e44fa89a700de01a446789b512a61804244495383ea61444e048cf83ea2704a5d89a683eb24244e781f50b5a26ba0fac8cf24de26a40fa806f00d642bc85185491fc1233e4d3858d1392233cb2389a8919f15c40fa8909139e1c4c916888d1076233c28e89530aa107d648489cf134e07d44fad747139125f6037806d0be61ab4a8b41f583ea26e448489cf0e56167c037806d00d218e49f1863b0cee26d42ed945513521c4c86793f3179907d62cf8909139e1c4439e888d0ffa20ec0fa867722da1d943b589a90e5e0e9c4be88cf02925cf4a1a41f59212273c0fa95e5135107d6c2c86172d52167c48489cf119e07d44a9c149200225f20fac9a70a1207d42eb936903a2254c09789f4ad53167c48489cf00d6233c8b6876513521cbc4be81491fc5591e48489cf2bcb591c4d74909b09a269c48489a90b0e613a484d5e5309a616c4e4870f0e7e22348609857309a24242cf89af30ba26e4c2686c70ea2033c066806f00da539cb549236b0bb1b1c3a880cf019a01ac30b86810d8661742a68fe2b0bb01bc8525857a9f6615c3aa585b8d8e1d444d380cf019a5d142c689b90d861a0485858578cee539c4dc55e58ae2269c03485092bc9613e4d3806f00d649bca1e859f309e162c4e4584f8b4e544c4dc584d938261344e4870f309e26a4c2b98598afa233ac2bd84f135261344e4873f111e20cc4d3851300de01a4467851d0432254c09798558912614e2098540b0a3142c4d3584f934e01a428985872bc961364d3851300d21634af2584b8e0614b414983a2a78f19a496c92e4838b046c98581c5278d61261df96332c61292e39d888f10a65bac51b8a4aacbb1c4c38a89849dc33b84783965d21394d5e7ff90809dc34d5c7708f02b08f6054ba1949ab08b43bc947584388464c9ac20c20d232d60f633b8d3e8cfb052487a44f38cfa13cc36556138e12584ca74583b8796405ac1cc74d0db160be4038bb4a9630244a5841258dea1bdc0924f2385323c8a78fc087011a3c7a668c71319a13f9681f8fe4a30b019c26c9184aff71c14296c52d0a5600da7dec6751f795fd607e83e7062d5fbe2ec81c30ba15e8e3b485d529561742accc3cb2bd256643b3578b8e7a223c4338bcd053219223ebc7110cf255ec99e95a7179a22543eb877d01da1b2a99ec71126795ddec0184e925690a060f882c305013a5674a8ee2a3870a348e15771832214b40924937811e0ac449b5485812652128b8c08922e15da61df839ca18742f486195208b7f01a4027978a831b06342df813eaecf14942b444a3894616aa369c6d3150d333e6678ac90aea2af2667c5770b06333abafc52d02713d7e7af8f0eaeaf4c844a345ab8b56166ab9ac08b0576461a7ffd8331ffd5ca61df83eeae2f143437084c101e620b2b7ac28d2de95bee1c091328a8f5544a5945458a8a151c7e356f38dfa1c0431b482d898217ee41684bc851713c4a374251851617ec12856bf894218ba896d12d07b94fd61c48b5a8dcf1b9c9fa56758b6a5fbab08c16d1d3546d61ee91b5235d5796037848d134d08be112822f006d56b6bab81e90ba94abe0e892ae9e230f74406880f0fe62244788556baf462a22aa2cf5b1d923e6aa91c5a92b09542633b94db85c21b6aa5bc26706f93bd60f6976f28ad171607b8ef486cb17141b24cd18e2a1c3c6685119ac664462a55c0ff3085517e38b982ea8af0b1cbfa415183560542790c3bf2c651a7e331869e9e0319c479040298bfe00a23c0cf010f0147be37991ee92db19d44b6531d89964c724d9c7311365507e08097faa8231d8cbb853a58cda5da299dc03b2ebd4b6e3989734a55713a4a2b52578cc65afa5f1c75117c5008e0178022935b1ce44d6521b89065f8a8bdc66524ad448633197669e37021c78d505f879a548a199c33320bd0cc61989120a27f133cb79508581be45ea180c3270601420eb2d97169e034fbcb7d40238036008a62dc70b227d26b638789ac90a3214462d45c38b8656b212ec66b04b91ebe3d78ec68d7b1af413c4eff88f65f8a77cc1c726493bde37d945e9deb3bd477c846308be116c77b4ef59e023bd423484651dfd3bd6841846b1de93c067809084a0db507c83651ef8df21c049d250998ce2142421184bc8d0b0b9434286cc9f8b19dcb054ecf85c2327627886d099370e9c8934c99870a4d8a649c14913e9322e18781e107e10e6e33a839b2a8a4c82640c6a328e5123e247921b09192d3609392f087872d341e18ece949b293496b425584aa096435f4c578e5e57ac19683cb2a1925ae28484bc87870f0c4b5983d19392f3699d873c92df13bc360496b8786167ca1883a70ea232044b58c8b18ae0cb4a84496b878616bc2d5896b12de2f3417e972899172d34b918c80979b47bc1f74ab18e62111495541118bfe04424b6c4232955221e12c953887872d344438c57278a2ac484c8c99078632744b685711916326c89888950efa1b44170896b12de455c0f284ff0eda0fba443c3c3193a426464c8c8b19362ac44b685710e1e1cfc44a877d179a0f0c558896d19163f1484c8c99193a15c464d870f0e7e)))) (q (q (ReplayFast.packedGroup 6 0x1a491b89b50e661cc41ea816313d623c4537899f140e12341d681491f923ae42a281751f9617347ca4163819a01bc0368639019e48dc39881630c0315d42c188d682c71cc4399806b02c623d44ca8a0904e305247ef416380de01a4b998548825705bc008812b13c104c60b7801100de01a409893ef02c62782098c16f002209c4300816f002204c4a9a964913c2160c2a4c06d00de18e433b801103ea430c8a396df130109c60089209026227820b7c01104e2502c0b785490c0304c44f74549819a032c138940b02de447c39483d50e4e00440fa806b026259244c089d50a170eb40a48fcc82df09c4a05854902de142a2a4c389000905be138940b019a185c06786c3281601b40358953266a18040b78fab0c3a3f8a0b7c0cd01960f54034816f0a923bcc7fd8a088c0301bc03580691e0605bc7ed450b819a032c1ea8617019e1b0c0fa88ef11ea232c34083ad210109c630082710022033405e806b00d227ac4788a41119e142c0988317288e3b7a467c06900de001400889eb091a13c424584130bba01b44678275045a0e4c46c813114d12366845900114dd233e170830714d24e6c368450b94821774034806f002227ac24680cd017a01b4285928104e9142e520894d00d201bc00889eb091a122c20981f5041a182442d881326b2142c534461580d601a47a28eaf02d23a72300c06f00d218041388005002207d406680cb2a6a5924a05838f283627bca56898107aa0eb430a89e7263219ac97b89d5041a19f230ac9ef0c2e033c06686c713821b0c8404271800a004438882710c2a246439e8899102604acb2489df119e09a411888d91861233e036806928ce09d446794de91b307d4035806905d23b7c9ac48cf85c21ea230ac1310e221854447873f0b06592230ac27100221fcc46788d92c92277c335861521ae0834b3e94ac919f233c0989648919f1c440fa80110b061cfc098900313b21434ac285d90b3e16b40e888cf13dd2466008806f00d2279c51e86018846122a138c01100de01a413889190c02086424589e69233180400888d913ce52b49d689330a1a50a4a5148d980de01a42454271aaf6223c429806d00d228dc10693f12af622543be87110d9a09c433b96490b06254a467c88d1132430440983e105c24d723d4c7110f5122be3f988830f7f14dc89447a98cf22f323c5c6772d011b1637f86fb00de01b431d454f85c20fee05783018cea0ae2138c06f00d2208cb3b9754826301bc0348162800b0c0446788f1000a0c0413880250032231c09883fb074e3d3c19381392e4623621fdc3fb11ae15d4a82859f114223d42d688d887f7161c93785b30b3e50c447a4131800a0c04463827103ea032c05e806f00d207440f48131016a273c46b4131874e3d3c0ca9450825701bc0349732816b15d49654005860209c446781f5000a1b1203bc2ad062d00160958131024e115c036806b000a15c42c388f111ae1c4c916851d1132204c1fd859f0a9e1eec03b90291f4901de03b878b0f8222bc037806b0f5202d426b81d91f763a5c1ee47bb81c603948dc47a980ee1e2c3c487c1269e0f740d781d88a9f01bc03580691d6e153477343fb8ae248b444c8813111a20ec38988af00da01a42a7855114ae0f741ed81ab01d207643df87bb0f121ea403b88811da22464a2183fb26a9295e457806d00d601a402f83a7036e3a5c1b98ed12052232c2e585c907523fa481580e30996458a002c45700da01ac478800511ae49bc2d9859f11ea50c41d383ad14ad3a5e036806b074e0d6c52bc3731195001603580690e2615d49168fbf1dd6226440980050356038c8ce81d8800b01b4035806923720f7417083a7000927d6937859f00de01aca1e83370b6601bc0368025003204f447a8f711ec2169c471861d10691b1619b8025003204f47bc430184e2233c0fa806f00d601a40128019060204f40b98f570b9e172c2c386c512ea281c09787619e923dc42a68f768d8b01ac0348019004a04f40b985870ec21b140978f788d8b01a40358019004a04f47ab81d100da1b123b0c06b00d20064012813d1eea05cc2c3857108ae01bc38a90bd111e22343f9883b2db6256c28e81490aa23eec75b8f4909ae4c4a362c95112b60dcc85f83a725910c064fa830100d601a4762827100da418477686c50ec20dcc52b47618d8a0c04034806b20c23bb44fa8ec504e21d849f38a578b0e15c4b2e85ad0e7e27cc44689890a3a05249c846c5860201a403590611dda27d40128019280604e4762857127d201b4c0d870b03ea0334065928d1d2e22841ea95e314ae18743628ef0a51b01b403583a706e628c41d690a3131128c61d38a3121470c9cb9150618602167ca82827093eb0c04a0190f1068e233c012801902721c2c06680cb14521d3c864866706a9273e2c397b124dd0c0606580bd03d21c2c3a790c90cce0c02138c8cf04e2273a4f2c35b266d273e4e4801100d601a401280192c9204e4762858f040e2762138c8cf2a6a07d4b2481d10022160c4e78981217a09c444c94ad10261c2cab28c3126b249244f349cf80da01ac1b9961f074e0044037806d07ba203c44892590e7e1c444f049c980d601a47ab964884e31c5439f888f0fe601b4034831b067609c48dc48cfa802233a4e0c06f00da19dc340867b13c254fc4f249b98bba10bc30189bb1e6d) (q (ReplayFast.packedGroup 6 0xec78788a31e25000e09580470ae207d4388873f1132204c44788330bca003400180410d8a04ac2b8801100be002428e8540801b04ac09885e50c3a161c023857103ea1c4439f888d1076004403c878522ce21143aa91cd001a22d4124851d218616942a847558256011c2b881f50e221cfc44c88130d8b0b1c15e83da8bcb15140028011019a02f4037806b004a389c7a588a303323e847c5803f0112473415e82c31f623ebc92480768253011c09585710e221cfc44b87b3002201bc035817702f600f409488cf1f2d04a6023812b0ae21c4439f88970f6605dc0bd803d002201ac45d85cf2c123f72023c1f5025604c400280cf0d8a1d544788047025a04a409789750702267c418871f117a0044037806d00d601a402f8587140e14740a488431f4e3e3c75884310b9e3ea4073931f0bca0c7cb464843800a04ac06781310d8a1d544788047025e25d41c0899f0b0e281c0a4851d03ea04b409488310e3e15c4008806f00d622c47cb8843119f173c2e58fd72f6e3f62458c0050256033c09886c50eaa23c4023812f12ea0e044cf8245029207d40968129106222f4008806b00be10c43b887872832479c7cd85cf1fb920c645e806f00da01ac034805f02e205940ea81d31d763ac412282470b0e594c50347558262163409546c58b1a2942023c131025616343628131025600140348025003223c42c38a070eaa05ac0a4899f0702011a3aac1310a1204c409586c50b0e281c28e871d03a215c43aa8831107645242a84755826204ac2c38a070a3a15c4037806930a91b16098812b0ae201bc03485870b1a23c4503851d0d8a173c3aa899f029205dc3d8883330a91d5609586c50b960014098858d0a8a009400c8381027a28a40c495672d66522a362c131025616342c38a0711e2001401280190d8a267c1c0813d1eb51b1603587548a8b04c40958587026204ac2a2858d1249151645f8913019e247406580bd03d2001403590bf111a1b149df85450702240c3aac1491f351b1648988bf217e223c419812b0a3a04c42b8806f00d2169e2a08549882614242444545917e07d40e981d50a3a1c74458800500de01b4035806900be04b409493bf02e205941c08ebb1d62240c219843103e6091c8b2424d841a08d4ad388de82df12ac2cb413182621c2c924812b000a004406789e102620e3c4f5857103ea0e044c090bd111a430444a877d0e16279ca2989ef02de45b43a786772d625a04618416f800a0e3c2c74131819e0014008812b02620e4c035858f0e6a27642d493ae826352b4b248011004a0064a0d8981027a04bc8b98149266a2752067c00500de01b409886390cee033ca9a941b0e4a0e3c31d94ad0dfe00444c081f52c9205bc4f7890f2df227620b7c31b0e360eb4a9088a5114e429c3f98801235a0d82067c06d00de04c409581f5019a032c0358163019e16344788a0714c225f42f98a6f24b2267c1ea850a819f04ac2c68131000a05bc320806d00de18e476d80cf019a290436293e3262a1cac1c997db0d8105be0b78163026204ac2b8858d140e1b14492880d0bfe093400281f500da01a40128019004e0e4c09e95f3074e0f741ed81d105c2293cb76424d8a3a23c441e962f133e1c840a485510b3e4b44514416f82c601b403781311db604ac2b8806910a620cc2c688f1140e1474284848908264d042a0820d024e04bc1a7897482c7161c0954131826204ac2b8801100de01b431c867702c64fbc0b785a728aa167c3c1858713dd05be036806f0c7219dc5049147074e57cc7fd416380da01bc2b8801103ea05bc395863b0bb64f940b189df0b0e27da0b7c06d00de18e433b80cf019a48dc3998731130a430c50441638ae2058c036806f0c7219dc0b78587140505be3a0888f112a214c3be824c82c700442a489d513de169c2d99454826304ac2b8801100de01b4034922d112a1df431c8677026215244f793ef0e56279c9f2863b13be176c36682e1211904c6036806f025604c49f7872b27ca18ec2ed8163200205ba126c06f00d2180ca1686ca82df0e9c2b881f5245a2264409806d00d25ae40028739072607d41168a59147a589c4a1416380da01bc39593ef0c7219dc002857103ea48b444a877d0e7201a4af9839302c623bc36682e905c2283c46241638ae248b4446883b0e261da42cf85ad0a3a15440a48988826301b403786390cee04ac2b881f5245a2234860871302620e9caf986c502c6430c3aa859f13124b444814163800a1ce41c98a31125104c6036806f0c7219dc095857103ea48b444c8813111a20ec3fe888f10661c4c39c861700220334065806b00d2451c47a813107aa268c0a491271d720d747e386ed0aa2135ca3083da826323d4036806f0c72150c2b88005019e033403483810e6625e491b982b025e122428e9852825704c40b7801100de01b40358069025618e433b816312fa1cac9f2863b287a1514467848d2c92279c4ea94df13be15f438996eb1fbe40ec7848bcd0292039412648cf8a8a01bc035806d025605bc09881630e5618eca1e897d27ca18e433b801100d213c446788d913aa28044fb848b0d96104cb6548d980de01a438988d92c9223a446f95c70915236627895d6919f004428489e68a8b04ac0b7813102c6502c034806f00225ccc4f5416380da01bc31c801103ea033c06680cb00d6) (ReplayFast.packedGroup 6 0x18544658601118e0c6c9df913c8c2b249400183850b4e240c489980511f909360d8800306060064013824c8b4f000c1c585a71e9d17960d88003062229a45208a6f231a29422d3c025003204e22bec3f32d6d15262be8c928a8b000c035806902e60fa475344b3848209da191c70f2d35093612093f925e906c60d88509049a0c8a1bfc59f29c50ce6333936886470c8c0d8800306fe59341c289510e2a0ce4446883b281e231c00187150ae2161c4ad851d029223f4afb855086ff0dfc001964d070a009400c813d0006240c4c4843583ca4fda1bfc1b1064601b4034940f0ae246aa19cc06f00d256e439f432386720c8c5204339836201bc03494b8864706c4126800300de01b403480250032009c2ff848904ea5cfc09e892503ca293a126c00300da01a41c582788263587c09841b1aa6a06c40fac00300220e141c596491302255cc0289d513b2081ca5141b1800645fca51417d8b3e55e20b1c8f111de23d4a8788e2828b01bc035943a8263000c036806b06fe3bdc62d412b828e06ec9b5412982d605946f140cf828e3f040d78176808f000c0358069004a00640678f77008e3bb2067c4d70251032e001837f27bd02d60a4831b2b69011e0f28138801b00444ea806f00d601a40128019027a52b44e48173025e172c3b040059e8a584430a4003800a04ac2b880cf0262011c39c800311c61c4439f888f111a214c43390c1016a235c065851d001a0e4c463832d200223d40a288830672058c46f962925c623a20b1c06f00d215243034145800600344638047025615c406788e30e221cfc44787f30dd6178c2ee833b11d2237c066c20d28cd003606581270019032e00180b511ae011c0958571019e238c388873f111e20cc098806f00d214742d340bd8cf25a0205ac16302610036067800311c6011c193824d069d000e2a281310256001406680cb0006161c00681d102ca05ac76e80b513e602f41c083272e4606241ea81a10b5a1d3c259859a817b009400c813d27ed02d60028003029202f406781310256161c2a28571001a059428e80470362223c419854108260e0405a89890a1250a48828028817b011c28e812b0ae2033c09885870362223c4198003001a05942a0841302d601bc0348025003204f47528ea90b92122205ac381132219c486b400d800602f40a28149008e1c4c002812b0ae2033c0fa81310b0e06c444c8813112e1ecc4478833111a0034008851d016a059c097817d086a1b140f994570f960c8c037806b00d2220c30c861b0bc91b1606781310256161c0fa8571008e4b240d845e58fca21720bec1f5025615c402380cf0262161c0d8889910260f740fa8011025615c4023800d019e04c42c381b1111a223c41988970f66226440980bd0006052405a812f074e257c00280470e720e4c8048544816b1c4c05a817c817b04ac2b880cf008e07d409885870362223c3f98545017a256c097833d1e2227cc18c83a72e4502d605a851d058e07cc2a0824907c2010427ed1670f0a5b9a21ac9fd07024faa0d8c73f245a1c444fe40bd801a000c023812b0ae200140fa838113ca261203bc4cb08690036001812b00de01b400685cf0b923b640b58feb03623fba006c003001a05ac76c400d8256000c0068545000a00440368025017a06c427e816700ee3fb47a988a32c1e3f9a03bc06d0b9640e47b2819b00ee3caa27ec06d00d23b042e58ed6836304ac001800d0262161c02380cf0ae200440dc854d13fa1c4439f888f106604a4093812f12b6471410682352b4e27da094c5a3108e460c92084350a3e150205ec06f00da01a48198ed31fd6059c7b1819b1e5201de01d81b0801b01bc0368069001a01dc26584cd1da640d40b585cb1fd501de037806d00d23b54819816b09ae3fb42e59038801b01bc03685cf0b9200340b58feb09ae3fba006c06f00da01a476b84d71da5000e036806b1f56011c09880cf025615c4001800d0b0e27f491687130a3a223441d943509ae1542006c003001a01dc06781f5008e04c409585710022161c4fe922d0e26223441d943528c246e204cc22d238901de0fa80470262033c0958571002207540e987990b0e0b1c15e89fd0ef648b2006c003008e04c4067812b0ae201bc03580691d7601dc2c389fd245a1c4c28e8899111a1ed441d81790aa2049c26b800c80ef011c09880cf025615c40bd87b51132161c91689fc801b01ac0348de500de3aec0018545002207d406680bd03a207540e9800f1f660af47598eb5249201dc0d2400380d601a475f812b026207d409481d303aa074400280470ae21c4439f88950efa223c429806f00d600940b88003013200fc020800d1e96228c7d0400d8b0e15c4035861b086600343038fa3126a08c44fb4099825604c42c380470ae2004403580790f0e1e3c3e2882f013213f426b84332d2228244f985ad1fc113f6002806f00d6009400c8f4b114604f47d0833726990266098812b0b0e011c2b881f50e221cfc44a877d002201bc0358509001a3f5c267968109f9003630e84d708665a04b488a0913e6280c289946e800704ac00280470ae207d4388873f1132204c39c801100d6000c00680990bca3c640439005239a0b1c1ed45e580d63e8a04cc0050022003403c87870f2607d4035802511463c3c134808701323d1c17191cc801b00140358025007e))) (q (ReplayFast.packedGroup 6 0x21744638003168624443838b7b0a3a19b486495af165a2e042ee920f16fa0a2c5ab48d983ae01b442e8b7e918f1c8c995485d8e461c1c46c885d0ae2447a42ed3ed260a00a2036c1d710ba2df428685ad0ba24eecaaa806c90bb075c46388f10fde000c47a924910ba1bdc37886f302225b74ae89271202e495c06b8399222523d600185ad254e170c96748f18432075a463cb7f03ae231c6a6428b8b5a55520ebc1d719fe0a2c5b488e98e0e235a0ebc8e9170a23a4145870711e243245be8b2d168616b40eb82e9293655541d3922716ad23c6b55828a8ec3000c39185b30b121d82477c5f92a8123a6145870711ae2362471c5ad2ef523663838d4d0b5a5be4bbd85c32192266c469c70306a917f67cc83768517234c5b4828b24c60f3c1e683a70b66234c5c39555000624442fe8b5691a7000c145965b0b66498caaa83a7079a0f3c4ee8cfd1aaa32dc2fec5c10bae0744a68428b91a617f45bd88d90a3a2df45c38b8516d22e0c2d687130aea177caaa873b16ae225444c94430efa204c5a19565165a4d6485c81d10515237e9d68b4291b3199c3a786f516fa16b496a45fd8006234c46b86f70de207fcb6e96210b82163c00185fc91af43248ec811091a72dfc6a688cf8b5a170c95381892df25deca4387650e06432c16c8354919755fc65a48c78b5a231c2c795848c7f43bc31f48c780064dc42d685250e5a4e0c96748c589e242e245fc36b2e8522f600180af149e50a48cc9175034522ee13e82e1084d21163978844916b000c395981328fd22c63ff912690bb143433680af1bb60c1ca69935b2335211e18183fa908b000c1e08c988f330e2c181822d0f31210e04b96cc906319d405782b690231df4bc786cc8fcb000c93891cf2a311ed6337936c8197000c331869d0db2032c92997f10cb2492c37c90168f334e5413d90f307e11dee33b916c8ec35e8c8b647558bba456a362c00325d2064496a84a10cc60e64748865d248e144430ac0a10981180614695c930051796b6b8c108b4f1c0c6084545a3a612ce0798316876f0edc1cc92e8876f199c25098010cba17cc917424da5aa1bfc1264383824e4712191c8772d01093625098010732166a11cc235238907d6877951083af2d0c10b8b7e8363000c8fe4173800616b49b897a3027d058e2a696e2828b1ab4b6c413f8b5a1d9202fc23900bd04c600189868253000c11397130bf25fea067d35910225a02065c6632de101beb0d86f10df6165ca4e874e80db163c396813f25164eba035c6ad277101a62d685d480bf000ca4492d1051214b2013c1ad179a5d5416584cf01d60eda012c1bd032a07a200cc19b02750046072915e801b000c09a904a800b443c0ae400380060014006838d003243c2006c003000a0e0c0028003072200140018969002200142c6800c8033000c0028391004a006400293612d690096002858d004d00660128018804f00144b48002804b00142c68026803308340018005004a006402f801111a601a48be9403074e04e49f0938913de278497d973b13ce46344ef406980060794487405f8022150c006c00d11a5011e2f194cc804f4374002c06f00d2011c00285712e65001602f800300320094013813d07164b5c002405f80da00640018025004e04f41c5962b00060014065805f004e40843a784b522ae167c33383a7019e539c035820d0bca0c8c52588a1148d033e00c8003004a009c09e838b008e00140d8831125ae142419c941122ad01b600181e5000901ae00c8003004a009c09e838b1351017e0658423008d009e013805f01960014a3181a4804f000c0d883e91e9e032c0238423000606c41f4830300da01a400c80270965017e0d88003060601b40348019004e1c2c384824100be0fa413b405f80321c2c0d880030606009c384824100da01a402f83e304ed017e0d880030606032c00281a509621c24385841300da01ac034953900be033c098812911e2231446f95db118d04c67068e3906b65f0a067c0190e1606c40018303004e1c2412083d700da01a40a240cb808e000c00281b107ae01bc0368069004a0064065838b07d20f8c1c28269027a122424584f10ae2069406784b9095a1d3c02f813106b6051671b8deb1c7e00fc0eb4131800606c406583e907c60064012838b027a011c034806f091200140d284ad09721d3c02f83d71c7238648058dee80bf01bc036806b00d2017c7148e211c16389c6f28e25011a1344071803d02e206b48b582c71c45032e0358fc300d23bbc065800302d6001496b81b100060f9c7fe40cf8362000c18882e1133e51944ce40cb808e000c06781b106220b84037806911e223bc06587150912122c27885710da24ce439d40cb91e2232c065961f205e058a067c019008e06c4001830300da01a4013827723960902023d649000a54d40fa800303ca01ac03480250032500c7628127027a15c42c781310a8600449f48981217a223c44b89d910661ecc2d480cf008d001645f824d004a00640028003071604e40358069069a05cca0185cb0289001649280052c9206c400188c7049a4efc2d389f507d2328a002c1b1000600640128137049a01ac03493bf0b4e05cc2a283e90009169e2c394a2849b185403685a700d2093413b41638c02000c036806b2a720e9c0d8831100de49640b14615924a169c00183852cba) (q (ReplayFast.packedGroup 6 0xee41f64eb187964022757c3a720111ade35c86b701ad3a760eb8488940b02045024e9787720e14a6741298e5e0f2c0948c56993b0cc48df49db84b259924c1c50d07f6376ca14805d2e3d22861c58f4f064e43dc113823314621c2c35889b50be6330a358c9cf2a5110d638789eb22fe4b5c2b882e1074e1cec45088950b3e1df464e9156873709f484b437f8a4e27020bec39b086a276c01186b11d2e0dfc4c180290ae205f274bcbff2bce31a21bfc6b113b60e6c21a837f13072d0caf38b2c86ff260c250977b06fe17924c1cc612bce2fda358c06d1d2e223c429843500460c9c19c86b1130635a2358c33913b60e6c21a86b1004535460f395f89a032234860888f10ce549cb4e88e48d631ac4661c32721ee0e2c11990ff1e9e2da608a81388d6300a45b48ade82fb0794387817d0bb20e9c27891a905c25d521cdccc3170a330c03689db1d2e225421a8023073619d47528b82873722543be8669073634043a7439b851a4c4433496d91fe619dc35786b1248a1b343b6849f05c20e741cd83a09a030a3437b86f3073a5ddc95a83bb0d85330e4ed84350e1e008c6808cbf198635a42ef920b0a6a14e433a9369288631a2680c9db004607948e48cc31aa206249424cc3a03619a4146874f081e1bdc379839d2eee1db265dd7d90d9528c6193838b123d10d665c89db0e1e008c5188c63063644ec0938b7f086a3532518c02316fe35340f28e9d040e4fdc2c7974914612e061d390a296d307948e449db804601b46b08cc30e2a276c636831b275a300ca12913b041a0c0c77d8d6d0a7e482a4edc06d064e1c2c6b080231d2e223c429874f0cce35b44c1d70b26e5008e0118b691306008c4ed8b85235e226440983ad218a19dc340867b06ae0ba45968b812db22e0a5fcd6d905d22fe24edceb1004732ec76c8eaf130601b44ed81890e2a46bc44788670046341462695e717ca34041d385e50742124413e828d254a340a680d1af111a430486294b311ca19dc68096d91a05008e44690c1111e219c3f981890046523c2cf92d12912522c381827d09225c8c4a392a50382231ca178127000644a41e149db99fa46bc44687fd21821c541d69521291e136c6a98c6113b6514c8ca94dd2322593c8da82ed0356509a65dced900da008c1938cbb1d5e260c67e91af1aa6223486095210cee0eb444c88130e2a514c4728d4f1aa25b647488bf69dbf08b41fd4ed99d5e260c76c8cfe9dbb19dc1068d3e9db30eb46ae8d4d040e35042ba90c3114219ec2cf977b1ab53abe4c1806d1ac23a5c44787f31d5e31b49d691291806049c9788d569d5f008c1938d5719770624851805f2106251c42881cf2ef600a24c1cb57197232fc0368cc3196e260c5ea8cbb2bce30ea65dc3272146420c1d388511d5d260e661870f130632ec02f8c3b284a2f34106854e80bf062419390a300be3b5e0e78946997719dc340867b19765b6465e4ed586223b4e33691de9da316a4bb34ecf8b3e3af4a994ec18b3e561275ec1d12b153aee2cf958a9d730c0c8d44ca3841a328a75bc9e307853abea61950f228e19dc7574eb58cf60c52759c5f330013ac60368b889d5f32f4b5f8cba9d4b19ec4084e9d8ae255e42d4885093d7079480d89eb2af105f60be94309d2f1cf48d7871519853a4617483569c731abc35880d69c5300fc747463f8c7e4a6a713c32d03920e7a712c69d0db13886bae87669bd71cac5034ca388264cc264cc5c30b5a56b2501ca030ec904a609495cc99270bdc18280d698b706fc0b04c318186034c0f44c2983020c22537c72f2b3129a6767942894c355c4894820d024e137252ccedf1fe1295e1e895ce816b1c8405a44dd949e13741fd4a518c6209d207cc0f901052936169983e9497569c6324a47a1c201340d249f58b8222e225cc0c501a2034c0e381c1117212e40d048c7838e58da036c06d077e58cc463839113e92906b19897d861e25f2463c06d118e01bc5be4a3da222064c19a961c918f49741df963303ca5ca417e858f2af217642dc88c680df16b40374a319a8232e4571814907163efa001c003309528a60019484941f000ca584a0980065fea296c0030a59281e00198489407000cbd14a0180063f924fec0032c2508be001822e93ef000cbab49f5800652924f9c003295527be0018ef893d7000c52649e780064d8a4f2c0032c612786001919e8737000c1cd49df800647a24eec0031d212766001980c89cf000c27349d5800657624e7c003285522e600188b89393000c83249c180065c9a4dac0032b611a9600186a49353000c8bb49a3800649da4cfc0032e0d26760018f04932b000c98d499180065f4217cc00305f1262600196e8930f000cbe7498580065f324c0c00329d125f600191ea92f3000ca3f497580065d824afc0032ec9256e001963a8613000c184495780064b324a9c003292525460019040929b000c82a494380063af23b6c0030ed924d600192ce9267000c81645c18006170224bc003092d24a60019712924b000c990491d800658d248cc0032581107e001841e9227000c9d5481b8006206a3aec0030eb924460019324921f000c9a1490380064d1a17dc00305f523f600192a291eb000c96348f1800630a246cc003248d231e00191ec90bb000c87440d78006035a0ebc003218d00de001803680db23c446c81d700da) (ReplayFast.packedGroup 6 0x47120b9c173042224ac1928733070209641ba837903960572495c3250e660e0412c837506f25c440ab86e3280e0324098421182e60c94399838104b20f2c1ba417382e608444ff9246842324ac0b98739147a33445018ccf0052339c6558bdb04223382501ca030b7600a46128c21248a2faa501ca03187e00a439d8dc71a4e22641748c669407280c014873b1132204c5c08cbba98649141d38fec970334b41748b811b4928f619389ff088a431c11990ff20420614100897494071ce40fe96e51e8924ae0b985038e561c2c4ff83272dba604c281962106aa23d42e080d70102444c0528185034a26d4382852f0812100c2444173998605ca33fc7150e7622543be888f10ce5bac2ef867b1082105e65d909682e7115c30b8739064e05cc8418cd10e7a19fc20b8ccf16520ba45b3884116c119fe5b78b731a022de220bc73d1132204c8d2841715160d5c92282e91535105e39e889910264694446883b112a1df4884841706ae49141748b36882f46945d68bbb167a24ac5cb95c526b25a040a4841703a619fc8c294348ebb0d5c36490c282e71ce48dc9277074e05cc6678b550e82226459488132c4d05ce93b83a7302627fc193926f0e56588406b80810b821ce438a873d111e223442987fd107605cc0fe875d16de365c244842d16d629e40a49759224d1d7650185d921521d74a0890530d9242c20b9c7150e7a2264409888d1076223c4299277074e604c4ff832724de1cacb1080d7010217040b983db07ba15c451e82e903a2365c2eb84890b3e10b4b4b8b2ea4ef1cac38592dd28a2525cbc987669b2f0c9c4ff870b0826101421284750c06182cb3785db041a00dc6cb91c4947b15c4446883b0e2a0c9c4ff870b150228f4244842d171a0524a044a3d880a109423a966f2b9600dc0c88b9882e727fc3858173140617640e894d1074e28f4a28490f879e0f3448750838b0e420a937c3cf23e2525a8d2cf451d2216ea79fc5090e563cfc83586030bb6497279fc50908ae185c2448bb5097e49bc83890771e7e132c8d280e121b149be04a848900fe604c395925d04da1bfc380951d13920d3c08a974ca4bb51a424445b58b0e55e488e85b50b6214540eb876d05fa46a208bc18927ee5a9c01881172b954966b84839ca18f161c22287312cde431a2dfc587088a1cc42df519f84a6467a92bcd9b11c9492e12b93c912de57523adcb0b15a65a1458845bfb0461bfc29389cf0b7e1d6a8cec5872339491e1c581e512664b5c8bf85090bae10fc20e94112ae9491633d90c297032e041ed5241863e4f72907c189128d48166e18dbd1b9647f634590c293d70e2c4f551f98b5a47b6c0993b90d7222e28f5ca5d255a28fa281c50324f9107e38083290656107cb4c51e98b0e3c128e7c587239d477e11a9196a39f16cc8bb85031fc146e63958587088a33dc84151ab829250d23adc05b0eb5467e144820aa33b14942d49580a2fb15d42c18af6a2eb1cac0b945038a0645d48bbd263257e45b28bac515088a498c2d9916d0b0e48142b351738e261c54666516b8cf637028afcb1115820eb4569514989c61b0288ac44512e94446bbc90b70565443e0c7891d0b361c0c8f8491d831e16720c5c033003a256c48e82850316035a87bc30d0b3541563889054a1d3160c58c50d7866a5dc2846c32725c524ce4998233044e4232055c0ab2981431e67b834f026a273cc114cf78e060cac67b493386960d4409a8932a11b0034499834ca1071cc4222966f2b964a2cc1891110acd420619390f12102605c87f5081864e43c4958839ca0cb034414a83bd25b92946528848897a72f4c10b8caa88535db4214894ca0c319bc7c9822d060e42dc820d0410571415638987151991412e2d683970ed128f63b381c9147941060268274a0730e4c026827aa06b1c3c3ab5033875a2392817c13b1e1d40b610694b4a057556ca5a50298fe21ff48805021a5ba43fc0e39708a02f1cac39c8da10b1e05ca805c3cf0b8140161c589eb1985400e1d694bca0031474c034ffb8cee3d5a7f9c0ff141d3fc685e88991026430c26d953306ae06bcc054fef8e2a0c6c9bf4fed96de428c68c4feb82222cb27f4cb5d0bdf081c66944218bde10827f3c081091d3f967cc937a9fc330c42e94fd981860c5a210c421264d3f5e6cb813886130c240f383ee8d5717ac9f183ff2bfd07360e6837c86d309ec1b4827487a30f4435581529f9716cc2eb4fc7846a5c027e0c30322fd3efe8cb8ae886df08dc114803682ab108c284909922f643e4242400586de05540024fb3801a5bea7d8d5f517e627cc8fc4faf8a22140406b4faba22a365a7d4c72f07a616e43b44fa39eae19b47d197169f4f15d4bcc495392a617427d2c5830aea2bca7d1c67727853e8633b81529f3744547c64f97860e3bea789cf1320113e561dc959c830714940c14a19865a0ee4aa18a532a16286228bc5050a2e035a7c7c3d101ad3e2e14482b29eeb0f1c1e480d69ecb3e64a28415d864a0dac0ae811306993d8e33697169ec319b4286983727493d6e2c1857f154d3d5e33695828ac31bfc2b092589ea70174b2f4f478aea160c5544f458aea60a2795c4df2e6d3ca63f582f09e330744aa88756830f061cb534f13a56e4fda788c32d07725434aa14f058b66280a77cc2071b393bde19683cb1ddb0df47cc93da9db3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3eb8ab9194e14745aa81f702e630e409794eb0a820834209966b0a1250a45e941f78fae329c28e84572c5a1cec44a877d10c632b42f1843308e22534658933d0cf21ea4c0782bb03ee188c076824909ea1f4a4a6c21916e108fe11f894c96e31f5cb168739072639bc9c392468faf1f5c0b992770fae05cc9d387e9154a400456947e98e720e4c0a4811d1f851f5e22b962d0e7622543be8863111e219c92c87d71a1e344c2f1867927421ea4c07862109924a7407690d88faf1fa492c962d23be1f5c69295c516e2104c284942902211f5e39d888d10764a040a4928d267a09f43eb851d0aa22dbc2cf94891a314a3669495c516ea104c284942900511fa639c8393023a3f0c3f49277959e3fbc62747e9829249da08ec15f26165d0c08e839e83df178c347933d0cf21ea4c0781ef2f1603b417787e9043d4a0656c87d715a549f61c99078a4ef2a9428e831b28822b52933d68920f14966bdf82190e720e4c73793870e720e4c933925917ce34349d68c4ea4cf2a9456993ad152149660a496d31f85365e6cb873aa3f3177c8fc52478e76223c4298cab26e632b461c8bd30fae4fb46584383ac960e0a346c1490a9205e40e981d5239910ce2f1868d08661882347c5e30d1e5aea1c1c3831509490639d88970f66223441d81490a92154c0bc81d507e6412a8fcccf7276547a62098c2ca3af5a0434091b9933233ca8d9c3ad224d46ae3be8863234a011c2179205161a0c9c0a48fdb2dba05828d2cc07017a361245dd33d11761ea28c2ca61078545ce27892c4a18f338c66f8ce1008e331a1c1c3830a91430e9b891f883171cb48f4402b8056062a713c3c91c4d05f639c817c9e0b1cb47824937812624da4eac02d13a9420e22b97bc9233108448c45bf8dfa16fa78fc2d12fe90d9639683649ac301b46b0408981123c7a004c0670011417e087974e8eeb01943ba504b80c24c7a7fcc3251ff126460478990907f1c8441f501781a2417a199c02d0665276604989d8a00b0b84bce49d5803e27527f4c2bd2fed3d060d79266930b5f744c24d8f9f4a363a79fc0ff2df9256eb1997048e3b58cc4ad40478e3a011a76bd74115ad1b7e183866f26e657ec106867704f6120c36f4e918e82365e447886710a6177c9d98d01a6e633de209820d185932ee67093ad17b9291e1068a471976549413d4c2d906230b48cc4cbb83a206940cf804d25163bbc7148fc298f305cc39c8393027631e47bc91b3274e1ce41c9813b1ef24f043a0888f10a64ecc39c8393027614fc7bc4c7982e62e0639c8a3d872615e24f2cb41169e49145a949e199223104646924518a526beba4959b02bd261ebf49258914319d4053949882e755940b9479585c226ba349c13900660454bb58ed7130d104620886fb0c75082e129820a8d235fa4a6b409f852e02bc7a080450f2a027a2dfc70320965d320b9d38102e515e62c790788a072784ac24173843215e40b986170e72140c45085bf13fe330c4f592470b1d16fe63c917d0e76223c43391eb1132204c44687fd0b7e00a46e58dc319c634a45868d85218654cc1d6835702921a44c1681d5224e49041ae45bf98f245f439d888d10761ff45d48b7517262a1c5db8b63177e16fc0a490c32a660eb4a1a835d0d221a4cc1681d5001d24ae2ef920b0a6a1dca450c92b13fe2282495c50302e61ce4193892b147a081c0be857f00523682495cc790e722ea4841817d0b7f5dcc5db45038e5627940b985bf22fa140c0b985bf13fe604c193872b2c4249bc06b850f22fa45cc39d889910261ce493b83a717522dd41ee892b03a2163c2ec492ba4ee0e9c4ff9813064e1cacb10926f01ae143c8be91730e762264409888d1076223c42983dd03a21764a378d9716b63cfc2168b9323562a1a281c0290a06405a2dfc5bf12560c9c11985bf0e561c2c5c0492b864e1cac385834f2a5e24aa5c0d23b125516fe67b8b81088a1cacb3785bf06992e065c084450e5659bc12f8cbb19ef1114395858719ed32ee1a785bf8e1627fc2df4c258bea55025c0c4450e5618ec5c08edb0dfe11141a6858730452e06222872b0c7618e432a86ff1db659bc96e91d70ade4144ae541738af205ca4e0d31713fe04c22e2d1f50a4a27022bcc3250e660e0412c837506f2072c4ff90f102ba10d61928733070209641bc870b02ae4c5c4944173997605cc39c817d0b8a15e45c08c25071610d46614c2599a21cec6128d0119c200a45b04d01912a1df433d8d0119565a045ed475d8eba42e459b4b818e7205f42bc858f200a2e02013c02707b5210e85c82e909e20f6c1d392dd04fa4a9442182a48af333442bc858515f62bc457a8d01235d32ee0b9873902fa17144ff88a10afe2e04898888f10a630947f48029276a2d82612d1311132204c3878c250052340459b8e9116e530968988899102632ec6108e911a4d2e065c08ce700522d9a5c0c7150e76223c4298a0300524ed45dd4a038e2a1cec44c8813184a2e045d645c582e6280cc0983270e5658844ff926f01ae1c2cb9b806d0e7217042c782110b8a17627f6c58f22e9319e44c8813112a1df4174938f2d0127961c589ff13c9280e3958173042224aec09832724de27fc395962101ae498c2d9916d0e1617042eb88fd120603dc25f950327aa149483981910c5224a413a4211864e1c2c91d952f0466) (ReplayFast.packedGroup 6 0x2e9c5d78921166e0e0c5db910903a61a1441490b8883f415428e873b111a20ec0a485510b3e226440988950efa00a46e18c2126b245cc85c441b8432011a1accd2700522dca18fcae716262c2c20c8822847f5594023c00f078608fc023831f158a332c09787130a3a2d8466b913d0efe19c418c84130312590cae5431f8e720e4c2bc800f07861c5439d888f0fe655c41069197047f003c1e1804719760f0c38a831b0e76223c3f9833d236200a411dd6db1615011e5c0800f0e82223c41983c3008e2b14665812f0a3a2d842a085092a35011e00787411132204c44787f307860c6c76b95072252083409384dd2361009e20c8540801f3c74013817320aa1cec446883b112a218c4478853008e1ce4007858f0476418411f93b5198e337c28e8ec1226908fe0fb8b56847741540be9773218d07de0148cb8808f3c7402341ef8fa6154a0eac23b0ce610a204fc23b0ce608d42144047804e05cc0fb81ef217a22543be88630e2a1ce4007858f02fa5dcc04f823f234a07540238ba8847f2c243eb8d8083ab05f485e88950efa218c8d291ab008e114c22884092f96368204fd079066e42f444a822d013e07543eb841a813f40941fd809f04c607b481d422b92ca2d0a0fbc219004d04aeacf88fc804f1ce451e800f83de003c013817320aa1cec44a877d03ee04ac115823996be2ca405e8b62845704ac0fb802702e6415439d8895001e19d48ef8b5f16c60c7c5ae412b83ee07bc0138173001e04ac8ef90550e7622543be802919c62f6c05e8cde8257009c0fb817320aa1cec4478867001e08b40958831045609f4671963f19bd07de10c8027801e07bc3a0888f1066219c2198027157a30f4666812f16b21b9c89e94eb198a1bac3768319041a1504b918413074e30b45eb94dc804f10cc39c8393001e07bc013813b18f229dc3a088950efa2d8c5af8b3f017a04bc5948e172191009e389843303de1d0444a877d0e720e4c007802715462b1c11c8ac103ee4e9c54780bd158508e63a0888f10ce08ac9d68a8e804f3c7428e8713086607bc3a088991026003c11c811119c6264c4c7802717b508e63a0888f10ce20cc057822b188204bcc298fbc84575bac2ef8cf72b89009e9ac82e91082009a0fbd7ff04624494339822b24ce4444096c2cf04b5003e0f790bd112a1df4007812d047205cc5798a7d04322bdc0fb80bd02562a5211cc00f025a07bc85e888f0fe61ce41c98aa9225229f41ac8af7248a2bec29b8aef1356207a096c00f03de04b411c823f23be05cc85e88950efa106c5c78b93017a2cba20dc67517262e3c5c6831f8cf2204211fc1ef001e04b40b9823923be07da095c235047619cc09541f7a17a22543be81f71b0a360445d91a483ef42f444788670e2a07da11cc219025b003c85e888f0fe61c54b6d8b45025a3c74638412d90ce07da007c1ef0eb605cc0078219025a477c0ead0bd112a1df438a8a8715062a0405e933d0f525bac539827d05c208343a2412d8a3a477c85e888f10ce1c5409681f7161104b685e88950efa11c418c812d161a02f499e87a9153209f4170822d272e5a4c1d1412d8bc642f444788670e2a0754b75412b883e08fa04cc5170dc1003e3ad817303de42f4446883b08ae052428e94350fd2026409685951762003c190831f083604ac5d28127047102663f4875b08ae04b48ef81ef02e6165420d90bd111a20ec0a494350a3a223c38a8431248a003c1938dc106420c7cb6e812b02c2049c7e191c5013209a460f82e91f6904b63f4875b08ae477c096412b8a3a052485e88970f66223c41987150a8205e40209240801f1c540a490bd111a20ec2a884d70ffa22543be888f224e220c1b1812b0752179c2f48439001e0bb4366441b8a3a42f444787150bbe571420d88830a7e0c8418f92408863219c6de81f7add6177c0ead5c519ee00a2096c715029207bc85e888d107614742a8943509ae019c0b9889510c6223c433868f03ee11c421891eb06420c7c34692050ea204b40e981d50f4605ee42685a4825b052485e88970f661c542a4817b025a1eea346c715029242f4446883b0a3a1544a1a84d7112e1eccae2841b0a7e1a323ddc7bb20951fa610c875b83de115c39c83930a3a10cc3f4881f18f239bc4a693a70eb62ab486481108eb742f444690c12886177c3ad8afd13571424861494da17a223c3f98ab32ae2510c10685df1f7e2c3240fcf1d103e42f444a877d1356603c278894c93572abcc038b08929b42f444a877d111e219c2f180bd2742510c2488a8d1bb629d240fcb1515660c6c23844338e720e4c1acce6f249106fe0b0930b2e9206fc0cf41f7829242f444b87b3112a1df443187150bc61a3c21980bd267a19e43d4980f0c460bb40328245212609fc0e987d90a9205ec3c4803d23cd07beb1687390e76223c42981f70b1e07bc65293b519560d646528ca72c5a1cec44a8863195a011cb0c8cb083df1ce40fb858f03de0d660b9927c83df1ce4b16873b111e07dc2c788950efa218c429835919f6343c9da8d0d24ee0cdc11a881f1a2607bc812481f846a26ac335881f0e0208fc5b54359ac5a1cec0fb888d10762254431894d15aa2b3428e85e308e210bc3128359286925360fb87390b1e1f5e0a484f48fa733b42a044f59fbe0584ba484e5037e3e147848171201d07deb16873b111e)) (q (ReplayFast.packedGroup 6 0x1df411c41d5813e050c5aa41d38e82223c59f8b5d25fa2ca20c6c00f0286011c0e9866b2b1214349ba924f2e2e3b4c7ab842123760c4c274803701ae063425341d38432027c0a1800f0e720e4c3a0831f111e214c5ae93b516ad011eab28c450e720e4c0078143013e1d04447885310ce074c02381d50e622d745ad8a770cea22849449013252a124494592a51da209f42c382b3056e0bdc0268a0f241907563a0888f013e219c0a1800f16be2d6c944849127422d8a023d7bf008d074e106823126e62d720a1c09f001e074c0b98363028607dc11a82110412223c44a888d10ce1df48608207047e2f6466c81d52d0107de04f814303ee003a1b1c21903a50d6613e883083a73c740e941f7805217ba0eaccd90cf233520e9c00f013e1ce41c981430e82223c429831f03ee4ed42f74143988a003c04f8e910bdd027e007871503a61cec44787f30286075404f835904760f0c0b9841f0e2a1cec44c8813112a1df45db875d17750d66ab2809f03a61c5439d888f0fe60f0c11dd1b12251027e0ea81d302861c5439d888d2182003c04f823b02e60d6411a82110a92081c6d994531b4d0d6638a873b111a430444a877d005230846e184390ef65a0211dc09f03aa074c0a187150e762264409888d2182223c3f9800f0e720e4c1e183632ae608ec1fa83592db62c4c58d9453163d0fd683c858707e9027e219809f086608b40b9800f03aa074c0a187150e762264409888d2182223c429821108720fec17085492eaa13c4a14841328460d5c6e94549840e36ba21ccdc31b76514c6e3443383aa074c38a873b1132204c44787f3230907560e98b730286074c69a89bf137a2b5c38a873b111a430444a877d001e150c0ea80291a4e10cc0b982351a5e084469c94f7296653ecb01960507660ed407684cd2dc510ce7f783c283ab050c0e98d350e2a10cc116843903aa349a21cc1731a5e08b439d888f10a6508c20983fb0f2a50a2219c1d30786074c56b87150e76223c20dc7f32db5050e10c81430e2a074c39d888f0fe60f0c1b195732c3208ea1b1d6db1535050e10c814284e73eac09c41438e72050c11897ff0871050e20d800f060e3dbc337871503a61cec44687fd111e1fcc39c839307860c6cab89129041a012421c8781008e41e4826827b04e611142408483048641c483590772aee0d7c1b183f3099603b46e38a67163e0ea410981428837074c5b98739086605cc20d443383a60c1c6978edf0e720f0c21c831b041a3f4220fd16d22ee138c6188fca87eb55c4894820d024e291cb354383a35a46420e9cf1d03a50d66931916d22ee0e9c271952b1f9508fe19382071a364b8c6914211a4c645b48bb84e31f9657b487841d38e2a074c10883830e7622543be823f0bce05cc5b78ba9166602f45d2423f8e2a084439d8899102622543be888f10ce1f7c429838303a6003c9da93b302fa104c11f843307ea05cc20f8359248a210c59e43f593ca24040c5423f8e2a084439d888f0706074c007823f02e6152442993b50af205f211fc7150e76223c3f9823f16810e0e0e98211001e0e0c1fa85a502e617a49029245140517a638a873b1132204c2f445a58e2a1cec44c8813111e1fcc2f489e10b4a5b6c9228b0c8bd3498c1d3965b07b636841748c1287eb1c5439d888d2182223c4338d2907ea05cc692946b092217a49498d188423084433f82190bcf1c5439d888f0fe6179a33fc21103a61c542ef873b111e219c7d14211843208422f4cd25211a34b21c1c1d3005108460e987150e76223c44687f32182084401483830b4a3b3ca4745a599225b6c588431f8b0e41e2108c7150e76223c3f981d3001e00a493185b3074e0e0c75e93ce83a70c7c0e985a502e617a41089205248a370445d8bac842317a42d2822d02e6003c396867f00da45b48bb80c309c613b48e282112bba3b8220fc41f239d19fe2f485a502e610a400745e9934e16922f3d3c122522d222d2c739072639bc864441b872639bc9f641d3801e559421990bd111e1c54bb98853112a1ce41c981d3168619d420d89e5169e1dec4084433a17a223438a843088371b7c83c431f863e0fd45b781731a4a22ec4d38d2887eb1c5439d888f0fe60e0e56996db18a50c7e38a843302e60e0c20d8549060e19bc1fa873b111e225442995fb276a0c7a2a4cb750cfe2de220dc3830866003c38a854902e61c5420d8579921a473a1c1c433045a0e0a1fac73b2dd60fd4ae24549aee601b21c1c5df0e2a0e0a20dc41b0eed10ce0e9843288730c1c337911088671c5439d888d168210c618d892a8853161c782841f819245da1fac457111e219c44a822d060e3e4c337827d216e57ec952827304ea19dc1fa948d090611ec81d96b7213d106e183866f2ba657ea1c1c73b111e214c43391e927650d665df91fd17610c7e9738d08847f55cc59541d38e2a365a023c3070cde40e415c400f801e011c0b981d3195e2b146658ce9217e22545b0877d047e027c5ee91d72c3233ba11fc04703a6003c5b0817319d241546708029045a0fec170830719de26645e6868119e5074e78e804702e6003c11f835903a60c7c39c858f0fae0d666c180291721074e007823f03a62c2c0148a8483a7003c023817320aa1cec4478853111a08fc28e845706b22264409883b112a1df40a494350aa2019c26b841b083e) (q (ReplayFast.packedGroup 6 0xc9c8788f4f0dbe247c119813916d226cc87f839f23e2556453f8327123e3d3c0e0914b0a1226f42e9848107fd27865908b172ec62c3a4dec5090cce13122b3c56706a202fc135807d13670c9c7a7868d96d2251a2b3c3271e9e43c4119891f0e1604e408a90ff260a0c9c1358f4f21e208cc2b38139022a251c48f80d10bde26ca2b3c3271e9e1b7c8788233046a247c4ff826b0e1626f409c88791e2e045487f8947073e034c8f881c10ba6159c762844d260a2144346890c937b0c9c7a790f10466089c48f89ff04d61c2c09c858f022a43fc4a3898f260a03444d9c7cf0d79159e385972f21c6159c0988f2f24e925d698485d691db03547ec47cf81a202fc18b47b98326251a36fd28b0f9e0e7a21dc41d09090e366e6867b1b890e2e2fc86de84d70e2c7a788ed044e0e2c6a8805913fe1ee496b917f001a0bf4135838d08761db23dcc8ed045a1ee2408c509097d1ee619c8cc28cc3198450046df893e496a2d8c67922d511ae4e789750e62263c92589b2871b06041c6443b8876107474e43ff9dde3ff40b58fc2871b0ef4a28405980b20e2c6a8835180a2020c027835086f3116484a405980b20e2c96b870b0e9e12e402c838b22fe4b5c168838d2036354406b85b1068f17048ab432b87fe1192194ce951f6d016602c926b00b20e3439a838b064a1b7c1bc870b04b23fe419c8f9a80b323b411688ed07160e344ff846b07e2077c4de8059069a1c0c37e832b06521ee41c5838d12521124408405988d627fc476805907160fc40ef89bd071a089c4e788110e620d1a235c46b07163d3a235c9ff11da27841f3822708d60e324f0c05902720454a2843478f721c2c13d8059068e089c45d862b04f126f68ff959b02b50ffe1ff842a935f55140b8816b1ea126ae3f4939892a3254475f49a7a2da138c8bb498f8be622ea495c7310be6157431d48bb9e5e0dfc01b446b86720eec1de85c1117511964d3846b08d21194783446b9dfa11ac84748bb931e16a42eb48979816160454f4799a00e507477e438d871a0e2c45d8896871b225c1c68f4f112e5cec44b94130f32225c1c696d5068e45fcb96892b03323e1a25cc1cf097124ae3cc82191356225c1c696d522fe26bcb9692d705a2083480d81e50342071c2e085d70f564f849c493090f9224ac33f8ef0935727ac3cc49a7a12242a42338f0893333b2475f498f864e572c83293d092cb052478a49519fba119c7ea494daa860ee41b9cf9906e524ae5748ae515c64e74576449589921252463c8c7282d1dee87784be8cff1dec33f440188561004260490d82fa2baa480c85120f123b61c590f08f330ce43cc48e7aff2196a46dc8bf1ec923363188562918f4ddc7d848bb8e8e1bf46a8805106951e663cc8cc2912f21442c7838b20f10ffe1ff886e90f300cc0108138909b1c2c4ff832714111b7e19286de90873ffc35d90b090830aacb36481f807a00ec787477ba4d21dea408c27930320faa3f4d44d21351f5e83b8eef08ce41aa3e9c67b26f91b9e83686e728663ba23e4ceef1fa641da3ddc67b0cf236423cad3030ac655f2346c68d20cd1e0638c95a08ef753cc6b847779ffe1d7635d907a8eb719e43e446e7a82a116477246df86960d3402c90de8d1b3bac22e906e8d0b016c78b8033027119fe8db8d6c8bdf1c941c787468bd34bb439e45e790f2174a2d2c189182216ac29688f5285d15e6429886727665a3c18a456f8e1e152633d978a890f19bc243453d80da31b2299c3fb084e50a46ed81fb012601742008950890f0c1c12c904088730b743b34433841a5092218d3ad166d0fd62df872b302658842e180d686c7104c7de431f8bbe340490542b78cde024c04797d70569027e4a8809f006d052e1d5814b06c108fe4338c2c8473277c36e4231879a573a108c455090d08262d693b883ef1c5439e84311119075601a8307045e19bc7c5400f801e07dc0ea8583158907560fb81d5001e2b7c104871515ae1cf444c8813111a430447388eb11da062c58f83ad2a42523c26d835729a203a416081af22c508260fb8c3f001d07de00781f703aa08245608a770afe2aec39c8ccf0ae22afc80985a90a123c040cb85d2841307540fb800f0afe2aec39c8ccf119a062c6198aca83ef003c2b8871503aa07dc104873d111a43042ba8a7d14fe3264a918a8b20662a1a104c1f703aa29e20fbc1d50e2a003c2b8873d111e22343f98867218207dc104857f0a7644a4108820715c1084610388db15563c1419393a7160e4b8c57f4209801e07540fb87150e7a223c42985392766081c57e41f7801e07dc78e8fa683ef0444ab281f7001e075453a87150e7a223c3f9831b232a44a41068209278219cca1f853308e22a0a104c7150e7a223c3f98211225107deab28715001e15c40fb873d111a43040ea87ef04123d1c7828f5b156e523ca90859f0cee1a2c5588aae841308240fb42118a7a482a104c7150e7a2264409888f0fe629820fbc1d5001e1ce40fe820715a107562c1800e83a7189c2b7409f830a231c4fb4047a852250c6ed400f813e011c0078b60831b29a41fd400f801e027c023820719ad050e2098127142d011e0e98709013e050c0078b5b0ce214948fa9289093a011c39885eb287e1c1411b8924808f027c0c68047028607520e9c09f031a011c0a181d302e607560ea8741112a) (ReplayFast.packedGroup 6 0x9ac19391c517da10ec1958081066618e42f3914912de174a199c9ff238a26d4193843f08863bfc00685d323e20cca195c26b064e47145f6813313fe04d488a82750c5a0cac3e7848d0ba6428c22185c6887b09ac19c83270876471402f97152b962da403f82752c4a0cac1ce443b84ae0804348437fa706035a1a8c3ff14fd0d3e8f891a10ba50d168be893a8657288493f405f80460e3c135805f0672003c35d8fff064e0cac8e28f89041a09b411690ff06a20d14786432b84d6017c011838f06720c9c195800f1ffe1aec1a4813517da1b7c81390111fc638a4786804d04de020c7a190571442222c9ab432b80460e3c02f826b0672003c35d8fff064e0cac786804d04de09b41338f4320ae4714813903d0dbe013c0f6976f1fc6020ca2b8a2126ad0cae135805f00460e3c19c8327001e2e1c7ff86bb0e160cac84a8685238a3e24106822d21fe0d441a2d28b02ce3f8a195c00f1ffe1aec234845d08ce10ec85290ad2eb647cc93a43059de641f4233907e80bf008c1c7805f04da099c182832b238a013402797e3010602ec9e589b50c7230dc3cf84be8657013419581a5069e4dbc0ee81e31c725bca195c70b21e60d14bf188430bb10c16011805f04da4714135802300be013c1a28083017e1a3202fd56500bd027e27785c680bf017c21e8339013d017e21e826b060a003c011838f0e1604d409983450692017c4ea8f170892163c3cf855d022221bc6af430580460e3c21e870b026a04cc1a2834900be275478b84490b1e100c3cf826b0d5e3c2c19586291255017e1bf822d238a10f4135802306fe0c140078135068a08b41c7870b13fe017c4da919f0d62163c6aa89ab21f246621bfc43d0a4e119404fd36f04d6003c011838f0e160c9c8e28227046643fcc0f809f030a0dfc42880291b45119621e826b0a4e008c1c7834508ca1576278843d026604d40118345069209ac007838f0e1627fc36f8bed0aba26d431682750bde094c48686b110a21712316c10124fe59ec18b4465826604d4385800f17da157423285d31ade341c6b98cc11802167cb6045ef801e17bc2c085c5805229646e48d2b05d2308a2aec00f0ae2163c01485c51b45149e21e8023071e09ac357862d04d6008c1c7843d0d5e1c2c1a2855d0a4e163c40889ab0812101c48f4527868a0d242f9826b0e161cc438285270f72094c91c800c8f7309d4a0f90748abb008c1a2826b071e10f435785f30e161572357c17d1ade341c6b98cc118020ba49ff8d550b3e5dea2aacd2b19ca0eb46e644ab992609d2223cf1502ce3a4a182c32713fe17cc1168efb256a0a3418297e91c7110f63178023071e09ac38589ff064e12ac8e28227045a08cc134825f0d5e0ce487f843d0f3e13fca4f9020887b4a2c5c3843d0aaa163c428881113563a9c223959f1fe5155645d855513911abe011838f0c5e12ac8e2822d04be08cc113832713fe2e1c385832b0b1e210c45d90ff13924a2c2aad0d7174112ae193826b00460e3c317870b0aaa1abc8648b8710f21a1440897152b9604543a784ab25121ee406881c72b751abe011838f0c5e2e1c43c86850aaa2044193870b0d5d20462c7922913551abe2f987310d5d10f621e8b2115b62a7c174904e8aab008c19397150d0a21e41a4826b071e18bc5c3870b08ca3b842ae858f08961554bf985f304ea11942c7832712860e7c1ce8115102258924a1c4651dc2156451082d107aa071c18b9353132212fa317c26b0672003a316c5f300460e3c38589ff064e47142ae82270466097c4c788431356137c87797370c5a18ba495c275283e18e248fc6270c5d15762328ee10aba163a421c92b0b1d204633a922b098a02b401b438d871a37220b7c74f0b9205ba357c6af0e091cde58e8b210cf62c92357c525174117be58e8b21161e2c94a7e843d88322c3a21dc00f10850ffe4d789991d550a464a184c080a3003c5d0402384320ffc385802313fe0c9c8788f4f1266247c028874b08761cdc9e98405052243fc0cc881085230ffc4ff89330522014221dc3ff00a227fc499843d0b0e10ea1a8c9e115922c941d68ada80a3008c19390f1044e3d3c1ff86df04d62fb411a891f0e160144840981f01820d4446b8afd0d7642ac7784051864e0ffc4ff8933123e0144785446b99662b6c5f889651a290146011826b1375008e1ff826b08d617bc4ff832721e23d3c499891f2e725d245f68023001e420406082570bce18e421f88510b1e01440148ec5161d179e06a94072b0d008e1ff89ff12663c2c135846b0bde0ffc8788327123e5ce47a78bed13fe24cc4fb8023041a19dc14897490b1e1abc76283512fc6179a357cb21161e2a7c56d89b31219008e1ff89ff12663c2c87883272e720ffc4ff89331e9e17bc235826b13ee0a44428802285231074333849f12d5008e3578cd12e9208342c78023052228840288a028523163c1ce8291073e06540c086af0b8e17042e94a03874e19dc4ca91471d8a52a4588446b87fe1c2c4ff832721e23d3c499823302660dfa224c02f089211aa4fbc1890a5612942ce49bd81aa54f24ddc9eb06a226f2111c5dd0c4226ec302421f843e001c11149eb8182030c36144118bea10424f2c2d3062d1d5628e8754937b29343618fd90d7910ee284843a93670ba48d1456785d2439a096c27b025a09da1ffc26b0ace)))) (q (q (ReplayFast.packedGroup 6 0xcac1aa41318e160144011872b064e04a44ff805f136a1c1409981fd0a5e4f4c8cc870b064e014439593d3006a5b744ff96210666572c0cc85c1097d017e011812900be0144395971510f20c9c4ff813f0b5a3fb4b10926f2ab20fd40eb803712520204a37805b01fa294202fc32702525c54028870b00461cac43c90e50e0a17ccab2805e82530144011872b064e27fc3858f4f238a236c113822d0602097c87f8129091a061449489a324f24f4c2084129a38a08cc11389ff00a221342fa837280a30144094838f303904a6028838f27c2008a08dc42b277904662e084c080a308640289701044e3f1c43f832702621c2c08c91d90222607c6d1411980a20e0408c811b02621dda08cc05102625c041198381226604e45b4811925d22e8208dd70104660e0443f83270e5e0f2caf5812902360dda028c70b249209ac0288f1d00460c9c385833906960d3409a836484d70144011870b23b209ac20f40518e164324193805100465b7478e8131067204446d192a72c420d52028c70b2192008c135813106720c9c4ff84290dbe21e4b8a837500a2572c64c85ad03222da42c7892900b6015428484bf28de124424c81d12b3e07a407e86bf052a1dac23583a717660f74406886717724e845de44298262008c7a788db17424714119822713fe0dcc29685ad25a50d9639689a7085245dc7e5806d24760d948798ee0847319b434e92531f5e08e2246c131174111d693f876a88933174247443993361afa05dc0bb010510163e4806c871b13a43b24375ae2a017a12dc25b303210e21b9d1c521ae24a21a5d2630b66269caf685d6868707043b440cf83a2033a198c0af225504c6385813104d621fc3a4800e864b00dc4e781130ad108d674f8f551d86059c7c84131826208d4b808131046a09aca33800e84e73d7c7ae41fd880a40da0fcc73304b21a6a098c2190261072e1b9839e82e70e34bef415d806e12944ee41318c5e0c941a1870b02621ccc12c81730be60cc44e08c9c826305742b8862f064a0d0c135870b03960d2c35d81fd0e6a27fc8788f4f21fe57347cd8131046609cc0c090fd078e10149ea927903f2411456f41fdaf0a07f21a5c1cb0c5e0d0cb8c41f983ae12120e5c15d0c5e0c941a1826b0e1627fc8788f4f041a089c11981cb03f207f433085f91266552c328874e83fb1ce47a28fa703fa303c8be85671b1d07e638583430c5e0c940ae89ff21e23d3c1138233039608340fc89ff13ee24ca0fcc73910f22da44c29013074e3d147d3917d231a363a0e5c72f079657ac4ac937b022a07e44ad92790ae209843f4848b00d90576317832506860d2c224873304b256341ba81cb02ba27fc21a44498c5e0c941a184490696089c10696fb026a04cc135870b13fe3ecc246849f0052607c23a88950efa368468c8c1321565a0224fc1b113ee28044d6873b111e22543be849f1b423464609878b1e15127e429860b0826127c33384bd0a4f13fcc13448d8e5e5c64af583cb11de3f9223ad13122823702224c26b089218bc192834321e23d3c7fc8227023204541cf95cb074e4ba45b68b31173e2e8c232c70f2cb111261a1862f18ae57ac0c88ff8887f603c8a2946a887b1774311443b89de609a094d0f113fe0c943858128883b1b2c2788578871b1bfc9db4211842212f21a1c3810c5d0cce2fc872b0d5a49e431a4321a54e062400187048603097cbc3421d82da0f7203bd6f71d55017eae5805127a1008e10c802280a3034414a97e880473c74028826b0672003c011838f1ffe0c041c6827d00be37646ea8dc91a7633d46ef87172005017e1358023071e017c028833906020e3413e8297001e3ffc22b8337066637746eb8a711b9a29b469e8cf90bc65b0ca9b871f10d2219c427880110aa21dc51b868f0c42188cc0786cd00960fcc26581ed05da08743e1881726aa209403b832102950cce1358023071e017c028833906020e34144827d045a471414b832713fe003c7ff8333083a10ec1a1843d075a2d9221ec717297a2ee221dcceb1ba21c6c801441d9b8a36fc67285e32d0a455484b438d845a0c9c135869105ee1d12199c00f1a6e34c46958cb3138e272c19988a51152214c433877d146e58fcc07834fafb21b32199d2e3296653ec43383b5076621dcc07970d0d990c060078333060204445de43018666003c180811117810c06180800f02222ecc5dc8b6516765a1488180bc8603003c0888b7680a30144116805f13fe0c9c8e2832b06020d0e00680af083a3ef2180c02300a208b48e2832713fe09ac19c838f00be0c044c38285068618e4133800f0a12122402d869317410d0e9e49149128e2da403f805b09110cae2fb919e8603014411691c500461c2c19582630c6618ac7eb805506010cae02f844300a208b48e2832713fe0cac1a1847d08ea09d41568fbc8687017c221802300a208b44ff8327238a0cac142834300fe020477f813901ae0d3c015434384d6008c1c7805f067201441168327238a27fc195800f04ea324c15691f117423ef4212975f2ad10cae1d197e916d2324c1c6405180460cac1a1825f06920ce402f838f04d627fc87f928b0876179c31c843f1252435c0c2805088774ac4348438d80fe09d2195c26b00460e3c19c833300be10f4195857100510cce007838d0aaa37246118ce51b9a34ac9fe95208657) (ReplayFast.packedGroup 6 0x1b622fbd4fd301253fa197cf0f1ebe0a7c7b341cbab221cd40e54225865e08922f7c6670186126c27f882c8bcf13c424888068ba70cb495945c59806085c6364251865a0f2c95941d583aa00da112c22504a110ee33392d5094210ea2dec2592b1916ee28c866d014a102a2dac70f2abd16cea7783c2884b1b5c260441d815a10947de411b8cf61072017c01b005e046a2ced3b72f96035a2aed239001a50a46ed849b0ace07742ae4567815e293c1bf81a08abb23d46498287084d07ee12081fb2439155621484ad801a003c39c83930cce1296737874e887710ec32c4429801a0cca1c6c6670936138c25e438189ce0e321bfc11524310ce61bf907886030c048e14187839e071c0c34333824210a419c81210222476437884a50b6e16e41c08332894b406c8ab93c509fe25e2214c121086210a217cc1e5015e06840e4867520360be42c9842723520b5c08c4431815e19d40f2924d299510a621481210bfe10c42b8911d0a1215fc0be4431824200a421481210cce476486886f708621d0444792fd095a167c25283a7049a50c460e44ada036455c9e284ff0eda4b5c8d4839f03020dd2218c1210cce4344214944f0e7622543be84310b3e12941d39431049a321a252d1d903ca1294b1c8e50894b476496b91a904de37e40f28e3d094a4474c0a8e291c5512968ec85c91d0910c6090866721a2442c21481e522ae4f1496a84f109fe320cbaa86cb05c219dc8d493230cb227bc25681a0885304840f2958b0a1a19b480d83112b1e46a446c80a50f55103e207876c86730c0c199c1e52e510c860c492d1285e000a090c00d024107de0fe806c824307dc007812106660c848ca820d00a2265c252432183ee0484190800e80a3199c146912b015a029c1c5808f124a1c74bf4890f00a2126c32e433382422d6c0fb820b932e003a090c1f7001e048419c842903ee003c8ca820d04160a3477d912b0716023c05689250e3a26f4199420ba75a1c5439e8899102622343fe90c104162caa214c7150e7a2264409888d21822d045a98b4f06ae5484a2982e90cee2d2cb6c8b2686730ce459f438f841a11aa19cc1f7275a003c5aa8b2916ce241c14691af284a0e2c44c820d10260e3a105cb3d11f62ce4a298428824307dc007820b06720a340909255079e0f3424d8238871f44ac23580ad12490ce60fb800f04160a349f690150dee1a42184c28d0d21082e0fb820b001d07f634e880483ef00340fb83bf00de58cc18481f700de0e3c21841f788620ce40fe81f716cd0c26932961b202e16e42db8308886307f45a9806f168d105e9c2806c867310c420b833903fa46e438a91b1203d0ce633a92390e9e1bdc37983388a9319d425091d90dea1bcc2cb859d267e072435086a51f5e4b7a218c1fd08622cf40378b3088634eb420bc1fd078648e45a991d90de21bdc33383bf21f65da4b10961b0ece072494b86570b82079c08c84bd1cf60fba190c997168d082e25284a11ec507f600681fd082e46bc44a86751d4a223c3f9820b0cea0c2c286832083fb00340fe423b850a035a0fec1fd078646bc44787f304762d8220bc3d703fa10c400691af112a1df4447886710a6152459b8b390bbe4dcc33d84172d2915268d7888f10a61c3caf383c3169e177c2a4937288630034336850d086219dcac744318a1a19b40fe91af111e15e421883c28a5f19dcb6c434b8942600c30086ff06950ce614692b32eee4c443b641fd8cce07f43a786f3219614bc19c830316b62d1cbf2919484172d3c5b186d3225107f610581fd0be60ce4333874f0dea1294297d33f25aa19dc79e41fd8672199c3a8874f0de607f4252c38f168d082e33393750a1a563c33b820b1d7620d2105c1df0415127e0198192891f3ea439780510eca054c2db8f8e891b1cbcc1d43778e5e3ea434e925306ed11ae95991371df510d62f989da86ef0f441bb87648853465418d8a1f23220d5c1d6948f22021a1c0dc951f29a1107e6338bc888230e1412c88871a6649421fac3112e1d0ede5e18149178d0e3e9d68b3087030c3c17e8f2101ad0dfe2dd8fa7275a3d1a0eac02d03a90dde33787e486eb0f8c520437380c6417a1b2c00d242d0d5638491d8829f03ac0a7434da03616d21a5c6c5049b0edc126433381e62642184c30901ad04861468121290102a63348efb2256501404780a906021db4bbb870103620614972432ba0365f2c1bf4321a95e19dcafd4301851a18041d094d909d230a2147c669051a4ad4bf48e3911cd0a0616f83ee84d70cb477642338d022eea0e5c32d0772294c10081ca838b0714bca422d87821cbc4f342278b7a598a105c1e70d49080e0e480d683fb128499f982713d6138c41641d38afe160c576413983721eba09ac62702673b84244806c82635b141014129a2a2462c140405f8be618fa028c6b50d66035a011c51d1715003602889ff064e00341c0873304b256348999701022610d48df400d80465aac011832713fe0144385805f184a04a42468131045a0cac00691c482631c2c02883270046017c61289ff02521234b6e8131238a26d4006820b051e16ccc0989f4826327fc499832700a224a418096448253008c02f90730046017c38583270a4a0144945872b22da16cc0e9405f80a2008c395832713fe1c2c094805f136a04d4b6e81312e460c8450483cd044e)) (q (ReplayFast.packedGroup 6 0xeb465f90091aa5097612e8b85044635bc4f490c5286246d42cf81d1066235a41908d528663088c6b7867707ae1904a79960b001d09761118d6f170a05f4006810e84472e1411188e91ab908f694485a911661742111cae9047a088a123c71b06be366c897423d848e4d84009823d1ae20974abf8cbe84bb15dc097831b02925d043d887ff02ee449c8c881d1074e0fb468242478712091c99a8012848f091c11e8d71197e00346348ae902920e44682919121ea081410688ad28ce19fca904247a96a4cd40068c69197e0834ab887f10ffa0c6c11e8d7100265b4457491b31a0908f6111957f197e0c6c391940b0ae22ba4b6d812f0fe24cd43fe8013224e1474b3480b484470034634410f80da35c4387873d111e088c0878d64844701b46b8870f0e7a223c6ae8c692bce2ffc4f482230be602bc198820d0c7a049c2e997772386240c527422380da35c4387873d111e219c4298d5d18d2579c5ff831f1ad1043e6ae806d1ae231a4af38bff10ce185c2ee810f0cfe35a4a538649041a0d62087cd5d0bba01b46b88c692bce2ffc4298331041a3f4431e86070632049c20992b3078e22f2009c76d00263c746a0405f895245ea00bc391118d004e0098d43002e2fd410b823d2ac632d200bc05f1a8a1c0467d825d1a8a32d42188d492f220e9c18d82970026350c2ff806d1a961a2cb4185dd13ae274c3ab94bd29ca2294453888310020ff41b0835f021e0914123827f0fb2460c00b929d0436088a380c05f1a8a004c6a185ff00da352c34596830bba097465a831b2a421b1645788a484bb004c2ff806d1a965a0c6a1832d2afe3524b45873c847b17fc0368d4b0026350c2ee94a70d89017e00985ff00da352cb418d430bba017c6a495e717ea08f4bc08f9680bf17fc0368d4b00be33ec11e86632afe32d41d6825d17ea085c69f9509244d09767cb8edd0f6908f62ff806d1a96017c67d80131a86351c340832317ea0974170823d0d9a174c43a83a729890c8e97e832284bb004c6a185ff00da352c3408efb041a34fc8c68cb5074e174a02fc5ff00da352c0098d4300be35241c897e11a8e4e74106821717ea53d411e8efa80bf17fc0368d4b066e0cccaf394f517e9004e3af80132da233ea009c75f11961c046a3825d00da352c6a0805f0cee185c4eb89d300261db60068c5e802754844568813114e200445287f3075a34fc18d912923220f6c1ee8213043644048d681ab1cda041417287a700261dc23afc25d00da352c380805f0cee35240be82590e6643141d3826a8e031a9c12e806d1a96350402f867717ea003462f82170e0232d469f8cfb08525b446a4470197ea003462f825d1a8201b46a595e70d8b55fc6a4425d8c5209746a497ff17ea58646a38cb500be19dc00696d118be33ecb4088770fe640aa12eccb5001a52d462f820d2329017e380805f1a8e448487786c504ba12a4a2e46c58d8a35246a0855500be351c0fc870080bf1b146a4800d18be017c5fa875f275a35023afd60b001a317c65a831b0ebe223c3f9902d06751d7e38086c51a924a3c87795110e5646bc6a5405f8e0219a4bff86c70d8a3524380817d0e66096402f46d7a1de53e2362c7010d8a350436b8d4b0e4a17cc0068c5f2da253e431b8cfb21de096494d9121196a19a46a393d717e91c060068c5f0e0235243af876d1a82582c8ca8cb48edb35142ff85df00da529c6a5475f8e0235246a2800d18be0834a5a8d4100da085c6a58bf50e1e482c6a494b51a82104c21882590e6618dc31c96f30de643bc79588068e0335140068c5f0c2e5b4467d86d71a961d7c6a085df0e02351c33d876d043655fc65a831b0e360eb4b4286d9297a22948b787f310ce220c3e59129062a0ff40848e768edb1b5c6a596d119f6003462f8d3f11951c063af8d410dae352cb68800d18be55fc3da920917ea15c410b87008ebf1b5c6a596d119f61c946a2800d18be17acbff960b0c6e2fd465a824306360eb488086d90ffe351c3f9875f2ae11c063808b7a8ebf083410b96671a811c06380866b00523502380ccb519f61b7ea6d93cc8db31c6c92b835e8daf224c03646c5b08a540235ad8131f52295c06b40bb803602ea359c73d235e1c446b34691857a516a2fcd741116114160d281a1022a2072218c429001d0e2e28285f8861328c421842f78cce4344975423d851a19a417b830311ce1c0434841238e120d2c2f696f5051a08f41c5871d124a0b7c97297e90612048c3af46b1842e1ac22f3c6cb0bce191a358c00d1891171e90785c68d0b5cdc79586848d5f4c0c229975b1fc11a6e5488aa515a6579c56e469388a61144061932e8d1b2bb458c842f15f518ce98185630ec90ce627186c2845b08b48e58632845b0e144a68385045a04ec0f28ed8845b0ee41c292a9045a0ce4346422d870a4b5c12c822d0ae21a344d6873b112a1df434982e106223de436986870d991a4e1c283ea8d1b0e1496b94132ad63de2319c63328261a32347c031003a0902346c38512011a1e36994f10d025f9a330c0650cc11a1627585d68cc307c41618f9c887310e4abe46518ace50a231fc4552eb6141c25e4633a826163a317c5e310bd18b62f688e68c573ebc26046298bd610849b3460da3de141c30646278c1a183c02e8a008bfb0cb42fe839e8c173ebcb8146018d02371a2fcc6630d4a) (q (ReplayFast.packedGroup 6 0x5740c786a10d4a3ebc30a41d583aa19b40eb82b7061a3d8a15bc189056d10963588ce4861b19b40eb9369061a164c15bc74f0dee0e8a0ebc1d7094219b415b85930e9e1c2c18642b78cda075c24c80932a8e16bc4ef8ed283af19b43a7866d0dea24742cb81d709821404288881b14521b6a0ebc6f50b2e24740eb85010a22206c514904883af1bd460881d50cda474441641d58cda07540eb910f2c32559415b8307084a0ae415980a7050a28a47d786dc884b075c336874f2c32559415b910f03aa109414282af0c55109618386f7056e19b415a839d014e23648d341d783aa19b42c9849903ae1d3c37b830723e20e7c1d18911014e144442641d783aa127424c8593012a19b4018801d066a26148f883a312220bec14280a70572182cb0c94912b8107569c585a72ab24e2c2cb86f50a56075c05681d483af443c33684c1084a075c7d7484d8cda0ad415c97030512267a2d3c34b001a0c3218ac1890cf6549c18a827d0922169c1d145f78cf619d42fb46e38cf60642335c00d188d097612e82b48c4f55ac8174623809a1412199cf1d066518861968395ae624022199cc8d066631dc2ba8713245a223c4298867169e0e541e1850f863e00a21cacb4f05ee320a199c3330b062aca199c973191a143c0878333192a062c6508c832512278c24883950785143e2bf8741111e214c9da8eb719050cce64685871566160c83c850f070a0cca287c5871566160c83c84450e7225cc1c989db271a272428497a68333482c1e14137820a0f0a08ac50f2285017e02f8ab280ab015408a8199026d15e6286857880bf3b4c310831100be032e9838ab480bf19b42aa800f155a389402f80ca8c431cbc4648fa924e2277a2b0c3d700090ebe1d383ad0ba62a8a1d2c00f0e5e04fc555421f954a1cf444a877d111e219c1e1920b001e1cbc546821f0cee285210fc4130bbe5a043238ab309224e92002c00f06a60f0c552870f235e223c44a888d10a6219c431877d2182087c0028aad26e6177c1d28aaf0d16517c9a595bf0c4255b488384d707f250e21d2c3c3043e2a348d7888f10a62a9400788950efa22348608005155a4dcc2ef856f1566003c8d7888f07862a9443388950efa2234860821f000a2ab42ef83a5075e3d1c01443af9f460f0a1d2c3c3043e2a9400791af112a1df444690c1000a2ab42ef8259074a19dc38786e32ee62a9a1d2c00f065a1ccc8d7888d2182223c43383c3106a40d432486470b3e0e9c13e849106fa0e945558f990ac2165a002ca8d11921c241d78aaf0e660964a5a960b0bd608a433b9681206a2acc1d3866b28ba533c1968627134600141be43af8e120f0c54680bd270e2aca10fd1af111a4304447886710a6003c1e1832d075e087c9b98aad2ffe4b8c55743af8bbe178c55697ff155d087e00791af111a430444788670786087c33b85e8843f083414b800f065a46bc44a8863111e219c1a983c3154a188c1d383af073a09f484b8ab3109a2abc345945f2d86516c73e821e909b1ccc12c84872dc209aa311d1af111a430438783c311ca1ed455945e9a06a18b432445e5874e12842f28a7484831c442f48622803700b4049801b012a0904334865e908700d4010824090230394986803f2301202e1d69606900f23d416fc5ad027e0b7c3b447e9aae61c6c18d87f10ee61ff469f93cd21ea5b1c88082c905ce06e42a584db2dc51e4606082d323c1124e3c884928fcb018423480e3229a1f4a3ecc08d099220a23e9c04128951f2627780d6827b044c027813c8f730c6c81491288f5f60bc25f4075853e01d23d5c00d027504f6006813c80f701840d784cd2e6a1e2403d47a79c3a1d3a2fbc5df015e4e8c27885f688774aec21d47778e3e0eb434096068edb0e14737475f83124f1a213c67b07f6109c106827d2a4e52f485d88688e6b0ba49e6467388420dbc48c462d874e58021a7c7250e62163a055cbb3069e36ac1d380ab1a625c8c804870319d65be41d68dd6869f36ac1a786a705ee1d7a1a7c0ab1a6237541a78c2b05d20f6c40590c10c5a375c6d582f7040e37445f188e48c5b1d7c4718daa869f0d3c86596f91b550d3e6eb8dab015634c417b8189040e60cc9428be31e3102ae1a7850d01550d3e0558bf30ed9075e14282b481570d3c5d940478cea075c0558046869f0d3c75c876c869f37543b6873519d60e9c1dd83bf1bae1c6c1a78dbf0c5a374447288a510ce19cc13e90970bb65dfa339d54f0ed918b6339828d0c590d3e1df83bb0eda0d3c334828d2216239a1a7cdd5077e375c39a8ceb0e360e9c1eb8dd13066064647288a90efa52f4b67834f0fa505760c8815c8edb2ecc3b6875e8e6b1ddc39a800d14aa08b23bbc7770f170ee41c292a88eef0414b8e476d85ee36aa3afcf1d022236fa380d1d90785194e9e085552ad5181e9218e388b5300341e1445186a6052422b85a90d26141c228975b0066057c4a845a99fb6316cba484e5201a3e040b88f02894b19bc15944478e222424abd432f888e09ce197827286f342941bc90ac81df03bc3d543fd91b2023c3d5435999ea0ccc6714105865a0ee40ff800d070a041496b822d0e6a4a2478843318cce20b2082ca530ca60e142524011820a004212ec3990341043e0878d7104473c74036410f970a088c6b7825d1a0a016478e810f02f909765c2825d074e) (ReplayFast.packedGroup 6 0x1c649b08012884f29ec0cc800d00be01b4576828b0bbe2b34215810f08722aec1c48729084e0e9c9b085fc884f003402f806d15da0a2c566842b021e19ec0de960705c2109a21cd68506361c6c362442b885608340368aed159a06f414581992afe0c1c3da8abb0cee0eb438d94bd04fa1292215cacd037a01b4576800d00be0664215810f2afe1ed4c1e8aba885701b45768acd001a017c0cc867b1a7e10aa0dec28b0bbe01b4576800d00be066446a88d11526085c0de8acd0fd210aeabf8aba837b003402f828b042e01b4576819907225b4457281bd273a043a0ded307033306640de810f2c321904575806d05162bb48d785df0862529c9d68895041a2a4c3378307090e57ec3458ae4837b29ec5758f1d00da0a2c57685df294e4eb4b4a820d0a9e2a4a095c1bd0255109607093288807100c2154411a74e18a20e5c105039509360ae824c880b11a43e943f58666327a1e0cc4513050ebe22b889682971c840a543a5820a28621c9c8d705750cbe01f84fd0d210b7e68382e918010aee78e828b851605746a6428b9a9a0aec65c828b19fe5f045bf42bb85be0aec2cf835302fa357c1458cff00b2318c18d8b7f2af22b8c2c485f900250b7e1a9817d1abe0a2c67f83a705be2dfa15dcb7f051633fc1a9817d1abe0aec1d382df87224b5a15dc28b19fe079402c8c631ac244bc45287f32b864fdc6a6428b801a318c1458cb9063605f46af8d61075a0aea145c28b16fe1c1c1968d4d20124764864973085170a2c6af42bba66a004c65c800d18c617e4571428b9ac2043c387873d1132204c44690c1065a2dfc14583a707724314a5988e519fe19dc6ac8d5b17f20f6a145d7231a99048e43e812282df1c7c340816e84131c94355861082df0eb4b2b4143a7c21d7209fc6ad026b1caca3a406fac1a0fbc0e186b680d73e0c2338f7e80d306340a184dc8013002403785ad00d601a4aaa800e80d3233c034800d02de55ac037806926e2002410485ad292e604c35c974d038e1704a3780d701ee165c2df813f001a0a2c1c98f1d1c2e12bc09a416f82de1494467813f00d2003400482090d7216b48ba981326e2170c06b85c128de23f407b956b0b1e3ddc7508f7308ae207cbdb416f80d200342d6806f2aaa0e4a09fc00d119e04ea034d57f001245d42d6820900d616349b898130d72170c06b8069027e1cac403949713e623f407b85bf0ec21c1cb9b87ab308e0034b379559219219cc14a806d1dc24d140b78f2714e505be19797ed00ed04fe00482090d72170c9b885c128dd01a607e810128dd00264cb800928de01a42d6958b09fe04fc37d86f102dd04fe16f86bf027d087e6fc81959cfe117473c4009a6e216b4004821f03c60654ba6859b0df60b7c1c08806843f1eac0044163953e04bc5e7415b90721502004c28b02ba056c0048162841700341c941638b5a1da437d806f2e9a06f40c481e88013056c93185ad0ed21becba6930b0ed6165ca2484552936003478e821f00de03640f180ff01ee03c41c9840508ae194c7878f731ed23dac7508f491eee3dc404384cd057606e42a6800882b7087c2d681c1075e030406180d903c603fc07b80f12ab2056c0b189970871058e1d2813f0df65d341cc916d0b5a04fc37d859708aa5dd4037800d0726082c313956b010e3dcc7b48f6b1e923ddc7b88f7b099e0aec0dc8162875f070403793710b5a0ebc4ca84e9291607a21d7c1c1079a0fd210fc06f26e216b407e83af043e070448182d107820fd609f86fb0b390f062d684e92196165a10fc0fd0b5a1da43b586fb05a6165c274821e875f279423a412b832e04aa1d2c9970d7d08f6a708b40843f4dc42d68a0f132a56aa108c42517c10666006805e8197465402fc05f043d001600280cb00be2ab2065c23d155208445538199155e10bc0658ab3156e1a04338860d214a0d5435d4211ae8a1424a64858d155e167c1d28aad0ce2465c211821104da1d2a1d2c0cb15662adca7d88a510a65c6ca11842d2e9508f600287070b1208f45554005956a001410fcf1d1559032e10f80050195087eb0c8aac833310843388c7480bf001455a870711ae29d2002c73900be001402f8739086214a455783c30bbe06645598c81156e529c10683f480bf1ce410f8511156e066402f421f9556066455988c90a9106662aa81991556087c4cb8ab6843f066439c8511075e04140ccc739078600140cc8ab70cf60e14aae41998e7214a45578733000a0f049d8972b0821001655a8431000a2adc2948aaf074a1a8c559867703321c4c79c8aa883330f0c2ef81990e7a087c209888f112a219c3be85e6800b001455a45298786177c55a84310a5255ec447888d10ce43042958ab70d1617a2295c3c30bbe1c44867820d043e017c3d4933d05c209f43a24529956a0f0c2ef84312af6223c433852b156e51cc33b85288a572ad4abd888f10ce0f0c2ef84310d1614a2288cab50a222a94214852b070a072a295cab50a2214045524511956a14442b043af956a2a941d790c5235e19dc44696d9256a430455786f3249252cc5594511951a2aac387815d06661794b2c4501820a10a224ec22b2fce10bc53e430d885e114215bc00d18d5075e7ac860e83ab034c05f80d10386283c919418f81e609d20aec1d702ba07520b9c74f0dee0e720aec66d094205cc91a923f0cba))))) (q (q (q (ReplayFast.packedGroup 6 0x22417b88fa826f519c044408d8fbe048c043808b128a4b0c508815d147d0226046825d01124ab44348891235e1d0409b858311ed02260448a5d02ba286a044c08914ce002450d408984ba048c04591af111e021c3ef92c3129224840448a1a811b103c0b9825d011a21a444891af0e7a1d0452487110b2a09749d3857f13e102360b9825d02460f5c007808d0b2a089c11d879d1f8a2922113c2271e3a28fa113d61902ba2842046c08d01160a920b9c2270e1205cc2ca8137111e219c3ef825d0246021c04582a725864cf4a3d874e854f5864046808b14ba0a962f1864c844f05cc2ca8137111e219c12e812307ae003c046808b1472178c1e58fa10c9d05ce09b888f04ba048c1eb800f044e28e41e58172844f097409183d7001e089c9ed825d02460f5c007832d262a0a942c8817314350a9612e812307ae554c007422784ba048c1eb83cb001d05ce433879d0cee5a8209bc25d0e82108c2b880851e0904d63978385140d048e12e81350e7a097438a81371316097438885951d2e048a09bc25d026a04dcabd8594826f09740918137085204d40428173044e149439882a5296a17ac11b842113f90a9612e91af149105ce12e8123026e10a409a817313f242fc4704173826e04d412e870900121d3c668866508461cea09bc1350246097439e87111d2e165209ac123111e219c09a8f1d026e057412e8a111f2a10a209bc25d147e14048f54135911e048c12e813708520a9409a82a7188a0a5ca3d8a39077e0a340b942a7911e0a9409a825d085222348608085054e264c51c8a490e2a0a3448d82f9074e02bc18042f98eae52cc33b96af0b290a9e62282a4826b09742148867011a022c970963f0f3a165433b8135188a2922152c25d0852223c433808d01160a94970963f0f3a165433b82a7026a2922153c867011658fc2ca8671274e0164ab787f30fbe0a9c17c892e854f021c04582a6854b097421482a5081f3c7451c42a584ba10a41528f1d12890be6ab8892c854b097421482f9111e1f7c0458087054e083412e8429054a0bdc48d42a58d8e17b4a5a82a485f33c7450842a5801210ea09bc25d111e219c09182a5255a0be49d6800d026d0be6091888f054a219c956878b04ba14044a442a5911e3c744338105147208ec3ce97831491048e2078123126209749d684968247048c485423b84ba023404594a1235d048e091848d13860974046808b054a223c446886721820be44e892e1137e174c1d390c5296608ea17cc1231d6226c2152c2f904b9048e207897f024624c415284979e3a26da091c25d001e021424b8123136d125e2aa825c891b0974b0c89b70aaa00344aa9619136e242c12e8085092e198c24689d12bce24c43a492d90de60c1c34f91c32566028c7ba448d891a125eb0c89b704ba26fc956886911220be68d7854e854b021c045965484bb0be412e89052afe125a12ec2f9001a23fc12e890b0a0623ec043808b054a164c8fd95708b270ba449182172c32246a152c2f90a0623ec00688ff010e022c15287e1222e5b6c4604561810a0d2a297c6d70cb1140eaf08497924e0be617c8a2b092e1f7443282f9011a022c0048a7102ba29ac97082f714c5125e17c8497129e09744e5808701164b0c5359619148651f42b0449785f20224515423b8a5e1652044c0af010a0624889928501123c6c0ee84990475103e006895485f31c1c864825d05f10ff62c692ef0a26140a17cd2230e0e0234043808b203a19b48ec88d7147225144db8a3f258628443ee800910ca4af212ec25d0e0e0ff4af088d705f10ff612e83fd2bc223ea1fec9690b1a016438383fd0c961d3a1fec3fd2446199c78e88eb0b4e23821fec297010e022c09795ef05f23c7448d42f992d2163402c81e524463c745088667022d0976493859d04ba298c3a486f514560be496a430b8cd20a34207425d8b3a164c1d381e5011a022c1df83bd07720eec53889a10e3652fc53593ed0cde0c2c37b825d092e028c2eb83fd0db916764a7859d14c6164c043808b001a25dc2d687dd0fe20a94170917f070a23ccb6d89a08b5b169c521961914d60234045886525c20efc53845a7810e022c4b3459d929e021c04583551486003408289772caa26822c9c56123520c0c4a7859314e24b5c8d482e1011a021c045838506222684535831b05420a9410b87dd148621941aa92e114c5164e0048a2a8ac300344bb454f936200244e845499c3638543648e1e8a5704ec329852a8a73024c04a80c701923b321e6c3cd050a127e38e849f07410c3e187960c83b7076c1f7452b9c2e1d3a294c1c30f91144662d92b90ba913fe53b812f167d13f60068c7289bb10644dc4485801a0fd2211c5710afe15d4009850909ba108c242909889bb3e9c26e8009187e30cc7a244dd89ba15c439c8fa702aa214226ec4dd0aea35e226ec53906e2482a11fc20d047d12169d384550909129694884c0868716e41a1959288eb255c06b876705a21b72215d3730785109e18d9153225104ae0958197186108269b9800d042e017a0ccd5e1033106f60048a7e83331c1c46b8a72802f005c5738ae105ee29ea00bcf1d002d06462f58208802f0664320806d05162bb40de842707ae5b4400b979115ca19fc08783a70e2e0642213c28b0bbe01b4576800d00be0664566842b021e10e455d8389084e) (ReplayFast.packedGroup 6 0x11e14e804700de02646da9747021d026614e80992c3207da04cc66d053a011c037961900da5d1c51696710a2646ec5d088f5117216ecac9885c80df02640379619082d02660378099001a2894117409988523c746d0406f80de5864075806f12da043a037c0eb00da02646d0806f0aa902660fe8099001d03ae0068f1d00da03740fe800f07963b2c0a995530d52389c4ef949081bb320c60c93ad1b410266af482851d960cb41e5866f02a6554c35491f105f60262037c3cb04a257a479c815304fa108c33b8741111e219cbdf8da12d8636ba023c06f188a0a74152806f008e03740c6806d01d610cc00686c7023e1fbc0c58135001e04fe1058e6f0e9104d639783cb04a2555413581530b6e095208fc121083a3ea4af59555079a228494b40eb9426003433a874f0a121bdc3789621173219446ed88f503c60e0206ec3bf2c66211475c842900a331145cc4047853a0a94037818d008e0374106805081bb0374146811e81bb31bc6d187f710ae28dc0a280aa808f0a741528d5500de06346d88c451b46037402385df174202bc075811faae257a466d40479b6231146d185df145a2e8405780eb067655c418c8cdb05120a14af596dd030a011a075c7f710ae0d8c30440dd854a355410680dd174219d400683fb015e22841668fbd0a121304a6a85670702466a06ec2a5041a20c45d0406f853a01bc0758f1d054a306c69082e9144e06346d18217023e336c18d95732bbe60d43fb87f3074e0eac1d480ab0fc621ac3be880d05524d6406e96a10cee1ab43678db10bbe1f64323411f8796054c60d8677064503ae14e806f031a04d49d6813f01d619dc08f81371a31047e8cb81c90e5e0cb41e5937b2bd21c2432a82d90e0a4ac408f89d881d703ac1e5815281d74eb400786410392346466980850e2a0ba49d68a0d232a5374811873d179a5d5410782cb0756049c4478899099e1f7c409935903a203ac3d087db05064b0c04b81a517310726b14800e827f33f4174806d026e19dc09f873d29ba0e9c0a9800f18ce1994a6a413f8e2a1c4465b960b1a9d04de1748371179904d614e818d17ee04d46099197041a0dc439e888f0fe60d040978a96826b0a742aa8bf706e21cf444a8863127e1cbc1e5818b02a619dc77b824304b210f460a406f853a06341528f1d053a01bc6d18a13108a2bf47f78cd280df04d42148cdb0636306c10b8a2d2ae650343fb80ab10d61cac09f8db1077e37acb0d96230ece13bc0e4867706ea5b0c037827d026d0636152800d190a258c0c68f1d18fa10a4117d72b0459063600682a5190a318462882eb05d22f244b68c7d0aaa08bc006896d18fa0c0463f957b10462254209877d031a2d1a180c22f001a258c12c8a050d6908be006896d18fa258c10695a718fe1554b889789045e0f0c86685710846276c222938c85d70a940068c8506e2021400682a5190a1cf444c88132eaa2f342678c5112ba0f841ed80eb035a0b2c41442a5ae8e4074036429d854a0bac6ab829d02aa3692152c2a51b720bac2c68d5685f30a946dc872905d651dc6ab42a5854a0be46d2830105d661046ab430186e21cf444787f3068204bc58342f985f24eb460e42f9853a31146d242eb810a0be46dc800d160e321c175812f0602348c14e8da51fde0dc4b0c8c450ce253ac39f913d1b6e307410688950dd61bb418e821505d250fc431877f2eaa463c6d6841508b21dd43124301801a321c583812f05f236e41758741111e2e8c3f9800d190e0794344912919b90be658393351afe0034643812f0a3a0bacabf8cdd06361c840f7c1492db65d043fc87b1107a20dc0f742eb960e16142bd8db9266a35fa14ec29d0cda28d417c8db907fa355c1758b07001a1a9c64396ad18390be6006829d1746321c9d68c1d2f7e0a9e18383c0853b003414e8db91b6e321c5d19425041a4eb460e837107f61cf4170888f2eaa214c43384f1063e15746d942a5801a321a14ec70711ae2e8a14dc5572d45097612e829d053e398212ece410536390a11dcf2d200a0a7480c423787de4842114d6a70275080e23c855f040600cc1b382278e0e163a104c8a30692487a101c4790abe57f20d0c6ed1155064e2708202830349d407d932e82e703441de81812dfd04de0c9801d093d048e5de8bb90cf62f02045cf1d02462b6c09b808b1512211c0888b0e8117048c56d8173001a2a240f2808a82e73c745878137163a0834006805f153e05cc1a087f710ae08220b9c00d1e3a2c3c09b81112ad504de54482f71609029e28c866f014e1292091cb050246002459241239512048c587815d1642081c57c8719026e0bdc58e4137862a21ac4549685026e2392091c15d02462a2209bceaf1591048e5908751188a0bdc54f8b1d0e6e081c1748af92b2a1c64564808d9d5e581a045c0af2499022625d81a106fe0692042c25d010a223c045873d0e221654044978904ba0214447808b0e7a1c442ca87130e8246bc0448a0b0afe10d44f8408b810a223c12e808b010a223c12e808d235e2692046c0091315022e38a873c810f199c24d838d0cb102160428089010e022c046828d122e02bc799408d8ac20222042c08d026e05cc04381230fbe022c9618229046e02240429619144612842968c111245023604687df02460974043808b02e651f4961800d12c205741994173927a)) (q (ReplayFast.packedGroup 6 0x4d602882391e7204d2028c00903b6096c028837107321cf4128828106de1554609436f83b600241b8873d275a319c68c425180120034128428186aa0c32028c25b00a20cb4b108ecb07960a0447a87670cee57acaaa859f1e72074c446883b112a1df4004875107321b2c27885d90ae20dbc0238c050a3a44d41bbc3b918290dbe1b782390012096c9d68f1d06ed0e6611c8009001a3c7406e437783a6076c0068d1901ba319c609436f83a608e400481db0e72096c00683f504a3107c628423984b608e4938830d24a6094211cd37507a23ea412d927100a224d406b83d11f52002411c85ba861f0034053cb31168e4eb45cc4051814e00245cc8051061e074c447800d00120cae5a392fd16610c3e0908009014e2e62128c6670d3a14348248343062611d2053d61900122e7c028800903b6096c1b8873d16da319c598405180a2094405342f9afaa00ba053c0a700a2002412d8f3907960cb4af590170ece0ee4bae40a7a6ea01441e8825b24e20ddc7d48009014e035a028c12100120142169c5551731096e17c87230e5a1cac3978009061a4c3c169830f0156096c386832b00da368c20c915b0636336a195c0090ea2115c023430f861a00240068c84861b076c00742d3ac3200243918db500121c8c0068c8500121c8c3978cdb00121c8c3968d7d0e461cac055800905a619e46d842d386361c8c39580ab00121cb4987870d0ea2011c6d8842f0c5d096e2ee85e31b8904c6098825a84773cb411d8f231e69076e78e81da85031da4277876683b70b4c0f2901b050202fc06983c503b616e4ac988b512f21dac94c82f98de24762140c2d303ca0a041df876b0b6e0be2140c1e50502406c2e091570b6e1d8c18780d685a70efcb19830c85030b4c140430d908a00242148b9885f329041f742a983820cfa0e6c72f07a607343b4426b9d5a3a8c3a98ea8830f061c78e8d80830f0aa417c80ab03a6223c429826b030e0c1c5c783fb015e08349b991c31b15061e6c68b8f001a31cc0c38d0f05520be40559425041a074c44c8813112a1df444787f310a601a413542f9abc209aa154c26b0cea155491180aa850b5484a4784db075a0c6c40987fb040a0f6c1ee9571220203a40d782a884d7302478e8d81030e343c142800d18e655fc664826b2ae50a1678e8d81181202ac00693ad18e509ae3f887f3218220341354187850a0e440c38fc1171d061e142800d07222e3c0f28c8b22fe4b5c6bb82fd2e5a0cac0c388d2850b13f40558f1d1b0210a40e9888f25fa1e2c604426b93f635dc0048d91291e0eb49cf952109b60f6c07481af05820d9a126cf8d207e0dbca5a41fd81da13340fe42418d021d442ee835305f20904a8998112b4e431444a869110c61df43e68f372c06132c0768284838b099c0c841198e4205243fe883b224e5a1c2a840b5863644a405a87f10b3e1ff464d87688143150c18640038e66000c12c826a800707141e383c904b25c943338eb30942093491c8607073204640508002838b0f2c1d381c50822074c44c8813111e108cb98815d077a2cdc59e94c316710ef621183bd2c4e0f342da8b7925fa1b8c1e1439585ee0e521e6cd2d2986349a1dec333275a2ea21dcc2591f325e520e2c733020a550c1dc8a53040207120e9c74103a60be421197890e7a1d040e987111f490be63a091af1e8a074e1de91af07820be43a091af233a074a1e0c73d0e221d048d790e8877b1cf40048370810b02143f243ab810a3fc21d4c08522c50e36042951e87030214821437f810a3d021bac0852ff90dce042916086cf0214b71414f810a053a1b1c08506e50d260429164863b02148254301810a473217dc085250d0bae042913e85970214b3f42a9810a509a153c08509f10a9604293d8851b02149aa4285810a4d3a141c0850ee1095604287a28173021405c422f810a1e6a115c0851049083e042918683fb02143d041f9810a22220fbc0850fcd07260428884830b02148a74153830a054c0e481f7042e07e415382f717ed07e67cb8b2c83ef07240fc800d18ca143441192f918c107260a981c903ee17fc036800d18da46bc44788670786177c2438fa31eb600a20fbc1c9030a054c10b84871fd507260c285ff00da0034359888f112a218c0fb8217041e07f40e4420f97fa0c1c1e08b8283fb0614109821710ce177c0fe86a717f507f61a9868b28be431432482c7220e1f2c8c4827e83ef17fc03686b3111e31b41e18c650d1619b42bc41c98bfe01b435385c4830b00340c2815d18c106160c291af031b17c444741858bfe01b40e9812f2271054e0a9820d0bfe01b40068185054e1acc447818d0be22f120c6d3ad149506160a9800d045608342ff806d001a1acc447863d1685054e10681f90bfe01b40068153111e46bc0e9874082a7214c2f8842a828b474c7ff40998e461d440758098823f085caab40eba4e214349ba8ed30686277a04cc29d008e003404c8c83144a1d84af08d7b183215cc10b86e91605026604c95e1001a03ac5e482e9053a003402387072d3e4ed438040eb808e1064075811f10b2216c41b87fb152e160409794950a81047e0238419053a1c8c22b93b52846180c60b8c150bb61ab4bbe94f92246073c275911f27c218dc2ac923d0b96520c54b82670f3103ae023841928420a7204cc06f11d22db2037d4710539) (q (ReplayFast.packedGroup 6 0x38240a58e5d05c21b3436880e1045a011444d921481b702143848ba50e123be2042c0db0de6014410780950e9a474c47380930e1203cc9558e8d02963974164861d1cfe4bcc20380f9020226a4bda847921a63cfc0d38e851bf238f404286830d2a372a07cce8308ae01449558e8d05921c243888e6f0e7a223407c8129045a1864384870b03da060c3408c8d2b4a09bc28f85211bf2039c17d41838e121c2c648826f2b4a37e428f852101ce00fc18e412999ce1a0467140f99d06115c1a98e6f045a09bca2d8df922ce00fc3c291e681e7014410786f30e9a02548e986410a86609c7408659098e0ce427680f31cfd036e3798051041e02543a691d30c82150c06d8e8d06721b0c27684e9098e39fc74080f387f203cc413881881b30ab406c40f39cfe3a0c94e931d08ae5f1473c805301f1036e107809500a2036c44783c081b739bc3a686f30cee196402891d311ce03cc15682ab1c12036c72840f390a639bc3a686f30cee196406c8e09146e036e022826f04c637e472e80db0c3a39fc9798457113a01e206cc6f30e9a15143b68428812b014410787090e161aec746809510820b3472880d9019210c41a981d31cde223c429886701e60f0c10b8263070a09bc72e8df90592516c3e5879310e2382415684b281e7177413e874d0e161a2c33c864d276632842488413042e130c1568c348193032434586791b95036602886bb1d1a1c2406c81291b7503664208e51059a09f43a684311cde074c44788951132214c433877d102603649d992a50826124426182ad01e60e1418b40d98fe6214c38583c31b9e085c6138baf060601a46974095841e014435d8e8d01260b84384870b1cc6025406c83c31b76374c6e795e70e1e5d5461384f1175e20c4651942881b3014438480d9025316c46de40d980a20364321843103a6223c4298605041a4ecc2098867185a044206cc75b1761025602887090e9a1c2c04a868b0bc619e46e58ca1086239bc0e9888f10a6219c97e93b3146e30d4209820d185a6094a7887a6812b398c0288709019210c40e9888f10a6060c09480d9252a0252094c4310e160f0c9d683531cc60b3c0948e5c81b3035c06c80f31c11060e028823303060252119c233176d036616280d701b21e5c51b409580a20252064c6011b8502566d986811b5d024e379874d0126025406380c923ea197c7318e810d7e3a343228a1c841f083c11fc26f1cdd083e107822d9ca209a4737420f82960c4418982ff0e9a1c2c37a820d04ee48441a98e5d1bf2083c742853b0f4e04ec3f7822d2cea5eb2116ce850daa3cfc7468e3d0592038c0ba926c841f0c440a5820d04ee484472e80651bf20d4c11686d51d1a0b24a2d87cd0b92173c7448e3d09b606bc071820e845b60e42c3817d80265f146fc8e832426119c73c414b84c639ba09fc12f002f0eb418d833d0fe6203400b83dc821f0034116406d8be614ba00bc3ad0ffe20344529101224e052c1ed948f2a420b2407485a10751004e009922300260944006817d00da043c09f806d1876005c0368c4d0bfe14f4aca82e90cea2f12087c667078501b609f85ff00da043c009870707262e22087c017047e043c0be8ca4821f005c11f866d021e199c681867b0bbe19d45f2831b0e3655cc3fb87f110d643043b986472cf2146c248859f0b2e33f211fc013047e0946983810e847f19d411f866717fa177c0be843917a908fe0098707042e1cd40be839316ad05f6abf801282a7085c33e40a98d020c8a00bc6750152004c02c80172e5a0f0a00bc01700265b44054867105165cb465e8bfd2b46358a09fc671051502a60548ed5021d02a6363864100260e44b6893a90e4619fc0a14017a826004e009813f001a02a4145843103a6223c4298867002e14f41e1870f1866143c5a14017802604fc054828b02a608fca128111041a0a2c21881d3112a1df4447817d051610c40e98899102622543be888f0fe6214c05780170cea532c08780691a0508fe21893ad03a622543be888f165a2e0c0bec67502361a9c087415380da2e24145843103a6223c429806d1ada4ecc20985df001a509411f85c4827f004c78e813f02fa041478e828b00da04fc009800d02a6199c29c8b7d0696237c59641539e3a04fc009815302f9088e02695dd0349054e19681d31132204c145800d05ee318467e93ad284a0e3c5fb413f9e3a0a2c009855500263c7400bc28b02a6005a054c5ff05750236a29828480270adc5c380a91a0e04fc08782231ae6004c145808d1aaa06243af92f1250a35ac09381d1062a21a44369117102644a41ee8eaf19810236009828b170e044417b8d5480272e1c1118d730152341c09f810f188a0b7c6aa820705ee004c6b587192b2a19ec0468cc082e721a445382a281532e1c02c8c6b027e043c5178cc104a20e9c1df8d730e36005c0548d6b11ca106c45240a980b231ac0548c0104a20efc6b983bb074e28bc660817313da0d5414595730fe24304897859f068d02a65178cc104a20efc6b9871b074e0f5c09f810f188a0a2c12d918d0dc608340548d6a84b70a5c1df8d730e3604fc1d3805918d60c6c08789ed0156096c6b5867b0db252f40f882c32fa609fa12dc30b0be65dda128d1a905fa5bfc0c48d54827f05746aa413581be0a7c1774051826a01440ed8739027e0c3211cc20b1cdd) (ReplayFast.packedGroup 6 0x3a048f291d480b7009473440458cae0802017c02504ba380c6fe82991c01006e284801b005e37e47288e8500b6032a017cdf9002600bc00d8025008a0da413a9819006a275493a8194808b01d40428df90b9e006c0128e691ca238f4adb8e8d008a0b0426d81c91c5501d60178df90b9e006c012836909c6004c0128e691ca209d404e8195096e026c03a8e08813b18c49968035089d02162e48e88805f00bc042801b004a09ec13a82590b9e009411b40958e0e163c2e4861e808b1c1c8ae402f803639446fc80951cfe00fc0428095008a3a1422b8617004a1bcc37880c71cd239c431d95b701ca0afc01782dd00f2027407f87851d12205c27384371d01031e04a848b008902760dd80c6808b025400d801301923a14009801b004a032c6f68def1be60afc033845b1be212a425b8df51bc2134402280df053e02740d681bb1bce17346fb40cb80260094383874d08d2118c73a8e65096e0ae4703829f075d03266f48e4908c6393204acdf91d0a142402dc74d00265eec04a805b018b14ec3d34085803600940428df91cd239447388e8901ca0afc01f81bb0a12004c0628e85018e5eec86a8e7e818b14240128e691bf2006c72882bf0e9a173c71e80c50c7e4bcc2af8e811c56134c0e440c59c7a37e400d8e51007e39fc01780c4818f118c26b8300815b009413a40858e121d3417c85cd004a39a46fc801b1ca2039473880ad1cf2021471e80c501921e343f680c704e9032603c840508ae4c2474240c7804a39a473883d9057e1bdc8bc81351cc6382416a80f503260e7a062c1ad004a39a415f80e51cfe065403c83010f1a136426887ed1d1a3a048bc94491cc502160428df1009637a2056d0d5003639447388e7f0b9a00be6fc803f004a39a415f8e3d035a00bc26884a91d0100be6fc80251cd2039404d83728037009438486f30de21c1c3a6870b1cde00bc02e80950952097c31d80ad01565fac27180c5003607ec32f9827052e0a1c73f8e811bf239a472e806709a2039415e80c70ed239c44788e3d035a0f640c240c79cde00bc12f86f10de6017404a863b015a1c1c05597eb0e161c24062801b09521d340fd865f1bf20abc7048e5d004a39a415e8e7f1d02134491789f31d1238f40d7809b286d0316017805d012a39bc12f87070de21bcc31d80ad01565fac27186f70d76588435f40ad9cde00bc12f86f10de6017404a863b09520094384870b00a202b435d8e7f1d0237e47348e5d1d1a39ac26883f901ca18743b784572b8212dc4218e09052e124c43840ad8de61d34293402f8a12004c10f8e6f002639e46fc97bb1d0a009473480e500c2137c009820d0e121bcc378874d0e16097c72e82bd015a3a3431b92f324e649d498486591d02157c42187651d1213547158297037207dc20c802e815b39740128e690e0e1c2c1018e2b0b9e38f40b588730196022a04ac70908e61e7a049c2bd049e5b9a017c0c90b6236ea012c02f004a1c1c428858f1d090216020803f1c8d00de00987090e9a3a0c6fc84591cf251b44ea8053052100bebcf80371cde09bc04980250e9a1c2c71e8df9005e05c471587a71f320212049c26f004a08b471e8df9007e3a3c4b88e2b03523e647194085822608a201bce6f01fa1bcc37b87070e9a098c1f4820b018a00dc8e9848f012900de13180c50de61bc40ee8085006e18ec22188f4810b098c38383e9041600943788ef7010a098c06281dd04de115c1168df9012600fc36389df05fe145c2638e8301ce13ea042c263018a09bc22b8025045a37e405680850b9e172c7418e89099a583a062c70707d2082c07e86f10dee497c93d837c815b1bcc3a691d307d2014407e86f7012b23d404a828f062d026e3a6870b1bf238f40b8816b0f4e4804715409581a6030c1c5408588463a12017c16b04de37e2012c14b004a1bcc3788095005e1bdc04281ff12f9021601781df010a08fc01780250de61bc46fc863b1cde397471e855f07c6038c71591db1ce100e638487070e9a1c2c29540378de61bc404d402f805e1c1c11c402f805e056406980d1018a0d4c01286f30dee09642de9795039a09bc48181cf038e4b6c83a85d70daa507c8a49285044a60940928037007202b40638e2b1c7a038c0b591691c65031e6f08de71bca22dc6f1402f804a1bcc378802f018e026e06a8790805f009437986f10e1600bc07e825903d21fbc06b8095889618ea017c02504b2558401785d9012a175a017c7090e9a00bc37986f107bd025601282590de61bc42ac863a810b5e94bd74025804a021438487070e9a1c2c73783e307d239c471e8303070a08b4131826f042239746fc808b06b605c471587a702264a2c11440938e0e1aec7ff8e8c804b39bc1378df904d2098c04a8085041e024c37987070e9a1bd40458239004a161c74284412cea05d42b684ab1c7a3a340a290da804b39bc1378263045a0214383808b1bf2004c039823906a600fc72e85430de21bdc3a680251ce20df488381570f961e4c04d87a70a7605c47428e3d0abe173cbe2409b8e165a9404d8e08804b1c1c11c83530e9a1c2c1b58e2b02ce05ac3d38e3d0276078c012810b1c65025610780930e0e498c0c5916d1cde08e413783d3133a05f2042c20f012a0214379805101b210ec6d440d9841e02540428051078222543be86f30e9a474c47380db01b2)))) (q (q (ReplayFast.packedGroup 6 0x39bc003801b04da03dc0e18a290566018405b80510b062a82030ce850b96006a02acaa1025e2f4200dc0510cee1c2c00d859f00aa049c41a94f1033e00fc7cc855b002100ee01d804480b704f43d340558036001c385804502762074089803e808b1d343d3403f9cde001c01286f10dee03bca5b823680771c2c09d401b80a239bc00380250e9a1c2c2eb85d501f6120caee826d009a088c23f82b92b16130c955802f2fda1e9a00ac0070e125eaa003c0070a1a001c01297c6802314ec7424007800e009400d8df91cce021402d8011002a00ec01e80790f0a09d403087090e0e1c2c1068e830d9238f472e8171057a022c02f837f00a220d4a128b108077005404e8007004a006c6fc8e67010a016c00887090e16011401d8e1b02761944104403b8e121d3438586c91c7a1e9c72e8e8d0276227c10487ef249a044c15780a31c56398ca2c816b00f639c446c8e88802b006c741809d1bf20214009805b0022009437986f10e9a1c2c00a86170c6e18ec22182751cba00fc3d3813b0fde07740f18995007500fe38487070e1600f4049835304160794329401580b6001c364809d004a006c6fc8e6700c202140088707002a02b403c87850f1a459c3f6803f1cbe394c15e81ed065e0d4c10583d707ca04d473980c906ea46f42a48e8b1c5a605429d8e86807f009473380790f0e1e4c3c287b7007e38fc02a87d1018d015671f80250e0e1d3438597a100aa1f446ff80f1032e38c408380751caa0acc40882990c82058c02886ba80eb0b642948e5b036a05fa02ac7090e0e1c2c9e0956b088e5f9a01fc0251cce01e43c687ed0f0a018438487070e160af401f805500ea37f4707809b278255acad397e6813703c404791670f6e065c71781070136390416c94490a52392c72781b526a1026e383915103660d4c72283e5041501d615e80251cce1c1c197835304160f5c17782970532079438487070e9a1c2c3298f0f1c2603c4a2485fa80ab01e43c38793084900fe03c87870f261e148b384250e1604ec0cd87071bfa07b4197835304160f9406440158e9a1c2c72e8e8d002a1e1499d80791c1200f400c87a6802b0af403080151d1213341ba9171045639c471981b920a238aa00ac81522ce0af4378874d038648bc2778e7100761e9c01e80790f1a1fb401f835322a20924731801505b25e6ca248e211d02190424a403f83860af438487070e16082c32983d703c20bbc51482971cc61a3c0f8926128ae38aa01dc0250e121bc437b87070e9a1c2c09d889f0412066c3f78113056a4dec16c89890415001e012801104f2026c383870b07ea009400d8df91cce021402d80110e1200ec15e803f07ae0e141f782f306b20e9c3f5831b0f121f349418079000e00f402097b92a5a1c7c3f887fd06c2471c71a8e0d1c7604ec2b38208807f016c00d8011010a37e404d803b0e0e1c2c1fa921106a60cbc7418e3d007e34ec56c818d03a500fe383870b07ea0d4c19782bd00c2004c384814f10e60f6401f8051286250946e5403f8e0e022c0ba85d90b0e36646da851d001222ac6ef403b804a399c72c8e37007e00ec03c87850f1a1e943f687ad1cae1c1c38583f524220d4c1b58e23035605ac4408151011605342ba8713021a44f201fc3d7007601e43c6878f0fda20bc03a82f280771c24385803d007600fc7088dff1c7e04ec02a92850411026e012801b1bf2399c042805b00221c24383870b013a026c1eb838507ca0d64065829701aa395c15f82f30fd61e2499d8079007a031a06ac7090e160af417987eb0f121f34941933b00f2001c01e80c91c1e3864347835b23ee382a065c0251cce1d3417a87eb0f121f3499d8079000e00f406387a701931c2c09d91ff033637eca2b8e04818f1c2c6ff80191c21026e0128011013609d2056c70b007a00ec01f8e0f003237f204dc0111cba0274012801b1bf2399c042805b057a02b417887eb0f121f3404d8fe8815b016c04e8df9010a1c2438582970d1e1c1c1fa820d0e9a02b49d688a3161a04bc3d340ad8e0e1c2c1fa87091b9202b406396e701261e1408f91670bc25ee2063c03d00823f3a056c7090e0e372438583f5146e216c3fd979706810276012801104f1026e1a99210810b37e400d8e8321060116056801180363a0c0128df9008a1bdc3a6870b013a021404d80b7216e0d4c1c2836906da0e7c7348e511ce238ac14f81b71c12015409587a707fe004205bc0251cd2394414c8e628137021404e80251bf2011404d90b706d20db4012801b1cce01847348e511ce238ac01f82bf036e0bac746944902fa3a0422b84c90601026e04e8025003637e473380451cd23944731809b08ae5f140be92f31d1a464c740409b804a02746fc8e510036399c94187850faa00947348e510496398a042c09d004a09ea03ac0b709ed01166fc80250036011402d86170e9a3a0c04d8e8d0c6239fcbe280851cde097c03a409b8de61bc433b809b0c69011602d801b1bf201143188e831d1a026e04d8e51013b097c737409b8d920b0404d845708ce39e4bd490851c11026e01f96e70f1e20bc8ee4045804a006c6fc8e6704a6016c30b87090e163a0c73f95b72f8a0214265867708265cfc94f8e51007e5b9c3c28787102e1f1421b8e81096201147318f2710224c041104085af8a1224009407585723944258803f2dce) (q (ReplayFast.packedGroup 6 0xa74c089695296a369a02dc04f007200fc025800f03a6226440988950efa003462883c31792589c05e82e92d020e9c63f8055ad2a19dcb50829c80a710ac63e404f809e0034641404f807e00e4025833701ba36bc00781d3111a430444a8863111e219c1a9804f041a465c02894b500260a746d4878112f65944345945f2b7e134c8a890c503765f242d1404f807e00e40258daf001e074c44690c1111e219c3f9833b0dd60c640278da925c629bc14e404f800e00e401f804b001e074c44787f306760c6419b80dd144a17ac1268410808b014414e403f807e012c78e800d0072076c14e8045235e0c64196888f08521fcc6698c7d1b3a367c3df8470807f3c7401c803f0097001c8ec403f800e3a5c21481db053a008c0f28d9f239200fa022cf1d0072076c14e802303ca46bc447888d0d12219c86084291b3a4b8c6cf403fa492368201cc0070046235c78e8da2805f0eb43f887f321822034a4792af07b9009e20c8012804729fc017812f0072008c013837100262e64b0c9099274e160c5cf8491173653aca35820d28ce2e7201cc00d168e001c01381210046011caf38b3103a6226440988950efa223c3f98039025e0d0419e8675041a0c649f6846b173e046c5ce4027807e2e8401180470026009c0068b4716da2cc40228b9f2c320e1c2c58b9916b6054c5c540458046011c009974517361c5c0138b6d0d020ba4405838716b500feaf08ba08047008c0068b4717420dc42c2873f111e20cc01f812f29d644f410686ed0a821064a5a8b98807f2e6c0118ba106e200342c2873f112a1df45a3812f29d644ec10686ed0efe104c20c8b992c3219c43098b9f087e2e72011d33500462e2c2bd802708ae00fc3578b9b085e41bc22893f4807f4824011c589171600bc097857100722454011957f16b60c6c00b9129053a04643f84039804e2db201bc0e903ed009e003803f005e00e401380371742074c44690c1111e219c0ed829d065a294c1d292491e3a09f4022952725c63672022cc192bce368201fc027020a2e7201dc007219100e63c58026806f504c013c037004e2e8201bc00724060b4a013c96928f2004c2b8802f006e3c745ad8a7f025e1474b6d87f9173220dc013403792d216245c5402f801a2d1a012cd752c3235ea00ec00d1921006e404884b04aa0a94032835c80332f6c65582e900320034620801b074e0e8413e839f06321c3c39e913b111e049c3ef95f10345006e655846517b500660c48cd2802b03a40d781f6802317dc08840078dea1d343788007003215c400a801b08f600bc00a80070036004423d801c803700642b8801b004a1c2c09d874d00761762012c007002a11dc00c85710de21d3437a8025005f15ac29d805a804b001c00a801108ee0076adb80190e0e363cbf582671cdd005600380152fc6006e00c874d018900567378011000e1bcc378801b002a099c31b401b8026006473f845f1d05006600880250e9a1b6c00c8e85000e39bc136800708fa120422b80111d1a001c73f8e791ca2099c2be8e5c80330064008800700e21c1c3a6870b1d0a01342c7916d0abe56dc7468e7f1cde09b401b921b0b9e1e9c0d2868680333a1400c801b0b92007422b85cb002200947468e2b1cd23a0c73f8e3d00c606ac16091dd01da132c4178254803b0044012800700263a347158e691d0639fc16084cf00c61b2407684591cf2438471e81ab054d006e00c80070e9a11f4a41978d0b9212f200cc011000e1bcc38380191cde3a1424180950b1e099c83a8180803300642e88011000e1bcc378801b044e187c00a8637089602ec2eb825904ae099c47a8038802b00543a692f30979006e003847d1cfd0066737842d002256dc30f800704ce5fac0c38e2b0a9a3a22008c0071cde09b400e8007002200943a684830dc2120423e8e6f0032006c37986f10e0e1c2c92e802f02c602dca2484bc805f0074003801109060064383848100361c2ca14956a8023004400cc0191d0a001c00e848309021d34022870b027a04ec017803b83361312017c03f0bad00662b8801d000e0094383874d0e16006415c804502761414040803b181e0774017895f1452174201dc01d000e1c2c0408e6f04ce2074089803102761fbca98804f004a15c437886f7064a23641be91a924210066383801b0116001c3a6870b0f4e006409e8e3d02da38aa00ec01d0036001c383870b0c4655ac01d401d803639bc00380250e0e1d3438580f704da43cc041804d003e014c15c804502c600bc16c82950cae130a00dce6f000e00943a6870b00a2006c136801d009643cc02682b91c1239a472887a7053e0152025c0071cde006c00e807f04ce018402880250de61bc43a68e8900ea1b84ad48e85009611f4738863b24421aec870808680eb014400386f10dea43ac23d8e850aca3d1200ece6f003619dc03a8783228e0074025c1bb000e09b401282671d0a39a47288e5d21c2120c23e82bf00ca07b473c8e831cfe012c07684cd03fa0fcc1179159050646f4a2d81031c560d4c8fb401d8cee39bc03a9147000e006c13680f70106013400e826700f247dc0128e091cd2394472e8ef51c5501e6012835306f501d603080070cee1d342b891af112a1df42e880752fc6031203ac571000e1bc438386f50ba213c4289847b0aca1b2c1a240618cee167c41a80250e9a) (ReplayFast.packedGroup 6 0x172c2c495e1001255fcc23807d0cce0084026826f04da00d44ea8295013900d69f0800d0e460024af0940b0b1a162404780070b6e172c03b80eb2afe611c91585b901ae01f4333802104ce09b4137804d0276004c3d790ef094e54eca8e8035223218ec14a876301263c9c1bc8099166e19e459a407d8b960084026807d0802131203bd40b000e172c047858d0b12002433893e12afe611c03b804d04da519c2054077801a008609d8350800f3c7439180eb27c255fc4cd957d0e461da4047940b0b1a004c2c495e1001200340108fad2456175c1a18f1f21c2020c12f88cd000e275403b98132efa47b414a97ed11fa3c9a041cf5304ea100c0414021a81655f43918769011e16340098589001a00842eb81e30fde02448f6804d0f2a3b82010d40b2afa023c2c680130b125784391800d013e2ed477086332bfa18c40108843031e02c204fd40b011e16342c4877b27c21c8c3b4808f026646842eb4091932a590425f408f811e502c006813b0b92266c39187690b9e0f3c9b285c0811f1c8ca0585c9013e266c3b485cf0122023c8054091833a481c04885c0813f1c8ca0585c90ed2173c2c493e1117e027c1ff81bc813f502c39185c90ed255f4271899b0b1a02ec07d83cf01ad02767938b3080bb0174a368675052101ae0358eaa813748c4770409997262d8c0508bb081270ac402f809304e602560cc8a9881274f0427f97e72b465fb2046c66d07f900465678011002600346278f1d1a1a56cc10b808c802300346278f1d1a1a0044ba2957f030e329cad1808d80762f9a008cd1516d63c7468680511a2e008c0ae82f71a260044688408ba012008a043d745030d001e0038130810b001c3424083800e0d92040c00711ad01fe003930480f7001c4c04079800e478a03ac0072c3901c6003924880c3001c2574059800e1d3a027c721304100660038019001d009601284ac803300649828ce2808b0144022888f0fe6003c19b804f00aa018414b8059008a2264409888d0ffa430456088dd22be2b4ca47808d2c9e0d5c15e83aa80c3014402a8337008a223c3f9804f1132204c44690c100c22b0446e915f15322b4ca4783db228e4cdc0d782e705c601be26d83a880c3003c02cc051008a223c3f996db05ee334a02ac05100c100960098059004a00ec21481db00aa01866738fef16210156214857f03b6011444787f3009e01545609445024e079402dd3f7004501562bf80230852076c022888f0fe6013c01cc0070e1e04bc92482f70071013e9e0912916b901168988f9e807f001c3a781e5011100e62148739288a44eca758bdb06b23384375856e804b001c02c8ed5085232340ed8c91004a07948e48700804b01642148b4880473c740038039004a346446b80228073001c01c8969004616242b8804500b200fc009806f11ae3c7463e8cd31aea2bf4b64831b2a9a04bc0f740478dce004a022c0390b1600e40278025007216344b48ad100721d2c00680390b1a25a40128c511a165d140228457008e1d441c48ca90a220c6c0a4805b0a265fbca6380550891016e0128d1b0ea200e468f8681306a3f8c5f497530d750116012803928f23462012c00d004a011478e8c7c808b0114011804b0221015604f948c804b01d40128f1d00e1009601c805500ea018402d83ad025e5b6c3dc87f3005e01944068589002e0f6c174802480eb018402d80550072085c03d807f2b66004c2c6807925fe01d203fc03900c2085c02a974500fd01ee01c8061042e015403d858d00ff56cc009407b80aa016c0308217007201e4ad98013070e144c415898d1eae254ca484079805e55ca03ac06100b633640548cd480e300fc669406986360eb43fa406180b6011401f8bd91272015401c9335027e301202dcf1d00720a7404c803f19a600e414e80991426015439180470ec204bc2c08d752a9a02d202ac03900aa0a7404c8f1d15f90156022802300aa19040888055008a2a5c01f8afd157e5864b778b0280ab012c580405381d20d9a027c58d02a90116af08038807f55fc01cc00724920114622804f008a00e401f804b001e074c447886710a6008c00683c300a647e463e404f807201440118045007200fc025800f03a6223c4338853053a1c3c0278daf063e3682027c039053a1c3c01f8023008a012c00781d31132204c44a877d111e1fcc4298891009e01546cf9425041a01a202ac03f009600e400781d30046011414e870f111a430444a877d2d2a598447282e109e20e9c299404f9a32347433d832d02e5011601c804b009e016c0228055182e018414e80712d290186028803880ab00e401f800f03a6226440988950efa4eb468c8d9f2c4e02f41748137074e01546ce404580720184022804b009e00e403c80752d2901e601c803f001e074c44c8813111e1f7c68e8c172c4e18b485a407580721c3c01f804b001e074c44787f300b6013c44690c110ce01c41748d1d0676239419686eb074e0e6c1ce407180721c3c01f800f03a6223486088950efa223c4338be91272305c17282ed11ca5984b0a832d074e0ec4266836725c60e7c2a1837680c300e4027804b007e003c0e9888d218222543be888f10ce0834028829d0e1e0184a5a9197002601c45f48939182e1de460a82e505da2394b0a84f311f20ec41b3407185d20a6468e96511a35018601c820d00a2))) (q (ReplayFast.packedGroup 6 0xa082c7270005040e3928002820300845aa40ff8042349a008c021002103ee01089c481f3008469440f580420f52079c02103d103c60108ad281df008453c40ed80422b62075c02118b1039e0108c5281c3008469a40df804230e206ec0211955036e3a3800281b300845f540d780422a4206ac02117dd032e01089cc810f000c99a80868193163400140c7804223b2062c00304da0712061c00304c609a40c840c1b02a316c2eb40bda66a000a04dc00307124a2cc0a809a817700844de85c680db01b400140b7a6c2000a05ad81d000502c6001858d2e8a030c28a8fe680ef43bc226840900ed02b6abf800281570e2400140218042000a042c507010902a6018868f025901d637f8074814b029477e80731e05029e84e806f1e0d029602a806b211102160429070814700941cf40a18a0e5d6c82c805520b9027e28e87190ee502160428eee8033009400c403586361c6c89640038006016401d866700690276012802281370a6c00c40919e963a6c0358f4c804351e41c8800d0122008402c409980de3fdc7478fba81230e440068091012f04ec7bc40919daa024400680a1000e5b44bf38391012e1a1c3698099074e488c1f582e10d9a21dc429809b278219940a1409b804e508a04cc091001a026405096d12fce025c369800729e21a1c38b809b09fe0e440f3875711521df436682e11d32090c0f54099812202641c896d1000e0034a7897e70e2e3cc41f883ed0d0e1b4c17083a710f5026e048800d118625a42c4810e813302440014097801a0244a3c80a08127068488d409180b20244184804b00690246006839128f20082047c83f114d022e0068c54810b01ac83b407d8b1e0d3c3a3401388da004a03cc46f002501ce22c801280df1174009406b88c2004a02ac467002501460398012808b160400940398af6004a019c42f0025008e2cd8022804b0624011401787ce0aa2004c4df24e5000e01d80331e3a000c05380a30012057404f801700d6021401280a9064500960198f1d0006005c05380a302ba027c035808505d2085c004802513c6199c25085ef00aa00e40098509220a0cc426084130182025c76696bd04fa1bac1504039a346137433b929b0149005e0198f1d0006029c10b804b002e3c74001803326f20142019c00d00dd0096051800900f9005e022802500f200cc04c871b0072027400b808b00460624103811102ba000c04d82e90eee202c9ff80a50cee167c9d392d10b361bec0fa4033802e188401140178066026401c8023001a0f0c04e802500f20244103808f169a005a019c09300460624196900907460f1c14485a509324a1488989128007000c01940a98006048a053c0031675029600180aa8147000c5d040a1800655aa04fc003177902760018d368137000c6ec4099800633c2049c00314c902460018a5e811f000c6ca408b800630ba042c00316ed01f60018bc080f3000c6ee406f80062d4202ac003172901460018b648073000c5dc8309007101160018bb88073000c5dc80358006044478e8032804b000c0048db08033166401140038076000a007c0e9058201ba001cf1d001e0034001807900fa009400c81e5069a3e9c01a8045158200e40114045a262223c3f98083225100d6007805100062c4467398051b11006603e800f00060154007800300fa01e400c831b008a14ec01a407d801e01e403e812f024e074c44c881300a20034517869b1e26008a041c12700b501f60e9888f0fe6003c03c833d06320e540114079800601e42c18a8080f3003c001800d27820144a228b99175a2a04387913116662d74a769617112a1bac376877d02ba1dfc5d484130ade2e9c0829105118a2dba007c00d0006003c78e8b48801f3c74038805100060074025800d06660f0c33d9695218a0b841d391a90116003a001c03b000501de2cb802280d70e140e540038102014400185ff061d000e001812103a6223c4338853065a4a2403c84910bb605744f1860500d62cf459b8eb5167101ae09081d3111e1ce497e84850b5215bc0068b52800701dc03e800d02420cb4011800300d501f603b800d0242074c44792fd065a17fc19980a700062d4c1208b4a80ef04840e9888f04320574195406b82422cf459a8241167100fe86b8022806b1c3c89d402192d2004c0f2901b007e4b5c8bf84b90c46008416885c08067368c5d58207006600246e640339b0e00cc6958719006a0e9c1d6900919c900d60c48a45006a167ca4492d10e060e7c16b806b094623d4190406ba9161244a44827d031200346e290f7297e372201aca45031200cc695800d191e1d6445288ad0fe6219c40983dd03a2067c0939129067a3394375831920120e8c13e80351eea128c2d58a331b8900d60c491128067012c006830903ca045c6d140218bae162422b800700661f5c770800d0e865e3491884eb081254c403583ff00be55fc042802129e213fc01a8305075a0e44a704035839e0e5c912403388ae4704019809a80430c9c6089531221a067a003c007004200243919016800f0084a05808f0b1a001c2e58013001a00d43118ee104624c2201ad40b000e172c00680768043502c047858d2456001c2e585b70b72002400680d7004200d403bc089244500d605284bf034a0454a98866721d900869f0940b001a01dc047858d2456001c2dc85b701ae) (q (ReplayFast.packedGroup 6 0x7c3fe85ed251e03ec18d951503ae03b40098011020a01ea009c3530c2e19dc2a191270292013c22a87530c3a3f6c95c90b280170334ab840018d161a04000800b06361fc488b87fd00924402005d6192ae20834a3396db16350006000831b0d2a1a0434b87170cee002c0328619048a004c8c88049222e2184894805127fe5b6c2a5813880a3000433b87170d2e1a0434a800b0092445cab8821500ca1864122801323220c6c430851b22520b8402893fb0b3e00648248ba880a306ac8d683630701012638b86970d2a00040328619048a004c8c883ad101e229c1ee83db291e0b9c0d7831b009244a43f887730a960d9a024c1650751004e1d6831b0ffe081440087f3110622b4407957122520424a4783dd07b608540d782e705960d2442485230b45002e1d6831b22021ffc40087f3101e0f6c17090492db62c32000c68b0d0219dc000800b01f21ed406c400bac32038463780d480030c6c34086970e2e0eb400980630002002c059975121ea2004110880f0f8e3ca41ed40138cee1a04345806700c204141d6831b0d2a1a5c38b80152202464430c82450c3a0504035859f037200dc406880f0fe6220c410833d2ae2146c0848049044215a43e185710b0e1e94115828d1d8e01441fb8012806f0f7401b83da80cf0c6c34586950d021a5c38b867700ce01a2035d3fb006e4ffa033d619075a1ed454c894100cd01a61d6806900d631bc54e894b00cd01ae1d68a3b00ce2c32034c3ad1636296c033c015224d01860308d93181a31bc6c24061ac321ed4603405d80220eb418d868b0d0219dc03083db101a1fcc19e8067025e0172033c12f15ed018600887170d2e1a0434a83ad2b460184032801523221a2c170803700d208340338d931df63032033c69500221c5c1d695a30d2e1a040308065002a464401b93fb037207dc072831b07ba20343f9833d05c201a4106893705d6203c410861d0d1619dc02e8169011a01e201bc1ab006d00561028801115a203c3ac83dd002a0f6a030c5dd06360eb438b803506be091c0d788031002218c407862507b6019c01b405dac321d44008800d0f6a001457a8af1152a198c10b86de8047031401140598186008a02bc09b0045011e0858022808709bc011402b809600aa020cf8300b23aaa015c023015604540218125000e01342e7810302460104015922b28da4384094810f0b9601dc05380c100c23b4cb1e804700ae2722023c00d008e0174b9f40618046040c08a80430082048c094810f0b9601dc003812504c603f431c863b01e648dc37f85f503aa3d82023c023000e02ac0068ed30d8200ec09d8295008e00c41398f83012256f4135805980d63e02026c1c101e9011e09d8f252fda3df2015c0230206045402181230b9e04a408785cb00ee04940158267234203dc76d8a0f073d010e08a85cf008e50a4011804703ba04542e7810f0206048c00380ab008643bc015811904ce18e431d8edb00e9010e0218114808f045403080438b960272020c5eb308604540878671084204da01ec5dd0082084c10d80e9007a085c1d6831b0e36010c0329751084e1ffc29b8882808703a402081af063607dc05c94530f82229445381d90fe620041c1403d835e0c6c38d84db2a42229445387f311062004894919102ca00f2020c5dd075a0c6c38d96c7291e446c9af93fb0426086c45281ab01d21fcc89491ad007b0d8c843400f80d25b1c87a8d3f279a06bc031800e8057029404a4023816a044c064802b026a5864011800d01b60414272816102be02a406883070d7900ae089810f00460584069815f01b6040c0689743017e00f435e802b025900f605b8113004603242724023826a010405b81130192001c011869308a604ac0508ee28047044c0068023008e001c02080b70192010c0268059093a3b9c82d803d024204f47478ff680b30034011813b000e483419481210279013602180470082008c08980b70192001c0068fbb1f6e1274090813d2419010e089800d0046011c27f800729e2010405b80c9009a40c402180591f85010e01181130192001c0218fba809b013400690b704c2099411d82b12fd9010e026905b1e760484021813d1fee05943de4059afce1274019861d02ca42840084047801a008c04b4041801a008c09d80071ef200c6a7884ff075a0082011c0730046044c01885cf001a022402c4023826a02dc0898073004604fc06d86f9264e044c06480470a1a044c06480470b9202940428eef0082026209fc0c9001225d2042c0b7022603240038ff51f72418c834854d0d1a061c578908b15ed01f609584528047044c2e785cb00e602dc064807d032e011c877802280fb044c2e78073016e03243bd804680e7044c064804d001a01cc870850480e7044c06480b7026a1a4c026800d0a0a173c83b906b00e641c2018c113016e032403e8084805b12d402c401f806200b400f81b10526196a053c1032cdd0256053908e8043008411e4003812a000a045c0210115001e0038002811b0234001413d804249ea09bcc75000504d69c4800282670664001413180420cfa096c0210f9d04ae01089bc8253008461841258042567a091d477000504860108a20823f4e4c001411bae8a000a08cc0212e11045e2c58002822b48240014113a1ba000a087c5890005043688f800282171d0c00141078e52) (ReplayFast.packedGroup 6 0x711e3a00240038001000a000c0408b10800b020407840038002003402f8009000a000c0408001015a2b02001c3ad0076000caef804b15325bbc58540058012001c000800d00be2c8c00280ad158d001658680ed000a049c00580af004a068a005cb0d01da2a7410b800e800b0eb489487b90fe21fcc86087fd101a5484a47919107b60f7400284db058206e4074838d0036552434c40098002003402f800701de2a2c5438a81015a29dc1d695df026500060068009025e0002004c0bd0012001c000800b015a00c40408f1d1881002e0048001024e001c1a98031037e004c0058c7b0292004464b805b002a03247ef4015806613d47ed85cf0d26141c7ee8ebf00aa3f52008c00706a600240008031024e0062005c00700120d4c0008031037e0e9c09383ad0022005400b81230016022c00cc02b00b5005e37e80a28027004c1d680168013000429d8008802f15dc00840138aee31ea004c007002602f400c81230df6002437e835301620074015801f0256005c026813d0382244c91082db01760082004c00919410086064835318b600ac8578fdf2162414c823903b09b6052400a81470f760bb41748660803f0064064801d00260d4c05e8c5b03a2001c7e48149002a31ec63b8547010d007608f80198002049c0228019003a016c369401d808a00640038001003a020ca78401d802600740a480bd008a00641a98001024e024c2cf811d0bae002c02d97e70042007c9e08027005a3f5200fc12700465ffc02c823505d25fb200ec0bd008a006400983530002049c5a2811d0c460ffa00cc0bd00260d4c62d802b000e006464b8c7b029200cc7e6807d1fb500660038013017a00ac00c801d009616ca00ec02b03a20074853808a803b0d4c62d81d1003a151c008401d8292002a00ccca1192a31dc00280330292023c9a54013800e000405e803b015a2f0c6238c4b01be13fc1748012800300ec00c8f1d000200346468081169d00660068001000e006405e8123020e00742bb8c7b010e004400f8c3c803b048c08380c9017a3e14ba48fdf002a00740a48c7b010e007e0b78bc6803b046c6258bc318860014067811e803302b40038019025a04c40638043001a3c7400080bd02c2007c00e80e71882142c638401f817a0114013801f1f0a3dfc1ff92a10b9e010200fc0810275006678e800d015a00040038019003a039c6208bcb0e360eb4b7782e92c0e0f0c3bb8677191202f4333806c80330114000800d015a3c7400f8fad1eda3e1402b80bd00323d4200fc02700023dfc82780bd001a02b4ba48fd50033005417483b6802b003405680df02920042005c617000a00cc7f185631fb5002600580ea800302b40048001017a00442bb803b0202012c78e802901b9002601d80bd0002002405680150aee2d6200ac33702762ca45ac89070a3a047400a8b5d007e19ca00ac21702b6565c013811b16bd00260568009002a0064174803b017a000419b8013804a012c0888f1d19c25b2433d9607074e004c051401980760004056804b02223c745ed4015800202b401d8b630096044478e8ce280271c0c37e8335003204342e596a68013001c00080ad16ce020478e8ce68003001c18d80010012032c05e801102921c8428e85772e821ec43ff883d02ee05e4893804f0aa2154c0d780e3058e135c0bd8254801300243f896da80131c6c000831b0ffa20ec00480bd0022027c0a49127009e1474ba08551076a0ecc0f985530f62168430d817702f2038c0fc4009800215dc0094001a2521fc43f987fd101a0004004800722521fc40008577008a14c405e8123010e5ecc37c98431b1100268c883ad0439000689487f9106e1fc43fe831b000e02f400085410dca1474ba88009172e020400f4009a2521fcc40687f10ffa43048c887b9291e54841d6814709b60b241ed805307b9000605e91290fe243043fd831b000e104c29a8009008e03240138015005e1ee438d952104861bbc33b80010bb618dc0c3402f817a001c00fcf1d1b1100563fc87b30fe220ec0a487210aa601bc0bc4009817a44a43f88353005e144408681030df209c405e8187264e5ecc6c44005800a02b400480010d161a041aa8cee800b000405686810012338c002803b17bd001600085dd015a1a04004866b000a2b1a004c00d0d16002433b87b52c3202b4000868b00fe2b14670933317ba0016097840c8003003400280010d0203ac345800980fe0f0a002c0bd000200343a88005002a0eb434086171ff631dc0a480390066024c41f859f101e0f740e885d50bae015c0048fda802b000400686810cee02f440281230df6002e3a8800518ee15dc28e8b4f2e42167c00c40018002002c02485dd06361c5cbd9915b0fe214fc894400b803e019400580010bba0c6c34a86810d2e1c5c1d68015232201ac01b880d1106152c05e805c803f000418d8697003e0eb488080350ffe20043f9880f2ae200f41ed401f80020c6c38b801f0026009c3aa401f8002177418d8717003e0d7c3ff888300931474009401f8002002c2ee831b0d161a0438b8677003e045c008851d11061ffc02787b501ad007e1d380e129b20352005d5a300031a2c3408001001603e403f80fe802702f4008400b80021a04345961901c219dc332800b0fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38386 : (runProg 6 (evenMask 217) (s38386,get4 s38386 0) p38386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h76 h84 h93 h94 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7461,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4606,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5256,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,Z6054,Z2570,Z2570⟩⟩,⟨⟨(R u84 Z186 84),Z3833,(R (R Z7796 u52 52) u116 116),(R u84 Z186 84)⟩,⟨Z1046,(R (R Z4745 u14 14) u76 76),Z1046,Z1046⟩,⟨Z1859,(R Z5393 u45 45),Z1859,Z1859⟩,⟨Z2830,(R (R Z6666 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z370 71),(R Z4060 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R (R Z4879 u45 45) u76 76),Z1217,Z1217⟩,⟨(R u102 Z2059 102),Z5593,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2962 121),Z6865,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4322,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1422 84),(R Z4997 u14 14),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u42 Z2257 42),Z5802,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3339,(R (R Z7156 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3654,Z7541,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4638 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1744 102),Z5299,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2634 u52 52),Z6174,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z286 102),Z3880,Z7829,(R u102 Z286 102)⟩,⟨(R Z1097 u30 30),(R Z4783 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1905 102),Z5416,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,(R Z6738 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4107 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),(R Z4901 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5630 u45 45),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z3034 57),Z6929,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4363,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5034 u14 14) u45 45),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2418,(R Z5825 u45 45),Z2418,Z2418⟩,⟨Z3388,Z7208,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7634,(R u1 Z39 1)⟩,⟨Z915,Z4686,Z915,Z915⟩,⟨Z1796,Z5321,Z1796,Z1796⟩,⟨Z2719,Z6354,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3975 u14 14) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z4807 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5452,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2875,Z6780,Z2875,Z2875⟩⟩,⟨⟨Z493,Z4229,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4939 u14 14),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5674,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7032 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4458,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,(R Z5056 u14 14),Z1586,Z1586⟩,⟨Z2441,Z5856,Z2441,Z2441⟩,⟨Z3472,(R Z7254 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4714,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z5355 u45 45),Z1825,Z1825⟩,⟨(R Z2771 u125 125),Z6450,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4027 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z4841 u45 45) u76 76),Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z5495,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6837 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4283 u45 45),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1364 u28 28),(R Z4962 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨Z3256,(R Z7097 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z798,Z4494,Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5220,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z5954,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3530,(R (R Z7290 u52 52) u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7469,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4618,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6094 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z4749 u14 14) u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1867 u116 116),Z5403,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2834,(R (R Z6702 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z396 1),(R Z4070 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R Z4889 u76 76),Z1222,Z1222⟩,⟨(R u112 (R u102 Z2067 102) 112),Z5597,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6879 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4338 u45 45),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1429 84),(R Z5001 u14 14),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 Z2274 112),Z5806,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3353,(R (R Z7172 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4642 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1757 102),Z5304,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2652,Z6210,Z2652,Z2652⟩⟩,⟨⟨Z290,Z3884,(R (R Z7844 u52 52) u116 116),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4790 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),(R Z5435 u45 45),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩⟩,⟨⟨(R u42 Z444 42),(R Z4118 u14 14),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u121 Z1270 121),(R Z4922 u14 14),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5640,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),Z6964,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4434,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R Z5044 u14 14),Z1558,Z1558⟩,⟨(R u112 Z2428 112),(R Z5829 u45 45),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3425,Z7222,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R (R Z7687 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4691,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,Z5325,Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6374,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3988 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z4811 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z5476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R (R Z6791 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z503,Z4239,Z503,Z503⟩,⟨Z1328,(R Z4946 u14 14),Z1328,Z1328⟩,⟨Z2198,Z5678,Z2198,Z2198⟩,⟨(R Z3120 u128 128),(R Z7043 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4462,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),(R Z5200 u45 45),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u112 Z2485 112),Z5860,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z7261,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R Z7745 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),Z4722,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1833,Z5360,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R (R Z6526 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4034 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z4846 u76 76),Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z5499,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6843 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,Z4295,Z550,Z550⟩,⟨Z1372,(R Z4979 u14 14),Z1372,Z1372⟩,⟨Z2238,Z5702,Z2238,Z2238⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7108 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z805 u76 76),Z4504,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1649,(R Z5239 u45 45),Z1649,Z1649⟩,⟨(R u57 Z2525 57),Z5974,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3546,(R Z7413 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R (R Z7488 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z871,(R Z4627 u45 45),Z871,Z871⟩,⟨Z1706,Z5284,Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6118,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R (R Z7813 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z4771 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨Z2839,Z6716,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z404 1),(R Z4076 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1226 84),(R Z4893 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2072 102),Z5621,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3020 57),Z6901,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4346,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1438 84),(R Z5025 u14 14),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,Z5810,Z2334,Z2334⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z4646 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,Z5309,Z1779,Z1779⟩,⟨Z2658,Z6242,Z2658,Z2658⟩⟩,⟨⟨Z294,(R Z3899 u14 14),(R (R Z7851 u52 52) u116 116),Z294⟩,⟨(R Z1123 u94 94),(R Z4795 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z1957 102),Z5440,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2864,Z6751,Z2864,Z2864⟩⟩,⟨⟨(R u42 Z460 42),Z4203,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 Z1277 121),(R (R Z4929 u14 14) u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5645,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4439 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,(R Z5048 u14 14),Z1563,Z1563⟩,⟨(R u112 Z2432 112),(R Z5833 u45 45),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7241,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R (R Z7716 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z4702,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1815,(R Z5344 u45 45),Z1815,Z1815⟩,⟨Z2752,(R (R Z6394 u52 52) u116 116),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z330 71),(R Z4001 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z4830 u45 45) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z5480,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6808 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4254,Z518,Z518⟩,⟨(R Z1340 u94 94),(R Z4950 u14 14),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2212,(R Z5683 u45 45),Z2212,Z2212⟩,⟨Z3211,(R (R Z7051 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z758,Z4467,Z758,Z758⟩,⟨Z1597,Z5207,Z1597,Z1597⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z5864,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3824,(R (R (R Z7752 u28 28) u52 52) u116 116),Z141⟩,⟨(R u84 Z1017 84),Z4731,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u52 52),Z5384,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6594 u52 52) u116 116),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4042 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R Z4870 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z5504,Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R Z6847 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z557,Z4303,Z557,Z557⟩,⟨Z1384,(R Z4986 u14 14),Z1384,Z1384⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),Z4511,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5245,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z5998,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z7440,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7512 u28 28),(R u65 Z19 65)⟩,⟨Z883,(R Z4632 u45 45),Z883,Z883⟩,⟨(R u42 Z1726 42),(R Z5289 u45 45),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2626,Z6134,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u14 14),Z3864,Z7823,(R Z268 u14 14)⟩,⟨Z1077,(R Z4778 u76 76),Z1077,Z1077⟩,⟨(R u102 Z1899 102),Z5412,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2848,Z6723,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R Z4098 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z4897 u76 76),Z1235,Z1235⟩,⟨(R u112 Z2076 112),(R Z5626 u45 45),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3030 57),(R (R Z6915 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z683,Z4354,Z683,Z683⟩,⟨(R u93 Z1487 93),(R (R Z5030 u14 14) u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5814,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,Z7198,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7624,Z35⟩,⟨Z907,Z4679,Z907,Z907⟩,⟨Z1791,Z5314,Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z6314,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3955,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R Z4800 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z1966 102),Z5448,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2869,Z6755,Z2869,Z2869⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4221 u45 45),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1296,(R Z4934 u14 14),Z1296,Z1296⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5649,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3071,(R (R Z6990 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z723 7),Z4450,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1580 93),(R Z5052 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u112 Z2437 112),(R Z5837 u45 45),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,(R Z7249 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4707,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,Z5349,Z1819,Z1819⟩,⟨(R Z2766 u125 125),Z6430,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,(R (R Z4018 u45 45) u76 76),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z4835 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z5485 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z6816 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z538,Z4267,Z538,Z538⟩,⟨Z1355,(R Z4957 u14 14),Z1355,Z1355⟩,⟨Z2220,Z5693,Z2220,Z2220⟩,⟨(R (R Z3234 u61 61) u64 64),Z7078,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4482 u45 45),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1614,(R Z5214 u45 45),Z1614,Z1614⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z5869,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3521,Z7275,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4738 u14 14) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1849,Z5388,Z1849,Z1849⟩,⟨Z2826,(R (R Z6622 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),(R Z4054 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R Z4874 u76 76),Z1210,Z1210⟩,⟨(R (R Z2054 u38 38) u48 48),Z5508,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u121 Z2955 121),Z6859,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4310,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1391,(R Z4990 u14 14),Z1391,Z1391⟩,⟨Z2250,(R Z5792 u45 45),Z2250,Z2250⟩,⟨Z3328,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z840 65),Z4599,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),(R (R Z6022 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,(R Z7449 u28 28),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7463,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4610,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5257,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6058,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z189 u76 76),Z3835,Z7798,(R Z189 u76 76)⟩,⟨(R Z1049 u29 29),(R (R Z4746 u14 14) u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1862,(R Z5394 u45 45),Z1862,Z1862⟩,⟨Z2831,(R (R Z6682 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z387,(R Z4062 u14 14),Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R Z4880 u45 45) u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 Z2061 112),Z5594,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2963 121),(R (R Z6867 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,Z4324,Z629,Z629⟩,⟨Z1424,(R Z4998 u14 14),Z1424,Z1424⟩,⟨(R u42 Z2258 42),Z5803,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3341,(R (R Z7165 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3656,Z7547,(R u65 Z24 65)⟩,⟨(R Z890 u20 20),(R Z4639 u45 45),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1750 102),Z5301,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2635 u52 52),Z6182,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z287,Z3881,(R (R Z7830 u52 52) u116 116),Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4784 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1911,Z5417,Z1911,Z1911⟩,⟨Z2856,Z6739,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z431 65),(R Z4111 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1256 u29 29),(R Z4902 u76 76),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u57 Z2097 57),(R Z5631 u45 45),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),(R Z6949 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4366,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5035 u14 14) u45 45),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5826 u45 45),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3390,(R (R Z7213 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R (R Z7641 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨Z1797,Z5322,Z1797,Z1797⟩,⟨Z2732,Z6358,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3976 u14 14) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z4808 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5453,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2876,Z6782,Z2876,Z2876⟩⟩,⟨⟨Z496,Z4230,Z496,Z496⟩,⟨Z1316,(R Z4940 u14 14),Z1316,Z1316⟩,⟨Z2189,Z5675,Z2189,Z2189⟩,⟨Z3107,(R (R Z7036 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z740 71),Z4459,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,Z5193,Z1588,Z1588⟩,⟨Z2443,Z5857,Z2443,Z2443⟩,⟨Z3488,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R Z7741 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4715,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,Z5357,Z1827,Z1827⟩,⟨(R u126 Z2800 126),(R (R Z6486 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z4843 u76 76),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z5496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z6839 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R Z4284 u45 45),Z545,Z545⟩,⟨(R Z1365 u28 28),(R Z4963 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2232,Z5698,Z2232,Z2232⟩,⟨Z3257,Z7100,Z3257,Z3257⟩⟩,⟨⟨(R u112 Z799 112),Z4495,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1637,Z5221,Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z5958,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R (R Z7292 u52 52) u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,Z7471,(R u1 Z10 1)⟩,⟨Z859,Z4619,Z859,Z859⟩,⟨(R u65 Z1701 65),Z5281,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6102,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7808,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z4750 u14 14) u76 76),Z1056,Z1056⟩,⟨(R Z1868 u116 116),Z5404,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2836,Z6706,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),(R Z4071 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z4890 u76 76),Z1223,Z1223⟩,⟨(R u102 Z2068 102),(R Z5617 u45 45),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6881 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4339 u45 45),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1431 84),(R (R Z5021 u14 14) u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2276,Z5807,Z2276,Z2276⟩,⟨Z3355,Z7181,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7592 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R Z4643 u45 45),Z897,Z897⟩,⟨(R Z1762 u106 106),Z5305,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2655,(R (R Z6226 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u102 Z291 102),Z3885,Z7845,(R u102 Z291 102)⟩,⟨Z1103,(R (R Z4791 u45 45) u76 76),Z1103,Z1103⟩,⟨(R u102 Z1953 102),Z5437,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2860,(R (R Z6746 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u42 Z450 42),(R Z4119 u14 14),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1271 121),(R Z4924 u14 14),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6968,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4436,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,(R Z5045 u14 14),Z1559,Z1559⟩,⟨(R u112 Z2429 112),(R Z5830 u45 45),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R (R Z7225 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),Z4694,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,Z5326,Z1808,Z1808⟩,⟨(R (R Z2743 u54 54) u61 61),Z6378,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3990 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z4812 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z5477,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6794,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z512,Z4241,Z512,Z512⟩,⟨(R Z1336 u94 94),(R Z4947 u14 14),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2202,Z5679,Z2202,Z2202⟩,⟨(R (R Z3123 u116 116) u128 128),Z7046,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4463,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),Z5202,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u112 Z2487 112),Z5861,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z4723,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1836,Z5361,Z1836,Z1836⟩,⟨(R u126 Z2809 126),Z6530,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4035 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,(R Z4847 u76 76),Z1198,Z1198⟩,⟨(R u71 Z2021 71),Z5501,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R Z6844 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z551,Z4298,Z551,Z551⟩,⟨Z1373,(R Z4982 u14 14),Z1373,Z1373⟩,⟨Z2239,Z5703,Z2239,Z2239⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7118 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z811,Z4506,Z811,Z811⟩,⟨(R (R Z1654 u94 94) u128 128),Z5241,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7416,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7502 u28 28),(R u1 Z16 1)⟩,⟨Z873,(R Z4628 u45 45),Z873,Z873⟩,⟨Z1712,(R Z5286 u45 45),Z1712,Z1712⟩,⟨Z2611,Z6122,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R (R Z7815 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4772 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5408,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2840,Z6717,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),(R Z4086 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z4894 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u112 Z2073 112),Z5622,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,Z4347,Z647,Z647⟩,⟨(R Z1443 u76 76),(R Z5026 u14 14),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2336,Z5811,Z2336,Z2336⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7613,(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z4647 u45 45),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,Z5310,Z1782,Z1782⟩,⟨Z2659,(R (R Z6286 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z303 7),Z3911,(R (R Z7852 u52 52) u116 116),(R u7 Z303 7)⟩,⟨(R Z1124 u94 94),(R Z4796 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z1960 102),Z5441,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2865,Z6752,Z2865,Z2865⟩⟩,⟨⟨Z472,Z4206,Z472,Z472⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4931 u14 14),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u42 Z2140 42),Z5646,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z3059 121),(R (R Z6980 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4440 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5049 u14 14),Z1571,Z1571⟩,⟨(R u112 Z2433 112),(R Z5834 u45 45),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,Z7244,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R (R Z7728 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z4703,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1816,Z5346,Z1816,Z1816⟩,⟨Z2755,Z6398,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z331 71),(R Z4002 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4832 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z5482 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2908,Z6811,Z2908,Z2908⟩⟩,⟨⟨Z519,Z4262,Z519,Z519⟩,⟨Z1341,(R Z4951 u14 14),Z1341,Z1341⟩,⟨Z2213,(R Z5684 u45 45),Z2213,Z2213⟩,⟨Z3231,Z7069,Z3231,Z3231⟩⟩,⟨⟨Z764,Z4477,Z764,Z764⟩,⟨Z1598,Z5209,Z1598,Z1598⟩,⟨(R u112 (R Z2502 u110 110) 112),Z5865,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3506,Z7269,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3825,(R (R (R Z7757 u28 28) u52 52) u116 116),Z159⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4734 u14 14) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1845,Z5385,Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z6598,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4043 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z4871 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2036,Z5505,Z2036,Z2036⟩,⟨(R u121 Z2951 121),(R (R Z6854 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z561,Z4304,Z561,Z561⟩,⟨Z1388,(R Z4987 u14 14),Z1388,Z1388⟩,⟨(R u42 Z2244 42),Z5707,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3321,(R Z7132 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z825 1),(R Z4590 u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),Z5246,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z6002,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,(R Z7444 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7513,(R u65 Z20 65)⟩,⟨Z884,(R Z4635 u45 45),Z884,Z884⟩,⟨(R u42 Z1732 42),(R Z5290 u45 45),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2629,Z6150,Z2629,Z2629⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3866,Z7824,(R (R Z269 u14 14) u38 38)⟩,⟨Z1079,(R Z4780 u76 76),Z1079,Z1079⟩,⟨(R u102 Z1900 102),Z5413,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2852,Z6731,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),(R Z4099 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z4898 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z5627 u45 45),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6920,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,Z4356,Z689,Z689⟩,⟨(R u93 Z1490 93),(R (R Z5031 u14 14) u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5815,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,(R (R Z7200 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7628 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z908,Z4681,Z908,Z908⟩,⟨Z1792,Z5315,Z1792,Z1792⟩,⟨(R Z2663 u116 116),Z6318,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3959,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z4801 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1969 102),Z5449,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2872,Z6757,Z2872,Z2872⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4222 u45 45),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4935 u14 14),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5650,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4451,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1581 93),(R Z5053 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2438,Z5853,Z2438,Z2438⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨Z969,Z4709,Z969,Z969⟩,⟨Z1820,Z5350,Z1820,Z1820⟩,⟨(R Z2767 u125 125),Z6438,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4020 u45 45) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z4836 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5486 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6818,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4278,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R (R Z4958 u14 14) u45 45),Z1358,Z1358⟩,⟨Z2222,Z5694,Z2222,Z2222⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7080 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z787,(R Z4483 u45 45),Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5216,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z5870,Z2507,Z2507⟩,⟨Z3524,(R (R Z7276 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R (R (R Z7768 u28 28) u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4739 u14 14) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1851,Z5389,Z1851,Z1851⟩,⟨Z2827,Z6638,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),(R Z4055 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z4875 u76 76),Z1212,Z1212⟩,⟨(R Z2055 u48 48),Z5589,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4311,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1392,(R Z4993 u14 14),Z1392,Z1392⟩,⟨Z2251,(R Z5793 u45 45),Z2251,Z2251⟩,⟨Z3333,(R Z7136 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),Z4601,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5253,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2551 121),Z6034,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R Z7450 u28 28),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7465,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4612,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5277 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6066,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z194,Z3837,Z7799,Z194⟩,⟨(R u93 Z1051 93),(R (R Z4747 u14 14) u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1865 u116 116),(R Z5395 u45 45),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2832,(R (R Z6694 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),(R Z4063 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z4881 u45 45) u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2062,Z5595,Z2062,Z2062⟩,⟨(R (R u121 Z2964 121) u125 125),Z6874,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 Z631 93),Z4334,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1425 84),(R Z4999 u14 14),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2262,Z5804,Z2262,Z2262⟩,⟨Z3351,(R (R Z7168 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R (R Z7562 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z4640 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1751 102),Z5302,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2637 u52 52),Z6198,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u102 Z288 102),Z3882,(R (R Z7832 u52 52) u116 116),(R u102 Z288 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4786 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,Z5431,Z1914,Z1914⟩,⟨Z2857,Z6741,Z2857,Z2857⟩⟩,⟨⟨Z436,(R Z4114 u14 14),Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z4903 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z5638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),Z6950,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4367,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5042 u14 14),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5827 u45 45),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3422,(R Z7217 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z932,Z4688,Z932,Z932⟩,⟨Z1799,Z5323,Z1799,Z1799⟩,⟨Z2735,Z6366,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z3982 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4809 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5473 u45 45),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2877,(R Z6783 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z497,Z4231,Z497,Z497⟩,⟨Z1317,(R Z4943 u14 14),Z1317,Z1317⟩,⟨Z2194,Z5676,Z2194,Z2194⟩,⟨(R (R Z3118 u116 116) u128 128),Z7038,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4460,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,Z5196,Z1589,Z1589⟩,⟨Z2444,Z5858,Z2444,Z2444⟩,⟨Z3489,(R Z7256 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4716,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1829,Z5358,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z6506,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4031 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z4844 u76 76),Z1191,Z1191⟩,⟨(R u71 Z2016 71),Z5497,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z6840 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z547,Z4290,Z547,Z547⟩,⟨(R Z1366 u28 28),(R Z4964 u14 14),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2236,Z5699,Z2236,Z2236⟩,⟨(R (R Z3258 u125 125) u128 128),Z7104,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u112 Z800 112),Z4498,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1638,Z5235,Z1638,Z1638⟩,⟨(R u57 Z2522 57),Z5962,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,(R Z7358 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R (R Z7472 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z864,(R Z4625 u45 45),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5282,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z6110,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,Z7809,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1058 93),(R Z4768 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1869 u116 116),Z5405,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2837,(R (R Z6710 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z401 1),(R Z4072 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1224,(R Z4891 u76 76),Z1224,Z1224⟩,⟨(R u112 (R u102 Z2070 102) 112),Z5619,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3018,(R (R Z6883 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z638,(R Z4340 u45 45),Z638,Z638⟩,⟨Z1433,(R Z5023 u14 14),Z1433,Z1433⟩,⟨(R u112 Z2285 112),Z5808,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3357,Z7183,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7593 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z4644 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨Z2656,Z6230,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R (R Z7848 u52 52) u116 116),(R u102 Z292 102)⟩,⟨Z1105,(R Z4793 u76 76),Z1105,Z1105⟩,⟨(R u102 Z1954 102),Z5438,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2862,Z6747,Z2862,Z2862⟩⟩,⟨⟨(R u42 Z455 42),Z4191,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4925 u14 14),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),Z5642,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),(R Z6972 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4437 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,(R Z5046 u14 14),Z1560,Z1560⟩,⟨(R u112 Z2430 112),(R Z5831 u45 45),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,Z7227,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),Z4695,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1813,Z5340,Z1813,Z1813⟩,⟨(R (R Z2744 u54 54) u61 61),Z6386,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3992 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z4826 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5478,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6795,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,Z4246,Z514,Z514⟩,⟨(R Z1337 u94 94),(R Z4948 u14 14),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,(R Z5681 u45 45),Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z7048,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4465,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),Z5204,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2489 112),Z5862,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3501,(R (R Z7263 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z4729,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1842 u52 52),Z5362,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6554 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4036 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,(R Z4848 u76 76),Z1202,Z1202⟩,⟨(R u71 Z2022 71),Z5502,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z6845 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z553,Z4299,Z553,Z553⟩,⟨Z1375,(R (R Z4983 u14 14) u45 45),Z1375,Z1375⟩,⟨Z2240,Z5704,Z2240,Z2240⟩,⟨Z3317,(R (R Z7126 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5243,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2538 121),Z5986,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7418,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7503,(R u1 Z17 1)⟩,⟨Z881,(R Z4630 u45 45),Z881,Z881⟩,⟨(R u42 Z1714 42),(R Z5287 u45 45),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R Z2612 u116 116),Z6126,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R (R Z7817 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z4775 u76 76),Z1072,Z1072⟩,⟨(R Z1897 u45 45),Z5409,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2842,Z6719,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4089 u14 14) u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R Z4895 u76 76),Z1228,Z1228⟩,⟨(R u112 Z2074 112),Z5623,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3022 57),Z6905,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z679,Z4350,Z679,Z679⟩,⟨(R u93 Z1484 93),(R Z5027 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2339,Z5812,Z2339,Z2339⟩,⟨Z3375,Z7193,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7615,(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z4648 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z5311,Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z6294,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3939,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R Z4797 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z1962 102),Z5445,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2866,Z6753,Z2866,Z2866⟩⟩,⟨⟨Z483,Z4218,Z483,Z483⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4932 u14 14),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5647,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z3060 121),(R Z6982 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4446,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,(R Z5050 u14 14),Z1572,Z1572⟩,⟨(R u112 Z2434 112),(R Z5835 u45 45),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R (R Z7246 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7729,(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z4704,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1817,Z5347,Z1817,Z1817⟩,⟨Z2758,Z6402,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R Z4003 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z4833 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),(R Z5483 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z6813,Z2914,Z2914⟩⟩,⟨⟨Z531,Z4263,Z531,Z531⟩,⟨Z1352,(R Z4953 u14 14),Z1352,Z1352⟩,⟨Z2217,(R Z5685 u45 45),Z2217,Z2217⟩,⟨(R (R Z3232 u61 61) u64 64),Z7071,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z775,Z4478,Z775,Z775⟩,⟨Z1604,Z5210,Z1604,Z1604⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z5866,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3517,(R (R Z7270 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z7759 u28 28),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4735 u14 14) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1846,Z5386,Z1846,Z1846⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6602,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4046 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u20 20),(R Z4872 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2052 u38 38) u48 48),Z5506,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,Z4306,Z564,Z564⟩,⟨Z1389,(R Z4988 u14 14),Z1389,Z1389⟩,⟨(R u42 Z2245 42),(R Z5790 u45 45),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3325,(R Z7133 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z827 1),(R Z4592 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),Z5249,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6006,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z7445 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R Z7520 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4636 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1739 102),(R Z5291 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,(R (R Z6162 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z270 u38 38),Z3868,(R (R Z7825 u52 52) u116 116),(R Z270 u38 38)⟩,⟨Z1082,(R Z4781 u76 76),Z1082,Z1082⟩,⟨(R u102 Z1902 102),Z5414,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2853,Z6733,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z427 65),(R Z4102 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z4899 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5628 u45 45),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3032 57),Z6925,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z700 u110 110),Z4358,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5032 u14 14) u45 45),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5823 u45 45),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7632 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z909,Z4682,Z909,Z909⟩,⟨Z1793,Z5318,Z1793,Z1793⟩,⟨(R Z2664 u116 116),(R (R Z6342 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z4804 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5450,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2873,Z6760,Z2873,Z2873⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4223 u45 45),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4936 u14 14),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2151 42),Z5652,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6997 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4453,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1582 93),(R Z5054 u14 14),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2439,Z5854,Z2439,Z2439⟩,⟨Z3470,(R Z7252 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R Z7736 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4711,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z5351,Z1822,Z1822⟩,⟨(R Z2769 u125 125),(R (R Z6442 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4025 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z4837 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z5487 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R (R Z6827 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4281 u45 45),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1362 u28 28),(R Z4960 u14 14),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2223,Z5695,Z2223,Z2223⟩,⟨(R Z3237 u61 61),Z7083,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u112 Z788 112),(R Z4484 u45 45),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5218,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z5871,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R (R Z7285 u52 52) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3830,(R (R Z7774 u52 52) u116 116),(R u84 Z179 84)⟩,⟨Z1023,(R (R Z4742 u14 14) u76 76),Z1023,Z1023⟩,⟨Z1853,(R Z5391 u45 45),Z1853,Z1853⟩,⟨Z2828,Z6642,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z368 71),(R Z4058 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R (R Z4877 u45 45) u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z5590 u45 45),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z2957 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4318,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,(R (R Z4994 u14 14) u45 45),Z1393,Z1393⟩,⟨Z2252,(R Z5794 u45 45),Z2252,Z2252⟩,⟨Z3335,(R (R Z7143 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4602,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),Z5254,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2556,Z6046,Z2556,Z2556⟩,⟨Z3572,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R (R Z7466 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4614,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6074,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,Z7800,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z4748 u14 14) u76 76),Z1053,Z1053⟩,⟨Z1866,(R Z5396 u45 45),Z1866,Z1866⟩,⟨Z2833,Z6698,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),(R Z4064 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R (R Z4882 u45 45) u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 Z2064 112),Z5596,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6876 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z632,(R Z4337 u45 45),Z632,Z632⟩,⟨Z1427,(R Z5000 u14 14),Z1427,Z1427⟩,⟨(R u112 Z2273 112),Z5805,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,(R (R Z7170 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R (R Z7566 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z4641 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,Z5303,Z1754,Z1754⟩,⟨Z2651,Z6206,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z289 102),Z3883,Z7839,(R u102 Z289 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4787 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z5434,Z1923,Z1923⟩,⟨Z2858,Z6744,Z2858,Z2858⟩⟩,⟨⟨Z440,(R Z4115 u14 14),Z440,Z440⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4921 u14 14),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2123 121),Z5639,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R (R Z6957 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,Z4422,Z705,Z705⟩,⟨Z1553,(R Z5043 u14 14),Z1553,Z1553⟩,⟨(R Z2426 u48 48),(R Z5828 u45 45),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R (R Z7683 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z935,Z4690,Z935,Z935⟩,⟨Z1803,Z5324,Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u61 61),Z6370,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3986 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z4810 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z5475,Z1977,Z1977⟩,⟨Z2878,Z6789,Z2878,Z2878⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨Z1322,(R (R Z4944 u14 14) u45 45),Z1322,Z1322⟩,⟨Z2196,Z5677,Z2196,Z2196⟩,⟨(R (R Z3119 u116 116) u128 128),Z7042,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4461,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),Z5199,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2453,Z5859,Z2453,Z2453⟩,⟨Z3491,Z7258,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R Z7744 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4719,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,Z5359,Z1831,Z1831⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6514,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4033 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z4845 u76 76),Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z5498,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z6841 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z548,Z4291,Z548,Z548⟩,⟨Z1370,(R Z4965 u14 14),Z1370,Z1370⟩,⟨Z2237,Z5701,Z2237,Z2237⟩,⟨(R (R Z3259 u125 125) u128 128),Z7107,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u112 Z804 112),Z4502,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1640,Z5238,Z1640,Z1640⟩,⟨(R u57 Z2524 57),Z5970,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,Z7398,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R (R Z7484 u52 52) u116 116),(R u1 Z14 1)⟩,⟨Z869,(R Z4626 u45 45),Z869,Z869⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z6114,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R (R Z7810 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4769 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1870 u116 116),Z5406,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2838,Z6713,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),(R Z4074 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R Z4892 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z5620,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u57 Z3019 57),(R (R Z6899 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4345,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1435 84),(R Z5024 u14 14),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5809,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3359,Z7189,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z4645 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,Z5308,Z1773,Z1773⟩,⟨Z2657,Z6238,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z293 102),(R Z3895 u76 76),(R (R Z7849 u52 52) u116 116),(R u102 Z293 102)⟩,⟨Z1108,(R Z4794 u76 76),Z1108,Z1108⟩,⟨(R u102 Z1956 102),Z5439,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2863,Z6749,Z2863,Z2863⟩⟩,⟨⟨(R u42 Z456 42),Z4195,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1276 121),(R Z4928 u14 14),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),Z5643,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3057 121),Z6973,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4438 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z5047 u14 14),Z1562,Z1562⟩,⟨(R u112 Z2431 112),(R Z5832 u45 45),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,Z7231,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z7710 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z4699,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,Z5343,Z1814,Z1814⟩,⟨(R Z2745 u61 61),Z6390,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3998 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z4829 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z5479,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6804 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4247,Z515,Z515⟩,⟨(R Z1339 u94 94),(R Z4949 u14 14),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R Z5682 u45 45),Z2210,Z2210⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7049,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),Z5206,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 Z2498 112),Z5863,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3503,Z7265,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R Z7750 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),Z4730,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1843 u52 52),(R Z5382 u45 45),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2813 126),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4038 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z4868 u45 45) u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z5503,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z555,Z4300,Z555,Z555⟩,⟨Z1377,(R Z4985 u14 14),Z1377,Z1377⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨Z3318,(R Z7128 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5244,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5994,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3555,Z7420,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7510 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z882,(R Z4631 u45 45),Z882,Z882⟩,⟨(R u42 Z1720 42),(R Z5288 u45 45),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2613,(R Z6130 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3863,(R (R Z7821 u52 52) u116 116),Z247⟩,⟨Z1076,(R (R Z4776 u45 45) u76 76),Z1076,Z1076⟩,⟨(R u102 Z1898 102),Z5411,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2843,Z6720,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4091 u14 14) u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R Z4896 u76 76),Z1232,Z1232⟩,⟨Z2075,Z5624,Z2075,Z2075⟩,⟨(R u57 Z3029 57),Z6906,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z680,Z4351,Z680,Z680⟩,⟨(R u93 Z1485 93),(R Z5028 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5813,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3378,Z7195,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R Z7616 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z4675,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6298,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3951,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R Z4798 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1963 102),(R Z5446 u45 45),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2868,(R Z6754 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z487 u76 76),Z4220,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1288,(R Z4933 u14 14),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5648,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3069,Z6983,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z722 7),Z4447,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u29 29),(R Z5051 u14 14),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u112 Z2435 112),(R Z5836 u45 45),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3441,(R Z7248 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R (R Z7732 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z4706,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,Z5348,Z1818,Z1818⟩,⟨Z2761,Z6414,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z4014 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z4834 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5484 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,Z6815,Z2920,Z2920⟩⟩,⟨⟨Z535,Z4266,Z535,Z535⟩,⟨Z1353,(R Z4954 u14 14),Z1353,Z1353⟩,⟨Z2219,(R Z5686 u45 45),Z2219,Z2219⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7072 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4479,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z5868,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3827,(R (R (R Z7761 u28 28) u52 52) u116 116),Z163⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4736 u14 14) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1848,Z5387,Z1848,Z1848⟩,⟨Z2825,Z6614,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R Z4047 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z4873 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2053 u38 38),Z5507,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2953 121),Z6858,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4307,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1390,(R Z4989 u14 14),Z1390,Z1390⟩,⟨(R u42 Z2246 42),(R Z5791 u45 45),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3326,(R Z7134 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z828 1),Z4598,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1668 1),(R Z5250 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z6018,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7446 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7539,(R u65 Z22 65)⟩,⟨(R Z886 u20 20),(R Z4637 u45 45),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1741,Z5298,Z1741,Z1741⟩,⟨Z2633,Z6166,Z2633,Z2633⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3875,(R (R Z7828 u52 52) u116 116),(R (R Z272 u14 14) u38 38)⟩,⟨Z1088,(R Z4782 u76 76),Z1088,Z1088⟩,⟨(R u102 Z1903 102),Z5415,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2854,Z6737,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),(R Z4103 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R Z4900 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5629 u45 45),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z3033 57),Z6926,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4362,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5033 u14 14) u45 45),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2401,(R Z5824 u45 45),Z2401,Z2401⟩,⟨Z3386,Z7204,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7633 u28 28),(R u1 Z38 1)⟩,⟨Z910,Z4683,Z910,Z910⟩,⟨Z1794,(R Z5319 u45 45),Z1794,Z1794⟩,⟨Z2665,Z6350,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3974 u14 14) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z4805 u45 45) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5451,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2874,(R (R Z6762 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4224 u45 45),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4937 u14 14),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5672 u45 45),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4455,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1583 93),(R Z5055 u14 14),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,Z5855,Z2440,Z2440⟩,⟨Z3471,(R Z7253 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3786,(R Z7737 u28 28),Z88⟩,⟨(R u84 Z998 84),Z4713,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1823,Z5354,Z1823,Z1823⟩,⟨(R Z2770 u125 125),Z6446,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4026 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z4840 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z5494,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6835,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4282 u45 45),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1363 u28 28),(R Z4961 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,Z5696,Z2224,Z2224⟩,⟨Z3255,Z7084,Z3255,Z3255⟩⟩,⟨⟨(R u112 Z794 112),Z4490,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5219,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z5872,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R (R Z7288 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3832,(R (R Z7789 u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R Z1044 u29 29),(R (R (R Z4743 u14 14) u45 45) u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1857,(R Z5392 u45 45),Z1857,Z1857⟩,⟨Z2829,(R (R Z6646 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z369 71),(R Z4059 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),(R (R Z4878 u45 45) u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z5592,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R u121 Z2961 121),Z6864,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4319,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1421,(R Z4996 u14 14),Z1421,Z1421⟩,⟨(R u42 Z2256 42),(R Z5795 u45 45),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3337,(R (R Z7150 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z847 65),Z4603,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z5255,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6050,Z2560,Z2560⟩,⟨Z3574,(R Z7452 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38386 ok38386)
